// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {VerigroundTest} from "./VerigroundTest.t.sol";
import {ParametricGuard} from "../src/ParametricGuard.sol";
import {ActionCertificate} from "../src/IVerigroundTypes.sol";

/// @title ParametricGuard suite (certificate oracle + state chain)
/// @notice EIP-712 verification (signature recovery, epoch validity,
/// deadline, frozen signers), the `feeBpsOf` curve, `verifyAndSettle`
/// chain continuity and fee charging, the pause, and guardian governance.
contract ParametricGuardTest is VerigroundTest {
    bytes32 internal constant ROOT_1 = bytes32(uint256(0xA11));
    bytes32 internal constant ROOT_2 = bytes32(uint256(0xA22));

    function setUp() public {
        _deploySystems(500_000e18);
    }

    // ------------------------------------------------------------------
    // The fee curve (§4 of the derivation — mirrors lorentz::fee_bps)
    // ------------------------------------------------------------------

    function test_fee_curve_endpoints_and_midpoints() public view {
        // Deep in the cone: 5 bps. At the boundary: 25 bps.
        assertEq(guard.feeBpsOf(10_000), 5);
        assertEq(guard.feeBpsOf(0), 25);
        // Convex midpoint values, identical to the Rust curve tests.
        assertEq(guard.feeBpsOf(7_500), 7);
        assertEq(guard.feeBpsOf(5_000), 10);
        // Monotone decreasing in slack over the whole range.
        uint256 prev = 25;
        for (int64 s = 0; s <= 10_000; s++) {
            uint256 f = guard.feeBpsOf(s);
            assertLe(f, prev);
            prev = f;
        }
    }

    // ------------------------------------------------------------------
    // verifyCertificate — the oracle
    // ------------------------------------------------------------------

    function test_valid_certificate_recovers_the_signer() public {
        ActionCertificate memory c = _midCert(AGENT_A, 0, bytes32(0), ROOT_1);
        (address recovered, bytes32 digest) = guard.verifyCertificate(c, _sign(c));
        assertEq(recovered, signer);
        // The guard's EIP-712 implementation matches the independent
        // test-local (spec) digest exactly.
        assertEq(digest, _certDigest(c));
    }

    function test_wrong_epoch_certificate_is_invalid() public {
        ActionCertificate memory c = _midCert(AGENT_A, 0, bytes32(0), ROOT_1);
        c.signerEpoch = EPOCH + 1;
        vm.expectRevert(
            abi.encodeWithSelector(ParametricGuard.InvalidUnderwriter.selector, signer)
        );
        guard.verifyCertificate(c, _sign(c));
    }

    function test_expired_certificate_reverts() public {
        ActionCertificate memory c = _midCert(AGENT_A, 0, bytes32(0), ROOT_1);
        c.deadline = uint64(block.timestamp);
        vm.warp(block.timestamp + 1);
        vm.expectRevert(
            abi.encodeWithSelector(ParametricGuard.CertificateExpired.selector, c.deadline)
        );
        guard.verifyCertificate(c, _sign(c));
    }

    function test_tampered_certificate_reverts() public {
        ActionCertificate memory c = _midCert(AGENT_A, 0, bytes32(0), ROOT_1);
        bytes memory sig = _sign(c);
        c.slackBps = 1; // signature no longer matches the digest
        vm.expectRevert(); // ECDSA recovery fails — fail-closed
        guard.verifyCertificate(c, sig);
    }

    function test_frozen_signer_is_rejected() public {
        vm.prank(address(guard));
        keys.recordPayout(signer, 600_000e18); // > threshold → self-freeze
        ActionCertificate memory c = _midCert(AGENT_A, 0, bytes32(0), ROOT_1);
        vm.expectRevert(
            abi.encodeWithSelector(ParametricGuard.InvalidUnderwriter.selector, signer)
        );
        guard.verifyCertificate(c, _sign(c));
    }

    // ------------------------------------------------------------------
    // verifyAndSettle — chain continuity + fee charging
    // ------------------------------------------------------------------

    function test_verifyAndSettle_advances_the_chain_and_charges_fee() public {
        _fund(AGENT_A, 100e18, address(guard));
        ActionCertificate memory c = _midCert(AGENT_A, 0, bytes32(0), ROOT_1);
        uint256 feeToBefore = token.balanceOf(feeTo);
        // slack 9375 → feeBps 6 → 6 bps of 100e18 = 0.06e18.
        guard.verifyAndSettle(c, _sign(c), 100e18);
        assertEq(token.balanceOf(feeTo) - feeToBefore, 0.06e18);
        assertEq(guard.agentStateRoot(AGENT_A), ROOT_1);
        assertEq(guard.agentNonce(AGENT_A), 1);
    }

    function test_verifyAndSettle_rejects_broken_chain() public {
        ActionCertificate memory c = _midCert(AGENT_A, 0, ROOT_2, ROOT_1); // wrong prev
        vm.expectRevert(
            abi.encodeWithSelector(
                ParametricGuard.StateRootMismatch.selector, AGENT_A, bytes32(0), ROOT_2
            )
        );
        guard.verifyAndSettle(c, _sign(c), 0);

        ActionCertificate memory c2 = _midCert(AGENT_A, 5, bytes32(0), ROOT_1); // wrong nonce
        vm.expectRevert(
            abi.encodeWithSelector(ParametricGuard.NonceMismatch.selector, AGENT_A, 0, 5)
        );
        guard.verifyAndSettle(c2, _sign(c2), 0);
    }

    function test_certificate_replay_is_refused_by_chain_advance() public {
        ActionCertificate memory c = _midCert(AGENT_A, 0, bytes32(0), ROOT_1);
        guard.verifyAndSettle(c, _sign(c), 0);
        // Same certificate again: the tracked chain moved on — the root
        // check fires first (the tracked root is now ROOT_1, the replay
        // still claims the zero genesis prev).
        vm.expectRevert(
            abi.encodeWithSelector(
                ParametricGuard.StateRootMismatch.selector, AGENT_A, ROOT_1, bytes32(0)
            )
        );
        guard.verifyAndSettle(c, _sign(c), 0);
        // The next link of the chain settles cleanly.
        ActionCertificate memory nextCert = _midCert(AGENT_A, 1, ROOT_1, ROOT_2);
        guard.verifyAndSettle(nextCert, _sign(nextCert), 0);
        assertEq(guard.agentStateRoot(AGENT_A), ROOT_2);
    }

    function test_zero_volume_settlement_charges_nothing() public {
        ActionCertificate memory c = _midCert(AGENT_A, 0, bytes32(0), ROOT_1);
        guard.verifyAndSettle(c, _sign(c), 0);
        assertEq(token.balanceOf(feeTo), 0);
    }

    // ------------------------------------------------------------------
    // Governance & pause
    // ------------------------------------------------------------------

    function test_pause_blocks_settlement() public {
        vm.prank(address(this));
        guard.setPaused(true);
        ActionCertificate memory c = _midCert(AGENT_A, 0, bytes32(0), ROOT_1);
        vm.expectRevert(ParametricGuard.PausedGuard.selector);
        guard.verifyAndSettle(c, _sign(c), 0);
    }

    function test_non_guardian_cannot_govern() public {
        address rogue = makeAddr("rogue");
        vm.prank(rogue);
        vm.expectRevert(
            abi.encodeWithSelector(ParametricGuard.NotGuardian.selector, rogue)
        );
        guard.setPaused(true);
        vm.prank(rogue);
        vm.expectRevert(
            abi.encodeWithSelector(ParametricGuard.NotGuardian.selector, rogue)
        );
        guard.anchorComplianceRoot(AGENT_A, ROOT_1);
    }
}
