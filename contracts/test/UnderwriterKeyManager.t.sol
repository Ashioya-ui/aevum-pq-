// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {VerigroundTest} from "./VerigroundTest.t.sol";
import {UnderwriterKeyManager} from "../src/UnderwriterKeyManager.sol";

/// @title UnderwriterKeyManager suite
/// @notice The 3-role RBAC trust root: signer registration, epoch
/// rotation (revocation-by-rotation), SETTLEMENT_ROLE payout recording and
/// the autonomous self-freeze, guardian unfreeze.
contract UnderwriterKeyManagerTest is VerigroundTest {
    UnderwriterKeyManager internal km;

    function setUp() public {
        _deploySystems(1_000e18);
        km = keys;
    }

    function test_roles_wired() public view {
        assertTrue(km.hasRole(km.DEFAULT_ADMIN_ROLE(), address(this)));
        assertTrue(km.hasRole(km.GUARDIAN_ROLE(), address(this)));
        assertTrue(km.hasRole(km.UPUNDERWRITER_ROLE(), signer));
        assertTrue(km.hasRole(km.SETTLEMENT_ROLE(), address(guard)));
    }

    function test_register_signer_sets_epoch_and_role() public {
        address fresh = makeAddr("fresh-signer");
        vm.prank(address(this));
        km.registerSigner(fresh, 42);
        assertEq(km.signerEpochs(fresh), 42);
        assertTrue(km.hasRole(km.UPUNDERWRITER_ROLE(), fresh));
        assertTrue(km.isValidUnderwriter(fresh, 42));
        // Wrong epoch is invalid — rotation kills old certificates.
        assertFalse(km.isValidUnderwriter(fresh, 41));
        assertFalse(km.isValidUnderwriter(fresh, 43));
    }

    function test_only_guardian_may_register() public {
        address rogue = makeAddr("rogue");
        vm.prank(rogue);
        vm.expectRevert();
        km.registerSigner(rogue, 1);
    }

    function test_rotation_revokes_old_and_bumps_epoch() public {
        address fresh = makeAddr("rotated-signer");
        vm.startPrank(address(this));
        km.rotateSigner(signer, fresh);
        vm.stopPrank();
        // The old signer is fully revoked.
        assertFalse(km.hasRole(km.UPUNDERWRITER_ROLE(), signer));
        assertFalse(km.isValidUnderwriter(signer, EPOCH));
        // The new signer operates one epoch higher.
        assertEq(km.signerEpochs(fresh), 1);
        assertTrue(km.isValidUnderwriter(fresh, 1));
    }

    function test_record_payout_requires_settlement_role() public {
        address rogue = makeAddr("rogue");
        vm.prank(rogue);
        vm.expectRevert();
        km.recordPayout(signer, 1);
    }

    function test_self_freeze_on_abnormal_rolling_payouts() public {
        // Threshold 1_000e18: two payouts of 600e18 inside the window
        // cross it and the signer freezes autonomously.
        vm.prank(address(guard));
        km.recordPayout(signer, 600e18);
        assertTrue(km.isValidUnderwriter(signer, EPOCH));
        vm.prank(address(guard));
        vm.expectEmit(true, false, false, true, address(km));
        emit UnderwriterKeyManager.SignerSelfFrozen(signer, 1_200e18);
        km.recordPayout(signer, 600e18);
        assertTrue(km.frozenSigners(signer));
        // Frozen signers are invalid underwriters even at the right epoch.
        assertFalse(km.isValidUnderwriter(signer, EPOCH));
        // The freeze is auditable.
        assertEq(km.rollingPayout(signer), 1_200e18);
    }

    function test_guardian_unfreeze_resets_the_window() public {
        vm.prank(address(guard));
        km.recordPayout(signer, 2_000e18);
        assertTrue(km.frozenSigners(signer));
        vm.prank(address(this));
        km.unfreezeSigner(signer);
        assertFalse(km.frozenSigners(signer));
        assertTrue(km.isValidUnderwriter(signer, EPOCH));
        assertEq(km.rollingPayout(signer), 0);
    }

    function test_payout_window_rolls() public {
        vm.prank(address(guard));
        km.recordPayout(signer, 900e18);
        // Warp past the 1-day window: the accumulator resets.
        vm.warp(block.timestamp + 2 days);
        vm.prank(address(guard));
        km.recordPayout(signer, 900e18);
        // 900 (new window) ≤ threshold 1_000 → no freeze.
        assertFalse(km.frozenSigners(signer));
        assertEq(km.rollingPayout(signer), 900e18);
    }
}
