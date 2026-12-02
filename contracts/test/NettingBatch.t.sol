// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {VerigroundTest} from "./VerigroundTest.t.sol";
import {ParametricGuard} from "../src/ParametricGuard.sol";
import {
    ActionCertificate,
    NettedBatchCertificate
} from "../src/IVerigroundTypes.sol";

/// @title NettingBatch suite (Category 2 — A2A dark pool)
/// @notice Atomic on-chain settlement of matched opposing intents: both
/// certificates EIP-712-verified and digest-bound into the batch, the
/// 12 bps internal netting spread, one-shot replay protection, state-chain
/// advancement, and every fail-closed tamper path.
contract NettingBatchTest is VerigroundTest {
    bytes32 internal constant ROOT_A1 = bytes32(uint256(0xA01));
    bytes32 internal constant ROOT_B1 = bytes32(uint256(0xB01));

    uint256 internal constant AMOUNT = 10e18;
    MockToken20 internal weth;
    MockToken20 internal usdc;

    ActionCertificate internal certA;
    ActionCertificate internal certB;
    NettedBatchCertificate internal batch;

    function setUp() public {
        _deploySystems(500_000e18);
        weth = new MockToken20();
        usdc = new MockToken20();
        // Both agents hold + approve their input tokens to the guard.
        weth.mint(AGENT_A, 1_000e18);
        usdc.mint(AGENT_B, 1_000e18);
        vm.prank(AGENT_A);
        weth.approve(address(guard), type(uint256).max);
        vm.prank(AGENT_B);
        usdc.approve(address(guard), type(uint256).max);
        _build();
    }

    /// The canonical opposing pair: A sells WETH for USDC, B sells USDC
    /// for WETH; the batch binds both certificate digests.
    function _build() internal {
        certA = _midCert(AGENT_A, 0, bytes32(0), ROOT_A1);
        certB = _midCert(AGENT_B, 0, bytes32(0), ROOT_B1);
        batch = NettedBatchCertificate({
            signerEpoch: EPOCH,
            nonce: 1,
            deadline: type(uint64).max,
            agentA: AGENT_A,
            agentB: AGENT_B,
            tokenA: address(weth),
            tokenB: address(usdc),
            amountA: AMOUNT,
            amountB: AMOUNT,
            nettingFeeBps: 12,
            intentADigest: _certDigest(certA),
            intentBDigest: _certDigest(certB),
            stateRootA: ROOT_A1,
            stateRootB: ROOT_B1
        });
    }

    function test_settle_happy_path_moves_funds_and_advances_chains() public {
        uint256 aWethBefore = weth.balanceOf(AGENT_A);
        uint256 bUsdcBefore = usdc.balanceOf(AGENT_B);
        guard.settleNettedBatch(batch, _signBatch(batch), certA, _sign(certA), certB, _sign(certB));
        // The 12 bps spread on 10e18 = 0.012e18, split 50/50: each side
        // delivers its amount minus 0.006e18; feeTo receives both legs.
        assertEq(weth.balanceOf(AGENT_A), aWethBefore - AMOUNT);
        assertEq(usdc.balanceOf(AGENT_B), bUsdcBefore - AMOUNT);
        assertEq(weth.balanceOf(AGENT_B), AMOUNT - 0.006e18);
        assertEq(usdc.balanceOf(AGENT_A), AMOUNT - 0.006e18);
        assertEq(weth.balanceOf(feeTo), 0.006e18);
        assertEq(usdc.balanceOf(feeTo), 0.006e18);
        // Both agents' state chains advanced to the certified post roots.
        assertEq(guard.agentStateRoot(AGENT_A), ROOT_A1);
        assertEq(guard.agentStateRoot(AGENT_B), ROOT_B1);
        assertEq(guard.agentNonce(AGENT_A), 1);
        assertEq(guard.agentNonce(AGENT_B), 1);
        assertTrue(guard.settledBatch(_batchDigest(batch)));
    }

    function test_replay_of_the_same_batch_is_refused() public {
        bytes memory sig = _signBatch(batch);
        guard.settleNettedBatch(batch, sig, certA, _sign(certA), certB, _sign(certB));
        vm.expectRevert(
            abi.encodeWithSelector(
                ParametricGuard.BatchAlreadySettled.selector, _batchDigest(batch)
            )
        );
        guard.settleNettedBatch(batch, sig, certA, _sign(certA), certB, _sign(certB));
    }

    function test_tampered_intent_digest_is_refused() public {
        batch.intentADigest = bytes32(uint256(0xDEAD));
        vm.expectRevert(
            abi.encodeWithSelector(
                ParametricGuard.IntentDigestMismatch.selector,
                0,
                _certDigest(certA), // got: the certificate's digest
                batch.intentADigest // want: the batch's bound digest
            )
        );
        guard.settleNettedBatch(batch, _signBatch(batch), certA, _sign(certA), certB, _sign(certB));
    }

    function test_agent_mismatch_between_cert_and_batch_is_refused() public {
        batch.agentA = makeAddr("not-agent-a");
        // Re-sign the tampered batch so the batch signature itself is valid.
        vm.expectRevert(
            abi.encodeWithSelector(
                ParametricGuard.BatchAgentMismatch.selector, 0, AGENT_A, batch.agentA
            )
        );
        guard.settleNettedBatch(batch, _signBatch(batch), certA, _sign(certA), certB, _sign(certB));
    }

    function test_self_netting_is_refused() public {
        batch.agentA = AGENT_A;
        batch.agentB = AGENT_A;
        vm.expectRevert(
            abi.encodeWithSelector(ParametricGuard.SelfNetting.selector, AGENT_A)
        );
        guard.settleNettedBatch(batch, _signBatch(batch), certA, _sign(certA), certB, _sign(certB));
    }

    function test_state_root_binding_is_enforced() public {
        batch.stateRootA = bytes32(uint256(0xBAD));
        vm.expectRevert(
            abi.encodeWithSelector(
                ParametricGuard.BatchStateRootMismatch.selector, 0, ROOT_A1, batch.stateRootA
            )
        );
        guard.settleNettedBatch(batch, _signBatch(batch), certA, _sign(certA), certB, _sign(certB));
    }

    function test_stale_agent_chain_is_refused() public {
        // Cert A's nonce is 1 while the tracked chain is at 0.
        certA.nonce = 1;
        batch.intentADigest = _certDigest(certA);
        vm.expectRevert(
            abi.encodeWithSelector(ParametricGuard.NonceMismatch.selector, AGENT_A, 0, 1)
        );
        guard.settleNettedBatch(batch, _signBatch(batch), certA, _sign(certA), certB, _sign(certB));
    }

    function test_unauthorized_batch_signer_is_refused() public {
        // Signed by a key that holds no UPUNDERWRITER_ROLE.
        uint256 roguePk = 0xBAD;
        bytes32 digest = _batchDigest(batch);
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(roguePk, digest);
        vm.expectRevert(
            abi.encodeWithSelector(
                ParametricGuard.InvalidUnderwriter.selector, vm.addr(roguePk)
            )
        );
        guard.settleNettedBatch(
            batch, abi.encodePacked(r, s, v), certA, _sign(certA), certB, _sign(certB)
        );
    }

    function test_sequential_batches_chain_cleanly() public {
        // First batch settles; the second pair (nonce 1 certs chaining from
        // ROOT_A1 / ROOT_B1) settles right after — full continuity.
        guard.settleNettedBatch(batch, _signBatch(batch), certA, _sign(certA), certB, _sign(certB));
        ActionCertificate memory certA2 = _midCert(AGENT_A, 1, ROOT_A1, bytes32(uint256(0xA02)));
        ActionCertificate memory certB2 = _midCert(AGENT_B, 1, ROOT_B1, bytes32(uint256(0xB02)));
        NettedBatchCertificate memory batch2 = NettedBatchCertificate({
            signerEpoch: EPOCH,
            nonce: 2,
            deadline: type(uint64).max,
            agentA: AGENT_A,
            agentB: AGENT_B,
            tokenA: address(weth),
            tokenB: address(usdc),
            amountA: AMOUNT,
            amountB: AMOUNT,
            nettingFeeBps: 12,
            intentADigest: _certDigest(certA2),
            intentBDigest: _certDigest(certB2),
            stateRootA: bytes32(uint256(0xA02)),
            stateRootB: bytes32(uint256(0xB02))
        });
        guard.settleNettedBatch(
            batch2, _signBatch(batch2), certA2, _sign(certA2), certB2, _sign(certB2)
        );
        assertEq(guard.agentStateRoot(AGENT_A), bytes32(uint256(0xA02)));
        assertEq(guard.agentStateRoot(AGENT_B), bytes32(uint256(0xB02)));
    }
}

/// @notice A second demo token for the two-sided netting fixture.
contract MockToken20 {
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    function mint(address to, uint256 amount) external {
        balanceOf[to] += amount;
    }

    function approve(address spender, uint256 amount) external returns (bool) {
        allowance[msg.sender][spender] = amount;
        return true;
    }

    function transferFrom(address from, address to, uint256 amount) external returns (bool) {
        require(allowance[from][msg.sender] >= amount, "insufficient allowance");
        allowance[from][msg.sender] -= amount;
        balanceOf[from] -= amount;
        balanceOf[to] += amount;
        return true;
    }
}
