// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "forge-std/Test.sol";
import {UnderwriterKeyManager} from "../src/UnderwriterKeyManager.sol";
import {ParametricGuard} from "../src/ParametricGuard.sol";
import {PrimeCreditVault} from "../src/PrimeCreditVault.sol";
import {AgentCDSMarket} from "../src/AgentCDSMarket.sol";
import {MockToken} from "../src/mocks/MockToken.sol";
import {
    ActionCertificate,
    NettedBatchCertificate,
    IParametricGuard,
    IPrimeCreditVault
} from "../src/IVerigroundTypes.sol";

/// @title VerigroundTest
/// @notice Shared fixture for the VERIGROUND Foundry suites: the full
/// contract wiring (keys → vault → guard → cds), an underwriter signing
/// key, and helpers to build and sign EIP-712 certificates exactly like
/// the off-chain kernel + vg-proxy do.
///
/// The digest helpers below re-implement the EIP-712 hashing **inside the
/// test** (no staticcall into the guard): they are usable inside call
/// arguments after `vm.expectRevert` / `vm.prank` (which a staticcall
/// would consume), and they independently cross-check the on-chain
/// implementation against the same spec the Rust engine implements.
abstract contract VerigroundTest is Test {
    /// @notice The underwriter test signing key (stands in for the
    /// vg-proxy EIP-712 signer).
    uint256 internal constant SIGNER_PK = 0xA11CE;
    /// @notice The epoch the test signer signs under.
    uint64 internal constant EPOCH = 1;
    /// @notice Default certified volume for test certificates (raw token
    /// units) — comfortably above every fee-base and draw in the suites.
    uint256 internal constant VOLUME = 1_000_000e18;

    // ---- EIP-712 typed data (byte-identical to vg-core signer.rs) ----
    bytes32 internal constant ACTION_CERT_TYPEHASH = keccak256(
        "ActionCertificate(uint64 signerEpoch,uint64 nonce,uint64 deadline,uint32 refusalCode,int64 slackBps,int64 maxLeverageBps,address agentId,bytes32 prevStateHash,bytes32 nextStateHash,bytes32 complianceLeaf,uint256 volume,uint64 maturity)"
    );
    bytes32 internal constant NETTED_BATCH_TYPEHASH = keccak256(
        "NettedBatchCertificate(uint64 signerEpoch,uint64 nonce,uint64 deadline,address agentA,address agentB,address tokenA,address tokenB,uint256 amountA,uint256 amountB,uint16 nettingFeeBps,bytes32 intentADigest,bytes32 intentBDigest,bytes32 stateRootA,bytes32 stateRootB)"
    );
    bytes32 internal constant EIP712_DOMAIN_TYPEHASH = keccak256(
        "EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)"
    );

    UnderwriterKeyManager internal keys;
    PrimeCreditVault internal vault;
    ParametricGuard internal guard;
    AgentCDSMarket internal cds;
    MockToken internal token;
    address internal signer;
    address internal feeTo = address(0xFEE);

    address internal AGENT_A = makeAddr("agent-a");
    address internal AGENT_B = makeAddr("agent-b");
    address internal LP_SENIOR = makeAddr("lp-senior");
    address internal LP_JUNIOR = makeAddr("lp-junior");
    address internal CDS_SELLER = makeAddr("cds-seller");
    address internal CDS_BUYER = makeAddr("cds-buyer");

    /// @notice Deploy the full system wiring.
    function _deploySystems(uint256 selfFreezeThreshold) internal {
        token = new MockToken("VERIGROUND Demo Dollar", "VGUSD", 1_000_000_000e18);
        keys = new UnderwriterKeyManager(address(this), selfFreezeThreshold, 1 days);
        vault = new PrimeCreditVault(token);
        guard = new ParametricGuard(
            keys,
            IPrimeCreditVault(address(vault)),
            token,
            100, // per-tx payout cap: 1% of TVL
            500, // rolling payout cap: 5% of TVL
            1 days
        );
        vault.setGuard(IParametricGuard(address(guard)));
        cds = new AgentCDSMarket(token, IParametricGuard(address(guard)));
        signer = vm.addr(SIGNER_PK);
        keys.registerSigner(signer, EPOCH);
        keys.grantRole(keys.SETTLEMENT_ROLE(), address(guard));
        // Timelocked fee-recipient wiring: queue, mature, execute.
        guard.queueGovernance(100, 500, 1 days, feeTo, 2_500);
        vm.warp(block.timestamp + guard.GOVERNANCE_DELAY());
        guard.executeGovernance();
        vm.warp(1);
    }

    /// @notice Build a certificate fixture. `prev`/`next` are the agent's
    /// state-root chain links; slack/leverage default to the kernel's
    /// mid-curve values (slack 9375 → fee 6 bps, leverage 45156 bps).
    /// `volume`/`maturity` are the v0.2 signed action parameters.
    function _cert(
        address agent,
        uint64 nonce,
        bytes32 prev,
        bytes32 next,
        int64 slackBps,
        int64 maxLeverageBps,
        uint256 volume,
        uint64 maturity
    ) internal pure returns (ActionCertificate memory) {
        return ActionCertificate({
            signerEpoch: EPOCH,
            nonce: nonce,
            deadline: type(uint64).max,
            refusalCode: 0,
            slackBps: slackBps,
            maxLeverageBps: maxLeverageBps,
            agentId: agent,
            prevStateHash: prev,
            nextStateHash: next,
            complianceLeaf: keccak256(abi.encodePacked("leaf", agent, nonce)),
            volume: volume,
            maturity: maturity
        });
    }

    /// @notice A mid-curve swap-intent certificate (slack 9375 → feeBps 6,
    /// leverage 10^4 + floor(4·9375²/10^4) = 45156 bps, volume `VOLUME`,
    /// no maturity).
    function _midCert(address agent, uint64 nonce, bytes32 prev, bytes32 next)
        internal
        view
        returns (ActionCertificate memory)
    {
        return _cert(agent, nonce, prev, next, 9375, 45_156, VOLUME, 0);
    }

    /// @notice The EIP-712 domain separator over the deployed guard
    /// (test-local — no contract calls).
    function _domainSeparator() internal view returns (bytes32) {
        return keccak256(
            abi.encode(
                EIP712_DOMAIN_TYPEHASH,
                keccak256(bytes("VERIGROUND")),
                keccak256(bytes("0.2")),
                block.chainid,
                address(guard)
            )
        );
    }

    /// @notice The EIP-712 digest of an ActionCertificate (test-local).
    function _certDigest(ActionCertificate memory c) internal view returns (bytes32) {
        return keccak256(
            abi.encodePacked(
                "\x19\x01",
                _domainSeparator(),
                keccak256(
                    abi.encode(
                        ACTION_CERT_TYPEHASH,
                        c.signerEpoch,
                        c.nonce,
                        c.deadline,
                        c.refusalCode,
                        c.slackBps,
                        c.maxLeverageBps,
                        c.agentId,
                        c.prevStateHash,
                        c.nextStateHash,
                        c.complianceLeaf,
                        c.volume,
                        c.maturity
                    )
                )
            )
        );
    }

    /// @notice The EIP-712 digest of a NettedBatchCertificate (test-local).
    function _batchDigest(NettedBatchCertificate memory b) internal view returns (bytes32) {
        return keccak256(
            abi.encodePacked(
                "\x19\x01",
                _domainSeparator(),
                keccak256(
                    abi.encode(
                        NETTED_BATCH_TYPEHASH,
                        b.signerEpoch,
                        b.nonce,
                        b.deadline,
                        b.agentA,
                        b.agentB,
                        b.tokenA,
                        b.tokenB,
                        b.amountA,
                        b.amountB,
                        b.nettingFeeBps,
                        b.intentADigest,
                        b.intentBDigest,
                        b.stateRootA,
                        b.stateRootB
                    )
                )
            )
        );
    }

    /// @notice Sign a certificate with the test underwriter key
    /// (65-byte `(r ‖ s ‖ v)`, v ∈ {27, 28} — exactly the vg-proxy format).
    function _sign(ActionCertificate memory c) internal view returns (bytes memory) {
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(SIGNER_PK, _certDigest(c));
        return abi.encodePacked(r, s, v);
    }

    /// @notice Sign a netted batch with the test underwriter key.
    function _signBatch(NettedBatchCertificate memory b) internal view returns (bytes memory) {
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(SIGNER_PK, _batchDigest(b));
        return abi.encodePacked(r, s, v);
    }

    /// @notice Fund + approve an account from the token owner faucet.
    function _fund(address account, uint256 amount, address spender) internal {
        token.mint(account, amount);
        vm.prank(account);
        token.approve(spender, type(uint256).max);
    }
}
