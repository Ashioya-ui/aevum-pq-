// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// @title IVerigroundTypes
/// @notice VERIGROUND DeFi v0.2 — shared EIP-712 typed data + vault
/// interface. The two typed-data structs and their type hashes are
/// byte-identical to the off-chain engine (`crates/vg-core/src/signer.rs`):
///
///   ACTION_CERT_TYPE     = "ActionCertificate(uint64 signerEpoch,uint64
///     nonce,uint64 deadline,uint32 refusalCode,int64 slackBps,int64
///     maxLeverageBps,address agentId,bytes32 prevStateHash,bytes32
///     nextStateHash,bytes32 complianceLeaf,uint256 volume,uint64 maturity)"
///
///   NETTED_BATCH_TYPE    = "NettedBatchCertificate(uint64 signerEpoch,
///     uint64 nonce,uint64 deadline,address agentA,address agentB,address
///     tokenA,address tokenB,uint256 amountA,uint256 amountB,uint16
///     nettingFeeBps,bytes32 intentADigest,bytes32 intentBDigest,bytes32
///     stateRootA,bytes32 stateRootB)"
///
/// The EIP-712 domain is `VERIGROUND / 0.2 / chainId / ParametricGuard`
/// (Base Sepolia 84532; local Anvil runs `--chain-id 84532` so the domain
/// binds identically). All wire encodings are checked on-chain with
/// `ECDSA.recover` — every malformed input reverts (fail-closed).
///
/// v0.2 hardening: the certificate now carries the signed `volume` and
/// `maturity` of the certified action. A certificate is a complete
/// authorization: the on-chain settlement paths enforce that the settled
/// `amountIn` / draw principal never exceeds `cert.volume`, and that a
/// prime-credit draw uses exactly `cert.maturity` (a future timestamp) —
/// a relayer can no longer substitute its own amounts or maturities.

/// @notice The kernel's acceptance certificate (Category 1). Signed by an
/// underwriter key at `signerEpoch`; `prevStateHash`/`nextStateHash` are two
/// consecutive links of the agent's `agentStateRoot` hash chain
/// (`nextStateHash = keccak256(prevStateHash ‖ certDigest)` off-chain).
struct ActionCertificate {
    uint64 signerEpoch;
    uint64 nonce;
    uint64 deadline;
    uint32 refusalCode;
    int64 slackBps;
    int64 maxLeverageBps;
    address agentId;
    bytes32 prevStateHash;
    bytes32 nextStateHash;
    bytes32 complianceLeaf;
    /// @dev v0.2: the certified action volume (raw units of the action's
    /// input token) — bounds `verifyAndSettle` fee bases and prime-credit
    /// principals. Signed: a relayer cannot inflate it.
    uint256 volume;
    /// @dev v0.2: the signed maturity of the certified prime-credit draw
    /// (unix seconds; must be in the future at execution). Zero for plain
    /// swap intents.
    uint64 maturity;
}

/// @notice The A2A dark-pool netting batch (Category 2): two kernel-
/// certified opposing intents matched off-chain, settled atomically
/// on-chain with the 12 bps internal netting spread (zero AMM, zero MEV).
struct NettedBatchCertificate {
    uint64 signerEpoch;
    uint64 nonce;
    uint64 deadline;
    address agentA;
    address agentB;
    address tokenA;
    address tokenB;
    uint256 amountA;
    uint256 amountB;
    uint16 nettingFeeBps;
    bytes32 intentADigest;
    bytes32 intentBDigest;
    bytes32 stateRootA;
    bytes32 stateRootB;
}

/// @notice The underwriter certificate oracle used by AgentCDSMarket:
/// recovers and validates the signer of an ActionCertificate without
/// settling anything (the breach feed of Category 4).
interface IParametricGuard {
    function verifyCertificate(
        ActionCertificate calldata cert,
        bytes calldata signature
    ) external view returns (address signer, bytes32 digest);
}

/// @notice The two-tier prime credit vault surface driven exclusively by
/// ParametricGuard (single executor).
interface IPrimeCreditVault {
    function executeCreditLine(
        address agent,
        uint256 principal,
        uint256 fee,
        uint64 maturity
    ) external;
    function absorbDefault(
        address agent
    ) external returns (uint256 shortfall, uint256 juniorHit);
    function collateralOf(address agent) external view returns (uint256);
    function debtOf(address agent) external view returns (uint256);
    function tvl() external view returns (uint256);
}
