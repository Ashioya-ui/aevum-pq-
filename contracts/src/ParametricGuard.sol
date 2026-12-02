// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {EIP712} from "@openzeppelin/contracts/utils/cryptography/EIP712.sol";
import {ECDSA} from "@openzeppelin/contracts/utils/cryptography/ECDSA.sol";
import {SafeERC20} from "@openzeppelin/contracts/token/ERC20/utils/SafeERC20.sol";
import {ReentrancyGuard} from "@openzeppelin/contracts/utils/ReentrancyGuard.sol";
import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";
import {UnderwriterKeyManager} from "./UnderwriterKeyManager.sol";
import {
    ActionCertificate,
    NettedBatchCertificate,
    IPrimeCreditVault
} from "./IVerigroundTypes.sol";

/// @title ParametricGuard
/// @notice VERIGROUND DeFi v0.2 — the on-chain mirror of the formally
/// verified kernel (`vg-core::kernel::verify_tx`) and the EIP-712
/// `verifyingContract` of the whole system.
///
/// The < 10 µs Lorentz verification happens off-chain in the kernel
/// (`rust_accept(tx) ⇒ lean_ordfield_invariant(tx)`); this contract is the
/// fail-closed settlement layer that only executes what a valid underwriter
/// certificate chain authorizes:
///
///  - `verifyCertificate` — the certificate oracle: recovers the signer,
///    requires a live (unfrozen, correct-epoch) `UPUNDERWRITER_ROLE` key
///    and an unexpired deadline. Used by `AgentCDSMarket` (Category 4).
///  - `verifyAndSettle` — commits one certificate on-chain: enforces the
///    `agentStateRoot` + `agentNonce` hash-chain continuity and charges the
///    certificate's dynamic `feeBps` (the convex slack curve, §4 of the
///    derivation) on the certified swap volume — the settled volume may
///    never exceed the certificate's signed `volume` (v0.2).
///  - `executePrimeCredit` — Category 1: an undercollateralized draw bounded
///    by `cert.maxLeverageBps` (≤ 5.0x), by the certificate's signed
///    `volume`, by the per-tx payout cap (1% of TVL) and by the rolling
///    payout cap (5% of TVL per window). The maturity is the certificate's
///    signed `maturity` and must be in the future; only one credit line per
///    agent may be outstanding (v0.2).
///  - `settleNettedBatch` — Category 2: atomically settles a matched A2A
///    dark-pool pair (both certificates verified, digests cross-bound to
///    the batch, 12 bps internal netting spread, zero AMM, zero MEV).
///    Same-token and zero-leg batches are refused (v0.2).
///  - `liquidateCredit` — overdue prime credit: the parameterized
///    first-loss waterfall, with the shortfall attributed to the drawing
///    signer for the KeyManager's autonomous self-freeze.
///  - `anchorComplianceRoot` / `verifyComplianceLeaf` — Category 3
///    proof-of-control: the epoch Merkle audit commitment and the
///    OpenZeppelin-compatible inclusion check.
///
/// Governance (RBAC lives in `UnderwriterKeyManager`): GUARDIAN_ROLE holders
/// queue value-affecting parameter changes (risk caps, fee recipient) which
/// become executable only after `GOVERNANCE_DELAY` (2 days) — anyone may
/// execute a matured queued change, and the guardian may cancel it before
/// execution. The `pause` circuit breaker stays instant (emergency use).
/// Everything else is permissionless and fail-closed (every malformed input
/// reverts).
contract ParametricGuard is EIP712, ReentrancyGuard {
    using SafeERC20 for IERC20;

    // ------------------------------------------------------------------
    // EIP-712 typed data (byte-identical to vg-core signer.rs)
    // ------------------------------------------------------------------

    bytes32 public constant ACTION_CERT_TYPEHASH = keccak256(
        "ActionCertificate(uint64 signerEpoch,uint64 nonce,uint64 deadline,uint32 refusalCode,int64 slackBps,int64 maxLeverageBps,address agentId,bytes32 prevStateHash,bytes32 nextStateHash,bytes32 complianceLeaf,uint256 volume,uint64 maturity)"
    );

    bytes32 public constant NETTED_BATCH_TYPEHASH = keccak256(
        "NettedBatchCertificate(uint64 signerEpoch,uint64 nonce,uint64 deadline,address agentA,address agentB,address tokenA,address tokenB,uint256 amountA,uint256 amountB,uint16 nettingFeeBps,bytes32 intentADigest,bytes32 intentBDigest,bytes32 stateRootA,bytes32 stateRootB)"
    );

    /// @notice The hard system leverage ceiling (5.0x), enforced on top of
    /// the certificate's `maxLeverageBps` (defense in depth: the kernel
    /// curve already caps at 50000 bps).
    uint256 public constant LEVERAGE_CEILING_BPS = 50_000;

    /// @notice Timelock for value-affecting governance (risk caps, fee
    /// recipient). Emergency `setPaused` stays instant by design.
    uint256 public constant GOVERNANCE_DELAY = 2 days;

    /// @notice Maximum term of a prime-credit draw (defense in depth on
    /// top of the certificate's signed maturity — a never-maturing line
    /// can never be signed into the system).
    uint256 public constant MATURITY_MAX_TERM = 365 days;

    /// @notice v0.2 PQ / geodesic: the Topological Royalty share of the
    /// internal 12 bps netting fee paid to the Hybrid PQ Attestor (bps
    /// OF THE FEE — 2500 = 25% of the fee = 3 bps of notional). The
    /// royalty is carved OUT of the fee (never added on top): the total
    /// user spread stays 12 bps and the off-chain fee-inclusive
    /// crossing stays exact. Timelocked via `queueGovernance`.
    uint256 public royaltyShareBps = 2_500;
    /// @notice Hard cap on the royalty share (bps of the fee).
    uint256 public constant ROYALTY_SHARE_CAP_BPS = 5_000;

    // ------------------------------------------------------------------
    // Wiring
    // ------------------------------------------------------------------

    /// @notice The underwriter trust root (signers, epochs, self-freeze).
    UnderwriterKeyManager public immutable keys;
    /// @notice The two-tier prime credit vault (sole executor: this guard).
    IPrimeCreditVault public immutable vault;
    /// @notice The token underwriting fees are charged in.
    IERC20 public immutable feeToken;

    // ------------------------------------------------------------------
    // Agent state chains (the on-chain mirror of the kernel's tracking)
    // ------------------------------------------------------------------

    /// @notice Per-agent `agentStateRoot` chain head (zero at genesis).
    mapping(address => bytes32) public agentStateRoot;
    /// @notice Per-agent next expected certificate nonce (zero at genesis).
    mapping(address => uint256) public agentNonce;
    /// @notice The underwriter signer that executed the agent's last
    /// prime-credit draw (self-freeze attribution at liquidation).
    mapping(address => address) public drawSigner;

    // ------------------------------------------------------------------
    // Category 3 — compliance anchoring
    // ------------------------------------------------------------------

    /// @notice Per-agent epoch Merkle audit root (append-only ledger).
    mapping(address => bytes32) public agentComplianceRoot;

    // ------------------------------------------------------------------
    // Category 2 — replay protection
    // ------------------------------------------------------------------

    /// @notice Settled batch digests (one-shot settlement).
    mapping(bytes32 => bool) public settledBatch;

    // ------------------------------------------------------------------
    // Risk caps (guardian-queued; bps of vault TVL)
    // ------------------------------------------------------------------

    /// @notice Per-tx payout cap (bps of TVL; 100 = 1%).
    uint256 public payoutPerTxCapBps;
    /// @notice Rolling-window payout cap (bps of TVL; 500 = 5%).
    uint256 public rollingPayoutCapBps;
    /// @notice Rolling payout window length (seconds).
    uint256 public payoutWindowLength;
    /// @notice Protocol-wide rolling payout accumulator.
    uint256 public rollingPayout;
    /// @notice Start of the current rolling payout window.
    uint256 public rollingWindowStamp;

    /// @notice Recipient of underwriting and netting fees.
    address public feeTo;
    /// @notice Settlement circuit breaker (guardian, instant).
    bool public paused;

    // ------------------------------------------------------------------
    // Timelocked governance (v0.2)
    // ------------------------------------------------------------------

    /// @notice A queued parameter change awaiting `GOVERNANCE_DELAY`.
    struct PendingGovernance {
        /// @dev Earliest execution timestamp (queue time + delay).
        uint64 executableAt;
        /// @dev Queued per-tx payout cap (bps of TVL).
        uint256 perTxBps;
        /// @dev Queued rolling payout cap (bps of TVL).
        uint256 rollingBps;
        /// @dev Queued rolling window length (seconds).
        uint256 windowLength;
        /// @dev Queued fee recipient (zero = keep the current one).
        address newFeeTo;
        /// @dev Queued Topological Royalty share (bps of the netting fee).
        uint256 royaltyBps;
        /// @dev A change is queued and not yet executed/cancelled.
        bool active;
    }
    /// @notice The queued parameter change (last queued wins).
    PendingGovernance public pendingGovernance;

    // ------------------------------------------------------------------
    // Events & errors
    // ------------------------------------------------------------------

    event CertificateSettled(
        address indexed agent,
        uint256 nonce,
        int64 slackBps,
        int64 maxLeverageBps,
        uint256 feeBps,
        uint256 feeCharged,
        bytes32 newStateRoot
    );
    event PrimeCreditDrawn(
        address indexed agent,
        address indexed signer,
        uint256 principal,
        uint256 fee,
        uint64 maturity
    );
    event NettedBatchSettled(
        bytes32 indexed batchDigest,
        address indexed agentA,
        address indexed agentB,
        address tokenA,
        address tokenB,
        uint256 amountA,
        uint256 amountB,
        uint256 feeA,
        uint256 feeB
    );
    event CreditLiquidated(
        address indexed agent, address indexed signer, uint256 shortfall, uint256 juniorHit
    );
    event ComplianceRootAnchored(address indexed agent, bytes32 root);
    event RiskCapsSet(uint256 perTxBps, uint256 rollingBps, uint256 windowLength);
    event FeeToSet(address feeTo);
    event Paused(bool paused);
    event GovernanceQueued(
        uint256 executableAt, uint256 perTxBps, uint256 rollingBps, uint256 windowLength, address newFeeTo
    );
    event GovernanceExecuted(
        uint256 perTxBps, uint256 rollingBps, uint256 windowLength, address feeTo
    );
    event GovernanceCancelled();
    event TopologicalRoyaltyPaid(
        bytes32 indexed batchId, address indexed pqAttestor, uint256 royaltyAmount
    );

    error NotGuardian(address caller);
    error PausedGuard();
    error InvalidUnderwriter(address signer);
    error CertificateExpired(uint64 deadline);
    error StateRootMismatch(address agent, bytes32 expected, bytes32 actual);
    error NonceMismatch(address agent, uint256 expected, uint256 actual);
    error BatchAlreadySettled(bytes32 digest);
    error IntentDigestMismatch(uint8 side, bytes32 got, bytes32 want);
    error BatchAgentMismatch(uint8 side, address got, address want);
    error SelfNetting(address agent);
    error BatchStateRootMismatch(uint8 side, bytes32 got, bytes32 want);
    error SameTokenBatch(address token);
    error ZeroAmountLeg();
    error ZeroPrincipal();
    error LeverageCapExceeded(uint256 maxDraw, uint256 requested);
    error MaxPayoutPerTxExceeded(uint256 cap, uint256 requested);
    error RollingPayoutCapExceeded(uint256 cap, uint256 requested);
    /// @dev v0.2: the settled volume/draw exceeds the certificate's signed
    ///      `volume` (AUD-01).
    error VolumeExceedsCertificate(uint256 certified, uint256 requested);
    /// @dev v0.2: the signed maturity is not in the future at execution
    ///      (AUD-02), or exceeds the maximum term (AUD-03).
    error MaturityNotFuture(uint64 maturity);
    error MaturityTermTooLong(uint256 maxTerm, uint64 maturity);
    /// @dev v0.2: an outstanding credit line blocks a new draw (AUD-04).
    error OutstandingDebt(uint256 outstanding);
    /// @dev v0.2: timelocked governance errors.
    error GovernanceNotQueued();
    error GovernanceTooEarly(uint64 executableAt);
    error RoyaltyShareCapExceeded(uint256 cap, uint256 requested);
    /// @dev v0.2: PQ-layer errors — the legacy batch path requires a PQ
    ///      seal while the PQ layer is active, and vice versa.
    error PQProofRequired();
    error PQModeRequired();

    modifier onlyGuardian() {
        if (!keys.hasRole(keys.GUARDIAN_ROLE(), msg.sender)) revert NotGuardian(msg.sender);
        _;
    }

    modifier notPaused() {
        if (paused) revert PausedGuard();
        _;
    }

    /// @param _keys               the UnderwriterKeyManager trust root
    /// @param _vault              the PrimeCreditVault (guard is its executor)
    /// @param _feeToken           token underwriting fees are charged in
    /// @param _payoutPerTxCapBps  per-tx payout cap, bps of TVL (100 = 1%)
    /// @param _rollingPayoutCapBps rolling payout cap, bps of TVL (500 = 5%)
    /// @param _payoutWindowLength rolling payout window length (seconds)
    constructor(
        UnderwriterKeyManager _keys,
        IPrimeCreditVault _vault,
        IERC20 _feeToken,
        uint256 _payoutPerTxCapBps,
        uint256 _rollingPayoutCapBps,
        uint256 _payoutWindowLength
    ) EIP712("VERIGROUND", "0.2") {
        keys = _keys;
        vault = _vault;
        feeToken = _feeToken;
        payoutPerTxCapBps = _payoutPerTxCapBps;
        rollingPayoutCapBps = _rollingPayoutCapBps;
        payoutWindowLength = _payoutWindowLength;
        rollingWindowStamp = block.timestamp;
        feeTo = msg.sender;
    }

    // ------------------------------------------------------------------
    // EIP-712 hashing (public helpers — the off-chain engine's digests
    // must equal these exactly; the e2e demo asserts the cross-check)
    // ------------------------------------------------------------------

    /// @notice The EIP-712 struct hash of an ActionCertificate.
    function hashCert(ActionCertificate calldata c) public pure returns (bytes32) {
        return keccak256(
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
        );
    }

    /// @notice The EIP-712 digest of an ActionCertificate
    /// (`keccak256(0x1901 ‖ domainSeparator ‖ structHash)`).
    function certDigest(ActionCertificate calldata c) public view returns (bytes32) {
        return keccak256(abi.encodePacked("\x19\x01", _domainSeparatorV4(), hashCert(c)));
    }

    /// @notice The EIP-712 digest of a NettedBatchCertificate.
    function batchDigest(NettedBatchCertificate calldata b) public view returns (bytes32) {
        return keccak256(
            abi.encodePacked(
                "\x19\x01",
                _domainSeparatorV4(),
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

    /// @notice The dynamic underwriting fee curve (§4 of the derivation):
    /// `feeBps = 5 + ceil(20·r²/10^8)` with `r = 10^4 − slackBps` —
    /// convex, 5 → 25 bps, rounded up (conservative). Byte-identical to
    /// `vg_core::lorentz::fee_bps`.
    function feeBpsOf(int64 slackBps) public pure returns (uint256) {
        int64 s = slackBps;
        if (s < 0) {
            s = 0;
        } else if (s > 10_000) {
            s = 10_000;
        }
        uint256 r = uint256(uint64(10_000 - s));
        uint256 extra = (20 * r * r + 100_000_000 - 1) / 100_000_000;
        return 5 + extra;
    }

    // ------------------------------------------------------------------
    // Certificate oracle (Category 4 breach feed)
    // ------------------------------------------------------------------

    /// @notice Verify an underwriter certificate: recover the signer,
    /// require a live unfrozen `UPUNDERWRITER_ROLE` key at the certificate
    /// epoch and an unexpired deadline. View — settles nothing.
    function verifyCertificate(
        ActionCertificate calldata cert,
        bytes calldata signature
    ) public view returns (address signer, bytes32 digest) {
        digest = certDigest(cert);
        signer = ECDSA.recover(digest, signature); // reverts on any malformation
        if (!keys.isValidUnderwriter(signer, cert.signerEpoch)) {
            revert InvalidUnderwriter(signer);
        }
        if (block.timestamp > cert.deadline) revert CertificateExpired(cert.deadline);
    }

    // ------------------------------------------------------------------
    // Internal: agent state chain
    // ------------------------------------------------------------------

    function _requireChain(ActionCertificate calldata cert) internal view {
        if (agentStateRoot[cert.agentId] != cert.prevStateHash) {
            revert StateRootMismatch(
                cert.agentId, agentStateRoot[cert.agentId], cert.prevStateHash
            );
        }
        if (agentNonce[cert.agentId] != cert.nonce) {
            revert NonceMismatch(cert.agentId, agentNonce[cert.agentId], cert.nonce);
        }
    }

    function _advanceChain(ActionCertificate calldata cert) internal {
        agentNonce[cert.agentId] = cert.nonce + 1;
        agentStateRoot[cert.agentId] = cert.nextStateHash;
    }

    // ------------------------------------------------------------------
    // Category 1 settlement — commit one certificate, charge feeBps
    // ------------------------------------------------------------------

    /// @notice Commit one kernel-certified action on-chain: full
    /// verification (signature, epoch, deadline), `agentStateRoot` /
    /// `agentNonce` hash-chain continuity, then the dynamic `feeBps` on
    /// the certified swap volume (`amountIn` of `feeToken`, pulled from
    /// the agent's allowance to `feeTo`).
    ///
    /// v0.2: `amountIn` must not exceed the certificate's signed `volume`
    /// — a relayer can no longer charge a fee on an attacker-chosen
    /// notional (AUD-01).
    function verifyAndSettle(
        ActionCertificate calldata cert,
        bytes calldata signature,
        uint256 amountIn
    ) external nonReentrant notPaused {
        verifyCertificate(cert, signature);
        _requireChain(cert);
        if (amountIn > cert.volume) {
            revert VolumeExceedsCertificate(cert.volume, amountIn);
        }
        _advanceChain(cert);
        uint256 feeBps = feeBpsOf(cert.slackBps);
        uint256 fee;
        if (amountIn > 0) {
            fee = (amountIn * feeBps) / 10_000;
            feeToken.safeTransferFrom(cert.agentId, feeTo, fee);
        }
        emit CertificateSettled(
            cert.agentId, cert.nonce, cert.slackBps, cert.maxLeverageBps, feeBps, fee,
            cert.nextStateHash
        );
    }

    // ------------------------------------------------------------------
    // Category 1 — prime credit (≤ maxLeverageBps, capped by TVL)
    // ------------------------------------------------------------------

    /// @notice Execute an undercollateralized prime-credit draw authorized
    /// by `cert`. The draw is bounded by the certificate's dynamic
    /// `maxLeverageBps` against the agent's vault collateral, by the
    /// certificate's signed `volume`, by the per-tx payout cap (1% of TVL)
    /// and by the rolling payout cap (5% of TVL per window). The maturity
    /// is exactly the certificate's signed `maturity` (must be in the
    /// future), and only one credit line per agent may be outstanding.
    /// Advances the agent's on-chain state chain.
    function executePrimeCredit(
        ActionCertificate calldata cert,
        bytes calldata signature,
        uint256 principal
    ) external nonReentrant notPaused {
        (address signer, ) = verifyCertificate(cert, signature);
        _requireChain(cert);
        if (principal == 0) revert ZeroPrincipal();
        if (cert.maxLeverageBps <= 0 || cert.maxLeverageBps > int64(uint64(LEVERAGE_CEILING_BPS))) {
            revert LeverageCapExceeded(0, principal);
        }
        // v0.2: the draw is bounded by the certificate's signed volume.
        if (principal > cert.volume) {
            revert VolumeExceedsCertificate(cert.volume, principal);
        }
        // v0.2: the maturity is the signed one, must be in the future and
        // within the maximum term — no instant-default griefing, no
        // never-maturing evasion.
        if (cert.maturity <= block.timestamp) revert MaturityNotFuture(cert.maturity);
        if (cert.maturity > block.timestamp + MATURITY_MAX_TERM) {
            revert MaturityTermTooLong(MATURITY_MAX_TERM, cert.maturity);
        }
        // v0.2: one credit line per agent — a second draw must never
        // overwrite (extend) the outstanding line's maturity.
        uint256 outstanding = vault.debtOf(cert.agentId);
        if (outstanding != 0) revert OutstandingDebt(outstanding);
        // The certificate's leverage bound against the agent's collateral.
        uint256 collateral = vault.collateralOf(cert.agentId);
        uint256 maxDraw = (collateral * uint256(uint64(cert.maxLeverageBps))) / 10_000;
        if (principal > maxDraw) revert LeverageCapExceeded(maxDraw, principal);
        // Protocol risk caps against the vault TVL.
        uint256 tvl = vault.tvl();
        uint256 perTxCap = (tvl * payoutPerTxCapBps) / 10_000;
        if (principal > perTxCap) revert MaxPayoutPerTxExceeded(perTxCap, principal);
        if (block.timestamp >= rollingWindowStamp + payoutWindowLength) {
            rollingWindowStamp = block.timestamp;
            rollingPayout = 0;
        }
        uint256 rollingCap = (tvl * rollingPayoutCapBps) / 10_000;
        if (rollingPayout + principal > rollingCap) {
            revert RollingPayoutCapExceeded(rollingCap, rollingPayout + principal);
        }
        rollingPayout += principal;
        drawSigner[cert.agentId] = signer;
        _advanceChain(cert);
        uint256 fee = (principal * feeBpsOf(cert.slackBps)) / 10_000;
        vault.executeCreditLine(cert.agentId, principal, fee, cert.maturity);
        emit PrimeCreditDrawn(cert.agentId, signer, principal, fee, cert.maturity);
    }

    /// @notice Liquidate overdue prime credit: the parameterized first-loss
    /// waterfall runs in the vault; the total shortfall is attributed to
    /// the signer that authorized the draw, feeding the KeyManager's
    /// autonomous self-freeze. Permissionless (the accounting is on-chain).
    function liquidateCredit(address agent) external nonReentrant notPaused {
        (uint256 shortfall, uint256 juniorHit) = vault.absorbDefault(agent);
        address signer = drawSigner[agent];
        if (shortfall > 0 && signer != address(0)) {
            keys.recordPayout(signer, shortfall);
        }
        emit CreditLiquidated(agent, signer, shortfall, juniorHit);
    }

    // ------------------------------------------------------------------
    // Category 2 — A2A dark pool netting settlement (zero AMM, zero MEV)
    // ------------------------------------------------------------------

    /// @notice Atomically settle a matched A2A intent pair. The batch and
    /// both certificates are EIP-712-verified; each certificate's digest
    /// must equal the batch's bound intent digest; both agents' state
    /// chains must be continuous; settlement is one-shot per batch digest.
    /// Same-token and zero-leg batches are refused (v0.2 — wash-trading
    /// and degenerate-batch vectors).
    ///
    /// Token flow (the 12 bps internal netting spread):
    ///   matchedNotional = min(amountA, amountB);
    ///   totalFee = matchedNotional · nettingFeeBps / 10^4  (split 50/50
    ///   across the two legs — equals the off-chain `netting_fee`);
    ///   B receives amountA − feeA of tokenA; A receives amountB − feeB
    ///   of tokenB; `feeTo` receives both fee legs.
    function settleNettedBatch(
        NettedBatchCertificate calldata batch,
        bytes calldata batchSignature,
        ActionCertificate calldata certA,
        bytes calldata sigA,
        ActionCertificate calldata certB,
        bytes calldata sigB
    ) external nonReentrant notPaused {
        // v0.2 PQ layer: while a PQ verification mode is active, batches
        // MUST carry a WOTS+ (or later ML-DSA-65) seal — use
        // `settleNettedBatchPQ`. This is the anti-downgrade gate that
        // makes the Hybrid PQ Attestor non-bypassable.
        if (keys.verifierMode() != UnderwriterKeyManager.VerifierMode.ECDSA_ONLY) {
            revert PQProofRequired();
        }
        bytes32 digest = _settleBatchVerify(batch, batchSignature, certA, sigA, certB, sigB);
        // On-chain state-chain continuity for both agents.
        _requireChain(certA);
        _requireChain(certB);
        if (certA.nextStateHash != batch.stateRootA) {
            revert BatchStateRootMismatch(0, certA.nextStateHash, batch.stateRootA);
        }
        if (certB.nextStateHash != batch.stateRootB) {
            revert BatchStateRootMismatch(1, certB.nextStateHash, batch.stateRootB);
        }
        settledBatch[digest] = true;
        _advanceChain(certA);
        _advanceChain(certB);
        // The 12 bps netting spread on the matched notional.
        (uint256 feeA, uint256 feeB) =
            _nettingFees(batch.amountA, batch.amountB, batch.nettingFeeBps);
        _settleBatchTransfers(batch, feeA, feeB);
        _emitNettedSettled(batch, digest, feeA, feeB);
    }

    /// @notice **PQ-sealed A2A netting settlement** (Aevum 44005
    /// `HYBRID_WOTS_PLUS` mode): identical batch/certificate/state-chain
    /// discipline to `settleNettedBatch`, but the batch is sealed by ONE
    /// real WOTS+ (XMSS-Lite, w=16, h=10) post-quantum signature over the
    /// canonical message
    /// `keccak256(chainId ‖ this ‖ batchId ‖ pqAttestor ‖ pqEpoch)`
    /// instead of an ECDSA batch signature — one PQ proof amortized
    /// across every netted micro-payment leg. The Topological Royalty
    /// (a share of the EXISTING 12 bps fee, never on top) is carved out
    /// and paid to the `pqAttestor` atomically: the total user spread
    /// stays 12 bps, so the off-chain fee-inclusive crossing (AUD-19)
    /// stays exact.
    function settleNettedBatchPQ(
        NettedBatchCertificate calldata batch,
        address pqAttestor,
        bytes calldata pqProof,
        ActionCertificate calldata certA,
        bytes calldata sigA,
        ActionCertificate calldata certB,
        bytes calldata sigB
    ) external nonReentrant notPaused {
        if (keys.verifierMode() == UnderwriterKeyManager.VerifierMode.ECDSA_ONLY) {
            revert PQModeRequired();
        }
        bytes32 digest = _settleBatchVerifyCommon(batch, certA, sigA, certB, sigB);
        // The canonical PQ message binds chain, guard, batch, attestor
        // and the current PQ epoch (byte-identical to
        // `vg_core::pq_wots::batch_pq_message`).
        bytes32 pqMessage = keccak256(
            abi.encodePacked(block.chainid, address(this), digest, pqAttestor, keys.pqEpoch())
        );
        keys.verifyPQAndConsume(pqMessage, pqProof);
        // On-chain state-chain continuity for both agents.
        _requireChain(certA);
        _requireChain(certB);
        if (certA.nextStateHash != batch.stateRootA) {
            revert BatchStateRootMismatch(0, certA.nextStateHash, batch.stateRootA);
        }
        if (certB.nextStateHash != batch.stateRootB) {
            revert BatchStateRootMismatch(1, certB.nextStateHash, batch.stateRootB);
        }
        settledBatch[digest] = true;
        _advanceChain(certA);
        _advanceChain(certB);
        // The 12 bps netting spread on the matched notional (unchanged),
        // split into the Treasury/LP share and the Topological Royalty.
        (uint256 feeA, uint256 feeB) =
            _nettingFees(batch.amountA, batch.amountB, batch.nettingFeeBps);
        uint256 royaltyA = _royaltyOf(feeA, pqAttestor);
        uint256 royaltyB = _royaltyOf(feeB, pqAttestor);
        _settleBatchTransfersPQ(batch, feeA, feeB, royaltyA, royaltyB, pqAttestor);
        _emitNettedSettled(batch, digest, feeA, feeB);
        if (royaltyA + royaltyB > 0) {
            emit TopologicalRoyaltyPaid(digest, pqAttestor, royaltyA + royaltyB);
        }
    }

    /// @dev The Topological Royalty carved from one fee leg: `fee ·
    ///      royaltyShareBps / 10⁴`, floored at 1 raw unit whenever the
    ///      fee is non-zero and an attestor is designated (the 8-decimal
    ///      `tUSD8` rounding guard — a 0.05 tUSD8 leg must still pay a
    ///      visible royalty), and never exceeding the fee itself.
    function _royaltyOf(uint256 fee, address attestor) internal view returns (uint256) {
        if (fee == 0 || attestor == address(0)) return 0;
        uint256 royalty = (fee * royaltyShareBps) / 10_000;
        if (royalty == 0) royalty = 1;
        if (royalty > fee) royalty = fee;
        return royalty;
    }

    /// @dev Observability hook for a settled A2A batch.
    function _emitNettedSettled(
        NettedBatchCertificate calldata batch,
        bytes32 digest,
        uint256 feeA,
        uint256 feeB
    ) internal {
        emit NettedBatchSettled(
            digest,
            batch.agentA,
            batch.agentB,
            batch.tokenA,
            batch.tokenB,
            batch.amountA,
            batch.amountB,
            feeA,
            feeB
        );
    }

    /// @dev Batch-level + both-certificate verification with the digest
    /// cross-binding (the ECDSA batch-signature check lives in the
    /// legacy wrapper; the PQ path replaces it with the WOTS+ seal).
    /// Returns the batch digest. Reverts on anything malformed
    /// (fail-closed).
    function _settleBatchVerifyCommon(
        NettedBatchCertificate calldata batch,
        ActionCertificate calldata certA,
        bytes calldata sigA,
        ActionCertificate calldata certB,
        bytes calldata sigB
    ) internal view returns (bytes32 digest) {
        digest = batchDigest(batch);
        if (block.timestamp > batch.deadline) revert CertificateExpired(batch.deadline);
        if (settledBatch[digest]) revert BatchAlreadySettled(digest);
        if (batch.agentA == batch.agentB) revert SelfNetting(batch.agentA);
        // v0.2: degenerate batches are refused fail-closed.
        if (batch.tokenA == batch.tokenB) revert SameTokenBatch(batch.tokenA);
        if (batch.amountA == 0 || batch.amountB == 0) revert ZeroAmountLeg();
        // Both certificates verify and bind into the batch.
        (, bytes32 digestA) = verifyCertificate(certA, sigA);
        if (digestA != batch.intentADigest) revert IntentDigestMismatch(0, digestA, batch.intentADigest);
        (, bytes32 digestB) = verifyCertificate(certB, sigB);
        if (digestB != batch.intentBDigest) revert IntentDigestMismatch(1, digestB, batch.intentBDigest);
        if (certA.agentId != batch.agentA) revert BatchAgentMismatch(0, certA.agentId, batch.agentA);
        if (certB.agentId != batch.agentB) revert BatchAgentMismatch(1, certB.agentId, batch.agentB);
    }

    /// @dev The legacy ECDSA batch-signature check over the common
    /// verification.
    function _settleBatchVerify(
        NettedBatchCertificate calldata batch,
        bytes calldata batchSignature,
        ActionCertificate calldata certA,
        bytes calldata sigA,
        ActionCertificate calldata certB,
        bytes calldata sigB
    ) internal view returns (bytes32 digest) {
        digest = _settleBatchVerifyCommon(batch, certA, sigA, certB, sigB);
        address batchSigner = ECDSA.recover(digest, batchSignature);
        if (!keys.isValidUnderwriter(batchSigner, batch.signerEpoch)) {
            revert InvalidUnderwriter(batchSigner);
        }
    }

    /// @dev The netting spread: `totalFee = min(a, b)·bps/10^4` on the
    /// matched notional, split evenly across the two legs (equals the
    /// off-chain `netting::netting_fee` when the legs are equal).
    function _nettingFees(
        uint256 amountA,
        uint256 amountB,
        uint16 bps
    ) internal pure returns (uint256 feeA, uint256 feeB) {
        uint256 matched = amountA < amountB ? amountA : amountB;
        uint256 total = (matched * bps) / 10_000;
        feeA = total / 2;
        feeB = total - feeA;
    }

    /// @dev Atomic A2A transfers: `feeTo` receives both fee legs, B
    /// receives side A's delivery net of fee, A receives side B's.
    function _settleBatchTransfers(
        NettedBatchCertificate calldata batch,
        uint256 feeA,
        uint256 feeB
    ) internal {
        IERC20(batch.tokenA).safeTransferFrom(batch.agentA, feeTo, feeA);
        IERC20(batch.tokenA).safeTransferFrom(batch.agentA, batch.agentB, batch.amountA - feeA);
        IERC20(batch.tokenB).safeTransferFrom(batch.agentB, feeTo, feeB);
        IERC20(batch.tokenB).safeTransferFrom(batch.agentB, batch.agentA, batch.amountB - feeB);
    }

    /// @dev Atomic A2A transfers with the Topological Royalty carved out
    ///      of each fee leg (the agents' delivered amounts are IDENTICAL
    ///      to the legacy path — the royalty redirects part of the fee
    ///      from `feeTo` to the `pqAttestor`, never added on top):
    ///      `feeTo` receives `fee − royalty`, the attestor receives the
    ///      royalty (in each leg's own token).
    function _settleBatchTransfersPQ(
        NettedBatchCertificate calldata batch,
        uint256 feeA,
        uint256 feeB,
        uint256 royaltyA,
        uint256 royaltyB,
        address pqAttestor
    ) internal {
        if (feeA - royaltyA > 0) {
            IERC20(batch.tokenA).safeTransferFrom(batch.agentA, feeTo, feeA - royaltyA);
        }
        if (royaltyA > 0) {
            IERC20(batch.tokenA).safeTransferFrom(batch.agentA, pqAttestor, royaltyA);
        }
        IERC20(batch.tokenA).safeTransferFrom(batch.agentA, batch.agentB, batch.amountA - feeA);
        if (feeB - royaltyB > 0) {
            IERC20(batch.tokenB).safeTransferFrom(batch.agentB, feeTo, feeB - royaltyB);
        }
        if (royaltyB > 0) {
            IERC20(batch.tokenB).safeTransferFrom(batch.agentB, pqAttestor, royaltyB);
        }
        IERC20(batch.tokenB).safeTransferFrom(batch.agentB, batch.agentA, batch.amountB - feeB);
    }

    // ------------------------------------------------------------------
    // Category 3 — proof-of-control compliance anchoring
    // ------------------------------------------------------------------

    /// @notice Anchor an agent's epoch compliance Merkle root (exported by
    /// the proxy at `GET /compliance/epoch-proof`). Guardian-gated relay —
    /// the root is a commitment to the proxy's append-only ledger.
    function anchorComplianceRoot(address agent, bytes32 root) external onlyGuardian {
        agentComplianceRoot[agent] = root;
        emit ComplianceRootAnchored(agent, root);
    }

    /// @notice OpenZeppelin-compatible Merkle inclusion check of one
    /// compliance leaf against the agent's anchored epoch root — the exact
    /// mirror of the off-chain `attestation::verify_inclusion`: walk the
    /// sibling path choosing left/right by the index bit, and require the
    /// final index to be 0 (index-bound, unlike the plain 3-arg check).
    function verifyComplianceLeaf(
        address agent,
        bytes32 leaf,
        uint256 index,
        bytes32[] calldata proof
    ) public view returns (bool) {
        bytes32 h = leaf;
        uint256 idx = index;
        for (uint256 i = 0; i < proof.length; i++) {
            h = idx % 2 == 0
                ? keccak256(abi.encodePacked(h, proof[i]))
                : keccak256(abi.encodePacked(proof[i], h));
            idx /= 2;
        }
        return idx == 0 && h == agentComplianceRoot[agent];
    }

    // ------------------------------------------------------------------
    // Governance (GUARDIAN_ROLE on the UnderwriterKeyManager)
    // ------------------------------------------------------------------

    /// @notice Queue a parameter change (risk caps, fee recipient and/or
    /// the Topological Royalty share). The change becomes executable
    /// after `GOVERNANCE_DELAY`; the last queued change wins; a zero
    /// `newFeeTo` keeps the current recipient; `royaltyBps` is capped by
    /// `ROYALTY_SHARE_CAP_BPS` (5000 bps of the fee) and cannot exceed
    /// the fee.
    function queueGovernance(
        uint256 perTxBps,
        uint256 rollingBps,
        uint256 windowLength,
        address newFeeTo,
        uint256 royaltyBps
    ) external onlyGuardian {
        if (royaltyBps > ROYALTY_SHARE_CAP_BPS) {
            revert RoyaltyShareCapExceeded(ROYALTY_SHARE_CAP_BPS, royaltyBps);
        }
        pendingGovernance = PendingGovernance({
            executableAt: uint64(block.timestamp + GOVERNANCE_DELAY),
            perTxBps: perTxBps,
            rollingBps: rollingBps,
            windowLength: windowLength,
            newFeeTo: newFeeTo,
            royaltyBps: royaltyBps,
            active: true
        });
        emit GovernanceQueued(
            block.timestamp + GOVERNANCE_DELAY, perTxBps, rollingBps, windowLength, newFeeTo
        );
    }

    /// @notice Execute the queued parameter change once the timelock has
    /// matured. Permissionless (like a TimelockController's execute).
    function executeGovernance() external {
        PendingGovernance memory p = pendingGovernance;
        if (!p.active) revert GovernanceNotQueued();
        if (block.timestamp < p.executableAt) revert GovernanceTooEarly(p.executableAt);
        payoutPerTxCapBps = p.perTxBps;
        rollingPayoutCapBps = p.rollingBps;
        payoutWindowLength = p.windowLength;
        royaltyShareBps = p.royaltyBps;
        if (p.newFeeTo != address(0)) {
            feeTo = p.newFeeTo;
            emit FeeToSet(p.newFeeTo);
        }
        pendingGovernance.active = false;
        emit RiskCapsSet(p.perTxBps, p.rollingBps, p.windowLength);
        emit GovernanceExecuted(p.perTxBps, p.rollingBps, p.windowLength, feeTo);
    }

    /// @notice Cancel the queued parameter change (guardian, before
    /// execution only).
    function cancelGovernance() external onlyGuardian {
        pendingGovernance.active = false;
        emit GovernanceCancelled();
    }

    /// @notice Emergency settlement circuit breaker — intentionally
    /// instant (incident response); value-affecting parameters are the
    /// timelocked ones.
    function setPaused(bool state) external onlyGuardian {
        paused = state;
        emit Paused(state);
    }
}
