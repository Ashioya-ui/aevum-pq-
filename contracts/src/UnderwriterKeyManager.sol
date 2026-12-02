// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {AccessControl} from "@openzeppelin/contracts/access/AccessControl.sol";
import {IPQVerifier} from "./interfaces/IPQVerifier.sol";

/// @title UnderwriterKeyManager
/// @notice VERIGROUND DeFi v0.2 — the underwriter trust root.
///
/// Three-role RBAC:
///   - DEFAULT_ADMIN_ROLE — parameter governance (caps, vault wiring);
///   - GUARDIAN_ROLE      — underwriter key rotation / registration;
///   - UPUNDERWRITER_ROLE — EIP-712 certificate signers (the vg-proxy keys).
///
/// Per-signer `signerEpoch` allows revocation-by-rotation: a rotated signer
/// must sign with the new epoch, and every accepted certificate carries its
/// signer's epoch. An AUTONOMOUS SELF-FREEZE protects the system from a
/// compromised signer whose certificates trigger abnormal rolling payouts:
/// once a signer's rolling shortfall payouts exceed `selfFreezeThreshold`
/// inside `payoutWindowLength`, the signer is frozen and all its future
/// certificates are rejected, without any operator intervention.
///
/// v0.2 hardening:
///  - **Two-step guardian transfer.** `transferGuardian(new)` queues the
///    change; the new guardian must call `acceptGuardian()` within 7 days
///    to take over (the old guardian is revoked atomically at acceptance).
///    A typo'd or hostile address never silently captures the operational
///    role, and a transfer left unaccepted simply expires.
///  - **Monotone signer epochs.** `registerSigner` refuses an epoch that
///    does not strictly advance the signer's live epoch — re-registering
///    a rotated signer at its old epoch can no longer resurrect every
///    dead-epoch certificate (revocation-by-rotation stays irrevocable).
///  - The unused `EIP712` inheritance was removed: this contract never
///    verifies signatures, so it must not carry a second, unused
///    EIP-712 domain (only the ParametricGuard domain exists in v0.2).
///
/// v0.2 post-quantum layer (QDay Aevum roadmap `ECDSA → Hybrid
/// ML-DSA-65 → Native PQ Accounts`):
///  - `VerifierMode` selects the settlement verification layer
///    (`ECDSA_ONLY` default — all pre-PQ behavior identical; the Aevum
///    deployment activates `HYBRID_WOTS_PLUS`);
///  - `rotatePQRoot` registers a fresh XMSS-Lite root per **strictly
///    monotone `pqEpoch`** — the AUD-08 discipline, so an expired PQ
///    root can never be resurrected by an epoch regression;
///  - `verifyPQAndConsume` is the single choke point through which
///    `ParametricGuard.settleNettedBatchPQ` and
///    `GeometricSeal.anchorWithPQProof` burn one-time WOTS+ leaves.
contract UnderwriterKeyManager is AccessControl {
    /// @notice Guardian role: key rotation, signer registration.
    bytes32 public constant GUARDIAN_ROLE = keccak256("GUARDIAN_ROLE");
    /// @notice Underwriter signer role: EIP-712 certificate signers.
    bytes32 public constant UPUNDERWRITER_ROLE = keccak256("UPUNDERWRITER_ROLE");
    /// @notice Settlement machinery (ParametricGuard) — the only caller
    /// allowed to record shortfall payouts (autonomous self-freeze feed).
    bytes32 public constant SETTLEMENT_ROLE = keccak256("SETTLEMENT_ROLE");

    /// @notice Per-signer epoch (revocation counter). Certificates carry
    /// the epoch they were signed under; rotation invalidates old epochs.
    mapping(address => uint64) public signerEpochs;

    /// @notice Autonomously frozen signers (abnormal rolling payouts).
    mapping(address => bool) public frozenSigners;

    /// @notice Rolling shortfall payouts per signer inside the window.
    mapping(address => uint256) public rollingPayout;
    /// @notice Start of the current rolling window per signer.
    mapping(address => uint256) public payoutWindowStamp;

    /// @notice Maximum tolerated rolling payout before self-freeze.
    uint256 public immutable selfFreezeThreshold;
    /// @notice Length of the rolling payout window (seconds).
    uint256 public immutable payoutWindowLength;

    // ---- v0.2: post-quantum verification root ----
    /// @notice The settlement verification layer.
    enum VerifierMode {
        /// @dev EIP-712 ECDSA only (pre-PQ behavior; default).
        ECDSA_ONLY,
        /// @dev ECDSA per-intent certificates + WOTS+ (XMSS-Lite) batch
        ///      seals — the Aevum 44005 mode.
        HYBRID_WOTS_PLUS,
        /// @dev QDay native ML-DSA-65 precompile (post-swap mode).
        NATIVE_ML_DSA_65
    }

    /// @notice The pluggable PQ verifier (pure-keccak256 XMSS-Lite today;
    ///         a ML-DSA-65 precompile wrapper after QDay ships it).
    IPQVerifier public pqVerifier;
    /// @notice The active settlement verification layer.
    VerifierMode public verifierMode;
    /// @notice The PQ epoch — strictly monotone (AUD-08 discipline).
    uint64 public pqEpoch;
    /// @notice The committed XMSS-Lite Merkle root per PQ epoch.
    mapping(uint64 => bytes32) public epochPQRoot;
    /// @notice The public per-root WOTS+ chain seed per PQ epoch.
    mapping(uint64 => bytes32) public epochPQRootSeed;

    // ---- v0.2: two-step guardian transfer state ----
    /// @notice The queued guardian candidate (zero = none).
    address public pendingGuardian;
    /// @notice Who queued the pending transfer (revoked on acceptance).
    address public pendingGuardianFrom;
    /// @notice Acceptance deadline of the pending transfer (unix seconds).
    uint64 public pendingGuardianUntil;

    event SignerRotated(address indexed oldSigner, address indexed newSigner, uint64 newEpoch);
    event SignerRegistered(address indexed signer, uint64 epoch);
    event SignerSelfFrozen(address indexed signer, uint256 rollingPayout);
    event PayoutRecorded(address indexed signer, uint256 amount, uint256 rollingPayout);
    event GuardianTransferQueued(address indexed from, address indexed to, uint64 until);
    event GuardianTransferAccepted(address indexed from, address indexed to);
    event GuardianTransferCancelled();
    event PQRootRotated(uint64 indexed epoch, bytes32 indexed pqRoot, bytes32 rootSeed);
    event PQVerifierSet(address indexed verifier, VerifierMode mode);
    event PQProofConsumed(
        uint64 indexed epoch, bytes32 indexed pqRoot, uint32 indexed leafIndex, bytes32 message
    );

    error PQModeDisabled();
    error PQRootNotRegistered(uint64 epoch);
    error PQVerifierRequired();
    error PQRootRequired();

    error SignerFrozen(address signer);
    error EpochMismatch(address signer, uint64 expected, uint64 actual);
    error EpochRegression(address signer, uint64 current, uint64 requested);
    error NoPendingGuardian();
    error NotPendingGuardian(address caller);
    error GuardianTransferExpired(uint64 until);

    /// @param guardian           the operational guardian (key rotation)
    /// @param _selfFreezeThreshold rolling payout that autonomously freezes a signer
    /// @param _payoutWindowLength  rolling window length in seconds
    constructor(
        address guardian,
        uint256 _selfFreezeThreshold,
        uint256 _payoutWindowLength
    ) {
        _grantRole(DEFAULT_ADMIN_ROLE, guardian);
        _grantRole(GUARDIAN_ROLE, guardian);
        selfFreezeThreshold = _selfFreezeThreshold;
        payoutWindowLength = _payoutWindowLength;
    }

    /// @notice Register a fresh underwriter signer at an explicit epoch.
    /// v0.2: for an already-live signer the epoch must strictly advance —
    /// a regression would resurrect every certificate signed under the
    /// revoked epochs.
    function registerSigner(address signer, uint64 epoch) external onlyRole(GUARDIAN_ROLE) {
        if (hasRole(UPUNDERWRITER_ROLE, signer) && epoch <= signerEpochs[signer]) {
            revert EpochRegression(signer, signerEpochs[signer], epoch);
        }
        signerEpochs[signer] = epoch;
        _grantRole(UPUNDERWRITER_ROLE, signer);
        emit SignerRegistered(signer, epoch);
    }

    /// @notice Rotate the underwriter key: revoke the old signer, bump the
    /// new signer's epoch (old epoch-0 certificates die with the old key).
    function rotateSigner(address oldSigner, address newSigner) external onlyRole(GUARDIAN_ROLE) {
        if (oldSigner != address(0)) {
            _revokeRole(UPUNDERWRITER_ROLE, oldSigner);
            frozenSigners[oldSigner] = false;
        }
        signerEpochs[newSigner] += 1;
        _grantRole(UPUNDERWRITER_ROLE, newSigner);
        emit SignerRotated(oldSigner, newSigner, signerEpochs[newSigner]);
    }

    /// @notice Unfreeze a signer (guardian manual override of self-freeze).
    function unfreezeSigner(address signer) external onlyRole(GUARDIAN_ROLE) {
        frozenSigners[signer] = false;
        rollingPayout[signer] = 0;
    }

    /// @notice Is `signer` a valid, unfrozen underwriter at `epoch`?
    function isValidUnderwriter(address signer, uint64 epoch) public view returns (bool) {
        return
            hasRole(UPUNDERWRITER_ROLE, signer) &&
            !frozenSigners[signer] &&
            signerEpochs[signer] == epoch;
    }

    /// @notice Record a shortfall payout attributed to `signer`'s
    /// certificate and autonomously self-freeze on abnormal payouts.
    /// Called by the settlement paths (ParametricGuard, SETTLEMENT_ROLE).
    function recordPayout(address signer, uint256 amount) external onlyRole(SETTLEMENT_ROLE) {
        if (block.timestamp >= payoutWindowStamp[signer] + payoutWindowLength) {
            payoutWindowStamp[signer] = block.timestamp;
            rollingPayout[signer] = 0;
        }
        rollingPayout[signer] += amount;
        if (rollingPayout[signer] > selfFreezeThreshold && !frozenSigners[signer]) {
            frozenSigners[signer] = true;
            emit SignerSelfFrozen(signer, rollingPayout[signer]);
        }
        emit PayoutRecorded(signer, amount, rollingPayout[signer]);
    }

    // ------------------------------------------------------------------
    // v0.2: post-quantum verification root
    // ------------------------------------------------------------------

    /// @notice Rotate the committed XMSS-Lite root: the PQ epoch is
    /// strictly monotone (rotation bumps it, it can never regress), so an
    /// expired root can never be resurrected — the AUD-08 discipline
    /// applied to the PQ layer.
    function rotatePQRoot(bytes32 newRoot, bytes32 rootSeed) external onlyRole(GUARDIAN_ROLE) {
        if (newRoot == bytes32(0)) revert PQRootRequired();
        pqEpoch += 1;
        epochPQRoot[pqEpoch] = newRoot;
        epochPQRootSeed[pqEpoch] = rootSeed;
        emit PQRootRotated(pqEpoch, newRoot, rootSeed);
    }

    /// @notice Set the PQ verifier + activation mode (guardian). Modes
    /// beyond `ECDSA_ONLY` require a non-zero verifier AND a registered
    /// PQ root at the current epoch (fail-closed — no half-wired PQ).
    function setPQVerifier(IPQVerifier verifier, VerifierMode mode)
        external
        onlyRole(GUARDIAN_ROLE)
    {
        if (mode != VerifierMode.ECDSA_ONLY) {
            if (address(verifier) == address(0)) revert PQVerifierRequired();
            if (epochPQRoot[pqEpoch] == bytes32(0)) revert PQRootNotRegistered(pqEpoch);
        }
        pqVerifier = verifier;
        verifierMode = mode;
        emit PQVerifierSet(address(verifier), mode);
    }

    /// @notice Verify AND consume a one-time WOTS+ proof against the
    /// CURRENT PQ epoch's committed root — the single choke point for
    /// `ParametricGuard.settleNettedBatchPQ` and
    /// `GeometricSeal.anchorWithPQProof` (the verifier's own
    /// `authorizedConsumers` gate limits burning to this contract).
    /// Reverts fail-closed on any invalid proof, replay, or a PQ layer
    /// that is not active.
    function verifyPQAndConsume(bytes32 message, bytes calldata proof)
        external
        returns (bytes32 pqRoot, uint32 leafIndex)
    {
        if (verifierMode == VerifierMode.ECDSA_ONLY || address(pqVerifier) == address(0)) {
            revert PQModeDisabled();
        }
        bytes32 root = epochPQRoot[pqEpoch];
        if (root == bytes32(0)) revert PQRootNotRegistered(pqEpoch);
        (pqRoot, leafIndex) = pqVerifier.verifyAndConsume(message, proof, root);
        emit PQProofConsumed(pqEpoch, pqRoot, leafIndex, message);
    }

    /// @notice The current PQ epoch's committed root (view helper).
    function currentPQRoot() external view returns (bytes32) {
        return epochPQRoot[pqEpoch];
    }

    // ------------------------------------------------------------------
    // v0.2: two-step guardian transfer
    // ------------------------------------------------------------------

    /// @notice Queue a guardian transfer: the candidate must call
    /// `acceptGuardian()` within 7 days. The current guardian keeps the
    /// role until acceptance (a queued transfer changes nothing).
    function transferGuardian(address newGuardian) external onlyRole(GUARDIAN_ROLE) {
        if (newGuardian == address(0)) revert NoPendingGuardian();
        pendingGuardian = newGuardian;
        pendingGuardianFrom = msg.sender;
        pendingGuardianUntil = uint64(block.timestamp + 7 days);
        emit GuardianTransferQueued(msg.sender, newGuardian, pendingGuardianUntil);
    }

    /// @notice Accept a queued guardian transfer (candidate only). Grants
    /// GUARDIAN_ROLE to the caller and revokes it from the queuer.
    function acceptGuardian() external {
        address candidate = pendingGuardian;
        if (candidate == address(0)) revert NoPendingGuardian();
        if (msg.sender != candidate) revert NotPendingGuardian(msg.sender);
        if (block.timestamp > pendingGuardianUntil) {
            revert GuardianTransferExpired(pendingGuardianUntil);
        }
        _grantRole(GUARDIAN_ROLE, candidate);
        _revokeRole(GUARDIAN_ROLE, pendingGuardianFrom);
        pendingGuardian = address(0);
        pendingGuardianFrom = address(0);
        pendingGuardianUntil = 0;
        emit GuardianTransferAccepted(pendingGuardianFrom, candidate);
    }

    /// @notice Cancel a queued guardian transfer (queuing guardian or the
    /// candidate).
    function cancelGuardianTransfer() external {
        if (pendingGuardian == address(0)) revert NoPendingGuardian();
        if (msg.sender != pendingGuardianFrom && msg.sender != pendingGuardian) {
            revert NotPendingGuardian(msg.sender);
        }
        pendingGuardian = address(0);
        pendingGuardianFrom = address(0);
        pendingGuardianUntil = 0;
        emit GuardianTransferCancelled();
    }
}
