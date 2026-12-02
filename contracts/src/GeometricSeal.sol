// SPDX-License-Identifier: MIT
pragma solidity 0.8.24;

import {AccessControl} from "@openzeppelin/contracts/access/AccessControl.sol";
import {UnderwriterKeyManager} from "./UnderwriterKeyManager.sol";

/// @title GeometricSeal — on-chain verifier and anchor for rigid-history
///        seals (the `V_Seal` primitive).
/// @notice Mirrors `crates/vg-core/src/seal.rs` bit-for-bit: the same
///         digest→direction keccak expansion, the same greedy sign choice,
///         the same separation threshold, centroid and seal digest. The
///         verifier never trusts submitted directions — it recomputes the
///         canonical embedding from the raw digests and per-direction
///         salts, re-checks pairwise separation (`dot ≤ MAX_DOT`), and
///         re-derives the centroid. A passing seal is exactly the one the
///         Rust sealer produced for that history.
/// @dev Cross-layer bit contract (do not change one side only):
///      * `coord_i = int32(keccak256(digest ‖ salt_be64 ‖ i_u8)[0:4])`
///      * `v_i = coord_i · SCALE / isqrt(Σ coord²)` (truncating)
///      * sign choice maximizes the minimum dot against earlier directions
///      * `MAX_DOT = floor(3/4 · SCALE²)`; `CAP_MAX = 64`
///      * digest = keccak256 over 32-byte words
///        `[epoch, agent, n, (salt, 8 coords) per direction, centroid]`.
contract GeometricSeal is AccessControl {
    /// @dev Admin of the sealer role (the deployer by default).
    bytes32 public constant SEAL_ADMIN_ROLE = keccak256("SEAL_ADMIN_ROLE");
    /// @dev May anchor epoch seals (the vg-proxy underwriter signer).
    bytes32 public constant SEALER_ROLE = keccak256("SEALER_ROLE");

    /// @notice Embedding dimension `D` (must equal `seal::SEAL_DIM`).
    uint256 public constant SEAL_DIM = 8;
    /// @notice Fixed-point scale `S = 10^9` (must equal `lorentz::SCALE`).
    int256 public constant SCALE = 1_000_000_000;
    /// @notice Separation threshold `floor(3/4 · S²)` — pairwise
    ///         `dot(v, w) ≤ MAX_DOT` (θ_sep ≈ 41.4°).
    int256 public constant MAX_DOT = 750_000_000_000_000_000;
    /// @notice Cap bound on the sealed history length (capped form of the
    ///         spherical cap bound `(3/ψ)^(D−1)`).
    uint256 public constant CAP_MAX = 64;

    /// @notice A seal anchored for an epoch.
    event SealAnchored(
        uint256 indexed epoch,
        address indexed agent,
        bytes32 indexed sealDigest,
        uint256 leafCount,
        int256[SEAL_DIM] centroid
    );
    /// @notice v0.2: a seal anchored WITH a consumed post-quantum WOTS+
    ///         proof (the same bit-exact digest, PQ-attested).
    event SealPQAnchored(bytes32 indexed sealDigest, bytes32 indexed pqRoot, uint32 leafIndex);

    error PQNotWired();
    error PQModeDisabled();

    /// @dev Latest anchored digest per epoch.
    mapping(uint256 => bytes32) public latestSeal;
    /// @dev Leaf count of the latest anchored seal per epoch.
    mapping(uint256 => uint256) public latestSealLeaves;
    /// @dev v0.2 PQ layer: the UnderwriterKeyManager trust root for
    ///      `anchorWithPQProof` (one-time wiring, admin-gated; unset ⇒
    ///      the PQ anchor path reverts fail-closed, the audited legacy
    ///      paths are untouched).
    UnderwriterKeyManager public keys;

    constructor() {
        _grantRole(SEAL_ADMIN_ROLE, msg.sender);
        _setRoleAdmin(SEALER_ROLE, SEAL_ADMIN_ROLE);
        _grantRole(SEALER_ROLE, msg.sender);
    }

    // ------------------------------------------------------------------
    // The canonical embedding (pure — mirrors seal.rs exactly)
    // ------------------------------------------------------------------

    /// @notice Expand one digest into a unit direction at `salt`
    ///         (exposed for cross-layer probes and tests).
    function mapDirection(bytes32 digest, uint64 salt)
        external
        pure
        returns (int256[SEAL_DIM] memory v)
    {
        return _mapDirection(digest, salt);
    }

    function _mapDirection(bytes32 digest, uint64 salt)
        internal
        pure
        returns (int256[SEAL_DIM] memory v)
    {
        int256 sqSum = 0;
        for (uint256 i = 0; i < SEAL_DIM; ++i) {
            bytes32 h = keccak256(abi.encodePacked(digest, salt, uint8(i)));
            int256 coord = int256(int32(uint32(bytes4(h))));
            v[i] = coord;
            sqSum += coord * coord;
        }
        int256 norm = int256(_isqrt(uint256(sqSum)));
        if (norm < 1) {
            norm = 1;
        }
        for (uint256 i = 0; i < SEAL_DIM; ++i) {
            v[i] = (v[i] * SCALE) / norm;
        }
    }

    /// @dev The greedy sign choice: the sign whose worst dot against the
    ///      already chosen directions is smallest. Returns the signed
    ///      direction and that worst dot.
    function _chooseSign(int256[SEAL_DIM] memory v, int256[SEAL_DIM][] memory chosen)
        internal
        pure
        returns (int256[SEAL_DIM] memory signed, int256 worst)
    {
        int256 worstPlus = type(int256).min;
        int256 worstMinus = type(int256).min;
        for (uint256 j = 0; j < chosen.length; ++j) {
            int256 d = _dot(chosen[j], v);
            if (d > worstPlus) {
                worstPlus = d;
            }
            if (-d > worstMinus) {
                worstMinus = -d;
            }
        }
        if (worstPlus <= worstMinus) {
            return (v, worstPlus);
        }
        for (uint256 i = 0; i < SEAL_DIM; ++i) {
            v[i] = -v[i];
        }
        return (v, worstMinus);
    }

    /// @dev `_chooseSign` restricted to the first `count` entries of
    ///      `chosen` — identical arithmetic without per-step allocations
    ///      (v0.2 gas hardening at the 64-direction cap).
    function _chooseSignPrefix(
        int256[SEAL_DIM] memory v,
        int256[SEAL_DIM][] memory chosen,
        uint256 count
    ) internal pure returns (int256[SEAL_DIM] memory signed, int256 worst) {
        int256 worstPlus = type(int256).min;
        int256 worstMinus = type(int256).min;
        for (uint256 j = 0; j < count; ++j) {
            int256 d = _dot(chosen[j], v);
            if (d > worstPlus) {
                worstPlus = d;
            }
            if (-d > worstMinus) {
                worstMinus = -d;
            }
        }
        if (worstPlus <= worstMinus) {
            return (v, worstPlus);
        }
        for (uint256 i = 0; i < SEAL_DIM; ++i) {
            v[i] = -v[i];
        }
        return (v, worstMinus);
    }

    function _dot(int256[SEAL_DIM] memory a, int256[SEAL_DIM] memory b)
        internal
        pure
        returns (int256)
    {
        int256 s = 0;
        for (uint256 i = 0; i < SEAL_DIM; ++i) {
            s += a[i] * b[i];
        }
        return s;
    }

    /// @dev Floor integer square root (Newton, matches seal.rs `isqrt`).
    function _isqrt(uint256 x) internal pure returns (uint256 r) {
        if (x < 2) {
            return x;
        }
        uint256 bit = 255;
        while ((x >> bit) == 0) {
            --bit;
        }
        r = 1 << ((bit + 1) / 2);
        while (true) {
            uint256 next = (r + x / r) >> 1;
            if (next >= r) {
                break;
            }
            r = next;
        }
        if (r * r > x) {
            --r;
        }
    }

    // ------------------------------------------------------------------
    // Verification
    // ------------------------------------------------------------------

    /// @notice Recompute the canonical embedding of a history: directions
    ///         from `digests` at `salts` with the greedy sign rule.
    function embed(bytes32[] calldata digests, uint64[] calldata salts)
        public
        pure
        returns (int256[SEAL_DIM][] memory vectors)
    {
        require(digests.length == salts.length, "length mismatch");
        require(digests.length > 0 && digests.length <= CAP_MAX, "cap bound");
        vectors = new int256[SEAL_DIM][](digests.length);
        for (uint256 j = 0; j < digests.length; ++j) {
            int256[SEAL_DIM] memory raw = _mapDirection(digests[j], salts[j]);
            // v0.2 gas hardening: the greedy sign choice reads the already
            // placed prefix in place (no per-direction allocation copies)
            // — the arithmetic is identical to the reference rule.
            (int256[SEAL_DIM] memory signed,) = _chooseSignPrefix(raw, vectors, j);
            vectors[j] = signed;
        }
    }

    /// @notice Verify a seal: recompute the embedding, check separation,
    ///         recompute the centroid, re-derive the digest. Returns the
    ///         canonical digest (zero when any check fails).
    function computeSeal(
        uint256 epoch,
        address agent,
        bytes32[] calldata digests,
        uint64[] calldata salts,
        int256[SEAL_DIM] calldata centroid
    ) public pure returns (bytes32 sealDigest, int256[SEAL_DIM][] memory vectors) {
        vectors = embed(digests, salts);
        // Rigidity: pairwise separation.
        for (uint256 i = 0; i < vectors.length; ++i) {
            for (uint256 j = i + 1; j < vectors.length; ++j) {
                if (_dot(vectors[i], vectors[j]) > MAX_DOT) {
                    return (bytes32(0), vectors);
                }
            }
        }
        // The centroid must be the true centroid.
        int256 n = int256(vectors.length);
        for (uint256 d = 0; d < SEAL_DIM; ++d) {
            int256 acc = 0;
            for (uint256 j = 0; j < vectors.length; ++j) {
                acc += vectors[j][d];
            }
            if (acc / n != centroid[d]) {
                return (bytes32(0), vectors);
            }
        }
        return (_sealDigest(epoch, agent, salts, vectors, centroid), vectors);
    }

    /// @notice Full verification against a submitted digest.
    function verifySeal(
        uint256 epoch,
        address agent,
        bytes32[] calldata digests,
        uint64[] calldata salts,
        int256[SEAL_DIM] calldata centroid,
        bytes32 expectedDigest
    ) external pure returns (bool) {
        (bytes32 dg,) = computeSeal(epoch, agent, digests, salts, centroid);
        return dg != bytes32(0) && dg == expectedDigest;
    }

    // ------------------------------------------------------------------
    // Anchoring
    // ------------------------------------------------------------------

    /// @notice Verify and anchor an epoch seal (the underwriter signer).
    function anchorSeal(
        uint256 epoch,
        bytes32[] calldata digests,
        uint64[] calldata salts,
        int256[SEAL_DIM] calldata centroid,
        bytes32 expectedDigest
    ) external onlyRole(SEALER_ROLE) {
        (bytes32 dg,) = computeSeal(epoch, msg.sender, digests, salts, centroid);
        require(dg != bytes32(0) && dg == expectedDigest, "seal does not verify");
        latestSeal[epoch] = dg;
        latestSealLeaves[epoch] = digests.length;
        emit SealAnchored(epoch, msg.sender, dg, digests.length, centroid);
    }

    /// @notice Wire the UnderwriterKeyManager trust root for PQ-anchoring
    /// (one-time, admin-gated; zero refused). The audited legacy anchor
    /// path is untouched when unwired.
    function setKeys(UnderwriterKeyManager _keys) external onlyRole(SEAL_ADMIN_ROLE) {
        if (address(keys) != address(0)) revert PQNotWired();
        if (address(_keys) == address(0)) revert PQNotWired();
        keys = _keys;
    }

    /// @notice **PQ-sealed epoch anchoring** (v0.2 Aevum mode): computes
    /// the EXACT existing bit-identical `sealDigest` (unchanged math,
    /// unchanged gas — AUD-23 preserved), then verifies and consumes a
    /// real WOTS+ proof over the canonical message
    /// `keccak256(chainId ‖ this ‖ sealDigest)` through the
    /// UnderwriterKeyManager, anchors the seal and reports the burned
    /// leaf. The PQ layer must be active (fail-closed otherwise).
    function anchorWithPQProof(
        uint256 epoch,
        bytes32[] calldata digests,
        uint64[] calldata salts,
        int256[SEAL_DIM] calldata centroid,
        bytes32 expectedDigest,
        bytes calldata pqProof
    ) external onlyRole(SEALER_ROLE) {
        if (address(keys) == address(0)) revert PQNotWired();
        if (keys.verifierMode() == UnderwriterKeyManager.VerifierMode.ECDSA_ONLY) {
            revert PQModeDisabled();
        }
        // The bit-exact audited digest (no changes to the math).
        (bytes32 dg,) = computeSeal(epoch, msg.sender, digests, salts, centroid);
        require(dg != bytes32(0) && dg == expectedDigest, "seal does not verify");
        // The canonical PQ message (byte-identical to
        // `vg_core::pq_wots::seal_pq_message`).
        bytes32 pqMessage = keccak256(abi.encodePacked(block.chainid, address(this), dg));
        (bytes32 pqRoot, uint32 leafIndex) = keys.verifyPQAndConsume(pqMessage, pqProof);
        latestSeal[epoch] = dg;
        latestSealLeaves[epoch] = digests.length;
        emit SealAnchored(epoch, msg.sender, dg, digests.length, centroid);
        emit SealPQAnchored(dg, pqRoot, leafIndex);
    }

    /// @notice The word-encoded seal digest (mirrors `seal::seal_digest`:
    ///         every field is one 32-byte big-endian word). v0.2 gas
    ///         hardening: the buffer is preallocated and written word by
    ///         word (the quadratic `abi.encodePacked(buf, …)` re-copying
    ///         dominated the 64-direction gas budget); the byte layout is
    ///         identical.
    function _sealDigest(
        uint256 epoch,
        address agent,
        uint64[] calldata salts,
        int256[SEAL_DIM][] memory vectors,
        int256[SEAL_DIM] calldata centroid
    ) internal pure returns (bytes32) {
        uint256 n = vectors.length;
        bytes memory buf = new bytes((3 + n * (SEAL_DIM + 1) + SEAL_DIM) * 32);
        _word(buf, 0, epoch);
        _word(buf, 32, uint256(uint160(agent)));
        _word(buf, 64, n);
        uint256 at = 96;
        for (uint256 j = 0; j < n; ++j) {
            _word(buf, at, uint256(salts[j]));
            at += 32;
            for (uint256 d = 0; d < SEAL_DIM; ++d) {
                // int256 → 32-byte two's-complement word (sign-extending
                // bits, exactly as abi.encodePacked encodes it).
                _word(buf, at, uint256(vectors[j][d]));
                at += 32;
            }
        }
        for (uint256 d = 0; d < SEAL_DIM; ++d) {
            _word(buf, at, uint256(centroid[d]));
            at += 32;
        }
        return keccak256(buf);
    }

    /// @dev Write one 32-byte big-endian word into `buf` at byte offset
    ///      `at` (the preallocated digest buffer).
    function _word(bytes memory buf, uint256 at, uint256 v) private pure {
        assembly ("memory-safe") {
            mstore(add(add(buf, 32), at), v)
        }
    }
}
