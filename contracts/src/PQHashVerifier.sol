// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {AccessControl} from "@openzeppelin/contracts/access/AccessControl.sol";
import {IPQVerifier} from "./interfaces/IPQVerifier.sol";

/// @title PQHashVerifier
/// @notice VERIGROUND v0.2 — the pure-keccak256 post-quantum verifier:
/// an exact **XMSS-Lite (WOTS+, w=16, h=10)** implementation (1,024
/// one-time leaves per Merkle root) requiring ZERO precompiles, so the
/// Aevum chain (44005) settles `tUSD8` batches and anchors
/// `GeometricSeal` epochs with genuine hash-based PQ proofs today.
///
/// Bit-for-bit mirror of `crates/vg-core/src/pq_wots.rs` (do not change
/// one side only):
///  * message → digits: `msgHash` → 64 nibbles + checksum
///    `csum = Σ(15 − m[i])` → 3 big-endian nibbles (`d[64..66]`);
///  * chain step: `node = keccak256(rootSeed ‖ leafIndex_be32 ‖ i_u8 ‖
///    step_u8 ‖ node)` (70 bytes), steps `d[i]..=14` from `sig[i]`;
///  * leaf public key: `leafHash = keccak256(pkTips[0..66])` (2,144
///    bytes);
///  * Merkle fold (depth 10): bit k of leafIndex 0 →
///    `keccak256(computed ‖ proof[k])`, 1 → `keccak256(proof[k] ‖
///    computed)`;
///  * proof ABI: `(bytes32[67], bytes32[10], uint32, bytes32)`.
///
/// Security model:
///  * **Strict one-time discipline** — `usedLeafBitmap` keyed by
///    `(committedRoot, leafIndex >> 8)` with bit `1 << (leafIndex & 255)`;
///    replay reverts `PQLeafAlreadyUsed(root, leafIndex)`.
///  * **Anti-grief consumption scoping** — `verifyAndConsume` is
///    restricted to `authorizedConsumers` (the UnderwriterKeyManager, so
///    ParametricGuard / GeometricSeal through it): a front-runner can
///    never burn an underwriter's leaf by calling the verifier directly.
///    `verifyView` is stateless and open.
///  * **Fail-closed** — malformed proofs (wrong length, out-of-range
///    leaf, wrong root) revert; nothing is consumed on failure.
contract PQHashVerifier is IPQVerifier, AccessControl {
    /// @dev Verifier administration (consumer authorization).
    bytes32 public constant PQ_ADMIN_ROLE = keccak256("PQ_ADMIN_ROLE");

    /// @notice WOTS+ chain count: 64 message nibbles + 3 checksum
    ///         nibbles.
    uint256 public constant WOTS_LEN = 67;
    /// @notice Merkle tree height (1,024 leaves per root).
    uint256 public constant XMSS_HEIGHT = 10;
    /// @notice One-time leaves per root (`2^10`).
    uint256 public constant XMSS_LEAVES = 1 << 10;

    /// @notice Burned one-time leaves: `usedLeafBitmap[root][bucket]`
    ///         bit `1 << (leafIndex & 255)` (bucket = `leafIndex >> 8`).
    mapping(bytes32 => mapping(uint256 => uint256)) public usedLeafBitmap;
    /// @notice Consumers allowed to burn leaves (anti-grief scope).
    mapping(address => bool) public authorizedConsumers;

    event PQLeafConsumed(
        bytes32 indexed pqRoot, uint256 indexed leafIndex, bytes32 indexed message
    );
    event ConsumerAuthorizationSet(address indexed consumer, bool authorized);

    error NotAuthorizedConsumer(address caller);
    error PQLeafAlreadyUsed(bytes32 pqRoot, uint256 leafIndex);
    error MalformedProof();
    error LeafIndexOutOfRange(uint256 leafIndex);

    constructor() {
        _grantRole(PQ_ADMIN_ROLE, msg.sender);
    }

    /// @notice Authorize/revoke a leaf consumer (PQ admin — the deployer
    /// that transfers to the Safe multisig).
    function setAuthorizedConsumer(address consumer, bool authorized) external onlyRole(PQ_ADMIN_ROLE) {
        authorizedConsumers[consumer] = authorized;
        emit ConsumerAuthorizationSet(consumer, authorized);
    }

    // ------------------------------------------------------------------
    // Verification (pure — byte-identical to pq_wots.rs)
    // ------------------------------------------------------------------

    /// @inheritdoc IPQVerifier
    function verifyView(
        bytes32 message,
        bytes calldata proof,
        bytes32 committedRoot
    ) external view returns (bool valid, uint32 leafIndex, bytes32 rootSeed) {
        (
            bytes32[67] memory sig,
            bytes32[10] memory merkleProof,
            uint32 leaf,
            bytes32 seed
        ) = _decode(proof);
        bytes32 leafHash = _chainsLeafHash(message, sig, leaf, seed);
        bytes32 computed = _fold(leafHash, merkleProof, leaf);
        return (computed == committedRoot, leaf, seed);
    }

    /// @inheritdoc IPQVerifier
    function verifyAndConsume(
        bytes32 message,
        bytes calldata proof,
        bytes32 committedRoot
    ) external returns (bytes32 pqRoot, uint32 leafIndex) {
        if (!authorizedConsumers[msg.sender]) revert NotAuthorizedConsumer(msg.sender);
        (
            bytes32[67] memory sig,
            bytes32[10] memory merkleProof,
            uint32 leaf,
            bytes32 seed
        ) = _decode(proof);
        if (leaf >= XMSS_LEAVES) revert LeafIndexOutOfRange(leaf);
        bytes32 leafHash = _chainsLeafHash(message, sig, leaf, seed);
        bytes32 computed = _fold(leafHash, merkleProof, leaf);
        if (computed != committedRoot) revert MalformedProof();
        // Strict one-time discipline (fail-closed: nothing burned above
        // until this check passes).
        uint256 bucket = uint256(leaf) >> 8;
        uint256 bit = 1 << (uint256(leaf) & 255);
        if (usedLeafBitmap[committedRoot][bucket] & bit != 0) {
            revert PQLeafAlreadyUsed(committedRoot, leaf);
        }
        usedLeafBitmap[committedRoot][bucket] |= bit;
        emit PQLeafConsumed(committedRoot, leaf, message);
        return (committedRoot, leaf);
    }

    // ------------------------------------------------------------------
    // Internals
    // ------------------------------------------------------------------

    /// @dev Decode + length-validate the ABI proof tuple.
    function _decode(bytes calldata proof)
        internal
        pure
        returns (bytes32[67] memory sig, bytes32[10] memory merkleProof, uint32 leaf, bytes32 seed)
    {
        if (proof.length != 79 * 32) revert MalformedProof();
        (sig, merkleProof, leaf, seed) = abi.decode(
            proof, (bytes32[67], bytes32[10], uint32, bytes32)
        );
    }

    /// @dev Message → 67 Winternitz digits (64 nibbles + 3 csum nibbles).
    function _digits(bytes32 message) internal pure returns (uint256[67] memory d) {
        uint256 csum = 0;
        for (uint256 b = 0; b < 32; ++b) {
            uint256 byteVal = uint8(message[b]);
            uint256 hi = byteVal >> 4;
            uint256 lo = byteVal & 0x0F;
            d[2 * b] = hi;
            d[2 * b + 1] = lo;
            csum += (15 - hi) + (15 - lo);
        }
        d[64] = (csum >> 8) & 0x0F;
        d[65] = (csum >> 4) & 0x0F;
        d[66] = csum & 0x0F;
    }

    /// @dev The 67 chain computations + the leaf public key hash.
    function _chainsLeafHash(
        bytes32 message,
        bytes32[67] memory sig,
        uint32 leafIndex,
        bytes32 rootSeed
    ) internal pure returns (bytes32) {
        uint256[67] memory d = _digits(message);
        bytes32[67] memory tips;
        for (uint256 i = 0; i < WOTS_LEN; ++i) {
            bytes32 node = sig[i];
            for (uint256 step = d[i]; step <= 14; ++step) {
                node = keccak256(
                    abi.encodePacked(rootSeed, leafIndex, uint8(i), uint8(step), node)
                );
            }
            tips[i] = node;
        }
        return keccak256(abi.encodePacked(tips));
    }

    /// @dev The depth-10 Merkle fold (index-bit ordered sibling join).
    function _fold(
        bytes32 leafHash,
        bytes32[10] memory merkleProof,
        uint32 leafIndex
    ) internal pure returns (bytes32) {
        bytes32 computed = leafHash;
        for (uint256 k = 0; k < XMSS_HEIGHT; ++k) {
            computed = (leafIndex >> k) & 1 == 0
                ? keccak256(abi.encodePacked(computed, merkleProof[k]))
                : keccak256(abi.encodePacked(merkleProof[k], computed));
        }
        return computed;
    }
}
