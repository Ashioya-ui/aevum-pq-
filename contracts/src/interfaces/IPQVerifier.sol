// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// @title IPQVerifier
/// @notice VERIGROUND v0.2 — the pluggable post-quantum proof-verifier
/// interface behind `UnderwriterKeyManager`. Today: the pure-keccak256
/// XMSS-Lite (WOTS+, w=16, h=10) verifier
/// (`PQHashVerifier.sol`); after QDay ships the native ML-DSA-65
/// precompile: a thin wrapper over it — swapped in through the 2-day
/// governance timelock, never bypassable (Collapse Failure economics).
///
/// The proof wire format (ABI-encoded tuple, all static — 79 words):
///   (bytes32[67] sig, bytes32[10] merkleProof, uint32 leafIndex,
///    bytes32 rootSeed)
interface IPQVerifier {
    /// @notice Pure verification of a PQ proof over `message` against
    /// `committedRoot` — stateless, open to anyone, consumes nothing.
    /// @return valid whether the chains + Merkle fold reproduce the root
    /// @return leafIndex the one-time leaf the proof commits to
    /// @return rootSeed the public per-root chain seed
    function verifyView(bytes32 message, bytes calldata proof, bytes32 committedRoot)
        external
        view
        returns (bool valid, uint32 leafIndex, bytes32 rootSeed);

    /// @notice Verify AND burn the one-time leaf (replay protection).
    /// @dev Restricted to authorized consumers (the UnderwriterKeyManager
    ///      — i.e. ParametricGuard and GeometricSeal through it): a third
    ///      party must NOT be able to front-run a settlement and
    ///      grief-burn an underwriter's leaf by calling the verifier
    ///      directly. Reverts `PQLeafAlreadyUsed` on replay and
    ///      `MalformedProof` on any invalid proof (fail-closed).
    /// @return pqRoot the committed root the leaf was burned against
    /// @return leafIndex the consumed one-time leaf
    function verifyAndConsume(bytes32 message, bytes calldata proof, bytes32 committedRoot)
        external
        returns (bytes32 pqRoot, uint32 leafIndex);
}
