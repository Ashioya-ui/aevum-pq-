// SPDX-License-Identifier: MIT
pragma solidity 0.8.24;

import {Test} from "forge-std/Test.sol";
import {GeometricSeal} from "../src/GeometricSeal.sol";

/// @title GeometricSeal tests
/// @notice Self-consistency of the on-chain verifier plus the greedy
///         sealing search (the cross-layer bit contract against the Rust
///         sealer is exercised by the live anchoring run and by the
///         rust-fixture test).
contract GeometricSealTest is Test {
    GeometricSeal internal seal;

    uint256 internal constant TRIES = 64;
    int256 internal constant MAX_DOT = 750_000_000_000_000_000;

    function setUp() public {
        seal = new GeometricSeal();
    }

    /// Deterministic test history.
    function history(uint256 n) internal pure returns (bytes32[] memory) {
        bytes32[] memory d = new bytes32[](n);
        for (uint256 i = 0; i < n; ++i) {
            d[i] = keccak256(abi.encodePacked("leaf", uint8(0), uint256(i)));
        }
        return d;
    }

    function dot(int256[8] memory a, int256[8] memory b) internal pure returns (int256) {
        int256 s = 0;
        for (uint256 i = 0; i < 8; ++i) {
            s += a[i] * b[i];
        }
        return s;
    }

    /// Mirror of the Rust greedy sealer (sign choice + salt retry), using
    /// the contract's own public mapDirection.
    function sealGreedy(bytes32[] memory digests, uint256 saltBase)
        internal
        view
        returns (uint64[] memory salts, int256[8][] memory vectors)
    {
        salts = new uint64[](digests.length);
        vectors = new int256[8][](digests.length);
        for (uint256 j = 0; j < digests.length; ++j) {
            bool placed = false;
            for (uint256 t = 0; t < TRIES; ++t) {
                uint64 salt = uint64(saltBase + j * TRIES + t);
                int256[8] memory raw = seal.mapDirection(digests[j], salt);
                // Sign choice: maximize the minimum dot against prior.
                int256 worstPlus = type(int256).min;
                int256 worstMinus = type(int256).min;
                for (uint256 k = 0; k < j; ++k) {
                    int256 d = dot(vectors[k], raw);
                    if (d > worstPlus) {
                        worstPlus = d;
                    }
                    if (-d > worstMinus) {
                        worstMinus = -d;
                    }
                }
                if (worstPlus <= worstMinus && worstPlus <= MAX_DOT) {
                    vectors[j] = raw;
                    salts[j] = salt;
                    placed = true;
                    break;
                } else if (worstMinus < worstPlus && worstMinus <= MAX_DOT) {
                    for (uint256 i = 0; i < 8; ++i) {
                        raw[i] = -raw[i];
                    }
                    vectors[j] = raw;
                    salts[j] = salt;
                    placed = true;
                    break;
                }
            }
            assertTrue(placed, "greedy placement");
        }
    }

    function centroidOf(int256[8][] memory vectors)
        internal
        pure
        returns (int256[8] memory c)
    {
        for (uint256 d = 0; d < 8; ++d) {
            int256 acc = 0;
            for (uint256 j = 0; j < vectors.length; ++j) {
                acc += vectors[j][d];
            }
            c[d] = acc / int256(vectors.length);
        }
    }

    function test_seal_verifies_and_is_rigid() public {
        bytes32[] memory leaves = history(6);
        (uint64[] memory salts, int256[8][] memory vectors) = sealGreedy(leaves, 0);
        int256[8] memory centroid = centroidOf(vectors);

        (bytes32 dg,) = seal.computeSeal(7, address(this), leaves, salts, centroid);
        assertTrue(dg != bytes32(0), "canonical seal verifies");
        assertTrue(seal.verifySeal(7, address(this), leaves, salts, centroid, dg));

        // Tamper: any leaf swap breaks the seal (digest changes or fails).
        bytes32 saved = leaves[2];
        leaves[2] = keccak256("forged");
        (bytes32 dg2,) = seal.computeSeal(7, address(this), leaves, salts, centroid);
        assertFalse(dg2 == dg, "forged history must change the seal");

        // Restore, then move the centroid.
        leaves[2] = saved;
        centroid[0] += 1;
        assertFalse(seal.verifySeal(7, address(this), leaves, salts, centroid, dg));
        centroid[0] -= 1;

        // Bind to the epoch: a different epoch is a different seal.
        (bytes32 dg3,) = seal.computeSeal(8, address(this), leaves, salts, centroid);
        assertFalse(dg3 == dg, "epoch is bound into the digest");
    }

    function test_separation_holds_after_embedding() public {
        bytes32[] memory leaves = history(16);
        (uint64[] memory salts, int256[8][] memory vectors) = sealGreedy(leaves, 0);
        for (uint256 i = 0; i < vectors.length; ++i) {
            for (uint256 j = i + 1; j < vectors.length; ++j) {
                assertLe(dot(vectors[i], vectors[j]), MAX_DOT, "pairwise separation");
            }
        }
    }

    function test_cap_bound_is_enforced() public {
        bytes32[] memory leaves = history(65);
        uint64[] memory salts = new uint64[](65);
        int256[8] memory centroid;
        vm.expectRevert("cap bound");
        seal.embed(leaves, salts);
    }

    function test_map_direction_is_deterministic() public {
        bytes32 d = keccak256("fixture");
        int256[8] memory a = seal.mapDirection(d, 0);
        int256[8] memory b = seal.mapDirection(d, 0);
        for (uint256 i = 0; i < 8; ++i) {
            assertEq(a[i], b[i], "deterministic");
        }
        int256[8] memory c = seal.mapDirection(d, 1);
        uint256 diff = 0;
        for (uint256 i = 0; i < 8; ++i) {
            if (c[i] != a[i]) {
                diff += 1;
            }
        }
        assertGt(diff, 0, "salt changes the direction");
        // Near-unit norm (truncation only).
        int256 sq = 0;
        for (uint256 i = 0; i < 8; ++i) {
            sq += a[i] * a[i];
        }
        int256 s2 = 1_000_000_000_000_000_000;
        assertLt(sq > s2 ? sq - s2 : s2 - sq, s2 / 100, "near-unit norm");
    }

    function test_anchor_requires_sealer_role_and_validity() public {
        bytes32[] memory leaves = history(4);
        (uint64[] memory salts, int256[8][] memory vectors) = sealGreedy(leaves, 0);
        int256[8] memory centroid = centroidOf(vectors);
        (bytes32 dg,) = seal.computeSeal(1, address(this), leaves, salts, centroid);

        // The deployer (test contract) holds SEALER_ROLE from construction.
        seal.anchorSeal(1, leaves, salts, centroid, dg);
        assertEq(seal.latestSeal(1), dg);
        assertEq(seal.latestSealLeaves(1), 4);

        // A wrong digest is refused.
        vm.expectRevert("seal does not verify");
        seal.anchorSeal(2, leaves, salts, centroid, bytes32(uint256(1)));

        // A stranger cannot anchor.
        vm.prank(address(0xBEEF));
        vm.expectRevert();
        seal.anchorSeal(3, leaves, salts, centroid, dg);

        // The admin can grant the sealer role to the underwriter signer.
        address underwriter = 0x9c86Ee84b765EB97694E78c073200159DA49E9C9;
        seal.grantRole(seal.SEALER_ROLE(), underwriter);
        // The seal binds the anchoring principal (msg.sender) into the
        // digest: recompute for the underwriter.
        (bytes32 du,) = seal.computeSeal(4, underwriter, leaves, salts, centroid);
        vm.prank(underwriter);
        seal.anchorSeal(4, leaves, salts, centroid, du);
        assertEq(seal.latestSeal(4), du);
    }
}
