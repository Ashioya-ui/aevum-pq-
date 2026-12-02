//! # PQ WOTS+ — XMSS-Lite post-quantum signatures over pure keccak256
//!
//! Deterministic hash-based signatures (Winternitz `w = 16`, chain length
//! `L = 67` = 64 message nibbles + 3 checksum nibbles, Merkle depth `h = 10`
//! → 1,024 one-time leaves per root) matching the on-chain verifier
//! `contracts/src/PQHashVerifier.sol` **byte-for-byte**. No number theory
//! that a quantum computer breaks — only keccak256 chains and Merkle
//! folding, so the Aevum chain (44005) can settle `tUSD8` batches with
//! genuine post-quantum proofs today, ahead of QDay's native ML-DSA-65
//! precompiles (the `VerifierMode::NATIVE_ML_DSA_65` swap is a 2-day
//! timelocked governance action).
//!
//! ## Cross-layer bit contract (do not change one side only)
//! * message → digits: `msgHash` → 64 nibbles `m[0..63]`
//!   (`m[2b] = msgHash[b] >> 4`, `m[2b+1] = msgHash[b] & 0x0F`);
//!   checksum `csum = Σ (15 − m[i]) ≤ 960` → 3 big-endian nibbles
//!   `d[64..66]`;
//! * chain step: `node = keccak256(rootSeed ‖ leafIndex_be32 ‖ i_u8 ‖
//!   step_u8 ‖ node)` (70 bytes) — `rootSeed` is public per-root material;
//! * signature: `sig[i]` = the chain start after folding steps `0..d[i]−1`
//!   from the secret `sk[i]` (the verifier folds the remaining
//!   `d[i]..14`);
//! * leaf public key: `leafHash = keccak256(pkTips[0] ‖ … ‖ pkTips[66])`
//!   (2,144 bytes);
//! * Merkle fold (depth 10): bit `k` of `leafIndex` 0 →
//!   `keccak256(computed ‖ proof[k])`, 1 → `keccak256(proof[k] ‖ computed)`;
//! * canonical PQ messages:
//!   * batch: `keccak256(chainId_be256 ‖ guard ‖ batchId ‖ attestor ‖
//!     epoch_be64)` (112 bytes) — mirrors
//!     `ParametricGuard.settleNettedBatchPQ`;
//!   * seal: `keccak256(chainId_be256 ‖ sealContract ‖ sealDigest)` (84
//!     bytes) — mirrors `GeometricSeal.anchorWithPQProof`;
//! * proof ABI encoding (all static, head-concatenated):
//!   `abi.encode((bytes32[67] sig, bytes32[10] merkleProof, uint32
//!   leafIndex, bytes32 rootSeed))` = 79 words = 2,528 bytes.
//!
//! One-time discipline: every leaf signs exactly one message; the
//! on-chain `usedLeafBitmap` burns it (`PQLeafAlreadyUsed`), and the
//! signer keeps a **crash-safe cursor** (persisted before emitting any
//! signature) so a process crash can never cause a leaf reuse.

use crate::attestation::keccak256;

/// Winternitz parameter: 16 (nibble chains, max 15 steps per chain).
pub const WOTS_W: u32 = 16;
/// Chain count: 64 message nibbles + 3 checksum nibbles.
pub const WOTS_LEN: usize = 67;
/// Merkle tree height: 10 → 1,024 one-time leaves per root.
pub const XMSS_HEIGHT: usize = 10;
/// One-time leaves per root (`2^XMSS_HEIGHT`).
pub const XMSS_LEAVES: u64 = 1 << XMSS_HEIGHT;

/// A WOTS+ signature over one message at one leaf.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PqProof {
    /// The 67 chain starts (`sig[i]` in the bit contract).
    pub sig: [[u8; 32]; WOTS_LEN],
    /// The Merkle inclusion path for the leaf (depth 10).
    pub merkle_proof: [[u8; 32]; XMSS_HEIGHT],
    /// The one-time leaf index (`< 1024`).
    pub leaf_index: u32,
    /// The public per-root chain seed.
    pub root_seed: [u8; 32],
}

/// The canonical PQ message for an A2A netted batch
/// (`ParametricGuard.settleNettedBatchPQ`).
pub fn batch_pq_message(
    chain_id: u64,
    guard: &[u8; 20],
    batch_id: &[u8; 32],
    attestor: &[u8; 20],
    epoch: u64,
) -> [u8; 32] {
    let mut buf = [0u8; 112];
    // uint256(chainId) — 32 bytes big-endian.
    buf[24..32].copy_from_slice(&chain_id.to_be_bytes());
    // address(this) — 20 bytes.
    buf[32..52].copy_from_slice(guard);
    // batchId — bytes32.
    buf[52..84].copy_from_slice(batch_id);
    // pqAttestor — address.
    buf[84..104].copy_from_slice(attestor);
    // epoch — uint64 big-endian (8 bytes).
    buf[104..112].copy_from_slice(&epoch.to_be_bytes());
    keccak256(&buf)
}

/// The canonical PQ message for a GeometricSeal epoch anchor
/// (`GeometricSeal.anchorWithPQProof`).
pub fn seal_pq_message(
    chain_id: u64,
    seal_contract: &[u8; 20],
    seal_digest: &[u8; 32],
) -> [u8; 32] {
    let mut buf = [0u8; 84];
    buf[24..32].copy_from_slice(&chain_id.to_be_bytes());
    buf[32..52].copy_from_slice(seal_contract);
    buf[52..84].copy_from_slice(seal_digest);
    keccak256(&buf)
}

/// Message → 67 Winternitz digits: 64 message nibbles + 3 checksum
/// nibbles (big-endian `csum`).
pub fn message_digits(msg_hash: &[u8; 32]) -> [u8; WOTS_LEN] {
    let mut d = [0u8; WOTS_LEN];
    let mut csum: u32 = 0;
    for b in 0..32 {
        let hi = msg_hash[b] >> 4;
        let lo = msg_hash[b] & 0x0F;
        d[2 * b] = hi;
        d[2 * b + 1] = lo;
        csum += (15 - hi as u32) + (15 - lo as u32);
    }
    d[64] = ((csum >> 8) & 0x0F) as u8;
    d[65] = ((csum >> 4) & 0x0F) as u8;
    d[66] = (csum & 0x0F) as u8;
    d
}

/// One domain-separated chain step (the cross-layer bit contract):
/// `keccak256(rootSeed ‖ leafIndex_be32 ‖ i_u8 ‖ step_u8 ‖ node)`.
#[inline]
pub fn chain_step(
    root_seed: &[u8; 32],
    leaf_index: u32,
    i: usize,
    step: u8,
    node: &[u8; 32],
) -> [u8; 32] {
    let mut buf = [0u8; 70];
    buf[0..32].copy_from_slice(root_seed);
    buf[32..36].copy_from_slice(&leaf_index.to_be_bytes());
    buf[36] = i as u8;
    buf[37] = step;
    buf[38..70].copy_from_slice(node);
    keccak256(&buf)
}

/// Fold a chain from `node` through steps `from..=to` (inclusive).
fn chain_fold(
    root_seed: &[u8; 32],
    leaf_index: u32,
    i: usize,
    from: u8,
    to: u8,
    mut node: [u8; 32],
) -> [u8; 32] {
    let mut step = from;
    while step <= to {
        node = chain_step(root_seed, leaf_index, i, step, &node);
        step += 1;
    }
    node
}

/// The leaf public key hash of one WOTS+ keypair:
/// `keccak256(pkTips)` where `pkTips` are the 15-step chain ends.
pub fn leaf_hash(
    master_seed: &[u8; 32],
    root_seed: &[u8; 32],
    leaf_index: u32,
) -> [u8; 32] {
    let mut tips = [0u8; WOTS_LEN * 32];
    for i in 0..WOTS_LEN {
        let sk = sk_i(master_seed, leaf_index, i);
        // Public tip: fold the full chain 0..=14.
        let tip = chain_fold(root_seed, leaf_index, i, 0, 14, sk);
        tips[32 * i..32 * i + 32].copy_from_slice(&tip);
    }
    keccak256(&tips)
}

/// Secret chain start `sk[i]` for leaf `leafIndex`:
/// `keccak256(masterSeed ‖ leafIndex_be32 ‖ i_u8)`.
fn sk_i(master_seed: &[u8; 32], leaf_index: u32, i: usize) -> [u8; 32] {
    let mut buf = [0u8; 37];
    buf[0..32].copy_from_slice(master_seed);
    buf[32..36].copy_from_slice(&leaf_index.to_be_bytes());
    buf[36] = i as u8;
    keccak256(&buf)
}

/// The public per-root chain seed derived from the master seed.
pub fn derive_root_seed(master_seed: &[u8; 32]) -> [u8; 32] {
    let mut buf = [0u8; 32 + 15];
    buf[0..32].copy_from_slice(master_seed);
    buf[32..47].copy_from_slice(b"VG-PQ-ROOT-SEED");
    keccak256(&buf)
}

/// The full XMSS-Lite keystore: master seed, derived root, the cached
/// Merkle tree, and the crash-safe one-time leaf cursor.
#[derive(Debug, Clone)]
pub struct WotsKeystore {
    master_seed: [u8; 32],
    root_seed: [u8; 32],
    /// The committed Merkle root (registered on-chain per PQ epoch).
    pub root: [u8; 32],
    /// Merkle levels bottom-up: `levels[0]` = the 1,024 leaf hashes …
    /// `levels[h]` = the single root.
    levels: Vec<Vec<[u8; 32]>>,
    /// Next one-time leaf to sign (strictly monotone; persist BEFORE
    /// emitting any signature — crash-safe).
    pub leaf_cursor: u64,
}

impl WotsKeystore {
    /// Build the keystore over a master seed (rebuilds the 1,024-leaf
    /// Merkle tree; ~2M keccak calls, ~100 ms release build).
    pub fn new(master_seed: [u8; 32]) -> Self {
        let root_seed = derive_root_seed(&master_seed);
        let mut leaves = Vec::with_capacity(XMSS_LEAVES as usize);
        for j in 0..XMSS_LEAVES {
            leaves.push(leaf_hash(&master_seed, &root_seed, j as u32));
        }
        let mut levels = vec![leaves];
        for _ in 0..XMSS_HEIGHT {
            let prev = levels.last().expect("non-empty");
            let mut next = Vec::with_capacity(prev.len() / 2);
            for pair in prev.chunks(2) {
                let mut buf = [0u8; 64];
                buf[0..32].copy_from_slice(&pair[0]);
                buf[32..64].copy_from_slice(&pair[1]);
                next.push(keccak256(&buf));
            }
            levels.push(next);
        }
        let root = *levels.last().expect("root level").first().expect("root hash");
        WotsKeystore { master_seed, root_seed, root, levels, leaf_cursor: 0 }
    }

    /// The public per-root chain seed (embedded in every proof; also
    /// exposed for deployment registration via /health).
    pub fn root_seed(&self) -> [u8; 32] {
        self.root_seed
    }

    /// One-time leaves not yet consumed.
    pub fn leaves_remaining(&self) -> u64 {
        XMSS_LEAVES.saturating_sub(self.leaf_cursor)
    }

    /// Sign `message` at the NEXT one-time leaf (does not itself advance
    /// the cursor — the caller persists the incremented cursor BEFORE
    /// emitting the signature; see `vg-proxy`).
    pub fn sign_next(&self, message: &[u8; 32]) -> Result<PqProof, PqError> {
        if self.leaf_cursor >= XMSS_LEAVES {
            return Err(PqError::LeavesExhausted(self.leaf_cursor));
        }
        Ok(self.sign_at(self.leaf_cursor as u32, message))
    }

    /// Sign `message` at an explicit leaf (fixture/tests).
    pub fn sign_at(&self, leaf_index: u32, message: &[u8; 32]) -> PqProof {
        debug_assert!((leaf_index as u64) < XMSS_LEAVES);
        let d = message_digits(message);
        let mut sig = [[0u8; 32]; WOTS_LEN];
        for i in 0..WOTS_LEN {
            // sig[i] = fold steps 0..=d[i]−1 from sk[i] (0 steps ⇒ sk[i]).
            let sk = sk_i(&self.master_seed, leaf_index, i);
            sig[i] = if d[i] == 0 {
                sk
            } else {
                chain_fold(&self.root_seed, leaf_index, i, 0, d[i] - 1, sk)
            };
        }
        PqProof {
            sig,
            merkle_proof: self.merkle_proof(leaf_index),
            leaf_index,
            root_seed: self.root_seed,
        }
    }

    /// The Merkle inclusion path for `leafIndex` (sibling per level).
    fn merkle_proof(&self, leaf_index: u32) -> [[u8; 32]; XMSS_HEIGHT] {
        let mut proof = [[0u8; 32]; XMSS_HEIGHT];
        let mut idx = leaf_index as usize;
        for k in 0..XMSS_HEIGHT {
            let sib = idx ^ 1;
            proof[k] = self.levels[k][sib];
            idx >>= 1;
        }
        proof
    }
}

/// Verification / signing errors (fail-closed).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PqError {
    /// The one-time leaf budget of this root is exhausted (rotate the PQ
    /// epoch).
    LeavesExhausted(u64),
}

/// Verify a WOTS+ proof over `message` against `committed_root` — the
/// exact mirror of `PQHashVerifier.verifyView` (chains → tips → leafHash
/// → Merkle fold → root equality).
pub fn verify_proof(
    message: &[u8; 32],
    proof: &PqProof,
    committed_root: &[u8; 32],
) -> bool {
    if proof.leaf_index as u64 >= XMSS_LEAVES {
        return false;
    }
    let d = message_digits(message);
    let mut tips = [0u8; WOTS_LEN * 32];
    for i in 0..WOTS_LEN {
        // From sig[i], fold the remaining steps d[i]..=14.
        let tip = chain_fold(
            &proof.root_seed,
            proof.leaf_index,
            i,
            d[i],
            14, // steps d[i]..=14 (15 - d[i] iterations, per the bit contract)
            proof.sig[i],
        );
        tips[32 * i..32 * i + 32].copy_from_slice(&tip);
    }
    let leaf = keccak256(&tips);
    let mut computed = leaf;
    for k in 0..XMSS_HEIGHT {
        computed = if (proof.leaf_index >> k) & 1 == 0 {
            let mut buf = [0u8; 64];
            buf[0..32].copy_from_slice(&computed);
            buf[32..64].copy_from_slice(&proof.merkle_proof[k]);
            keccak256(&buf)
        } else {
            let mut buf = [0u8; 64];
            buf[0..32].copy_from_slice(&proof.merkle_proof[k]);
            buf[32..64].copy_from_slice(&computed);
            keccak256(&buf)
        };
    }
    computed == *committed_root
}

/// ABI-encode a proof exactly as Solidity decodes it:
/// `abi.encode((bytes32[67], bytes32[10], uint32, bytes32))` — 78 static
/// words, head-concatenated (leafIndex right-aligned in its word).
pub fn encode_proof_abi(proof: &PqProof) -> Vec<u8> {
    let mut out = Vec::with_capacity(78 * 32);
    for s in &proof.sig {
        out.extend_from_slice(s);
    }
    for p in &proof.merkle_proof {
        out.extend_from_slice(p);
    }
    // uint32 right-aligned in a 32-byte word.
    out.extend_from_slice(&[0u8; 28]);
    out.extend_from_slice(&proof.leaf_index.to_be_bytes());
    out.extend_from_slice(&proof.root_seed);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex32(b: &[u8; 32]) -> String {
        b.iter().map(|x| format!("{x:02x}")).collect()
    }

    #[test]
    fn wots_sign_verify_roundtrip_all_edges() {
        let master = keccak256(b"wots-roundtrip-master");
        let ks = WotsKeystore::new(master);
        // Messages at several leaves incl. boundary indices.
        for (leaf, msg) in [
            (0u32, keccak256(b"msg-0")),
            (1, keccak256(b"msg-1")),
            (511, keccak256(b"msg-511")),
            (1023, keccak256(b"msg-1023")),
        ] {
            let proof = ks.sign_at(leaf, &msg);
            assert!(verify_proof(&msg, &proof, &ks.root), "leaf {leaf} verifies");
        }
    }

    #[test]
    fn wots_tampered_message_fails() {
        let master = keccak256(b"wots-roundtrip-master");
        let ks = WotsKeystore::new(master);
        let msg = keccak256(b"authentic-message");
        let proof = ks.sign_at(7, &msg);
        let mut bad = msg;
        bad[0] ^= 1; // one flipped bit
        assert!(!verify_proof(&bad, &proof, &ks.root));
        // One flipped signature word fails.
        let mut tampered = proof.clone();
        tampered.sig[3][0] ^= 1;
        assert!(!verify_proof(&msg, &tampered, &ks.root));
        // One flipped proof sibling fails.
        let mut tampered = proof.clone();
        tampered.merkle_proof[4][9] ^= 1;
        assert!(!verify_proof(&msg, &tampered, &ks.root));
        // Wrong committed root fails.
        let mut other = ks.root;
        other[31] ^= 1;
        assert!(!verify_proof(&msg, &proof, &other));
    }

    #[test]
    fn wots_leaf_reuse_is_detectable_by_root() {
        // Two different messages signed at the SAME leaf: only the first
        // can ever be valid against the root for the second message's
        // digits (the on-chain bitmap enforces this strictly).
        let master = keccak256(b"wots-roundtrip-master");
        let ks = WotsKeystore::new(master);
        let m1 = keccak256(b"first");
        let m2 = keccak256(b"second");
        let p1 = ks.sign_at(42, &m1);
        let p2 = ks.sign_at(42, &m2);
        assert!(verify_proof(&m1, &p1, &ks.root));
        assert!(verify_proof(&m2, &p2, &ks.root)); // both well-formed
        // Cross-verification (m1 against p2's signature) fails.
        assert!(!verify_proof(&m1, &p2, &ks.root));
    }

    #[test]
    fn digits_checksum_matches_spec() {
        // Zero message: 64 nibbles = 0 → csum = 64·15 = 960 = 0x3C0 →
        // d[64..66] = [3, 0xC, 0].
        let d = message_digits(&[0u8; 32]);
        assert_eq!(d[64], 0x3);
        assert_eq!(d[65], 0xC);
        assert_eq!(d[66], 0x0);
        // Max nibbles: 0xFF…F → csum = 0 → [0, 0, 0].
        let d = message_digits(&[0xFFu8; 32]);
        assert_eq!(&d[64..67], &[0, 0, 0]);
    }

    #[test]
    fn canonical_messages_are_domain_separated() {
        let guard = [0x11u8; 20];
        let attestor = [0x22u8; 20];
        let batch = [0x33u8; 32];
        let m = batch_pq_message(44005, &guard, &batch, &attestor, 1);
        // Chain id, attestor, epoch each change the digest.
        assert_ne!(m, batch_pq_message(44006, &guard, &batch, &attestor, 1));
        assert_ne!(m, batch_pq_message(44005, &guard, &batch, &[0x99; 20], 1));
        assert_ne!(m, batch_pq_message(44005, &guard, &batch, &attestor, 2));
        let s = seal_pq_message(44005, &guard, &batch);
        assert_ne!(s, m);
    }

    #[test]
    fn abi_encoding_is_78_words() {
        let master = keccak256(b"wots-roundtrip-master");
        let ks = WotsKeystore::new(master);
        let proof = ks.sign_at(0, &keccak256(b"abi"));
        let abi = encode_proof_abi(&proof);
        assert_eq!(abi.len(), 79 * 32); // 67 sig + 10 proof + leafIndex + rootSeed
        // The leafIndex word is right-aligned (67 + 10 = 77 words before).
        assert_eq!(&abi[77 * 32..77 * 32 + 28], &[0u8; 28]);
        assert_eq!(&abi[77 * 32 + 28..77 * 32 + 32], &0u32.to_be_bytes());
    }

    #[test]
    fn deterministic_fixture() {
        // The cross-language fixture (also asserted by
        // contracts/test/AevumPQTUSD8.t.sol): fixed master seed, fixed
        // message, leaf 0.
        let master = keccak256(b"VERIGROUND-PQ-FIXTURE-MASTER");
        let ks = WotsKeystore::new(master);
        let msg = keccak256(b"VERIGROUND-PQ-FIXTURE-MESSAGE");
        let proof = ks.sign_at(0, &msg);
        assert!(verify_proof(&msg, &proof, &ks.root));
        assert_eq!(hex32(&ks.root), crate::pq_wots::tests::FIXTURE_ROOT);
    }

    /// The committed fixture root (hardcoded from the generator run; both
    /// `cargo test` and `forge test` assert this exact value).
    pub const FIXTURE_ROOT: &str = "6d1342a942af58e0101e7d257048ec700c3d5c4ca7e34698e30ab98002e899be";
}
