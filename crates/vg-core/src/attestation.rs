//! # Category 3 — Cryptographic Regulatory Clearing ("Proof-of-Control")
//!
//! Every decision the underwriter makes — every `ActionCertificate` **and**
//! every `ProofCarryingRefusal` — is hashed into an append-only Merkle audit
//! ledger whose root is anchored on-chain as `agentComplianceRoot[agent]`.
//! The leaves carry only policy-relevant fields (decision kind, agent,
//! nonce, slack/leverage numbers, state-root chain, refusal code): **no
//! prompts, no alpha, no order details** — proving policy adherence without
//! exposing proprietary strategy.
//!
//! Hot-path discipline: `verify_tx` computes only the leaf hash (a pure
//! `keccak256` over a fixed stack buffer). Appending to the [`Ledger`] and
//! exporting inclusion proofs happen in the proxy, outside the < 10 µs
//! kernel path.

use tiny_keccak::{Hasher, Keccak};

/// Keccak-256 over one slice (stack-backed, zero allocation).
pub fn keccak256(data: &[u8]) -> [u8; 32] {
    let mut k = Keccak::v256();
    let mut out = [0u8; 32];
    k.update(data);
    k.finalize(&mut out);
    out
}

/// Keccak-256 over two slices without concatenating (zero allocation).
pub fn keccak256_2(a: &[u8], b: &[u8]) -> [u8; 32] {
    let mut k = Keccak::v256();
    let mut out = [0u8; 32];
    k.update(a);
    k.update(b);
    k.finalize(&mut out);
    out
}

/// Decision kind recorded in a compliance leaf.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum DecisionKind {
    /// Certified accepted action (swap / prime-credit execution).
    Accepted = 1,
    /// Fail-closed refusal with a proof-carrying reason code.
    Refused = 2,
}

impl DecisionKind {
    /// The u64 code used in the leaf's first word.
    pub fn code(self) -> u64 {
        self as u8 as u64
    }
}

/// The compliance leaf of one decision: `keccak256` over 7 fixed words:
/// `w0 = kind ‖ refusalCode`, `w1 = agentId`, `w2 = nonce`,
/// `w3 = slackBps`, `w4 = maxLeverageBps`, `w5 = prevStateHash`,
/// `w6 = nextStateHash`. Pure, allocation-free — this is the function the
/// kernel calls in the hot path.
pub fn compliance_leaf(
    kind: DecisionKind,
    refusal_code: u32,
    agent_id: &[u8; 20],
    nonce: u64,
    slack_bps: i64,
    max_leverage_bps: i64,
    prev_state_hash: &[u8; 32],
    next_state_hash: &[u8; 32],
) -> [u8; 32] {
    let mut buf = [0u8; 224];
    // w0: kind (BE u64) ‖ refusal_code (BE u64) ‖ 16 zero bytes
    buf[0..8].copy_from_slice(&kind.code().to_be_bytes());
    buf[8..16].copy_from_slice(&(refusal_code as u64).to_be_bytes());
    // w1: agentId right-aligned (Solidity address ABI slot)
    buf[32 + 12..64].copy_from_slice(agent_id);
    // w2: nonce (BE u64, right-aligned in its 32-byte ABI slot)
    buf[64 + 24..96].copy_from_slice(&nonce.to_be_bytes());
    // w3: slackBps (two's complement BE i64, right-aligned)
    buf[96 + 24..128].copy_from_slice(&slack_bps.to_be_bytes());
    // w4: maxLeverageBps (right-aligned)
    buf[128 + 24..160].copy_from_slice(&max_leverage_bps.to_be_bytes());
    // w5, w6: state-root chain
    buf[160..192].copy_from_slice(prev_state_hash);
    buf[192..224].copy_from_slice(next_state_hash);
    keccak256(&buf)
}

/// Keccak-pair hash of a Merkle node: `keccak256(left ‖ right)`.
fn pair_hash(a: &[u8; 32], b: &[u8; 32]) -> [u8; 32] {
    keccak256_2(a, b)
}

/// The append-only audit ledger for one epoch. Allocation happens only on
/// `append` (proxy-side); the kernel never touches this structure.
#[derive(Debug, Default, Clone)]
pub struct Ledger {
    leaves: Vec<[u8; 32]>,
}

impl Ledger {
    /// A fresh epoch ledger.
    pub fn new() -> Self {
        Ledger { leaves: Vec::new() }
    }

    /// Append one decision leaf (certificate or refusal) — append-only.
    pub fn append(&mut self, leaf: [u8; 32]) {
        self.leaves.push(leaf);
    }

    /// Number of recorded decisions.
    pub fn len(&self) -> usize {
        self.leaves.len()
    }

    /// True iff no decision has been recorded yet.
    pub fn is_empty(&self) -> bool {
        self.leaves.is_empty()
    }

    /// The current `complianceRoot`: a balanced keccak Merkle root over all
    /// leaves, zero-padded to the next power of two (compatible with
    /// OpenZeppelin `MerkleProof.verify`). The empty ledger's root is the
    /// zero word. (Epochs are small — recomputing is cheap and obviously
    /// correct; the kernel path never calls this.)
    pub fn root(&self) -> [u8; 32] {
        merkle_root(&self.leaves)
    }

    /// Merkle inclusion proof (sibling path) for the leaf at `index`.
    pub fn inclusion_proof(&self, index: usize) -> Option<Vec<[u8; 32]>> {
        if index >= self.leaves.len() {
            return None;
        }
        let mut level: Vec<[u8; 32]> = self.leaves.clone();
        let mut proof = Vec::new();
        let mut idx = index;
        while level.len() > 1 {
            if level.len() % 2 == 1 {
                level.push([0u8; 32]);
            }
            let mut next = Vec::with_capacity(level.len() / 2);
            for i in 0..level.len() / 2 {
                let (l, r) = (level[2 * i], level[2 * i + 1]);
                next.push(pair_hash(&l, &r));
                if idx == 2 * i {
                    proof.push(r);
                } else if idx == 2 * i + 1 {
                    proof.push(l);
                }
            }
            idx /= 2;
            level = next;
        }
        Some(proof)
    }

    /// The recorded leaf at `index`.
    pub fn leaf(&self, index: usize) -> Option<[u8; 32]> {
        self.leaves.get(index).copied()
    }

    /// All leaves of the epoch (used by the epoch-proof export).
    pub fn leaves(&self) -> &[[u8; 32]] {
        &self.leaves
    }
}

/// Balanced Merkle root over `leaves`, zero-padded to a power of two.
pub fn merkle_root(leaves: &[[u8; 32]]) -> [u8; 32] {
    if leaves.is_empty() {
        return [0u8; 32];
    }
    let mut level: Vec<[u8; 32]> = leaves.to_vec();
    while level.len() > 1 {
        if level.len() % 2 == 1 {
            level.push([0u8; 32]);
        }
        let mut next = Vec::with_capacity(level.len() / 2);
        for i in 0..level.len() / 2 {
            next.push(pair_hash(&level[2 * i], &level[2 * i + 1]));
        }
        level = next;
    }
    level[0]
}

/// Verify an inclusion proof the same way `MerkleProof.verify` does
/// on-chain (off-chain mirror, used by the demo and the tests).
pub fn verify_inclusion(
    leaf: &[u8; 32],
    index: usize,
    proof: &[[u8; 32]],
    root: &[u8; 32],
) -> bool {
    let mut h = *leaf;
    let mut idx = index;
    for &p in proof {
        let (l, r) = if idx % 2 == 0 { (h, p) } else { (p, h) };
        h = pair_hash(&l, &r);
        idx /= 2;
    }
    idx == 0 && &h == root
}

#[cfg(test)]
mod tests {
    use super::*;

    fn dummy_leaf(b: u8) -> [u8; 32] {
        let mut l = [0u8; 32];
        l[0] = b;
        l[31] = b;
        l
    }

    #[test]
    fn compliance_leaf_is_deterministic_and_private() {
        let a = compliance_leaf(
            DecisionKind::Accepted,
            0,
            &[0x42; 20],
            7,
            8_125,
            40_500,
            &[1; 32],
            &[2; 32],
        );
        let b = compliance_leaf(
            DecisionKind::Accepted,
            0,
            &[0x42; 20],
            7,
            8_125,
            40_500,
            &[1; 32],
            &[2; 32],
        );
        assert_eq!(a, b);
        // Any field change changes the leaf.
        let c = compliance_leaf(
            DecisionKind::Refused,
            0,
            &[0x42; 20],
            7,
            8_125,
            40_500,
            &[1; 32],
            &[2; 32],
        );
        assert_ne!(a, c);
        let d = compliance_leaf(
            DecisionKind::Accepted,
            0,
            &[0x42; 20],
            8,
            8_125,
            40_500,
            &[1; 32],
            &[2; 32],
        );
        assert_ne!(a, d);
    }

    #[test]
    fn ledger_root_and_proofs() {
        let mut ledger = Ledger::new();
        assert_eq!(ledger.root(), [0u8; 32]);
        let n = 9; // non-power-of-two to exercise zero padding
        let leaves: Vec<[u8; 32]> = (0..n).map(|i| dummy_leaf(i as u8)).collect();
        for l in leaves {
            ledger.append(l);
        }
        let root = ledger.root();
        assert_ne!(root, [0u8; 32]);
        for i in 0..n {
            let proof = ledger.inclusion_proof(i).unwrap();
            assert!(verify_inclusion(&ledger.leaf(i).unwrap(), i, &proof, &root));
        }
        // A wrong leaf must not verify.
        let bad_proof = ledger.inclusion_proof(3).unwrap();
        assert!(!verify_inclusion(&dummy_leaf(200), 3, &bad_proof, &root));
        // Appending changes the root (append-only discipline).
        let before = ledger.root();
        ledger.append(dummy_leaf(99));
        assert_ne!(ledger.root(), before);
    }

    #[test]
    fn single_leaf_root_matches_merkle_root() {
        let mut ledger = Ledger::new();
        let l = dummy_leaf(1);
        ledger.append(l);
        assert_eq!(ledger.root(), l); // single-leaf tree roots at the leaf
        assert_eq!(ledger.root(), merkle_root(&[l]));
    }
}
