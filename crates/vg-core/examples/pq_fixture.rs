//! Prints the cross-language WOTS+ fixture so BOTH test suites assert the
//! same bytes (run: `cargo run -p vg-core --example pq_fixture`).
//!
//! Fixture: fixed master seed, fixed message, leaf 0 — outputs the PQ
//! root, root seed, leaf hash, signature, Merkle proof, the ABI-encoded
//! proof hex, and the canonical batch/seal message digests for the
//! Aevum chain (44005).
use vg_core::keccak256;
use vg_core::pq_wots::{batch_pq_message, encode_proof_abi, seal_pq_message, WotsKeystore};

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn main() {
    let master = keccak256(b"VERIGROUND-PQ-FIXTURE-MASTER");
    let message = keccak256(b"VERIGROUND-PQ-FIXTURE-MESSAGE");
    let ks = WotsKeystore::new(master);
    let proof = ks.sign_at(0, &message);

    // Canonical Aevum messages (parity targets for the Solidity tests).
    let guard = [0x11u8; 20];
    let attestor = [0x22u8; 20];
    let batch_id = [0x33u8; 32];
    let batch_msg = batch_pq_message(44005, &guard, &batch_id, &attestor, 1);
    let batch_proof = ks.sign_at(1, &batch_msg);
    let seal_msg = seal_pq_message(44005, &guard, &batch_id);
    let seal_proof = ks.sign_at(2, &seal_msg);

    println!("== PQ WOTS+ fixture (w=16, L=67, h=10) ==");
    println!("masterSeed: 0x{}", hex(&master));
    println!("rootSeed:  0x{}", hex(&proof.root_seed));
    println!("pqRoot:    0x{}", hex(&ks.root));
    println!("message:   0x{}", hex(&message));
    println!("leafIndex: {}", proof.leaf_index);
    println!("leafHash:  (on-chain recomputed)");
    println!("sig:");
    for s in &proof.sig {
        println!("  0x{}", hex(s));
    }
    println!("merkleProof:");
    for p in &proof.merkle_proof {
        println!("  0x{}", hex(p));
    }
    println!("proofAbi:  0x{}", hex(&encode_proof_abi(&proof)));
    println!();
    println!("== Aevum canonical messages ==");
    println!("batchMessage(44005, 0x{}…, epoch 1): 0x{}", hex(&guard[..4]), hex(&batch_msg));
    println!("batchProofAbi: 0x{}", hex(&encode_proof_abi(&batch_proof)));
    println!("sealMessage(44005, seal 0x{}…): 0x{}", hex(&batch_id[..4]), hex(&seal_msg));
    println!("sealProofAbi:  0x{}", hex(&encode_proof_abi(&seal_proof)));
    println!("leavesRemaining: {}", ks.leaves_remaining());
}
