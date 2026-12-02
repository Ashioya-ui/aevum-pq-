//! Prints Geometric Seal fixtures over fixed digests so the Solidity
//! test suite can lock the cross-layer bit contract (run:
//! `cargo run -p vg-core --example seal_fixture`).
//!
//! v0.2 audit fixtures:
//!  * the original 6-leaf seal (regression lock);
//!  * a 64-leaf seal at the `CAP_MAX` bound (worst-case gas fixture);
//!  * a 1-leaf seal (minimum history);
//!  * a 3-leaf seal (odd count → negative centroid truncation edge).
use vg_core::seal::{seal_digest, seal_epoch, CAP_MAX};

fn fake_digest(seed: u64) -> [u8; 32] {
    let mut d = [0u8; 32];
    d[..8].copy_from_slice(&seed.to_be_bytes());
    vg_core::keccak256(&d)
}

fn print_fixture(tag: &str, digests: &[[u8; 32]], epoch: u64, agent: [u8; 20]) {
    let seal = seal_epoch(digests, epoch, agent, 0)
        .unwrap_or_else(|| panic!("{tag} fixture seals"));
    let digest = seal_digest(&seal);
    println!("== {tag} ==");
    println!("digests:");
    for d in digests {
        println!("  0x{}", vg_core::seal::hex32(d));
    }
    println!("epoch: {}", seal.epoch);
    println!("salts: [{}]", seal.salts.iter().map(|s| s.to_string()).collect::<Vec<_>>().join(","));
    println!("centroid: [{}]", seal.centroid.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","));
    println!("sealDigest: 0x{}", vg_core::seal::hex32(&digest));
}

fn main() {
    let agent: [u8; 20] = {
        let mut a = [0u8; 20];
        a.copy_from_slice(&vg_core::keccak256(b"fixture-agent")[..20]);
        a
    };

    print_fixture("six-leaf", &(1..=6u64).map(fake_digest).collect::<Vec<_>>(), 12, agent);
    print_fixture(
        "cap-bound-64",
        &(100..(100 + CAP_MAX as u64)).map(fake_digest).collect::<Vec<_>>(),
        64,
        agent,
    );
    print_fixture("single-leaf", &vec![fake_digest(777)], 1, agent);
    print_fixture("odd-three", &(200..=202u64).map(fake_digest).collect::<Vec<_>>(), 3, agent);

    // The 64-leaf embedding is genuinely separated (the greedy sealer
    // placed every direction).
    let digests: Vec<[u8; 32]> = (100..(100 + CAP_MAX as u64)).map(fake_digest).collect();
    let seal = seal_epoch(&digests, 64, agent, 0).expect("cap-bound seal");
    assert!(vg_core::seal::separated(&seal.vectors));
    assert!(vg_core::seal::verify_seal(&seal, &digests));
}

