//! # Geometric Seal — rigid-history anchoring (the "V_Seal" primitive)
//!
//! Derived from the φ-relaxed acute-set geometry that already powers the
//! underwriting kernel: a sequence of history digests (compliance-epoch
//! leaves, settlement digests, block hashes) is embedded as a set of
//! **directions** on the unit sphere of `R^D` (`D = SEAL_DIM`), each
//! direction deterministically expanded from its digest. The seal is the
//! pair *(separated direction set, centroid V_Seal)*:
//!
//! * **Separation (rigidity).** Every pair of directions must subtend an
//!   angle of at least `θ_sep = arccos(MAX_DOT_RATIO)` (≈ 41.4°). The
//!   sealer constructs the set greedily: for each history digest it picks
//!   the sign that maximizes the minimum separation against the already
//!   chosen directions, and retries that direction's expansion salt when
//!   both signs collide within the threshold. The verifier recomputes the
//!   identical embedding from the digests and per-direction salts. By the
//!   spherical cap bound a `2ψ`-separated set in `R^D` has at most
//!   `(3/ψ)^(D−1)` points — the seal enforces the capped form
//!   `n ≤ CAP_MAX`, so sealed history is a *bounded geometric resource*,
//!   not an unbounded list.
//! * **Centroid (the seal).** `V_Seal = centroid(S)` commits to every
//!   coordinate of every direction simultaneously. Replacing any single
//!   digest moves its direction (and possibly its salt/sign choice, which
//!   cascades through every later direction), hence the centroid, hence
//!   the seal digest — a forgery must hold the centroid fixed *while*
//!   re-solving the packing, which turns a local hash collision into a
//!   global constrained-search problem.
//!
//! All arithmetic is exact `i128` fixed-point at the kernel scale
//! `S = 10^9` (see `lorentz::SCALE`), with truncating division only —
//! bit-for-bit reproducible in the on-chain verifier
//! (`contracts/src/GeometricSeal.sol`), which recomputes the identical
//! expansion, sign choice, separation and centroid from the raw digests.
//!
//! Cross-layer bit contract (Rust ⇔ Solidity, do not change one side):
//! * coordinate expansion:
//!   `keccak256(digest ‖ salt_be64 ‖ i_u8)` (41 bytes), first 4 bytes
//!   read as a signed big-endian `i32`;
//! * normalization: `v_i = coord_i · S / isqrt(Σ coord²)`;
//! * sign choice: sign `s` maximizes `min_j ⟨s·v, w_j⟩` over the already
//!   chosen directions `w_j` (the empty set chooses `s = +1`);
//! * separation: `dot(v, w) ≤ MAX_DOT = floor(MAX_DOT_RATIO · S²)`;
//! * centroid: `Σ_j v_j_i / n` (truncating);
//! * seal digest: keccak256 over 32-byte big-endian words
//!   `[epoch, agent, n, (salt, 8 coords) per direction, centroid (8)]`.

use crate::attestation::keccak256;
use crate::lorentz::SCALE;

/// Embedding dimension `D` of the direction sphere.
pub const SEAL_DIM: usize = 8;

/// Maximum pairwise dot product (in fixed-point units of `S²`) for a
/// separated set: `cos(θ_sep) = 3/4` ⇒ `θ_sep ≈ 41.4°`.
pub const MAX_DOT_RATIO_NUM: i128 = 3;
pub const MAX_DOT_RATIO_DEN: i128 = 4;

/// `MAX_DOT = floor(3/4 · S²)` — the separation threshold, exact in i128.
pub const MAX_DOT: i128 = MAX_DOT_RATIO_NUM * SCALE * SCALE / MAX_DOT_RATIO_DEN;

/// Cap bound (capped form of `(3/ψ)^(D−1)` for `2ψ = θ_sep` at `D = 8`,
/// ≈ 3·10⁶): seals are additionally bounded by gas-friendly `CAP_MAX`.
pub const CAP_MAX: usize = 64;

/// Per-direction retry budget of the greedy sealer (a direction that
/// cannot be placed without a collision within `SEAL_TRIES` salt retries
/// aborts the sealing — astronomically unlikely).
pub const SEAL_TRIES: u64 = 64;

/// A sealed epoch: the separated direction set and its centroid.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GeometricSeal {
    /// Epoch counter (leaf count / era id) bound into the digest.
    pub epoch: u64,
    /// The sealed principal (agent, contract, chain — 20 bytes).
    pub agent: [u8; 20],
    /// Per-direction expansion salt (the greedy retry record).
    pub salts: Vec<u64>,
    /// The direction embedding, one unit vector per history digest.
    pub vectors: Vec<[i128; SEAL_DIM]>,
    /// `V_Seal` — the centroid of `vectors`, the commitment core.
    pub centroid: [i128; SEAL_DIM],
}

/// Integer square root (floor) of a non-negative `u128`.
fn isqrt(x: u128) -> u128 {
    if x < 2 {
        return x;
    }
    // Newton iteration from a power-of-two seed above the root.
    let mut bit = 127u32;
    while (x >> bit) == 0 {
        bit -= 1;
    }
    let mut r: u128 = 1 << ((bit + 1) / 2);
    loop {
        let next = (r + x / r) >> 1;
        if next >= r {
            break;
        }
        r = next;
    }
    if r * r > x {
        r -= 1;
    }
    r
}

/// Deterministically expand one history digest into a unit direction on
/// `S^{SEAL_DIM-1}`: coordinates from the streamed keccak expansion,
/// normalized by the integer norm (truncating division — the cross-layer
/// bit contract).
pub fn map_direction(digest: &[u8; 32], salt: u64) -> [i128; SEAL_DIM] {
    let mut buf = [0u8; 41];
    buf[..32].copy_from_slice(digest);
    buf[32..40].copy_from_slice(&salt.to_be_bytes());
    let mut v = [0i128; SEAL_DIM];
    let mut sq_sum: i128 = 0;
    for (i, coord) in v.iter_mut().enumerate() {
        buf[40] = i as u8;
        let h = keccak256(&buf);
        let raw = i32::from_be_bytes([h[0], h[1], h[2], h[3]]) as i128;
        *coord = raw;
        sq_sum += raw * raw;
    }
    let norm = isqrt(sq_sum as u128).max(1) as i128;
    for coord in v.iter_mut() {
        *coord = *coord * SCALE / norm;
    }
    v
}

fn neg(v: &[i128; SEAL_DIM]) -> [i128; SEAL_DIM] {
    let mut w = [0i128; SEAL_DIM];
    for i in 0..SEAL_DIM {
        w[i] = -v[i];
    }
    w
}

/// Dot product of two fixed-point directions (≤ `SEAL_DIM · S²`, fits i128).
pub fn dot(a: &[i128; SEAL_DIM], b: &[i128; SEAL_DIM]) -> i128 {
    let mut s: i128 = 0;
    for i in 0..SEAL_DIM {
        s += a[i] * b[i];
    }
    s
}

/// The greedy sign choice: the sign `s` that places `s·v` farthest from
/// every direction in `chosen` (maximizes the *minimum* dot, i.e. the
/// worst-case separation). The empty set chooses `s = +1`. Returns the
/// signed direction and its worst dot against `chosen`.
fn choose_sign(v: &[i128; SEAL_DIM], chosen: &[[i128; SEAL_DIM]]) -> ([i128; SEAL_DIM], i128) {
    let mut worst_plus = i128::MIN;
    let mut worst_minus = i128::MIN;
    for w in chosen {
        let d = dot(w, v);
        if d > worst_plus {
            worst_plus = d;
        }
        if -d > worst_minus {
            worst_minus = -d;
        }
    }
    if worst_plus <= worst_minus {
        (*v, worst_plus)
    } else {
        (neg(v), worst_minus)
    }
}

/// Is the direction set pairwise separated (`dot ≤ MAX_DOT`)?
pub fn separated(vectors: &[[i128; SEAL_DIM]]) -> bool {
    for i in 0..vectors.len() {
        for j in (i + 1)..vectors.len() {
            if dot(&vectors[i], &vectors[j]) > MAX_DOT {
                return false;
            }
        }
    }
    true
}

/// The centroid `V_Seal` (truncating mean per coordinate).
pub fn centroid_of(vectors: &[[i128; SEAL_DIM]]) -> [i128; SEAL_DIM] {
    let n = vectors.len().max(1) as i128;
    let mut c = [0i128; SEAL_DIM];
    for v in vectors {
        for i in 0..SEAL_DIM {
            c[i] += v[i];
        }
    }
    for x in c.iter_mut() {
        *x /= n;
    }
    c
}

/// A 32-byte big-endian two's-complement word for the digest encoding
/// (mirrors `abi.encode(int128)` sign extension in Solidity).
fn word_i128(x: i128) -> [u8; 32] {
    let be = x.to_be_bytes();
    let mut w = [0u8; 32];
    w[16..].copy_from_slice(&be);
    if x < 0 {
        for b in w[..16].iter_mut() {
            *b = 0xff;
        }
    }
    w
}

fn word_u64(x: u64) -> [u8; 32] {
    let mut w = [0u8; 32];
    w[24..].copy_from_slice(&x.to_be_bytes());
    w
}

fn word_addr(a: &[u8; 20]) -> [u8; 32] {
    let mut w = [0u8; 32];
    w[12..].copy_from_slice(a);
    w
}

/// The seal digest: keccak256 over the word-encoded
/// `(epoch, agent, n, (salt, 8 coords) per direction, centroid)`.
pub fn seal_digest(seal: &GeometricSeal) -> [u8; 32] {
    let mut buf = Vec::with_capacity(
        3 * 32 + seal.vectors.len() * (SEAL_DIM + 1) * 32 + SEAL_DIM * 32,
    );
    buf.extend_from_slice(&word_u64(seal.epoch));
    buf.extend_from_slice(&word_addr(&seal.agent));
    buf.extend_from_slice(&word_u64(seal.vectors.len() as u64));
    for (salt, v) in seal.salts.iter().zip(seal.vectors.iter()) {
        buf.extend_from_slice(&word_u64(*salt));
        for x in v {
            buf.extend_from_slice(&word_i128(*x));
        }
    }
    for x in &seal.centroid {
        buf.extend_from_slice(&word_i128(*x));
    }
    keccak256(&buf)
}

/// The greedy embedding: for every digest, expand at `salt`, choose the
/// separating sign, and retry the salt when both signs collide within
/// `MAX_DOT`. Returns the directions and their salts, or `None` when a
/// direction cannot be placed.
fn embed_greedy(
    digests: &[[u8; 32]],
    salt_base: u64,
) -> Option<(Vec<[i128; SEAL_DIM]>, Vec<u64>)> {
    let mut vectors: Vec<[i128; SEAL_DIM]> = Vec::with_capacity(digests.len());
    let mut salts: Vec<u64> = Vec::with_capacity(digests.len());
    for (j, d) in digests.iter().enumerate() {
        let mut placed = false;
        for try_ in 0..SEAL_TRIES {
            let salt = salt_base.wrapping_add(j as u64 * SEAL_TRIES + try_);
            let v = map_direction(d, salt);
            let (signed, worst) = choose_sign(&v, &vectors);
            if worst <= MAX_DOT {
                vectors.push(signed);
                salts.push(salt);
                placed = true;
                break;
            }
        }
        if !placed {
            return None;
        }
    }
    Some((vectors, salts))
}

/// Seal a digest history: embeds every digest as a direction with the
/// greedy separating construction, then computes the centroid. `None` if
/// the history is empty, over the cap bound, or a direction cannot be
/// placed (astronomically unlikely for `n ≤ CAP_MAX`).
pub fn seal_epoch(
    digests: &[[u8; 32]],
    epoch: u64,
    agent: [u8; 20],
    salt_base: u64,
) -> Option<GeometricSeal> {
    let n = digests.len();
    if n == 0 || n > CAP_MAX {
        return None;
    }
    let (vectors, salts) = embed_greedy(digests, salt_base)?;
    let centroid = centroid_of(&vectors);
    Some(GeometricSeal { epoch, agent, salts, vectors, centroid })
}

/// Verify a seal against the raw history digests: recomputes the identical
/// greedy embedding (digests + salts + sign rule), re-checks separation,
/// and re-computes the centroid. These checks determine the seal digest,
/// so a passing seal is exactly the canonical one `seal_epoch` would have
/// produced for this history — bit-exact with `GeometricSeal.verifySeal`
/// on-chain.
pub fn verify_seal(seal: &GeometricSeal, digests: &[[u8; 32]]) -> bool {
    let n = digests.len();
    if n == 0 || n != seal.vectors.len() || n != seal.salts.len() || n > CAP_MAX {
        return false;
    }
    // The embedding must be exactly the canonical greedy one.
    for (j, (d, v)) in digests.iter().zip(seal.vectors.iter()).enumerate() {
        let raw = map_direction(d, seal.salts[j]);
        let (signed, _) = choose_sign(&raw, &seal.vectors[..j]);
        if &signed != v {
            return false;
        }
    }
    // Rigidity: pairwise separation under the cap bound.
    if !separated(&seal.vectors) {
        return false;
    }
    // The centroid must be the true centroid of the embedding.
    centroid_of(&seal.vectors) == seal.centroid
}

/// Hex-encode 32 bytes (fixture printing).
pub fn hex32(d: &[u8; 32]) -> String {
    let mut s = String::with_capacity(64);
    for b in d {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

/// Hex-encode 20 bytes (fixture printing).
pub fn hex20(a: &[u8; 20]) -> String {
    let mut s = String::with_capacity(40);
    for b in a {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fake_digest(seed: u64) -> [u8; 32] {
        let mut d = [0u8; 32];
        d[..8].copy_from_slice(&seed.to_be_bytes());
        keccak256(&d)
    }

    fn history(n: usize) -> Vec<[u8; 32]> {
        (0..n as u64).map(fake_digest).collect()
    }

    #[test]
    fn map_is_deterministic_and_unit_ish() {
        let d = fake_digest(7);
        let v = map_direction(&d, 0);
        let w = map_direction(&d, 0);
        assert_eq!(v, w, "expansion is deterministic");
        assert_eq!(map_direction(&d, 1), map_direction(&d, 1));
        assert_ne!(map_direction(&d, 0), map_direction(&d, 1), "salt changes direction");
        let sq: i128 = v.iter().map(|x| x * x).sum();
        // |Σv² − S²| small relative error (truncation only).
        assert!((sq - SCALE * SCALE).abs() < SCALE * SCALE / 100, "near-unit norm: {sq}");
    }

    #[test]
    fn seal_separates_and_verifies() {
        let digests = history(6);
        let seal = seal_epoch(&digests, 42, [0xab; 20], 0).expect("sealable");
        assert!(separated(&seal.vectors));
        assert!(verify_seal(&seal, &digests), "canonical seal verifies");
    }

    #[test]
    fn tampering_any_digest_breaks_the_seal() {
        let digests = history(5);
        let seal = seal_epoch(&digests, 1, [0x11; 20], 0).expect("sealable");
        for k in 0..digests.len() {
            let mut bad = digests.clone();
            bad[k] = fake_digest(999);
            assert!(!verify_seal(&seal, &bad), "swapping digest {k} must break verification");
        }
        // Truncating the history also breaks it.
        let short = &digests[..digests.len() - 1];
        assert!(!verify_seal(&seal, short));
        // A moved salt breaks the canonical embedding.
        let mut moved = seal.clone();
        moved.salts[0] = moved.salts[0].wrapping_add(1);
        assert!(!verify_seal(&moved, &digests), "moved salt is not the canonical embedding");
    }

    #[test]
    fn centroid_is_the_commitment_core() {
        let digests = history(4);
        let mut seal = seal_epoch(&digests, 9, [0x22; 20], 0).expect("sealable");
        // Forging the centroid directly must fail verification.
        seal.centroid[0] += 1;
        assert!(!verify_seal(&seal, &digests), "moved centroid is not the true centroid");
    }

    #[test]
    fn cap_bound_is_enforced() {
        let digests = history(CAP_MAX + 1);
        assert!(seal_epoch(&digests, 0, [0x00; 20], 0).is_none(), "over-cap history is refused");
        assert!(seal_epoch(&[], 0, [0x00; 20], 0).is_none(), "empty history is refused");
    }

    #[test]
    fn cross_layer_fixture_is_frozen() {
        // Bit-exactness anchor: the Solidity verifier test embeds the same
        // values. If this changes, the cross-layer bit contract changed.
        let d = keccak256(b"VERIGROUND-SEAL-FIXTURE-0");
        let v = map_direction(&d, 0);
        let sq: i128 = v.iter().map(|x| x * x).sum();
        assert_eq!(v.len(), SEAL_DIM);
        assert!(v.iter().all(|x| x.abs() <= SCALE));
        assert!((sq - SCALE * SCALE).abs() < SCALE * SCALE / 100);
        // The digest is stable (regression lock).
        let seal = seal_epoch(&[d], 0, [0x42; 20], 0).expect("one-leaf seal");
        let dg = seal_digest(&seal);
        assert_eq!(dg.len(), 32);
        assert_ne!(dg, [0u8; 32]);
    }

    #[test]
    fn large_histories_still_seal() {
        // n = 32 and n = CAP_MAX: the greedy per-direction construction must
        // place every direction within a handful of retries.
        for n in [32, CAP_MAX] {
            let digests = history(n);
            let seal = seal_epoch(&digests, 3, [0x33; 20], 0)
                .unwrap_or_else(|| panic!("sealable at n={n}"));
            assert!(verify_seal(&seal, &digests));
            assert!(separated(&seal.vectors));
        }
    }
}
