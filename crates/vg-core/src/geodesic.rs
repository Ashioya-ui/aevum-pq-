//! # Geodesic clearing — `sa_{π/12}` trajectories, drift, collapse failure
//!
//! Exact integer / fixed-point geometry for the agentic `tUSD8` clearing
//! layer (Aevum chain 44005). **Zero floating point** — every consensus
//! value is computed with checked `i128` coordinates and an internal
//! little-endian `u64`-limb big-unsigned type (`U512` products, bit-wise
//! long division, integer Newton `isqrt`), so Rust and any future
//! on-chain mirror agree bit-for-bit.
//!
//! * **`verify_sa_pi_12`** — the self-approaching `sa_{π/12}` step
//!   predicate: consecutive non-zero step vectors `u = z_t − z_{t−1}`,
//!   `v = z_{t+1} − z_t` must turn by at most 75° (`π/12` short of
//!   reversal): `dot(u, v) > 0` and the exact conservative encoding
//!   `dot² · 10¹² ≥ 66_987_298_108 · ‖u‖² · ‖v‖²`
//!   (`cos²(75°) = (2 − √3)/4 = 0.06698729810778…`, ceil'd to
//!   `66_987_298_108` of `10¹²`).
//! * **Drift Liability** — per step `2·sin(ψ)·‖Δz‖` in raw token units:
//!   `L = ⌊√(4·(‖u‖²‖v‖² − dot²) / ‖u‖²)⌋` (exact integers throughout);
//!   cumulative drift above staked collateral is rejected.
//! * **Collapse Failure (Prop. 2.1 anti-downgrade lock)** — a trajectory
//!   whose `sa_{π/12}` validity *depends* on the designated PQ attestor
//!   vertex: the full chain passes, removing the attestor breaks it.
//!   Omitting a required attestor is `DowngradeCollapseViolation`
//!   (slashable); a necessary-and-present attestor is
//!   `topological_royalty_eligible`.
//! * **Cocircular committee bound** — unordered PQ committee size cap
//!   `n_max = ⌊4π/(π − 2φ)⌋` (4 at `φ = 0`, 6 at `φ = 30°`) with a steep
//!   congestion surcharge above `n_max`; ordered sequential pipelines
//!   stay at the flat 12 bps base spread.
//! * **Detour telemetry** — Workspace-Diameter Detour
//!   `Θ(φ) = path_length / workspace_diameter` alongside Endpoint Detour
//!   `Ψ(φ) = path_length / |z_end − z_start|` (key-rotation turbulence).

use crate::lorentz::MAX_ASSETS;
use std::cmp::Ordering;

/// `cos²(75°) · 10¹²`, rounded UP (conservative per the spec): the
/// `sa_{π/12}` acceptance bound.
pub const COS2_PI_12_E12: u64 = 66_987_298_108;
/// Fixed-point scale of the geodesic telemetry (`10⁹`, kernel parity).
pub const GEO_SCALE: u128 = 1_000_000_000;
/// Half-turn in fixed-point degrees (`10⁶` scale) — the exact rational
/// committee-bound form `⌊4π/(π−2φ)⌋ = ⌊720/(180−2φ°)⌋` needs no π.
pub const TURN_180_E6: i128 = 180_000_000;
/// The numerator `4·180°` of the committee bound (fixed-point `10⁶`).
pub const COMMITTEE_NUM_E6: i128 = 720_000_000;
/// Congestion surcharge per committee member above `n_max` (bps).
pub const COMMITTEE_SURCHARGE_BPS: u64 = 100;
/// Congestion surcharge cap (bps).
pub const COMMITTEE_SURCHARGE_CAP_BPS: u64 = 500;

// ----------------------------------------------------------------------
// Minimal exact big-unsigned arithmetic (little-endian u64 limbs).
// Consensus-critical: no floats, no external crates.
// ----------------------------------------------------------------------

fn trim(mut v: Vec<u64>) -> Vec<u64> {
    while v.len() > 1 && *v.last().expect("non-empty") == 0 {
        v.pop();
    }
    v
}

fn from_u128(x: u128) -> Vec<u64> {
    trim(vec![x as u64, (x >> 64) as u64])
}

fn vec_cmp(a: &[u64], b: &[u64]) -> Ordering {
    let (a, b) = (trim_ref(a), trim_ref(b));
    if a.len() != b.len() {
        return a.len().cmp(&b.len());
    }
    for i in (0..a.len()).rev() {
        if a[i] != b[i] {
            return a[i].cmp(&b[i]);
        }
    }
    Ordering::Equal
}

fn trim_ref(v: &[u64]) -> &[u64] {
    let mut n = v.len();
    while n > 1 && v[n - 1] == 0 {
        n -= 1;
    }
    &v[..n]
}

fn vec_mul(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut out = vec![0u64; a.len() + b.len()];
    for (i, &x) in a.iter().enumerate() {
        if x == 0 {
            continue;
        }
        let mut carry: u128 = 0;
        for (j, &y) in b.iter().enumerate() {
            let t = x as u128 * y as u128 + out[i + j] as u128 + carry;
            out[i + j] = t as u64;
            carry = t >> 64;
        }
        let mut k = i + b.len();
        while carry > 0 {
            let t = out[k] as u128 + carry;
            out[k] = t as u64;
            carry = t >> 64;
            k += 1;
        }
    }
    trim(out)
}

fn vec_mul_small(a: &[u64], m: u64) -> Vec<u64> {
    if m == 0 {
        return vec![0];
    }
    let mut out = Vec::with_capacity(a.len() + 1);
    let mut carry: u128 = 0;
    for &x in a {
        let t = x as u128 * m as u128 + carry;
        out.push(t as u64);
        carry = t >> 64;
    }
    while carry > 0 {
        out.push(carry as u64);
        carry >>= 64;
    }
    trim(out)
}

fn vec_sub(a: &[u64], b: &[u64]) -> Vec<u64> {
    debug_assert!(vec_cmp(a, b) != Ordering::Less);
    let mut out = a.to_vec();
    let mut borrow: i128 = 0;
    for i in 0..out.len() {
        let bi = if i < b.len() { b[i] } else { 0 };
        let d = out[i] as i128 - bi as i128 - borrow;
        if d < 0 {
            out[i] = (d + (1i128 << 64)) as u64;
            borrow = 1;
        } else {
            out[i] = d as u64;
            borrow = 0;
        }
    }
    debug_assert_eq!(borrow, 0);
    trim(out)
}

/// Bit-by-bit long division (a ≥ 0, b > 0): exact quotient + remainder.
fn vec_divmod(a: &[u64], b: &[u64]) -> (Vec<u64>, Vec<u64>) {
    debug_assert!(vec_cmp(b, &[0]) != Ordering::Equal, "division by zero");
    if vec_cmp(a, b) == Ordering::Less {
        return (vec![0], a.to_vec());
    }
    let bits = a.len() * 64;
    let mut quotient = vec![0u64; a.len()];
    let mut rem: Vec<u64> = vec![0];
    for bit in (0..bits).rev() {
        // rem <<= 1; rem |= bit(a, bit); if rem >= b { rem -= b; q.set(bit) }
        rem = vec_shl1(&rem);
        let limb = bit / 64;
        let off = bit % 64;
        if (a[limb] >> off) & 1 == 1 {
            rem[0] |= 1;
        }
        if vec_cmp(&rem, b) != Ordering::Less {
            rem = vec_sub(&rem, b);
            quotient[limb] |= 1u64 << off;
        }
    }
    (trim(quotient), trim(rem))
}

fn vec_shl1(a: &[u64]) -> Vec<u64> {
    let mut out = vec![0u64; a.len() + 1];
    let mut carry = 0u64;
    for (i, &x) in a.iter().enumerate() {
        out[i] = (x << 1) | carry;
        carry = x >> 63;
    }
    out[a.len()] = carry;
    trim(out)
}

/// Integer floor square root (Newton, exact for the full u64-limb range).
fn vec_isqrt(n: &[u64]) -> Vec<u64> {
    if vec_cmp(n, &[0]) == Ordering::Equal {
        return vec![0];
    }
    // Initial guess: 2^(floor(bits/2)) ≥ √n.
    let t = trim_ref(n).len() * 64;
    let mut x = {
        let mut v = vec![0u64; (t / 2) / 64 + 1];
        v[(t / 2) / 64] = 1u64 << ((t / 2) % 64);
        trim(v)
    };
    loop {
        let (q, _) = vec_divmod(n, &x);
        // next = (x + n/x) / 2  ==  (x + q) >> 1
        let sum = vec_add(&x, &q);
        let next = vec_shr1(&sum);
        if vec_cmp(&next, &x) != Ordering::Less {
            break x; // converged (next >= x)
        }
        x = next;
    }
}

fn vec_add(a: &[u64], b: &[u64]) -> Vec<u64> {
    let n = a.len().max(b.len());
    let mut out = Vec::with_capacity(n + 1);
    let mut carry: u128 = 0;
    for i in 0..n {
        let x = if i < a.len() { a[i] } else { 0 };
        let y = if i < b.len() { b[i] } else { 0 };
        let t = x as u128 + y as u128 + carry;
        out.push(t as u64);
        carry = t >> 64;
    }
    if carry > 0 {
        out.push(carry as u64);
    }
    trim(out)
}

fn vec_shr1(a: &[u64]) -> Vec<u64> {
    let mut out = vec![0u64; a.len()];
    for i in 0..a.len() {
        out[i] = a[i] >> 1;
        if i + 1 < a.len() {
            out[i] |= a[i + 1] << 63;
        }
    }
    trim(out)
}

/// `u128` floor square root (bit-by-bit — exact).
pub fn isqrt_u128(n: u128) -> u128 {
    if n == 0 {
        return 0;
    }
    let mut rem = n;
    let mut root: u128 = 0;
    let mut bit: u128 = 1u128 << 126;
    while bit > n {
        bit >>= 2;
    }
    while bit != 0 {
        if rem >= root + bit {
            rem -= root + bit;
            root = (root >> 1) + bit;
        } else {
            root >>= 1;
        }
        bit >>= 2;
    }
    root
}

// ----------------------------------------------------------------------
// Vector helpers (i128 coordinates, checked — fail-closed)
// ----------------------------------------------------------------------

/// Checked dot product of two fixed-point vectors (≤ 8 dims).
fn dot(a: &[i128], b: &[i128]) -> Option<i128> {
    let mut acc: i128 = 0;
    for i in 0..a.len().min(b.len()) {
        acc = acc.checked_add(a[i].checked_mul(b[i])?)?;
    }
    Some(acc)
}

/// Checked squared norm.
fn norm_sq(a: &[i128]) -> Option<u128> {
    let d = dot(a, a)?;
    if d < 0 {
        return None;
    }
    Some(d as u128)
}

/// The step vector between two trajectory points (checked).
fn step(z_from: &[i128], z_to: &[i128]) -> Option<Vec<i128>> {
    if z_from.len() != z_to.len() {
        return None;
    }
    let mut u = Vec::with_capacity(z_to.len());
    for i in 0..z_to.len() {
        u.push(z_to[i].checked_sub(z_from[i])?);
    }
    Some(u)
}

fn is_zero(v: &[i128]) -> bool {
    v.iter().all(|&x| x == 0)
}

// ----------------------------------------------------------------------
// sa_{π/12} — the self-approaching step predicate
// ----------------------------------------------------------------------

/// The exact `sa_{π/12}` pair predicate:
/// `dot(u, v) > 0` AND `dot²·10¹² ≥ 66_987_298_108·‖u‖²·‖v‖²`
/// (all products exact in big-unsigned arithmetic). Fail-closed on
/// overflow or zero steps.
pub fn verify_sa_pi_12(u: &[i128], v: &[i128]) -> bool {
    if u.len() != v.len() || u.is_empty() || u.len() > MAX_ASSETS {
        return false;
    }
    if is_zero(u) || is_zero(v) {
        return false;
    }
    let d = match dot(u, v) {
        Some(d) => d,
        None => return false,
    };
    if d <= 0 {
        return false;
    }
    let nu = match norm_sq(u) {
        Some(x) => x,
        None => return false,
    };
    let nv = match norm_sq(v) {
        Some(x) => x,
        None => return false,
    };
    // dot² · 10¹²  ≥  C · nu · nv   (exact big-unsigned comparison)
    let dot_abs = d as u128;
    let dot2 = vec_mul(&from_u128(dot_abs), &from_u128(dot_abs));
    let lhs = vec_mul_small(&dot2, 1_000_000_000_000u64);
    let rhs = vec_mul_small(&vec_mul(&from_u128(nu), &from_u128(nv)), COS2_PI_12_E12);
    vec_cmp(&lhs, &rhs) != Ordering::Less
}

/// Verify a full trajectory: every consecutive non-zero step pair
/// satisfies `sa_{π/12}`. Degenerate zero steps are skipped (a hold is
/// not a turn); malformed/overflowing input fails closed.
pub fn verify_sa_pi_12_trajectory(trajectory: &[Vec<i128>]) -> bool {
    if trajectory.len() < 2 {
        return true; // a single point (or none) has no turns
    }
    let mut steps: Vec<Vec<i128>> = Vec::new();
    for w in trajectory.windows(2) {
        let u = match step(&w[0], &w[1]) {
            Some(s) => s,
            None => return false,
        };
        if !is_zero(&u) {
            steps.push(u);
        }
    }
    for pair in steps.windows(2) {
        if !verify_sa_pi_12(&pair[0], &pair[1]) {
            return false;
        }
    }
    true
}

// ----------------------------------------------------------------------
// Drift Liability
// ----------------------------------------------------------------------

/// Per-step drift telemetry (exact integers; ψ reported as
/// `cos²ψ · 10¹⁸` — the exact angular-deviation witness).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StepDrift {
    /// `cos²ψ · 10¹⁸` between the incoming and outgoing steps.
    pub cos2_e18: u128,
    /// The step's Drift Liability `⌊2·sin(ψ)·‖v‖⌋` in raw token units.
    pub liability_raw: u128,
}

/// Compute the Drift Liability of a trajectory: per step
/// `L = ⌊√(4·(‖u‖²‖v‖² − dot²)/‖u‖²)⌋` (raw units), cumulative sum.
/// Returns `None` on malformed/overflowing input (fail-closed).
pub fn compute_drift_liability(trajectory: &[Vec<i128>]) -> Option<Vec<StepDrift>> {
    if trajectory.len() < 2 {
        return Some(Vec::new());
    }
    let mut steps: Vec<Vec<i128>> = Vec::new();
    for w in trajectory.windows(2) {
        steps.push(step(&w[0], &w[1])?);
    }
    let mut out = Vec::new();
    for pair in steps.windows(2) {
        let (u, v) = (&pair[0], &pair[1]);
        if is_zero(u) || is_zero(v) {
            out.push(StepDrift { cos2_e18: 1_000_000_000_000_000_000, liability_raw: 0 });
            continue;
        }
        let d = dot(u, v)?;
        let nu = norm_sq(u)?;
        let nv = norm_sq(v)?;
        // cos² ψ = d²/(nu·nv) — exact scaled witness.
        let den = vec_mul(&from_u128(nu), &from_u128(nv));
        let cos2_e18 = if d > 0 {
            let num = vec_mul_small(&vec_mul(&from_u128(d as u128), &from_u128(d as u128)), 1_000_000_000_000_000_000u64);
            let (q, _) = vec_divmod(&num, &den);
            limbs_to_u128(&q)
        } else {
            0
        };
        // L² = 4·(nu·nv − d²)/nu  (valid when |cos ψ| ≤ 1 ⇒ nu·nv ≥ d²).
        let diff = {
            let d2 = vec_mul(&from_u128(d.unsigned_abs()), &from_u128(d.unsigned_abs()));
            if vec_cmp(&den, &d2) == Ordering::Less {
                // |cos ψ| > 1 is impossible for real steps; fail closed.
                return None;
            }
            vec_sub(&den, &d2)
        };
        let num = vec_mul_small(&diff, 4);
        let nu_v = from_u128(nu);
        let (q, _) = vec_divmod(&num, &nu_v);
        let l = vec_isqrt(&q);
        out.push(StepDrift { cos2_e18, liability_raw: limbs_to_u128(&l) });
    }
    Some(out)
}

fn limbs_to_u128(v: &[u64]) -> u128 {
    let t = trim_ref(v);
    if t.len() > 2 {
        return u128::MAX; // saturate (telemetry only)
    }
    let lo = t.first().copied().unwrap_or(0) as u128;
    let hi = t.get(1).copied().unwrap_or(0) as u128;
    (hi << 64) | lo
}

/// Cumulative Drift Liability across a trajectory (raw token units).
pub fn cumulative_drift_liability(trajectory: &[Vec<i128>]) -> Option<u128> {
    let per = compute_drift_liability(trajectory)?;
    Some(per.iter().map(|s| s.liability_raw).sum())
}

// ----------------------------------------------------------------------
// Collapse Failure — the PQ attestor necessity (anti-downgrade lock)
// ----------------------------------------------------------------------

/// The outcome of the attestor-necessity check (Proposition 2.1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AttestorReport {
    /// The full trajectory passes `sa_{π/12}`.
    pub full_trajectory_valid: bool,
    /// A designated PQ attestor vertex was provided.
    pub attestor_present: bool,
    /// Removing the attestor breaks the trajectory's validity.
    pub attestor_necessary: bool,
    /// Full && present && necessary — the royalty condition.
    pub topological_royalty_eligible: bool,
    /// The trajectory requires an attestor but none was designated
    /// (a downgrade attempt — slashable).
    pub collapse_failure_violation: bool,
    /// Slashable Drift Liability attached to a violation (raw units).
    pub slashable_liability_raw: u128,
}

/// Verify Proposition 2.1 (Collapse Failure) for a trajectory with a
/// designated PQ attestor vertex at index `attestor` (`None` = omitted):
///
/// * trajectory PASSES with the attestor present, AND
/// * trajectory FAILS with the attestor removed
///   ⇒ `topological_royalty_eligible = true` (the attestor is
///   topologically load-bearing — bypassing it collapses the settlement).
///
/// If some interior vertex is load-bearing but NO attestor was
/// designated, the trajectory is a downgrade attempt:
/// `collapse_failure_violation = true` with the slashable Drift
/// Liability attached.
pub fn verify_pq_attestor_necessity(
    trajectory: &[Vec<i128>],
    attestor: Option<usize>,
) -> AttestorReport {
    let mut report = AttestorReport {
        full_trajectory_valid: verify_sa_pi_12_trajectory(trajectory),
        attestor_present: attestor.is_some(),
        attestor_necessary: false,
        topological_royalty_eligible: false,
        collapse_failure_violation: false,
        slashable_liability_raw: 0,
    };
    if let Some(k) = attestor {
        if k == 0 || k + 1 >= trajectory.len() {
            // Endpoints are never interior vertices — not load-bearing.
            return report;
        }
        let mut without = trajectory.to_vec();
        without.remove(k);
        report.attestor_necessary =
            report.full_trajectory_valid && !verify_sa_pi_12_trajectory(&without);
        report.topological_royalty_eligible =
            report.full_trajectory_valid && report.attestor_necessary;
    } else if trajectory.len() >= 3 {
        // No attestor designated: if ANY interior vertex is load-bearing,
        // omitting it is a downgrade (Collapse Failure).
        for k in 1..trajectory.len() - 1 {
            let mut without = trajectory.to_vec();
            without.remove(k);
            if report.full_trajectory_valid && !verify_sa_pi_12_trajectory(&without) {
                report.collapse_failure_violation = true;
                report.slashable_liability_raw =
                    cumulative_drift_liability(trajectory).unwrap_or(0);
                break;
            }
        }
    }
    report
}

// ----------------------------------------------------------------------
// Cocircular committee congestion
// ----------------------------------------------------------------------

/// The cocircular committee bound `n_max = ⌊4π/(π − 2φ)⌋` at angular
/// slack `φ` (fixed-point `10⁶` DEGREES). `φ = 0` → 4; `φ = 30°`
/// → 6. Returns `None` for `φ ≥ π/2` (degenerate).
pub fn committee_max(phi_deg_e6: i128) -> Option<i128> {
    // 4π/(π−2φ) ≡ 720/(180−2φ°) — evaluated in exact integer degrees
    // (fixed-point 10⁶) so the 30° case lands on exactly 6.
    let den = TURN_180_E6.checked_sub(phi_deg_e6.checked_mul(2)?)?;
    if den <= 0 {
        return None;
    }
    Some(COMMITTEE_NUM_E6 / den)
}

/// The committee congestion surcharge (bps of notional): flat 0 for
/// ordered sequential pipelines (committee size 1) and unordered
/// committees within `n_max`; a steep `100 bps` per member above
/// `n_max`, capped at `500 bps`.
pub fn committee_congestion_tax_bps(committee_size: u64, phi_deg_e6: i128) -> u64 {
    if committee_size <= 1 {
        return 0; // ordered sequential pipeline: flat base spread
    }
    let n_max = match committee_max(phi_deg_e6) {
        Some(m) if m > 0 => m as u64,
        _ => return COMMITTEE_SURCHARGE_CAP_BPS, // degenerate slack: max surcharge
    };
    if committee_size <= n_max {
        return 0;
    }
    let excess = committee_size - n_max;
    (excess * COMMITTEE_SURCHARGE_BPS).min(COMMITTEE_SURCHARGE_CAP_BPS)
}

// ----------------------------------------------------------------------
// Detour telemetry — Workspace-Diameter Θ(φ) and Endpoint Ψ(φ)
// ----------------------------------------------------------------------

/// Path length and workspace diameter of a trajectory (fixed-point
/// `10⁹` scaled: `⌊Σ‖Δz‖⌋`, `⌊max pairwise ‖z_i − z_j‖⌋`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DetourReport {
    /// Total path length (scaled `10⁹`).
    pub path_length_e9: u128,
    /// Workspace diameter — max pairwise distance (scaled `10⁹`).
    pub workspace_diameter_e9: u128,
    /// Endpoint chord `‖z_end − z_start‖` (scaled `10⁹`).
    pub endpoint_chord_e9: u128,
    /// Workspace-Diameter Detour `Θ = path/diameter` (scaled `10⁹`).
    pub theta_detour_e9: u128,
    /// Endpoint Detour `Ψ = path/chord` (scaled `10⁹`).
    pub psi_detour_e9: u128,
}

/// Compute the detour telemetry. A degenerate (single-point or
/// zero-diameter) trajectory reports zero detours.
pub fn workspace_diameter_detour(trajectory: &[Vec<i128>]) -> Option<DetourReport> {
    if trajectory.len() < 2 {
        return Some(DetourReport {
            path_length_e9: 0,
            workspace_diameter_e9: 0,
            endpoint_chord_e9: 0,
            theta_detour_e9: 0,
            psi_detour_e9: 0,
        });
    }
    let mut path: u128 = 0;
    for w in trajectory.windows(2) {
        let u = step(&w[0], &w[1])?;
        path = path.saturating_add(isqrt_u128(norm_sq(&u)?));
    }
    // Brute-force pairwise diameter (trajectories are ≤ 16 points).
    let mut diameter: u128 = 0;
    for i in 0..trajectory.len() {
        for j in (i + 1)..trajectory.len() {
            let u = step(&trajectory[i], &trajectory[j])?;
            diameter = diameter.max(isqrt_u128(norm_sq(&u)?));
        }
    }
    let chord = step(&trajectory[0], &trajectory[trajectory.len() - 1])?;
    let chord = isqrt_u128(norm_sq(&chord)?);
    let theta = if diameter > 0 { path.saturating_mul(GEO_SCALE) / diameter } else { 0 };
    let psi = if chord > 0 { path.saturating_mul(GEO_SCALE) / chord } else { 0 };
    Some(DetourReport {
        path_length_e9: path,
        workspace_diameter_e9: diameter,
        endpoint_chord_e9: chord,
        theta_detour_e9: theta,
        psi_detour_e9: psi,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn v2(x: i128, y: i128) -> Vec<i128> {
        vec![x, y]
    }

    #[test]
    fn big_uint_arithmetic_is_exact() {
        // 2^200 · 2^200 = 2^400 (fits 7 limbs).
        let a = {
            let mut v = vec![0u64; 4];
            v[3] = 1 << (200 - 192);
            v
        };
        let sq = vec_mul(&a, &a);
        assert_eq!(trim_ref(&sq).len(), 7);
        // Division round-trip.
        let (q, r) = vec_divmod(&sq, &a);
        assert_eq!(vec_cmp(&vec_mul(&q, &a)[..], &sq), Ordering::Equal);
        assert_eq!(trim_ref(&r), &[0]);
        // isqrt exactness: isqrt(n²) = n.
        let n = from_u128(123_456_789_012_345_678u128);
        let n2 = vec_mul(&n, &n);
        assert_eq!(vec_cmp(&vec_isqrt(&n2), &n), Ordering::Equal);
        assert_eq!(isqrt_u128(u128::MAX), 18_446_744_073_709_551_615u128); // 2^64 - 1
    }

    #[test]
    fn sa_pi_12_accepts_and_rejects_known_angles() {
        // Same direction (0°): accepts.
        assert!(verify_sa_pi_12(&v2(1_000_000_000, 0), &v2(1_000_000_000, 0)));
        // 90° turn: dot = 0 → rejects.
        assert!(!verify_sa_pi_12(&v2(1_000_000_000, 0), &v2(0, 1_000_000_000)));
        // 60° turn: cos² = 0.25 ≥ 0.0669 → accepts.
        assert!(verify_sa_pi_12(&v2(1_000_000_000, 0), &v2(500_000_000, 866_025_404)));
        // 80° turn: cos² ≈ 0.0302 < 0.0669 → rejects (sa_{π/12} = 75° bound).
        assert!(!verify_sa_pi_12(&v2(1_000_000_000, 0), &v2(173_648_178, 984_807_753)));
        // 74°: cos² ≈ 0.0760 — comfortably inside the 75° bound (the
        // boundary itself is a razor edge at 1e9 coordinate rounding).
        assert!(verify_sa_pi_12(&v2(1_000_000_000, 0), &v2(275_637_356, 961_261_696)));
        // Reversal: rejects.
        assert!(!verify_sa_pi_12(&v2(1_000_000_000, 0), &v2(-1_000_000_000, 0)));
        // Zero step: fail-closed.
        assert!(!verify_sa_pi_12(&v2(0, 0), &v2(1, 1)));
    }

    #[test]
    fn trajectory_and_attestor_necessity() {
        // Steps at +70°, 0°, −70°: consecutive turns are 70° (inside the
        // 75° cone), but the vertex z1 is load-bearing — removing it merges
        // the +70° and 0° steps into one at ~35°, leaving a 105° turn.
        let traj = vec![
            v2(0, 0),
            v2(342_020_143, 939_692_621),
            v2(1_342_020_143, 939_692_621),
            v2(1_684_040_286, 0),
        ];
        // step1 = (1e9, 0); step2 = (9e8, 5e8) (29.05°); step3 = (9e8, −5e8).
        // step2·step3 = 8.1e16 − 2.5e16 = 5.6e16; ‖step2‖² = ‖step3‖² =
        // 1.06e17 → cos² = 3.136e33/1.1236e34 = 0.279 ≥ 0.0669 ✓ full passes.
        assert!(verify_sa_pi_12_trajectory(&traj));
        let mut without = traj.clone();
        without.remove(1);
        assert!(!verify_sa_pi_12_trajectory(&without));

        let with_attestor = verify_pq_attestor_necessity(&traj, Some(1));
        assert!(with_attestor.full_trajectory_valid);
        assert!(with_attestor.attestor_present);
        assert!(with_attestor.attestor_necessary);
        assert!(with_attestor.topological_royalty_eligible);
        assert!(!with_attestor.collapse_failure_violation);

        let omitted = verify_pq_attestor_necessity(&traj, None);
        assert!(omitted.collapse_failure_violation);
        assert!(omitted.slashable_liability_raw > 0);
    }

    #[test]
    fn drift_liability_is_zero_for_straight_lines() {
        let traj = vec![v2(0, 0), v2(1_000_000_000, 0), v2(2_000_000_000, 0)];
        let per = compute_drift_liability(&traj).unwrap();
        assert_eq!(per[0].liability_raw, 0);
        assert_eq!(cumulative_drift_liability(&traj), Some(0));
        // A 60° turn carries positive liability.
        let turn = vec![v2(0, 0), v2(1_000_000_000, 0), v2(1_500_000_000, 866_025_404)];
        let per = compute_drift_liability(&turn).unwrap();
        assert!(per[0].liability_raw > 0);
        // cos²60° ≈ 0.25 (within coordinate rounding at 1e9 scale).
        assert!(per[0].cos2_e18 > 249_000_000_000_000_000 && per[0].cos2_e18 < 251_000_000_000_000_000);
    }

    #[test]
    fn committee_bound_matches_the_closed_form() {
        assert_eq!(committee_max(0), Some(4)); // φ = 0 → 4
        assert_eq!(committee_max(30_000_000), Some(6)); // 30° → exactly 6
        assert_eq!(committee_max(15_000_000), Some(4)); // 15° → 4.8 → 4
        assert_eq!(committee_max(10_000_000), Some(4)); // 10° → 4.235 → 4
        assert_eq!(committee_max(89_000_000), Some(360)); // near-degenerate: 720/2
        // Ordered pipelines are always flat; unordered over-cap is steep.
        assert_eq!(committee_congestion_tax_bps(1, 0), 0);
        assert_eq!(committee_congestion_tax_bps(4, 0), 0);
        assert_eq!(committee_congestion_tax_bps(5, 0), 100);
        assert_eq!(committee_congestion_tax_bps(10, 0), 500); // capped
        assert_eq!(committee_congestion_tax_bps(6, 30_000_000), 0);
        assert_eq!(committee_congestion_tax_bps(7, 30_000_000), 100);
    }

    #[test]
    fn detour_telemetry_geometry() {
        // Straight line: Θ = Ψ = 1 (scaled 10⁹).
        let line = vec![v2(0, 0), v2(1_000_000_000, 0), v2(2_000_000_000, 0)];
        let d = workspace_diameter_detour(&line).unwrap();
        assert_eq!(d.theta_detour_e9, 1_000_000_000);
        assert_eq!(d.psi_detour_e9, 1_000_000_000);
        // An L-shaped path: path = 2e9, diameter = √2·1e9, chord = 1.4e9ish.
        let lshape = vec![v2(0, 0), v2(1_000_000_000, 0), v2(1_000_000_000, 1_000_000_000)];
        let d = workspace_diameter_detour(&lshape).unwrap();
        assert!(d.theta_detour_e9 > 1_400_000_000 && d.theta_detour_e9 < 1_415_000_000);
        assert!(d.psi_detour_e9 > 1_400_000_000 && d.psi_detour_e9 < 1_415_000_000);
    }
}
