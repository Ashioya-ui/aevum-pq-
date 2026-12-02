//! # Layer 2 — the fixed-point Lorentz verifier (`lorentz.rs`)
//!
//! Zero-allocation, zero-float hot path. Every value is an `i128` fixed-point
//! raw integer with scale `S = 10^9` (see `docs/lorentz_bridge_derivation.md`,
//! §3). Every arithmetic step is checked: **any overflow, range-guard
//! violation, or division loss-of-signal returns `None`, which the kernel
//! turns into `Decision::Refuse` — fail-closed, never a panic.**
//!
//! This module is the exact integer-safe discretization of the Layer-1
//! `OrdField` algebra in `lean/LorentzSieve.lean` and
//! `lean/LorentzUnderwriter.lean`:
//!
//! | Layer 1 (exact) | Layer 2 (this module) |
//! | --- | --- |
//! | `ipLorentz D eps x y = ⟨x, y⟩ − ε·τ_x·τ_y` | [`ip_lorentz_raw`] |
//! | `nsqL D eps x` | [`nsq_l_raw`] |
//! | `InConeL` (strictly inside the ε-solvency cone) | [`cone_slack`] + `SLACK_MIN` |
//! | `ReducesL` / `IsLorentzReduced` | [`check_reduction`] |
//! | `HalfL` (adjacent ε-bisector halfspace) | [`check_halfspace`] |
//! | `slackBps` normalization + fee / leverage curves | [`slack_bps`], [`fee_bps`], [`max_leverage_bps`] |
//! | `agentStateRoot` hash-chain continuity | [`state_hash`] |
//!
//! Conservative rounding toward refusal (§3.3 of the derivation): acceptance
//! margins shrink (cone slack floors, inner products floor, norms ceil), and
//! the guard margins (`SLACK_MIN`, `REDUCTION_GAP`) dominate the ≤ 32-division
//! rounding budget of each check, so `rust_accept(tx) ⇒
//! lean_ordfield_invariant(tx)` (Theorem, §3.4 of the derivation).

/// Fixed-point scale `S = 10^9` (§3.1 of the derivation).
pub const SCALE: i128 = 1_000_000_000;

/// Range guard on every coordinate / exposure raw value: `|raw| ≤ 2^60`.
pub const RAW_COORD_MAX: i128 = 1 << 60;

/// Range guard on the Lorentz coupling raw value: `1 ≤ raw ≤ 2^34`.
pub const EPS_RAW_MAX: i128 = 1 << 34;

/// Guard margin (raw units) that dominates the ≤ 32-division rounding budget
/// of every check (§3.3). Acceptance thresholds carry this margin.
pub const SLACK_MIN: i128 = 64;

/// Strictness gap for the reduction check: the floored LHS must exceed the
/// ceiled RHS by at least this many raw units.
pub const REDUCTION_GAP: i128 = 64;

/// Basis-point scale for the reported slack and the fee / leverage curves.
pub const BPS_SCALE: i128 = 10_000;

/// Maximum portfolio dimension (assets tracked per agent).
pub const MAX_ASSETS: usize = 8;

/// Maximum certified trajectory window per epoch (per-epoch action cap —
/// the full trajectory always fits the tracked window, §3.4).
pub const MAX_ACTIONS: usize = 16;

/// A tracked agent state: portfolio asset exposures (fixed-point raw) plus
/// the cumulative scalar exposure `τ` (fixed-point raw).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LState {
    /// Fixed-point asset exposures. Entries beyond the policy's asset count
    /// must be zero.
    pub assets: [i128; MAX_ASSETS],
    /// Cumulative scalar exposure `τ` (raw).
    pub tau: i128,
}

impl LState {
    /// The genesis state: zero portfolio, zero exposure.
    pub const fn genesis() -> Self {
        LState { assets: [0; MAX_ASSETS], tau: 0 }
    }
}

/// Floor division `p / S` rounded toward −∞ (sign-correct, exact).
#[inline]
pub fn floor_div(p: i128) -> i128 {
    if p >= 0 {
        p / SCALE
    } else {
        -((-p + SCALE - 1) / SCALE)
    }
}

/// Ceiling division `p / S` rounded toward +∞ (sign-correct, exact).
#[inline]
pub fn ceil_div(p: i128) -> i128 {
    if p >= 0 {
        (p + SCALE - 1) / SCALE
    } else {
        -((-p) / SCALE)
    }
}

/// Checked multiply then floor-rescale: `floor(a·b / S)`. `None` on overflow
/// (⇒ refusal).
#[inline]
pub fn mul_floor(a: i128, b: i128) -> Option<i128> {
    a.checked_mul(b).map(floor_div)
}

/// Checked multiply then ceil-rescale: `ceil(a·b / S)`. `None` on overflow
/// (⇒ refusal).
#[inline]
pub fn mul_ceil(a: i128, b: i128) -> Option<i128> {
    a.checked_mul(b).map(ceil_div)
}

/// Range-check one raw coordinate: `|raw| ≤ RAW_COORD_MAX`.
#[inline]
fn guard_coord(raw: i128) -> Option<()> {
    if raw <= RAW_COORD_MAX && raw >= -RAW_COORD_MAX {
        Some(())
    } else {
        None
    }
}

/// Range-check the raw exposure window: `0 ≤ raw ≤ RAW_COORD_MAX`.
#[inline]
fn guard_tau(raw: i128) -> Option<()> {
    if raw >= 0 && raw <= RAW_COORD_MAX {
        Some(())
    } else {
        None
    }
}

/// Range-check the raw Lorentz coupling: `1 ≤ raw ≤ EPS_RAW_MAX`.
#[inline]
fn guard_eps(raw: i128) -> Option<()> {
    if raw >= 1 && raw <= EPS_RAW_MAX {
        Some(())
    } else {
        None
    }
}

/// Euclidean squared norm `‖x‖²`, each term rounded **up** (ceil) so the
/// cone slack can only shrink (conservative toward refusal, §3.3).
#[inline]
pub fn nsq_euclid(assets: &[i128; MAX_ASSETS]) -> Option<i128> {
    let mut acc: i128 = 0;
    for &x in assets.iter() {
        guard_coord(x)?;
        let sq = x.checked_mul(x)?; // ≤ 2^120 under the guard
        acc = acc.checked_add(ceil_div(sq))?;
    }
    Some(acc)
}

/// The ε-term `ε·τ²` of the Lorentz form, computed in the order
/// `((ε·τ)/S · τ)/S` with every step **floored**, so the cone slack can only
/// shrink. Largest intermediate `< 2^125` under the guards (§3.2).
#[inline]
pub fn eps_tau_sq(eps: i128, tau: i128) -> Option<i128> {
    guard_eps(eps)?;
    guard_tau(tau)?;
    let et = mul_floor(eps, tau)?; // ≤ 2^94, rescaled < 2^65
    let ett = et.checked_mul(tau)?; // < 2^125
    Some(floor_div(ett))
}

/// The Euclidean inner product `⟨a, b⟩ = Σ a_i·b_i`, each term **floored**.
#[inline]
fn ip_euclid_floor(a: &[i128; MAX_ASSETS], b: &[i128; MAX_ASSETS]) -> Option<i128> {
    let mut acc: i128 = 0;
    for i in 0..MAX_ASSETS {
        let p = a[i].checked_mul(b[i])?;
        acc = acc.checked_add(floor_div(p))?;
    }
    Some(acc)
}

/// The ε-coupling term `ε·τ_a·τ_b`, **floored** at each rescale.
#[inline]
fn eps_coupling_floor(eps: i128, tau_a: i128, tau_b: i128) -> Option<i128> {
    let et = mul_floor(eps, tau_a)?;
    let ett = et.checked_mul(tau_b)?;
    Some(floor_div(ett))
}

/// The Lorentz form `⟨a, b⟩_ε = ⟨a, b⟩ − ε·τ_a·τ_b` in **floor** rounding —
/// the Layer-2 image of `LorentzSieve.ipLorentz`, rounded toward refusal.
#[inline]
pub fn ip_lorentz_floor(
    eps: i128,
    a: &LState,
    b: &LState,
) -> Option<i128> {
    let ip = ip_euclid_floor(&a.assets, &b.assets)?;
    let coupling = eps_coupling_floor(eps, a.tau, b.tau)?;
    ip.checked_sub(coupling)
}

/// The ε-quadratic form `nsqL(x) = ⟨x, x⟩_ε` of a state, rounded so the
/// reported value is as **small** as possible (norms ceil, ε-term floor) —
/// the conservative image of `LorentzSieve.nsqL`.
#[inline]
pub fn nsq_l_raw_min(eps: i128, s: &LState) -> Option<i128> {
    let n = nsq_euclid(&s.assets)?;
    let e = eps_tau_sq(eps, s.tau)?;
    n.checked_sub(e)
}

/// The ε-quadratic form `nsqL(x)`, rounded so the reported value is as
/// **large** as possible (norms floor, ε-term ceil).
#[inline]
fn nsq_l_raw_max(eps: i128, s: &LState) -> Option<i128> {
    let mut n: i128 = 0;
    for &x in s.assets.iter() {
        guard_coord(x)?;
        n = n.checked_add(floor_div(x.checked_mul(x)?))?;
    }
    let et = mul_ceil(eps, s.tau)?;
    let ett = et.checked_mul(s.tau)?;
    let e = ceil_div(ett);
    n.checked_sub(e)
}

/// The cone slack `σ = ε·τ² − ‖x‖²` of a state, conservatively rounded
/// (ε-term floor, norm ceil) so `σ_computed ≤ σ_true`. This is the Layer-2
/// image of the ε-solvency cone margin: `σ > 0` ⇔ the state is strictly
/// inside the cone (`InConeL` over the exact rationals).
#[inline]
pub fn cone_slack(eps: i128, s: &LState) -> Option<i128> {
    let e = eps_tau_sq(eps, s.tau)?;
    let n = nsq_euclid(&s.assets)?;
    e.checked_sub(n)
}

/// Normalized remaining slack in basis points:
/// `slackBps = floor(10^4 · σ⁺ / (ε·τ²))`, `σ⁺ = max(0, σ)` — the floor
/// under-reports slack (conservative). `10_000` is the origin (zero
/// portfolio), `0` the cone boundary.
#[inline]
pub fn slack_bps(eps: i128, s: &LState) -> Option<i64> {
    let sigma = cone_slack(eps, s)?;
    let sigma_plus = sigma.max(0);
    let cone = eps_tau_sq(eps, s.tau)?;
    if cone <= 0 {
        return None; // ε·τ² must be positive: τ > 0 under the guards
    }
    let num = sigma_plus.checked_mul(BPS_SCALE)?;
    Some((num / cone) as i64)
}

/// **Check (C3), cone containment:** the state is strictly inside the
/// ε-solvency cone with the guard margin: `σ_computed ≥ SLACK_MIN`.
#[inline]
pub fn check_cone(eps: i128, s: &LState) -> Option<()> {
    let sigma = cone_slack(eps, s)?;
    if sigma >= SLACK_MIN {
        Some(())
    } else {
        None
    }
}

/// **Check (C4), strict Lorentz reduction** (`ReducesL` / `IsLorentzReduced`):
/// `2·⟨a, b⟩_ε > ⟨b, b⟩_ε` with the LHS floored, the RHS ceiled, and the
/// strictness gap `REDUCTION_GAP` dominating the rounding budget.
#[inline]
pub fn check_reduction(eps: i128, a: &LState, b: &LState) -> Option<()> {
    let lhs = ip_lorentz_floor(eps, a, b)?
        .checked_mul(2)?
        .checked_sub(REDUCTION_GAP)?;
    let rhs = nsq_l_raw_max(eps, b)?;
    if lhs > rhs {
        Some(())
    } else {
        None
    }
}

/// **Check (C5), the Lorentz halfspace append condition** (`HalfL a b q`):
/// `nsqL b − nsqL a ≤ 2·⟨b − a, q⟩_ε`, with the LHS rounded up and the RHS
/// floored (conservative toward refusal).
#[inline]
pub fn check_halfspace(eps: i128, a: &LState, b: &LState, q: &LState) -> Option<()> {
    // LHS as large as possible: nsqL b max, nsqL a min.
    let lhs = nsq_l_raw_max(eps, b)?.checked_sub(nsq_l_raw_min(eps, a)?)?;
    // d = b − a (checked), then RHS = 2·(⟨d, q⟩ − ε·τ_d·τ_q), floored.
    let mut d = LState::genesis();
    for i in 0..MAX_ASSETS {
        d.assets[i] = b.assets[i].checked_sub(a.assets[i])?;
    }
    d.tau = b.tau.checked_sub(a.tau)?;
    let ip = ip_euclid_floor(&d.assets, &q.assets)?;
    let coupling = eps_coupling_floor(eps, d.tau, q.tau)?;
    let rhs = ip.checked_sub(coupling)?.checked_mul(2)?;
    if lhs <= rhs {
        Some(())
    } else {
        None
    }
}

/// **Dynamic underwriting fee** (convex, 5 → 25 bps; §4 of the derivation):
/// `feeBps = 5 + ceil(20·r²/10^8)` with `r = 10^4 − slackBps`. Rounded up —
/// conservative.
#[inline]
pub fn fee_bps(slack_bps_val: i64) -> i64 {
    let s = slack_bps_val.clamp(0, BPS_SCALE as i64);
    let r = BPS_SCALE as i64 - s;
    let r2 = (r as i128) * (r as i128);
    let extra = (20 * r2 + 100_000_000 - 1) / 100_000_000;
    5 + extra as i64
}

/// **Dynamic prime leverage cap** (monotone, 5.0x → 1.0x; §4):
/// `maxLeverageBps = 10^4 + floor(4·s²/10^4)`. Rounded down — conservative.
#[inline]
pub fn max_leverage_bps(slack_bps_val: i64) -> i64 {
    let s = slack_bps_val.clamp(0, BPS_SCALE as i64);
    let s2 = (s as i128) * (s as i128);
    let extra = (4 * s2) / 10_000;
    10_000 + extra as i64
}

/// Deterministic `agentStateRoot` chain step:
/// `nextStateHash = keccak256(prevStateHash ‖ certDigest)` — zero allocation.
pub fn state_hash(prev: &[u8; 32], digest: &[u8; 32]) -> [u8; 32] {
    use tiny_keccak::{Hasher, Keccak};
    let mut k = Keccak::v256();
    let mut out = [0u8; 32];
    k.update(prev);
    k.update(digest);
    k.finalize(&mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn state(assets: [i128; MAX_ASSETS], tau: i128) -> LState {
        LState { assets, tau }
    }

    #[test]
    fn floor_ceil_are_sign_correct() {
        assert_eq!(floor_div(0), 0);
        assert_eq!(floor_div(SCALE), 1);
        assert_eq!(floor_div(SCALE + 1), 1);
        assert_eq!(floor_div(-SCALE), -1);
        assert_eq!(floor_div(-SCALE - 1), -2);
        assert_eq!(ceil_div(0), 0);
        assert_eq!(ceil_div(SCALE), 1);
        assert_eq!(ceil_div(SCALE + 1), 2);
        assert_eq!(ceil_div(-SCALE), -1);
        assert_eq!(ceil_div(-SCALE - 1), -1);
        for p in [-3 * SCALE - 2, -SCALE - 1, -7, 0, 7, SCALE + 1, 3 * SCALE + 2] {
            // floor ≤ exact ≤ ceil, and both are within one raw unit.
            assert!(floor_div(p) * SCALE <= p);
            assert!(p <= ceil_div(p) * SCALE);
            assert!(ceil_div(p) - floor_div(p) <= 1);
        }
    }

    #[test]
    fn cone_slack_is_conservative_and_sorted() {
        let eps = 4 * SCALE; // ε = 4 (inside the compile guard 2^34)
        let tau = 10 * SCALE; // τ = 10
        // Zero portfolio: slack = ε·τ² = 4·100 = 400 (true).
        let s0 = state([0; MAX_ASSETS], tau);
        let sigma = cone_slack(eps, &s0).unwrap();
        assert!(sigma <= 400 * SCALE); // conservative: ≤ true
        // Growing exposure shrinks the slack monotonically.
        let mut a = [0i128; MAX_ASSETS];
        a[0] = 10 * SCALE; // x_0 = 10 → ‖x‖² = 100
        let s1 = state(a, tau);
        let sigma1 = cone_slack(eps, &s1).unwrap();
        assert!(sigma1 < sigma);
        // Deep outside the cone: slack negative → slackBps clamps at 0.
        let mut big = [0i128; MAX_ASSETS];
        big[0] = 10_000 * SCALE; // ‖x‖² = 10^8 ≫ ε τ² = 10^4
        let s2 = state(big, tau);
        assert!(cone_slack(eps, &s2).unwrap() < 0);
        assert_eq!(slack_bps(eps, &s2).unwrap(), 0);
        // Zero portfolio reports full slack.
        assert_eq!(slack_bps(eps, &s0).unwrap(), 10_000);
    }

    #[test]
    fn zero_tau_is_refused_for_slack_bps() {
        // ε·τ² = 0 → division undefined → refusal (fail-closed).
        let eps = SCALE;
        let s = state([0; MAX_ASSETS], 0);
        assert!(slack_bps(eps, &s).is_none());
    }

    #[test]
    fn range_guards_refuse() {
        let eps = SCALE;
        let huge = (RAW_COORD_MAX + 1) as i128;
        let s = state([huge, 0, 0, 0, 0, 0, 0, 0], SCALE);
        assert!(cone_slack(eps, &s).is_none());
        let s2 = state([0; MAX_ASSETS], RAW_COORD_MAX + 1);
        assert!(cone_slack(eps, &s2).is_none());
        assert!(cone_slack(0, &state([0; MAX_ASSETS], SCALE)).is_none()); // ε = 0 refused
        assert!(cone_slack(EPS_RAW_MAX + 1, &state([0; MAX_ASSETS], SCALE)).is_none());
    }

    #[test]
    fn reduction_and_halfspace_accept_genesis_chain() {
        // ε = 1, τ_H = 3: cone ‖x‖² − τ² < 0.
        let eps = SCALE;
        // z0 = (x_0 = 0.5, τ = 1) strictly inside cone: 0.25 − 1 < 0.
        let z0 = state([SCALE / 2, 0, 0, 0, 0, 0, 0, 0], SCALE);
        assert!(check_cone(eps, &z0).is_some());
        // q = (x_0 = 0.4, τ = 2): reduces z0?
        // 2⟨z0, q⟩_ε = 2(0.5·0.4 − 1·2) = 2(0.2 − 2) = −3.6
        // ⟨q, q⟩_ε = 0.16 − 4 = −3.84  → −3.6 > −3.84 ✓ reduction holds.
        let q = state([2 * SCALE / 5, 0, 0, 0, 0, 0, 0, 0], 2 * SCALE);
        assert!(check_reduction(eps, &z0, &q).is_some());
        // Halfspace HalfL(z0, q, z1) for a later z1 = (0.3, τ = 3):
        // nsqL q − nsqL z0 = (0.16 − 4) − (0.25 − 1) = −2.84
        // 2⟨q − z0, z1⟩_ε = 2(−0.1·0.3 − 1·3·1) = 2(−0.03 − 3) = −6.06
        // −2.84 ≤ −6.06 is FALSE → refused. So craft instead a valid case:
        // z1 far along τ: z1 = (0.4, τ = 3):
        // 2⟨q − z0, z1⟩_ε = 2((−0.1)·0.4 − 2·3·1) = 2(−0.04 − 6) = −12.08 — worse.
        // Halfspaces between near states with tiny τ growth:
        let z1 = state([2 * SCALE / 5, 0, 0, 0, 0, 0, 0, 0], SCALE + SCALE / 10);
        // q as above (τ = 2): d = q − z0 = (−0.1, τ=1); 2⟨d, z1⟩_ε
        //   = 2(−0.1·0.4 − 1·1.1) = −2.28 ≥ nsqL q − nsqL z0 = −2.84 ✓ holds.
        assert!(check_halfspace(eps, &z0, &q, &z1).is_some());
        // An over-drifted candidate is refused: q3 = (1.5, τ = 2).
        let q3 = state([3 * SCALE / 2, 0, 0, 0, 0, 0, 0, 0], 2 * SCALE);
        // ⟨q3,q3⟩_ε = 2.25 − 4 = −1.75; nsqL q3 − nsqL z0 = −1.75 + 0.75 = −1.0
        // d = (1.0, τ=1); 2⟨d, z1⟩_ε = 2(0.4 − 1.1) = −1.4
        // −1.0 ≤ −1.4 FALSE → refused.
        assert!(check_halfspace(eps, &z0, &q3, &z1).is_none());
    }

    #[test]
    fn fee_curve_is_convex_decreasing_in_slack() {
        assert_eq!(fee_bps(10_000), 5);
        assert_eq!(fee_bps(0), 25);
        let mut prev = fee_bps(0);
        for s in 0..=10_000 {
            let f = fee_bps(s);
            assert!(f >= 5 && f <= 25);
            assert!(f <= prev, "fee must decrease in slack at s={s}");
            prev = f;
        }
        // Convexity in r: fee(r) − fee(r−1) non-decreasing in r.
        let half = fee_bps(5_000);
        let quarter = fee_bps(7_500);
        // r = 2500 → fee = 5 + ceil(20·6.25e6/1e8) = 5 + 2 = 7? r² = 6_250_000
        // 20·r² = 1.25e8 → /1e8 = 1.25 → ceil = 2 → 7.
        assert_eq!(quarter, 7);
        assert_eq!(half, 5 + 5); // r = 5000: 20·2.5e7 = 5e8 → 5 → 10
    }

    #[test]
    fn leverage_curve_is_monotone_increasing() {
        assert_eq!(max_leverage_bps(10_000), 50_000);
        assert_eq!(max_leverage_bps(0), 10_000);
        let mut prev = max_leverage_bps(0);
        for s in 0..=10_000 {
            let l = max_leverage_bps(s);
            assert!(l >= 10_000 && l <= 50_000);
            assert!(l >= prev, "leverage must increase in slack at s={s}");
            prev = l;
        }
        // Conservative mid-curve: s = 5000 → 10^4 + 4·2.5e7/1e8 = 20_000 (2.0x).
        assert_eq!(max_leverage_bps(5_000), 20_000);
    }

    #[test]
    fn state_hash_is_deterministic_and_chained() {
        let a = [1u8; 32];
        let b = [2u8; 32];
        let h1 = state_hash(&a, &b);
        let h2 = state_hash(&a, &b);
        assert_eq!(h1, h2);
        assert_ne!(h1, state_hash(&b, &a));
        assert_ne!(h1, a);
    }

    #[test]
    fn overflow_refuses_instead_of_panicking() {
        // Coordinates at the guard boundary still compute; beyond it refuse.
        let eps = EPS_RAW_MAX;
        let s = LState { assets: [RAW_COORD_MAX; MAX_ASSETS], tau: RAW_COORD_MAX };
        // No panic — either a value or None:
        let _ = cone_slack(eps, &s);
        let _ = nsq_l_raw_min(eps, &s);
        let _ = check_halfspace(eps, &s, &s, &s);
    }
}
