# The Lorentz Bridge: from `QL_Qsl` to the `i128` check in `lorentz.rs`

**VERIGROUND DeFi v0.1 — Machine Clearinghouse Edition.**
This document is the complete Layer 1 → Layer 2 bridge: it starts from the
ε-bridge identity `QL_Qsl` and the soundness bounds `lorentz_soundness` and
`lorentz_future_monotone` in `LorentzSieve.lean` (with the new trajectory
theorems in `LorentzUnderwriter.lean`), derives the multi-step solvency cone
over `N` certified actions as a function of `ε`, `τ_H` and the per-step
Lorentz slack `δ_k`, then derives the exact integer-safe fixed-point
discretization (checked `i128`, explicit scale `S`, overflow bounds,
conservative rounding toward refusal) that powers `vg-core::lorentz`, and
proves `rust_accept(tx) ⇒ lean_ordfield_invariant(tx)`. It closes with the
two monotone mappings from `slackBps` — the dynamic underwriting fee and the
dynamic prime leverage cap.

**Field instantiation.** Layer 1 is stated over `OrdField` (an ordered field
with a total square root, so Euclidean norms exist). The canonical such field
containing the exact rationals denoted by the `i128` fixed-point values is
the field ℝ_alg of real algebraic numbers. Every lemma cited in this bridge
(`QL_Qsl`, `QL_nonneg`, `Qsl_eq_nsq`, `lorentz_append_rule`,
`lorentz_underwriter_invariant`, `lorentz_underwriter_run`, `drift_step_sq`,
`QL_Qsl_sq`, `bridgeDrift_telescope`, `bridgeDrift_budget`,
`bridgeDrift_tight`, `halfL_adj_QL`, `underwriter_risk_bound`,
`lorentz_soundness`, `lorentz_future_monotone`) is a pure ordered-field
statement — it never mentions `sqr` — so each holds in *every* ordered field,
in particular for the rationals inside ℝ_alg. All Layer-2 `i128` values below
denote exact rationals (`raw / S`), and every "exact" inequality is an
inequality between those rationals.

---

## 1. Layer 1 starting points (verbatim from the Lean files)

**Data model.** An agent state is a lifted point: coordinates `0..D-1` are
portfolio asset exposures, coordinate `D` is the cumulative scalar exposure
`τ` (time budget). The ε-indefinite form on lifted points is

```
⟨(τ, x), (σ, y)⟩_ε = ⟨x, y⟩ − ε·τ·σ                (LorentzSieve.ipLorentz)
```

For a trajectory `Z = [z_0, …, z_{k-1}]`, witness `x`, and pair `(i, j)`:

```
Qsl D Z x i j  (Euclidean halfspace drop)  = ‖z_i − x‖² − ‖z_j − x‖²
                                            (SelfApproaching.Qsl, via Qsl_eq_nsq)
QL  D eps Z x i j (Lorentz slack)
   = 2·⟨z_j − z_i, x⟩_ε − (nsqL z_j − nsqL z_i)
```

**(P1) ε-bridge identity — `QL_Qsl` (LorentzSieve.lean):**

```
Qsl(i, j) = QL(i, j) + ε·(τ_j − τ_i)·(2τ_x − τ_i − τ_j)
```

where `τ_p` is the time coordinate (index `D`) of `z_p` and `τ_x` that of `x`.

**(P2) Adjacent telescoping — `QL_split` / `QL_nonneg` (LorentzSieve.lean):**

```
QL(i, j) = QL(i, m) + QL(m, j)                 (QL_split)
0 ≤ QL(k, k+1) for all k < N  ⇒  0 ≤ QL(i, j) for all i ≤ j < N   (QL_nonneg)
```

**(P3) Soundness bounds (LorentzSieve.lean).** If `0 ≤ τ_0 ≤ … ≤ τ_{N-1} ≤ τ_H`,
`0 ≤ τ_x ≤ τ_H`, `0 ≤ ε`, and all adjacent Lorentz slacks are nonnegative:

```
lorentz_soundness:      ‖z_j − x‖² ≤ ‖z_i − x‖² + ε·τ_H·(2τ_H)      (general budget 2ετ_H²)
lorentz_future_monotone: if additionally τ_H ≤ τ_x, then
                        ‖z_j − x‖² ≤ ‖z_i − x‖²                     (zero regression)
```

**(P4) New in `LorentzUnderwriter.lean` (all `lake build`-checked, zero
`sorry`, zero custom axioms):**

```
drift_step_sq:        (b − a)·(2c − a − b) = (c − a)² − (c − b)²
QL_Qsl_sq:            Qsl(i, j) = QL(i, j) + ε·((τ_x − τ_i)² − (τ_x − τ_j)²)
lorentz_underwriter_invariant:  Underwritten L → StepCertified L q
                                 → Underwritten (L ++ [q])
lorentz_underwriter_run:        CertifiedRun L acts → Underwritten L
                                 → Underwritten (L ++ acts)
bridgeDrift_telescope: Σ_{k=0}^{N-1} ε·(τ_{k+1} − τ_k)(2τ_x − τ_k − τ_{k+1})
                        = ε·((τ_x − τ_0)² − (τ_x − τ_N)²)
bridgeDrift_budget:    the sum is ≤ ε·τ_H·τ_H  for any τ_x ∈ [0, τ_H]
bridgeDrift_tight:     the constant 1 in ε·τ_H·τ_H is attained
                       (single step from τ = 0 to τ = τ_H)
underwriter_risk_bound: ‖z_j − x‖² ≤ ‖z_i − x‖² + ε·τ_H·τ_H
halfL_adj_QL:          HalfL(z_i, z_{i+1}, x) ↔ 0 ≤ QL(i, i+1)
```

The online step certification `StepCertified L q` (the runtime content of
the underwriter) has five components:

```
(C1) 0 ≤ τ_q ≤ τ_H                                    exposure window
(C2) τ_i ≤ τ_q for every prior site i                 cumulative exposure monotone
(C3) HalfL(z_i, z_{i+1}, q) for every adjacent pair of the prefix
                                                      Lorentz halfspace append condition
(C4) L = [] ∧ InConeL q        (genesis: ‖q‖² − ετ_q² < 0, strictly inside the
     or, for L ≠ [], ReducesL(z_last, q)               ε-solvency cone)
     where ReducesL(a, b) ⇔ 2⟨a, b⟩_ε > ⟨b, b⟩_ε      strict Lorentz reduction
```

and `Underwritten Z` additionally keeps `SAvL Z`, exposure monotonicity, the
reduction chain, and strict cone entry of the first state.

---

## 2. The multi-step solvency cone over N certified actions

**Chosen domain: the horizon witness.** The underwriter evaluates all drift
at a settlement target `x` whose exposure coordinate lies in the window
`0 ≤ τ_x ≤ τ_H`; the settlement case is `τ_x = τ_H`. In this domain
`drift_step_sq` turns the ε-correction of (P1) into a telescoping square
difference, which is the engine of every bound below.

**Per-pair cone (ε-bridge inequality, square form).** By `QL_Qsl_sq`:

```
Qsl(i, j) = QL(i, j) + ε·((τ_x − τ_i)² − (τ_x − τ_j)²)          (2.1)
```

For a *future-dominating* witness (`τ_j ≤ τ_x`) the correction is
nonnegative, so the Lorentz slack *underestimates* the Euclidean drop:
accepting on `Qsl` is conservative relative to accepting on `Qsl`'s exact
Euclidean content.

**Multi-step cone with per-step slack δ_k.** Let the trajectory be
`Underwritten` (so each of the `N` appends was `StepCertified`), let the
witness satisfy `0 ≤ τ_x ≤ τ_H`, and let the `k`-th append carry the
per-step Lorentz slack floor

```
δ_k := QL(k−1, k) ≥ 0        (nonnegative by halfL_adj_QL from (C3))
```

Then for any pair `i ≤ j` inside the trajectory, since `0 ≤ τ_i ≤ τ_j ≤ τ_H`
(the append conditions (C1),(C2) give monotone exposures) and `τ_x, τ_j ∈
[0, τ_H]`:

```
‖z_j − x‖²
  = ‖z_i − x‖² − Qsl(i, j)                    (Qsl_eq_nsq)
  = ‖z_i − x‖² − QL(i, j) − ε·((τ_x − τ_i)² − (τ_x − τ_j)²)   by (2.1)
  ≤ ‖z_i − x‖² − (δ_{i+1} + … + δ_j) + ε·(τ_x − τ_j)²
                                              by QL_split + Σδ_k ≤ QL(i,j)
                                                and ε·(τ_x − τ_i)² ≥ 0
  ≤ ‖z_i − x‖² + ε·τ_H·τ_H − Σ_{k=i+1}^{j} δ_k
                                              since (τ_x − τ_j)² ≤ τ_H² (sq_diff_le)
```

This is the **multi-step solvency cone**: risk toward the settlement target
grows by at most the polynomial regression budget `B₀ = ε·τ_H²`, *improved*
(reduced) one-for-one by the accumulated per-step Lorentz slacks. At the
horizon witness `τ_x = τ_H` the middle bound is exact:

```
‖z_j − x‖² ≤ ‖z_i − x‖² + ε·(τ_H − τ_j)² − Σ_{k=i+1}^{j} δ_k          (2.2)
```

and at settlement (`τ_j = τ_H`) the cone closes to zero growth — the
`lorentz_future_monotone` guarantee: certified actions never increase the
distance to the horizon target.

**Cumulative drift budget (exact, tight).** Summing the per-step bridge
discrepancies `Qsl(k, k+1) − QL(k, k+1) = ε·(τ_{k+1} − τ_k)(2τ_x − τ_k −
τ_{k+1})` (P1 plus `bridge_pair_drop`) over the whole trajectory, the
squares telescope (`bridgeDrift_telescope`):

```
Σ_{k=0}^{N−1} [Qsl(k, k+1) − QL(k, k+1)]
  = ε·((τ_x − τ_0)² − (τ_x − τ_N)²)  ≤  ε·τ_H·τ_H =: B₀        (2.3)
```

with the *exact tight constant 1*: the bound is attained by the single
certified step from `τ_0 = 0` to `τ_N = τ_H` (`bridgeDrift_tight`), so no
smaller polynomial in `ε` and `τ_H` bounds the cumulative drift. For
comparison, the general-witness bound of `lorentz_soundness` (P3) is
`2ετ_H²`; the horizon-witness domain halves it to the tight `ετ_H²`.

---

## 3. Exact integer-safe fixed-point discretization (Layer 2)

### 3.1 Representation

| quantity | type | scale | guard (raw units) |
| --- | --- | --- | --- |
| portfolio exposure `x_i` (per asset, ≤ 8 assets) | `i128` | `S = 10^9` | `|raw| ≤ 2^60` |
| cumulative exposure `τ`, horizon `τ_H` | `i128` | `S` | `0 ≤ raw ≤ 2^60` |
| Lorentz coupling `ε` | `i128` | `S` | `1 ≤ raw ≤ 2^34` |
| slack threshold `Δ_min`, per-step floors `δ_k` | `i128` | `S` | `raw ≥ 64` |

Every raw value `v` denotes the exact rational `v / S`. All arithmetic is
checked (`checked_add`, `checked_mul`, …); **any overflow, any range-guard
violation, any division loss-of-signal returns `Decision::Refuse`** —
fail-closed, never a panic. The hot path performs no heap allocation and no
floating point.

### 3.2 Overflow bounds (exact)

The guards translate to true (rational) units as `|x_i| < 2^31`, `τ < 2^31`,
`0 < ε < 2^11`. With them, every intermediate of every fixed-point product
stays below `2^127` with at least a factor-`2^2` margin (all raw):

| intermediate | computation order | bound |
| --- | --- | --- |
| `x_i · x_j` | single `checked_mul` | `≤ 2^120` |
| `Σ x_i · x_j` (8 assets) | `checked_add` chain | `< 2^123` |
| `ε · τ` | single `checked_mul` | `≤ 2^94` |
| `(ε·τ)/S · τ` | rescale, then `checked_mul` | `< 2^65 · 2^60 = 2^125` |
| `ε·τ²` (final, rescaled) | `/S` | `< 2^96` |
| `⟨a, b⟩_ε = Σ a_i b_i − (ε·τ_a·τ_b)/S²` | as above | `< 2^124` |
| `nsqL = ‖x‖² − ετ²` | difference of the above | `< 2^97` |
| `10^4 · σ⁺` (slackBps numerator) | `checked_mul` | `< 2^111` |

The largest intermediate anywhere is `2^125 < 2^127`; `checked_mul` converts
any guard violation into a refusal before an overflow can occur. (The guards
are re-asserted on every input; they are policy, not trust.)

### 3.3 Conservative rounding toward refusal

Fixed-point products of two `S`-scaled values must be rescaled by `/S`. The
rounding direction is chosen per use so that **acceptance can only get
harder**:

| check | expression | rounding |
| --- | --- | --- |
| (C3) cone slack `σ = ε·τ² − ‖x‖²` | `ε·τ²` | **floor** (shrinks slack) |
| (C3) cone slack `σ = ε·τ² − ‖x‖²` | `‖x‖² = Σ x_i²` | **ceil** (shrinks slack) |
| (C3) acceptance | `σ_computed ≥ Δ_min` | computed slack ≤ true slack |
| (C4) reduction `2⟨a,b⟩_ε > ⟨b,b⟩_ε` | `2⟨a,b⟩_ε` | **floor**; RHS **ceil** |
| (C5) halfspace `nsqL b − nsqL a ≤ 2⟨b−a, q⟩_ε` | LHS **ceil**, RHS **floor** | |
| `slackBps` report | `10^4·σ⁺/(ε·τ²)` | **floor** (under-reports slack) |
| fee / leverage | see §4 | fee **ceil**, leverage **floor** |

Floor and ceil on `i128` are exact: `floor(p/S) = p/S` (truncation, `p ≥ 0`),
`ceil(p/S) = (p + S − 1)/S` (`p ≥ 0`), with sign-correct variants
`floor_div`/`ceil_div` used for the mixed-sign inner products
`⟨a, b⟩_ε = Σ a_i·b_i − ε·τ_a·τ_b`.

**Rounding budget.** Each check performs at most `D = 32` divisions (8 assets
× up to 4 rescales). Each floor/ceil moves the computed value by `< 1` raw
unit = `S⁻¹` in true units, always toward refusal. Hence for every check

```
|computed − true| < 32·S⁻¹  = 3.2·10^−8        (3.1)
```

in the unsafe direction only. The acceptance thresholds carry explicit guard
margins strictly above this budget:

```
Δ_min (cone slack floor)   = 64 raw units = 6.4·10^−8 true   > 32/S
reduction strictness gap   = 64 raw units                     > 32/S
```

so a passing i128 check implies the exact rational inequality with a
strictly positive margin.

### 3.4 Layer-2 soundness: `rust_accept(tx) ⇒ lean_ordfield_invariant(tx)`

**Theorem.** Let `kernel::verify_tx(policy, agent_state, tx)` return
`Decision::Accept(cert)`. Denote by `q ∈ ℝ_alg^D` and `z_0,…,z_{k−1}` the
exact rationals denoted by the raw i128 values of the candidate action and
the tracked trajectory window (the per-epoch action cap keeps the full
trajectory inside the window). Then over ℝ_alg (an `OrdField`):

1. (C1)–(C5) of `StepCertified z_0…z_{k−1} q` hold exactly;
2. hence `Underwritten [z_0, …, z_{k−1}, q]` holds by
   `lorentz_underwriter_invariant` (and across the whole run by
   `lorentz_underwriter_run`);
3. the cumulative risk/drift is bounded: for all `i ≤ j` in the trajectory,
   `‖z_j − x‖² ≤ ‖z_i − x‖² + ε·τ_H·τ_H` (`underwriter_risk_bound`), and the
   bridge drift telescopes within `B₀ = ε·τ_H²` (`bridgeDrift_budget`), the
   tight constant.

**Proof.** (1) Each of (C1)–(C5) is evaluated by the kernel as an i128
inequality whose rounding directions (§3.3) make the computed inequality
*stronger* than the exact rational one, with the guard margins (§3.3)
dominating the rounding budget (3.1). Concretely: (C1),(C2) are exact integer
comparisons — no rounding; (C3)'s computed slack is `≤` the true slack, so
`σ_computed ≥ Δ_min ⇒ σ_true ≥ Δ_min > 0`, which is exactly `InConeL q` (and
`IsLorentzReduced ε 0 q` by `inConeL_iff_isLorentzReduced_genesis`); (C4)'s
floored LHS and ceiled RHS make `computed-LHS > computed-RHS + 64` imply
`2⟨a,b⟩_ε > ⟨b,b⟩_ε` exactly, which is `ReducesL a b` (the Pt-level form of
`IsLorentzReduced`, by `reducesL_iff`); (C5)'s ceiled LHS and floored RHS
make each computed halfspace acceptance imply `HalfL(z_i, z_{i+1}, q)`
exactly (which is `0 ≤ QL(i, i+1)` by `halfL_adj_QL`). (2) is then
`lorentz_underwriter_invariant` with (1) as the `StepCertified` hypothesis
and the inductively maintained `Underwritten` prefix. (3) follows from
`underwriter_risk_bound` and `bridgeDrift_budget` with the exposure-window
hypotheses supplied by (C1)/(C2). ∎

**Deterministic state chain.** The kernel's acceptance is committed as
`nextStateHash = keccak256(prevStateHash ‖ certDigest)` — a pure function of
the certificate fields (`agentId, slackBps, maxLeverageBps, nonce, deadline,
complianceLeaf`) — so the on-chain `agentStateRoot[agent]` continuity check
in `ParametricGuard.verifyAndSettle` is a commitment to exactly the
trajectory whose Layer-1 invariant was verified here.

---

## 4. The two monotone `slackBps` mappings

**Normalized remaining slack.** For a passing action, the kernel reports

```
slackBps = floor( 10^4 · σ⁺ / (ε·τ²) ),   σ⁺ = max(0, ε·τ² − ‖x‖²)
```

`slackBps ∈ [0, 10000]`: `10000` is the origin (portfolio zero — deep inside
the cone), `0` is the cone boundary. The floor under-reports slack, so every
consumer below is conservative. Both mappings are pure `i128` functions with
checked arithmetic (overflow ⇒ refusal).

**Dynamic underwriting fee (convex, 5 → 25 bps).** With
`r := 10000 − slackBps ∈ [0, 10^4]`:

```
feeBps = 5 + ceil( 20·r² / 10^8 )
```

At `slackBps = 10000` (deep in cone): `feeBps = 5`. At `slackBps = 0`
(boundary): `feeBps = 25`. As a function of slack it is
`5 + 20·(1 − s/10^4)²` — strictly decreasing, with second derivative
`40/10^8 > 0`: convex. The ceiling rounds the fee *up* (conservative).

**Dynamic prime leverage cap (monotone, 5.0x → 1.0x).**

```
maxLeverageBps = 10^4 + floor( 4·slackBps² / 10^4 )
```

At `slackBps = 10000`: `50000` (5.0x). At `slackBps = 0`: `10000` (1.0x — no
credit at the boundary). It is `10^4 + 4·10^4·(s/10^4)²` — strictly
increasing in slack, sub-linearly near the boundary (a 5000-bps-slack agent
gets `20000` bps = 2.0x, the conservative mid-curve value: `4·5000²/10^4 =
10000`). The floor rounds the cap *down* (conservative).

**Fees to the epoch, leverage to the credit line.** `verifyAndSettle` charges
`feeBps` on certified swap volume; `PrimeCreditVault.drawPrimeCredit` bounds
the undercollateralized draw by `cert.maxLeverageBps`; `AgentCDSMarket`
strikes are parametric on `slackBps` breaches recorded by `ParametricGuard`.

---

## 5. Where each piece lives

| Layer-1 statement | file | Layer-2 implementation |
| --- | --- | --- |
| `ipLorentz`, `nsqL`, `QL`, `HalfL`, `IsLorentzReduced` | `lean/LorentzSieve.lean` | `crates/vg-core/src/lorentz.rs` (fixed-point ε-form, slack, checks C1–C5) |
| `QL_Qsl`, `drift_step_sq`, `QL_Qsl_sq` | both | `lorentz.rs::bridge_correction` (ε-correction in square form) |
| `lorentz_underwriter_invariant`, `…_run` | `lean/LorentzUnderwriter.lean` | `kernel.rs::verify_tx` (per-append certification, fail-closed) |
| `bridgeDrift_telescope/budget/tight` | `lean/LorentzUnderwriter.lean` | `lorentz.rs::drift_budget` (B₀ = ετ_H² accounting) |
| `underwriter_risk_bound` | `lean/LorentzUnderwriter.lean` | risk gate behind `slackBps` normalization |
| `halfL_adj_QL` | `lean/LorentzUnderwriter.lean` | adjacent-pair halfspace check in slack form |
| — (Layer-2 commitment) | — | `lorentz.rs::state_hash`, `attestation.rs` Merkle compliance root |
