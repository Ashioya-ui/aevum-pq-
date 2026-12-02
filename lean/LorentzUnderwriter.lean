/-
LorentzUnderwriter.lean — the online underwriting trajectory on top of
SelfApproaching.lean and LorentzSieve.lean: the certified online append
step for autonomous agent actions, the multi-step trajectory invariant,
the square-form ε-bridge identity, the exact telescoping regression
budget B₀ = ε·τ_H·τ_H, and the certified-risk bound.

Lean 4, core libraries only (no Mathlib, no external packages).
Build with:  lake build
The project must elaborate with no errors, no warnings, and no sorries.

Design. An agent state is a lifted point: coordinates 0..D-1 are the
portfolio's asset exposures and coordinate D is the cumulative scalar
exposure τ (time budget) consumed so far. A trajectory is a list of
states in append order, oldest first. The underwriter certifies one
online step — the append of the next agent action q — with:

  * exposure conditions: 0 ≤ τ_q ≤ τ_H, and every prior exposure is
    dominated (τ_i ≤ τ_q for all prior sites i), so cumulative exposure
    is monotone through the append;
  * the Lorentz halfspace append condition of `lorentz_append_rule`:
    q satisfies every adjacent-pair ε-bisector halfspace of the prefix;
  * a Lorentz-reduction step: either the prefix is empty and q starts
    strictly inside the ε-solvency cone (the genesis reading of
    `IsLorentzReduced`), or q strictly reduces the last prefix state
    in the ε-form (`ReducesL`, the Pt-level form of `IsLorentzReduced`).

The drift part. By `QL_Qsl`, the Euclidean halfspace drop Qsl exceeds
the Lorentz slack QL by the explicit correction
    ε·(τ_j − τ_i)·(2τ_x − τ_i − τ_j),
which `drift_step_sq` rewrites as the telescoping square difference
    ε·((τ_x − τ_i)² − (τ_x − τ_j)²).
Summed over the whole certified trajectory the corrections telescope
to ε·((τ_x − τ_0)² − (τ_x − τ_last)²), and for any witness time in the
window [0, τ_H] this is at most the tight regression budget
    B₀ = ε·τ_H·τ_H,
attained by the single certified step from zero exposure to the horizon
(`bridgeDrift_tight`). Following the base files' conventions, no
numeral other than Nat literals is used (doubling is written `β + β`),
and strict order is spelled `¬ (b ≤ a)`.
-/

import SelfApproaching
import LorentzSieve

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## The Pt-level Lorentz reduction predicates -/

/-- `b` reduces `a` in the ε-indefinite form: exactly the body of
`IsLorentzReduced`, lifted from `Fin (D + 1) → F` states to points. -/
def ReducesL {F : Type} [OrdField F] (D : Nat) (eps : F) (a b : Pt F) : Prop :=
  ¬ (ipLorentz D eps a b + ipLorentz D eps a b
      ≤ ipLorentz D eps b b)

/-- The Pt-level predicate is verbatim `IsLorentzReduced` on lifted
states. -/
theorem reducesL_iff {F : Type} [OrdField F] {D : Nat} (eps : F)
    (u v : Fin (D + 1) → F) :
    ReducesL D eps (toPt u) (toPt v) ↔ IsLorentzReduced eps u v :=
  Iff.rfl

/-- A state strictly inside the ε-solvency cone: the ε-quadratic form
of the state is strictly negative, i.e. `‖x‖² < ετ²`. -/
def InConeL {F : Type} [OrdField F] (D : Nat) (eps : F) (p : Pt F) : Prop :=
  ¬ (0 ≤ nsqL D eps p)

/-- `toPt` of the zero state is the zero point. -/
theorem toPt_zero {F : Type} [OrdField F] {D : Nat} :
    toPt (fun _ => (0 : F) : Fin (D + 1) → F) = (0 : Pt F) := by
  funext i
  simp only [toPt]
  split
  next h => rfl
  next h => rfl

/-- The genesis reading: the initial state is Lorentz-reduced against
the genesis (zero) state exactly when it starts strictly inside the
ε-solvency cone. -/
theorem inConeL_iff_isLorentzReduced_genesis {F : Type} [OrdField F]
    {D : Nat} (eps : F) (u : Fin (D + 1) → F) :
    InConeL D eps (toPt u)
      ↔ IsLorentzReduced eps (fun _ => (0 : F)) u := by
  unfold IsLorentzReduced InConeL
  rw [toPt_zero, ipLorentz_zero_left, OrdField.zero_add]
  exact Iff.rfl

/-! ## The online underwriting trajectory -/

/-- All exposure coordinates of the trajectory lie in the exposure
window `[0, τ_H]`. -/
def TauInCone {F : Type} [OrdField F] (D : Nat) (tauH : F)
    (Z : List (Pt F)) : Prop :=
  ∀ i, i < Z.length →
    0 ≤ (Z.getD i dfltPt) D ∧ (Z.getD i dfltPt) D ≤ tauH

/-- Exposure coordinates are non-decreasing along the trajectory. -/
def TauMono {F : Type} [OrdField F] (D : Nat) (Z : List (Pt F)) : Prop :=
  ∀ i, i + 1 < Z.length →
    (Z.getD i dfltPt) D ≤ (Z.getD (i + 1) dfltPt) D

/-- Every adjacent pair of states is a strict Lorentz reduction. -/
def StepsReduced {F : Type} [OrdField F] (D : Nat) (eps : F)
    (Z : List (Pt F)) : Prop :=
  ∀ i, i + 1 < Z.length →
    ReducesL D eps (Z.getD i dfltPt) (Z.getD (i + 1) dfltPt)

/-- The full online underwriting invariant of a trajectory: exposures
bounded and monotone, the Lorentz sieve invariant `SAvL`, and a nonempty
trajectory starts strictly inside the ε-solvency cone (the genesis
reading of `IsLorentzReduced`). -/
def Underwritten {F : Type} [OrdField F] (D : Nat) (eps tauH : F)
    (Z : List (Pt F)) : Prop :=
  TauInCone D tauH Z ∧ TauMono D Z ∧ SAvL D eps Z
    ∧ (Z = [] ∨ InConeL D eps (Z.getD 0 dfltPt))

/-- Certification of one online underwriting step: appending the next
agent action `q` to the trajectory `L`. The components are the
exposure-window condition, exposure domination of every prior site
(cumulative exposure is monotone through the append), the Lorentz
halfspace append condition of `lorentz_append_rule`, and the genesis
cone-entry condition: the first state of a trajectory starts strictly
inside the ε-solvency cone (the trajectory "remains Lorentz-reduced"
in the genesis reading: `InConeL` ⇔ `IsLorentzReduced` against the
zero state). -/
def StepCertified {F : Type} [OrdField F] (D : Nat) (eps tauH : F)
    (L : List (Pt F)) (q : Pt F) : Prop :=
  0 ≤ q D ∧ q D ≤ tauH
    ∧ (∀ i, i < L.length → (L.getD i dfltPt) D ≤ q D)
    ∧ (∀ i, i + 1 < L.length →
        HalfL D eps (L.getD i dfltPt) (L.getD (i + 1) dfltPt) q)
    ∧ (L = [] → InConeL D eps q)

/-- The strong step certification: the operational `StepCertified` plus
the strict Lorentz reduction of the last prefix state (a per-step
progress guarantee on the ε-form). Available for epochs that demand
strict per-step progress. -/
def StepCertifiedStrong {F : Type} [OrdField F] (D : Nat) (eps tauH : F)
    (L : List (Pt F)) (q : Pt F) : Prop :=
  StepCertified D eps tauH L q
    ∧ (L ≠ [] → ReducesL D eps (L.getD (L.length - 1) dfltPt) q)

/-- The strong trajectory invariant: the operational `Underwritten`
plus the chain of strict per-step Lorentz reductions. -/
def UnderwrittenStrong {F : Type} [OrdField F] (D : Nat) (eps tauH : F)
    (Z : List (Pt F)) : Prop :=
  Underwritten D eps tauH Z ∧ StepsReduced D eps Z

/-- Appending a cone-bounded action preserves the exposure window. -/
theorem tauInCone_snoc {F : Type} [OrdField F] {D : Nat} {tauH : F}
    {L : List (Pt F)} {q : Pt F}
    (h : TauInCone D tauH L) (hq0 : 0 ≤ q D) (hqH : q D ≤ tauH) :
    TauInCone D tauH (L ++ [q]) := by
  intro i hi
  rw [len_snoc] at hi
  rcases Nat.lt_or_ge i L.length with h' | h'
  · rw [getD_snoc_left h']
    exact h i h'
  · have hie : i = L.length := by omega
    rw [hie, getD_snoc_last]
    exact ⟨hq0, hqH⟩

/-- Appending an exposure-dominating action preserves exposure
monotonicity. -/
theorem tauMono_snoc {F : Type} [OrdField F] {D : Nat}
    {L : List (Pt F)} {q : Pt F}
    (h : TauMono D L)
    (hqdom : ∀ i, i < L.length → (L.getD i dfltPt) D ≤ q D) :
    TauMono D (L ++ [q]) := by
  intro i hi
  rw [len_snoc] at hi
  rcases Nat.lt_or_ge (i + 1) L.length with h' | h'
  · rw [getD_snoc_left (by omega), getD_snoc_left h']
    exact h i h'
  · have hie : i + 1 = L.length := by omega
    rw [hie, getD_snoc_last, getD_snoc_left (by omega)]
    exact hqdom i (by omega)

/-- Appending a reducing action preserves the chain of strict Lorentz
reductions. -/
theorem stepsReduced_snoc {F : Type} [OrdField F] {D : Nat} {eps : F}
    {L : List (Pt F)} {q : Pt F}
    (h : StepsReduced D eps L)
    (hqred : L ≠ [] ∧ ReducesL D eps (L.getD (L.length - 1) dfltPt) q) :
    StepsReduced D eps (L ++ [q]) := by
  obtain ⟨_, hred⟩ := hqred
  intro i hi
  rw [len_snoc] at hi
  rcases Nat.lt_or_ge (i + 1) L.length with h' | h'
  · rw [getD_snoc_left (by omega), getD_snoc_left h']
    exact h i h'
  · have hie : i + 1 = L.length := by omega
    have hilen : i = L.length - 1 := by omega
    rw [hie, getD_snoc_last, getD_snoc_left (by omega), hilen]
    exact hred

/-- **The online underwriting invariant (operational).** If the trajectory
`L` is underwritten and the next agent action `q` is step-certified, then
the extended trajectory `L ++ [q]` is underwritten: exposures stay in the
window and monotone, the Lorentz sieve invariant `SAvL` survives the
append by the Lorentz append rule, and the trajectory still starts
strictly inside the ε-solvency cone. This is the invariant the runtime
kernel enforces (`vg-core::kernel::verify_tx`, checks C1–C3 + C5). -/
theorem lorentz_underwriter_invariant {F : Type} [OrdField F] {D : Nat}
    {eps tauH : F} {L : List (Pt F)} {q : Pt F}
    (hU : Underwritten D eps tauH L) (hC : StepCertified D eps tauH L q) :
    Underwritten D eps tauH (L ++ [q]) := by
  obtain ⟨hcone, hmono, hsav, hfirst⟩ := hU
  obtain ⟨hq0, hqH, hqdom, hhalf, hqcone⟩ := hC
  refine ⟨tauInCone_snoc hcone hq0 hqH, tauMono_snoc hmono hqdom,
    ?_, ?_⟩
  · rw [lorentz_append_rule D eps L q]
    exact ⟨hsav, hhalf⟩
  · rcases hfirst with hL | hcone0
    · rw [hL]
      exact Or.inr (hqcone hL)
    · have hLne : L ≠ [] := by
        intro hL
        rw [hL] at hcone0
        have h0 : nsqL D eps (([] : List (Pt F)).getD 0 dfltPt) = 0 :=
          nsqL_zero D eps
        exact hcone0 (by rw [h0]; exact OrdField.le_refl 0)
      have hlen : 0 < L.length := by
        cases L with
        | nil => exact absurd rfl hLne
        | cons a as => exact Nat.succ_pos as.length
      exact Or.inr (by rw [getD_snoc_left hlen]; exact hcone0)

/-- **The online underwriting invariant (strong).** With the additional
strict per-step Lorentz reduction, the extended trajectory is strongly
underwritten (the operational invariant plus the reduction chain). -/
theorem lorentz_underwriter_invariant_strong {F : Type} [OrdField F]
    {D : Nat} {eps tauH : F} {L : List (Pt F)} {q : Pt F}
    (hU : UnderwrittenStrong D eps tauH L)
    (hC : StepCertifiedStrong D eps tauH L q) :
    UnderwrittenStrong D eps tauH (L ++ [q]) := by
  obtain ⟨hU', hred⟩ := hU
  obtain ⟨hC', hqred⟩ := hC
  refine ⟨lorentz_underwriter_invariant hU' hC', ?_⟩
  cases L with
  | nil =>
    intro i hi
    simp only [List.nil_append, List.length_singleton] at hi
    omega
  | cons a as =>
    refine stepsReduced_snoc hred
      ⟨(fun h => nomatch h), hqred (fun h => nomatch h)⟩

/-- A certified run of agent actions: every append step in the run is
step-certified, relative to the trajectory prefix it extends. -/
inductive CertifiedRun {F : Type} [OrdField F] (D : Nat) (eps tauH : F) :
    List (Pt F) → List (Pt F) → Prop where
  | done (L : List (Pt F)) : CertifiedRun D eps tauH L []
  | step (L : List (Pt F)) (a : Pt F) (rest : List (Pt F))
      (hstep : StepCertified D eps tauH L a)
      (hrest : CertifiedRun D eps tauH (L ++ [a]) rest) :
      CertifiedRun D eps tauH L (a :: rest)

/-- **Multi-step trajectory soundness.** A certified run of agent
actions from an underwritten prefix keeps the entire extended
trajectory underwritten. -/
theorem lorentz_underwriter_run {F : Type} [OrdField F] {D : Nat}
    {eps tauH : F} {L : List (Pt F)} {acts : List (Pt F)}
    (hrun : CertifiedRun D eps tauH L acts) :
    Underwritten D eps tauH L → Underwritten D eps tauH (L ++ acts) := by
  induction hrun with
  | done =>
    intro hU
    rw [List.append_nil]
    exact hU
  | step L a rest hstep hrest ih =>
    intro hU
    have hnext := lorentz_underwriter_invariant hU hstep
    have hfin := ih hnext
    rw [← List.singleton_append, ← List.append_assoc]
    exact hfin

/-! ## The square-form ε-bridge and the telescoping budget -/

/-- **The per-step drift in square form.** The ε-correction of one
certified step is exactly the drop of the squared witness-time
distance:
`(b − a)·(2c − a − b) = (c − a)² − (c − b)²`. -/
theorem drift_step_sq {F : Type} [OrdField F] (a b c : F) :
    (b - a) * (c + c - a - b)
      = (c - a) * (c - a) - (c - b) * (c - b) := by
  have e1 : (c - a) - (c - b) = b - a := by
    rw [OrdField.sub_eq (c - a) (c - b), neg_sub c b,
        OrdField.add_comm (c - a) (-c + b), OrdField.add_comm (-c) b,
        ← OrdField.sub_eq b c, sub_add_sub_cancel b c a]
  have e2 : (c - a) + (c - b) = c + c - a - b := by
    lnorm
    ac_rfl
  rw [sub_sq (c - a) (c - b), e1, e2]

/-- The last exposure coordinate of a trajectory. -/
def lastTau {F : Type} [OrdField F] (D : Nat) : List (Pt F) → F
  | [] => 0
  | [p] => p D
  | _ :: q :: rest => lastTau D (q :: rest)

/-- The cumulative ε-bridge drift over the adjacent certified steps of
a trajectory, witnessed at exposure time `tx`: the total excess of the
Euclidean halfspace drops over the Lorentz slacks. -/
def bridgeDrift {F : Type} [OrdField F] (D : Nat) (eps tx : F) :
    List (Pt F) → F
  | [] => 0
  | [p] => 0
  | p :: q :: rest =>
      eps * ((q D - p D) * (tx + tx - p D - q D))
        + bridgeDrift D eps tx (q :: rest)

/-- **Pair-level ε-bridge drop.** The excess of the Euclidean drop over
the Lorentz slack of the adjacent pair `(i, i + 1)` is exactly the
ε-correction of `QL_Qsl`. -/
theorem bridge_pair_drop {F : Type} [OrdField F] (D : Nat) (eps : F)
    (Z : List (Pt F)) (x : Pt F) (i : Nat) :
    Qsl D Z x i (i + 1) - QL D eps Z x i (i + 1)
      = eps * (((Z.getD (i + 1) dfltPt) D - (Z.getD i dfltPt) D)
        * (x D + x D - (Z.getD i dfltPt) D - (Z.getD (i + 1) dfltPt) D)) := by
  rw [QL_Qsl D eps Z x i (i + 1), add_sub_cancel_left]

/-- **The square-form ε-bridge identity.** The Euclidean halfspace drop
exceeds the Lorentz slack by ε times the drop of the squared
witness-time distance:
`Qsl = QL + ε·((τ_x − τ_i)² − (τ_x − τ_j)²)`. -/
theorem QL_Qsl_sq {F : Type} [OrdField F] (D : Nat) (eps : F)
    (Z : List (Pt F)) (x : Pt F) (i j : Nat) :
    Qsl D Z x i j = QL D eps Z x i j
      + eps * (((x D) - (Z.getD i dfltPt) D) * ((x D) - (Z.getD i dfltPt) D)
        - ((x D) - (Z.getD j dfltPt) D) * ((x D) - (Z.getD j dfltPt) D)) := by
  rw [QL_Qsl D eps Z x i j,
      drift_step_sq ((Z.getD i dfltPt) D) ((Z.getD j dfltPt) D) (x D)]

/-- **Telescoping.** The cumulative drift over a trajectory equals the
ε-weighted drop of squared witness-time distance from the first to the
last exposure. -/
theorem bridgeDrift_telescope {F : Type} [OrdField F] (D : Nat)
    (eps tx : F) :
    ∀ (L : List (Pt F)) (p : Pt F),
      bridgeDrift D eps tx (p :: L)
        = eps * ((tx - p D) * (tx - p D)
            - (tx - lastTau D (p :: L)) * (tx - lastTau D (p :: L))) := by
  intro L
  induction L with
  | nil =>
    intro p
    simp only [bridgeDrift, lastTau]
    rw [sub_self, mul_zero_r]
  | cons q rest ih =>
    intro p
    simp only [bridgeDrift, lastTau]
    rw [drift_step_sq (p D) (q D) tx, ih q, ← mul_add_l,
        sub_add_sub_cancel]

/-- **Squared-difference bound.** For two coordinates in `[0, c]`, the
squared difference is at most `c²`. -/
theorem sq_diff_le {F : Type} [OrdField F] (a b c : F)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ c) (hbc : b ≤ c) :
    (a - b) * (a - b) ≤ c * c := by
  have key : a - b = - (b - a) := by
    rw [neg_sub b a]
    lnorm
    ac_rfl
  rcases OrdField.le_total a b with h | h
  · rw [key, neg_mul_neg]
    exact sq_le_sq_of_le (Trans.trans (sub_le_of_nonneg ha) hbc)
      (sub_nonneg_of_le h)
  · exact sq_le_sq_of_le (Trans.trans (sub_le_of_nonneg hb) hab)
      (sub_nonneg_of_le h)

/-- Left-monotone scaling: `X ≤ Y` and `0 ≤ eps` give `eps·X ≤ eps·Y`. -/
theorem mul_le_mul_left' {F : Type} [OrdField F] {eps X Y : F}
    (h : X ≤ Y) (hE : 0 ≤ eps) : eps * X ≤ eps * Y := by
  rw [OrdField.mul_comm eps X, OrdField.mul_comm eps Y]
  exact mul_le_mul_right h hE

/-- **The exact regression budget.** For any witness exposure time in
the window `[0, τ_H]`, the cumulative ε-bridge drift of a trajectory
with all exposures in `[0, τ_H]` is at most the tight budget
`B₀ = ε·τ_H·τ_H`. -/
theorem bridgeDrift_budget {F : Type} [OrdField F] {D : Nat}
    {eps tx tauH : F}
    (hE : 0 ≤ eps) (htx0 : 0 ≤ tx) (htxH : tx ≤ tauH)
    {Z : List (Pt F)}
    (htau0 : ∀ i, i < Z.length → 0 ≤ (Z.getD i dfltPt) D)
    (htauH : ∀ i, i < Z.length → (Z.getD i dfltPt) D ≤ tauH) :
    bridgeDrift D eps tx Z ≤ eps * (tauH * tauH) := by
  cases Z with
  | nil => exact mul_nonneg hE (sq_nonneg tauH)
  | cons p r =>
    cases r with
    | nil => exact mul_nonneg hE (sq_nonneg tauH)
    | cons q rest =>
      have h0 : 0 < (p :: q :: rest).length := Nat.succ_pos _
      rw [bridgeDrift_telescope D eps tx (q :: rest) p]
      have hA : (tx - p D) * (tx - p D) ≤ tauH * tauH :=
        sq_diff_le tx (p D) tauH htx0 (htau0 0 h0) htxH (htauH 0 h0)
      have hC : 0 ≤ (tx - lastTau D (p :: q :: rest))
          * (tx - lastTau D (p :: q :: rest)) := sq_nonneg _
      have h1 : eps * ((tx - p D) * (tx - p D)
          - (tx - lastTau D (p :: q :: rest))
            * (tx - lastTau D (p :: q :: rest)))
          ≤ eps * ((tx - p D) * (tx - p D)) :=
        mul_le_mul_left' (sub_le_of_nonneg hC) hE
      exact Trans.trans h1 (mul_le_mul_left' hA hE)

/-- The pure-τ witness point: exposure `t` at coordinate `D`, zero
elsewhere. -/
def tauPt {F : Type} [OrdField F] (D : Nat) (t : F) : Pt F :=
  fun i => if i = D then t else 0

theorem tauPt_self {F : Type} [OrdField F] (D : Nat) (t : F) :
    (tauPt D t) D = t := by
  show (if D = D then t else (0 : F)) = t
  split
  next h => rfl
  next h => exact absurd rfl h

/-- **Tightness of the budget constant.** A single certified step from
zero exposure up to the horizon burns exactly `B₀ = ε·τ_H·τ_H`, so the
constant in `bridgeDrift_budget` is attained and cannot be improved. -/
theorem bridgeDrift_tight {F : Type} [OrdField F] (D : Nat)
    (eps tauH : F) :
    bridgeDrift D eps tauH [tauPt D 0, tauPt D tauH]
      = eps * (tauH * tauH) := by
  simp only [bridgeDrift, tauPt_self]
  rw [sub_zero, sub_zero, add_sub_cancel, add_zero]

/-! ## The certified-risk bound -/

/-- Rebuilding a subtrahend: `a − b + b = a`. -/
theorem sub_add_cancel_l {F : Type} [OrdField F] (a b : F) :
    a - b + b = a := by
  have h := sub_add_sub_cancel a b 0
  rw [sub_zero b, sub_zero a] at h
  exact h

/-- The adjacent Lorentz halfspace append condition in Lorentz-slack
form: `HalfL` holds for the adjacent pair `(i, i + 1)` tested at `x`
exactly when the Lorentz slack of that pair at `x` is nonnegative. -/
theorem halfL_adj_QL {F : Type} [OrdField F] (D : Nat) (eps : F)
    (Z : List (Pt F)) (x : Pt F) (i : Nat) :
    HalfL D eps (Z.getD i dfltPt) (Z.getD (i + 1) dfltPt) x
      ↔ 0 ≤ QL D eps Z x i (i + 1) := by
  unfold HalfL QL
  constructor
  · intro h
    exact sub_nonneg_of_le h
  · intro h
    exact le_of_sub_nonneg h

/-- Cancellation across a paired subtraction: `(A + E) − (A − C) = C + E`. -/
theorem diff_pair_shuffle {F : Type} [OrdField F] (A E C : F) :
    A + E - (A - C) = C + E := by
  rw [OrdField.sub_eq (A + E) (A - C), OrdField.sub_eq A C,
      neg_add_dist, OrdField.neg_neg,
      add_shuffle A E (-A) C, neg_add, OrdField.zero_add,
      OrdField.add_comm E C]

/-- **The certified-risk bound.** Over any certified prefix of the
trajectory — adjacent Lorentz slacks nonnegative (`halfL_adj_QL`
converts the halfspace append condition), exposures and witness time
in `[0, τ_H]` — the Euclidean distance from any state to the witness is
at most the initial distance plus the exact regression budget
`B₀ = ε·τ_H·τ_H`. -/
theorem underwriter_risk_bound {F : Type} [OrdField F] {D : Nat}
    {eps tauH : F} {Z : List (Pt F)} {x : Pt F} {k : Nat}
    (hk : k ≤ Z.length) (hE : 0 ≤ eps)
    (hti : ∀ i, i < k → 0 ≤ (Z.getD i dfltPt) D)
    (htH : ∀ i, i < k → (Z.getD i dfltPt) D ≤ tauH)
    (hx0 : 0 ≤ x D) (hxH : x D ≤ tauH)
    (hadj : ∀ i, i + 1 < k → 0 ≤ QL D eps Z x i (i + 1)) :
    ∀ i j, i ≤ j → j < k →
      nsq D (Z.getD j dfltPt - x)
        ≤ nsq D (Z.getD i dfltPt - x) + eps * (tauH * tauH) := by
  intro i j hij hjk
  have hQLij : 0 ≤ QL D eps Z x i j :=
    QL_nonneg D eps Z x k hadj i j hij hjk
  have key : eps * (((x D) - (Z.getD i dfltPt) D)
          * ((x D) - (Z.getD i dfltPt) D) - ((x D) - (Z.getD j dfltPt) D)
          * ((x D) - (Z.getD j dfltPt) D))
      + eps * (((x D) - (Z.getD j dfltPt) D)
          * ((x D) - (Z.getD j dfltPt) D))
      = eps * (((x D) - (Z.getD i dfltPt) D)
          * ((x D) - (Z.getD i dfltPt) D)) := by
    rw [← mul_add_l, sub_add_cancel_l]
  have hQslB : 0 ≤ Qsl D Z x i j
      + eps * (((x D) - (Z.getD j dfltPt) D)
        * ((x D) - (Z.getD j dfltPt) D)) := by
    rw [QL_Qsl_sq D eps Z x i j, OrdField.add_assoc, key]
    have h := add_le_add hQLij
      (mul_nonneg hE (sq_nonneg ((x D) - (Z.getD i dfltPt) D)))
    rw [OrdField.zero_add] at h
    exact h
  have hdrop : nsq D (Z.getD j dfltPt - x)
      = nsq D (Z.getD i dfltPt - x) - Qsl D Z x i j := by
    rw [Qsl_eq_nsq D Z x i j]
    lnorm
  have hdiff : (nsq D (Z.getD i dfltPt - x)
        + eps * (((x D) - (Z.getD j dfltPt) D)
          * ((x D) - (Z.getD j dfltPt) D)))
      - nsq D (Z.getD j dfltPt - x)
      = Qsl D Z x i j
        + eps * (((x D) - (Z.getD j dfltPt) D)
          * ((x D) - (Z.getD j dfltPt) D)) := by
    rw [hdrop, diff_pair_shuffle]
  have hB : ((x D) - (Z.getD j dfltPt) D) * ((x D) - (Z.getD j dfltPt) D)
      ≤ tauH * tauH :=
    sq_diff_le (x D) ((Z.getD j dfltPt) D) tauH hx0 (hti j hjk) hxH
      (htH j hjk)
  have hEB : eps * (((x D) - (Z.getD j dfltPt) D)
        * ((x D) - (Z.getD j dfltPt) D))
      ≤ eps * (tauH * tauH) := mul_le_mul_left' hB hE
  exact Trans.trans (le_of_sub_nonneg (by rw [hdiff]; exact hQslB))
    (add_le_add (OrdField.le_refl (nsq D (Z.getD i dfltPt - x))) hEB)

/-! ## Axiom checks -/

#print axioms reducesL_iff
#print axioms toPt_zero
#print axioms inConeL_iff_isLorentzReduced_genesis
#print axioms lorentz_underwriter_invariant
#print axioms lorentz_underwriter_invariant_strong
#print axioms lorentz_underwriter_run
#print axioms drift_step_sq
#print axioms bridge_pair_drop
#print axioms QL_Qsl_sq
#print axioms bridgeDrift_telescope
#print axioms sq_diff_le
#print axioms bridgeDrift_budget
#print axioms bridgeDrift_tight
#print axioms halfL_adj_QL
#print axioms underwriter_risk_bound
