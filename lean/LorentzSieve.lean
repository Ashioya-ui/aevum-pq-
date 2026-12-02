/-
LorentzSieve.lean — the Lorentz extension of SelfApproaching.lean:
the ε-indefinite bilinear core, the verbatim collapse and append rules,
the algebraic lattice-reduction predicate, the ε-bridge identity, and
the algebraic soundness lemmas for the indefinite telescoping slicer.

Lean 4.36.0, core libraries only (no Mathlib, no external packages).
Build with:  lake build
The project must elaborate with no errors, no warnings, and no sorries.

Design. The ε-indefinite form on lifted points is
    ⟨(τ, x), (σ, y)⟩_ε = ⟨x, y⟩ − ετσ,
with the time coordinate of a lifted point stored at index D
(a lifted point is a `Pt F` whose coordinates 0..D-1 are spatial and
whose coordinate D is time).  For ε = 0 the form is Euclidean; for
ε > 0 it is indefinite.  Every statement below is a pure ordered-field
statement.  Following the base file's conventions, no numeral other
than Nat literals is used (doubling is written `β + β`), and strict
order is spelled `¬ (b ≤ a)`.
-/

import SelfApproaching

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Field helpers -/

/-- Left distributivity (multiplication over addition on the left). -/
theorem mul_add_l {F : Type} [OrdField F] (a b c : F) :
    a * (b + c) = a * b + a * c := by
  rw [OrdField.mul_comm a (b + c), right_distrib,
      OrdField.mul_comm b a, OrdField.mul_comm c a]

/-- Multiplication into zero on the right. -/
theorem mul_zero_r {F : Type} [OrdField F] (a : F) : a * 0 = 0 := by
  rw [OrdField.mul_comm, zero_mul]

/-- Negation pulled out of the right factor. -/
theorem mul_neg_l {F : Type} [OrdField F] (a b : F) :
    a * (-(b)) = -(a * b) := by
  rw [OrdField.mul_comm a (-(b)), neg_mul, OrdField.mul_comm b a]

/-- `a + b - a = b`. -/
theorem add_sub_cancel_left {F : Type} [OrdField F] (a b : F) :
    a + b - a = b := by
  rw [OrdField.add_comm a b, add_sub_cancel]

/-- From `a ≤ a + c` conclude `0 ≤ c`. -/
theorem nonneg_of_le_add_self {F : Type} [OrdField F] (a c : F)
    (h : a ≤ a + c) : 0 ≤ c := by
  have h1 : 0 ≤ a + c - a := sub_nonneg_of_le h
  rw [add_sub_cancel_left] at h1
  exact h1

/-- Cancellation of `a` against `-a` around an intermediate sum. -/
theorem cancel_mid {F : Type} [OrdField F] (a c x : F) :
    a + (c + (-a + x)) = c + x := by
  rw [← OrdField.add_assoc, add_shuffle, neg_add, OrdField.zero_add]

/-- Permutation: exchange the two outer summands of a right-nested triple. -/
theorem swap_mid {F : Type} [OrdField F] (a b c : F) :
    a + (b + c) = b + (a + c) := by
  rw [← OrdField.add_assoc, ← OrdField.add_assoc, OrdField.add_comm a b]

/-- Permutation: exchange the two ends of a right-nested triple. -/
theorem swap_ends {F : Type} [OrdField F] (a b c : F) :
    a + (b + c) = c + (b + a) := by
  rw [← OrdField.add_assoc, OrdField.add_comm (a + b) c, OrdField.add_comm a b]

/-- The reversal of a four-element right-nested chain. -/
theorem rev4 {F : Type} [OrdField F] (a b c d : F) :
    a + (b + (c + d)) = d + (c + (b + a)) := by
  rw [swap_ends b c d, swap_mid a d (c + b), swap_mid a c b,
      OrdField.add_comm a b]

/-- The six-term permutation of the Euclidean-slack identity. -/
theorem perm6 {F : Type} [OrdField F] (P M Q N : F) :
    P + (M + (P + (M + (Q + N)))) = N + (Q + (M + (P + (M + P)))) := by
  rw [swap_ends P M (P + (M + (Q + N))), rev4 P M Q N,
      OrdField.add_assoc N (Q + (M + P)) (M + P),
      OrdField.add_assoc Q (M + P) (M + P),
      OrdField.add_assoc M P (M + P)]

/-! ### Additive-AC infrastructure for the ε-bridge identities

The identities below hold between signed multisets of atoms; after the
terminating normalization `lnorm` (purely local rewrites: subtraction
elimination, negation distribution, adjacent cancellation) they are
closed by `ac_rfl` over the associative-commutative `+` of the field. -/

instance {F : Type} [OrdField F] : Std.Associative (α := F) (· + ·) :=
  ⟨fun a b c => OrdField.add_assoc a b c⟩

instance {F : Type} [OrdField F] : Std.Commutative (α := F) (· + ·) :=
  ⟨OrdField.add_comm⟩

/-- Terminating additive normalization: eliminate subtraction,
distribute negation, cancel adjacent `a + -a` pairs, right-nest. -/
macro "lnorm" : tactic =>
  `(tactic| simp only [OrdField.sub_eq, neg_add_dist, OrdField.neg_neg,
    neg_add, neg_add_sub, neg_add_sub2, add_neg_neg, add_neg_neg3,
    add_zero, OrdField.zero_add, OrdField.add_assoc])

/-! ## The ε-indefinite bilinear form -/

/-- `⟨(τ, x), (σ, y)⟩_ε = ⟨x, y⟩ − ετσ`: the ε-indefinite Lorentz form
on lifted points; the time coordinate is stored at index `D`. -/
def ipLorentz {F : Type} [OrdField F] (D : Nat) (eps : F) (x y : Pt F) : F :=
  ip D x y - eps * (x D * y D)

/-- The ε-degeneration: at `eps = 0` the form is exactly Euclidean. -/
theorem ipLorentz_zero {F : Type} [OrdField F] (D : Nat) (x y : Pt F) :
    ipLorentz D 0 x y = ip D x y := by
  unfold ipLorentz
  rw [zero_mul, sub_zero]

theorem ipLorentz_comm {F : Type} [OrdField F] (D : Nat) (eps : F)
    (x y : Pt F) :
    ipLorentz D eps x y = ipLorentz D eps y x := by
  unfold ipLorentz
  rw [ip_comm, OrdField.mul_comm (x D) (y D)]

theorem ipLorentz_add_left {F : Type} [OrdField F] (D : Nat) (eps : F)
    (x y z : Pt F) :
    ipLorentz D eps (x + y) z = ipLorentz D eps x z + ipLorentz D eps y z := by
  unfold ipLorentz
  rw [ip_add_left, add_apply, right_distrib, mul_add_l]
  exact sub_pair_split _ _ _ _

theorem ipLorentz_add_right {F : Type} [OrdField F] (D : Nat) (eps : F)
    (x y z : Pt F) :
    ipLorentz D eps x (y + z) = ipLorentz D eps x y + ipLorentz D eps x z := by
  rw [ipLorentz_comm, ipLorentz_add_left, ipLorentz_comm D eps x y,
      ipLorentz_comm D eps x z]

theorem ipLorentz_neg_left {F : Type} [OrdField F] (D : Nat) (eps : F)
    (x z : Pt F) :
    ipLorentz D eps (-(x : Pt F)) z = -(ipLorentz D eps x z) := by
  unfold ipLorentz
  rw [ip_neg_left, neg_apply, neg_mul, mul_neg_l]
  fieldac

theorem ipLorentz_neg_right {F : Type} [OrdField F] (D : Nat) (eps : F)
    (x z : Pt F) :
    ipLorentz D eps x (-(z : Pt F)) = -(ipLorentz D eps x z) := by
  rw [ipLorentz_comm, ipLorentz_neg_left, ipLorentz_comm D eps z x]

theorem ipLorentz_sub_left {F : Type} [OrdField F] (D : Nat) (eps : F)
    (x y z : Pt F) :
    ipLorentz D eps (x - y) z = ipLorentz D eps x z - ipLorentz D eps y z := by
  have h1 : x - y = x + (-(y : Pt F)) := by
    funext i
    rw [sub_apply, add_apply, neg_apply, OrdField.sub_eq]
  rw [h1, ipLorentz_add_left, ipLorentz_neg_left, OrdField.sub_eq]

theorem ipLorentz_sub_right {F : Type} [OrdField F] (D : Nat) (eps : F)
    (x y z : Pt F) :
    ipLorentz D eps x (y - z) = ipLorentz D eps x y - ipLorentz D eps x z := by
  rw [ipLorentz_comm, ipLorentz_sub_left, ipLorentz_comm D eps y x,
      ipLorentz_comm D eps z x]

theorem ipLorentz_zero_left {F : Type} [OrdField F] (D : Nat) (eps : F)
    (y : Pt F) :
    ipLorentz D eps (0 : Pt F) y = 0 := by
  have h1 : ipLorentz D eps (0 : Pt F) y + ipLorentz D eps (0 : Pt F) y
      = ipLorentz D eps (0 + (0 : Pt F)) y :=
    (ipLorentz_add_left D eps 0 0 y).symm
  rw [pt_add_zero] at h1
  have h2 : ipLorentz D eps (0 : Pt F) y + 0
      = ipLorentz D eps (0 : Pt F) y := add_zero _
  exact add_eq_of_add_eq (ipLorentz D eps (0 : Pt F) y)
    (ipLorentz D eps (0 : Pt F) y) 0 (by rw [h1, h2])

theorem ipLorentz_zero_right {F : Type} [OrdField F] (D : Nat) (eps : F)
    (x : Pt F) :
    ipLorentz D eps x (0 : Pt F) = 0 := by
  rw [ipLorentz_comm, ipLorentz_zero_left]

/-- The ε-quadratic form of a lifted point. -/
def nsqL {F : Type} [OrdField F] (D : Nat) (eps : F) (x : Pt F) : F :=
  ipLorentz D eps x x

theorem nsqL_sub {F : Type} [OrdField F] (D : Nat) (eps : F) (x y : Pt F) :
    nsqL D eps (x - y)
      = nsqL D eps x - (ipLorentz D eps x y + ipLorentz D eps x y)
        + nsqL D eps y := by
  unfold nsqL
  rw [ipLorentz_sub_left, ipLorentz_sub_right, ipLorentz_sub_right,
      ipLorentz_comm D eps y x]
  exact sub_sub_eq (ipLorentz D eps x x) (ipLorentz D eps x y)
    (ipLorentz D eps y y)

theorem nsqL_zero {F : Type} [OrdField F] (D : Nat) (eps : F) :
    nsqL D eps (0 : Pt F) = 0 := ipLorentz_zero_left D eps 0

/-! ## The Lorentz halfspace calculus (Theorem 1, verbatim) -/

/-- Membership in the ε-bisector halfspace `H+_ε(a, b)`. -/
def HalfL {F : Type} [OrdField F] (D : Nat) (eps : F) (a b x : Pt F) : Prop :=
  nsqL D eps b - nsqL D eps a
    ≤ ipLorentz D eps (b - a) x + ipLorentz D eps (b - a) x

/-- The ε-halfspace slack of the pair `(z_i, z_j)` tested at `x`: the
amount by which the Lorentz pair inequality holds. -/
def QL {F : Type} [OrdField F] (D : Nat) (eps : F) (Z : List (Pt F))
    (x : Pt F) (i j : Nat) : F :=
  ipLorentz D eps (Z.getD j dfltPt - Z.getD i dfltPt) x
    + ipLorentz D eps (Z.getD j dfltPt - Z.getD i dfltPt) x
    - (nsqL D eps (Z.getD j dfltPt) - nsqL D eps (Z.getD i dfltPt))

theorem QL_split {F : Type} [OrdField F] (D : Nat) (eps : F)
    (Z : List (Pt F)) (x : Pt F) (i m j : Nat) :
    QL D eps Z x i j = QL D eps Z x i m + QL D eps Z x m j := by
  have h1 : Z.getD j dfltPt - Z.getD i dfltPt
      = (Z.getD m dfltPt - Z.getD i dfltPt)
        + (Z.getD j dfltPt - Z.getD m dfltPt) := by
    rw [vsub_split (Z.getD j dfltPt) (Z.getD m dfltPt) (Z.getD i dfltPt),
        pt_add_comm]
  have h2 : nsqL D eps (Z.getD j dfltPt) - nsqL D eps (Z.getD i dfltPt)
      = (nsqL D eps (Z.getD m dfltPt) - nsqL D eps (Z.getD i dfltPt))
        + (nsqL D eps (Z.getD j dfltPt) - nsqL D eps (Z.getD m dfltPt)) :=
    sub_split3 _ _ _
  unfold QL
  rw [h1, ipLorentz_add_left, h2]
  rw [add_shuffle (ipLorentz D eps (Z.getD m dfltPt - Z.getD i dfltPt) x)
    (ipLorentz D eps (Z.getD j dfltPt - Z.getD m dfltPt) x)
    (ipLorentz D eps (Z.getD m dfltPt - Z.getD i dfltPt) x)
    (ipLorentz D eps (Z.getD j dfltPt - Z.getD m dfltPt) x)]
  exact sub_pair_split _ _ _ _

theorem QL_self {F : Type} [OrdField F] (D : Nat) (eps : F)
    (Z : List (Pt F)) (x : Pt F) (i : Nat) :
    QL D eps Z x i i = 0 := by
  have h1 : Z.getD i dfltPt - Z.getD i dfltPt = (0 : Pt F) := pt_sub_self _
  have h2 : nsqL D eps (Z.getD i dfltPt) - nsqL D eps (Z.getD i dfltPt) = 0 :=
    sub_self _
  unfold QL
  rw [h1, ipLorentz_zero_left, h2, add_zero, sub_zero]

theorem QL_nonneg {F : Type} [OrdField F] (D : Nat) (eps : F)
    (Z : List (Pt F)) (x : Pt F) (k : Nat)
    (hadj : ∀ i, i + 1 < k → 0 ≤ QL D eps Z x i (i + 1)) :
    ∀ i j, i ≤ j → j < k → 0 ≤ QL D eps Z x i j := by
  have main : ∀ n i, i + n < k → 0 ≤ QL D eps Z x i (i + n) := by
    intro n
    induction n with
    | zero =>
      intro i _
      rw [Nat.add_zero, QL_self D eps Z x i]
      exact OrdField.le_refl 0
    | succ m ih =>
      intro i hi
      have h1 : QL D eps Z x i (i + (m + 1))
          = QL D eps Z x i (i + m) + QL D eps Z x (i + m) (i + (m + 1)) :=
        QL_split D eps Z x i (i + m) (i + (m + 1))
      rw [h1]
      have h2 : 0 ≤ QL D eps Z x i (i + m) := ih i (by omega)
      have h3 : 0 ≤ QL D eps Z x (i + m) (i + (m + 1)) :=
        hadj (i + m) (by omega)
      have h4 := add_le_add h2 h3
      rw [OrdField.zero_add] at h4
      exact h4
  intro i j hij hjk
  have heq : i + (j - i) = j := by omega
  have h := main (j - i) i (by omega)
  rw [heq] at h
  exact h

/-- **Theorem 1 (Lorentz halfspace collapse).** A point `x` satisfies all
pair ε-halfspaces of the first `k` points of `Z` if and only if it
satisfies the adjacent-pair ε-halfspaces; the proof is the telescoping of
`QL`, verbatim from the Euclidean case. -/
theorem lorentz_halfspace_collapse {F : Type} [OrdField F] (D : Nat)
    (eps : F) (Z : List (Pt F)) (x : Pt F) (k : Nat) (hk : k ≤ Z.length) :
    (∀ i j, i < j → j < k →
        HalfL D eps (Z.getD i dfltPt) (Z.getD j dfltPt) x)
      ↔ (∀ i, i + 1 < k →
          HalfL D eps (Z.getD i dfltPt) (Z.getD (i + 1) dfltPt) x) := by
  constructor
  · intro h i hi
    exact h i (i + 1) (Nat.lt_succ_self i) hi
  · intro h i j _ hjk
    have hadj : ∀ i, i + 1 < k → 0 ≤ QL D eps Z x i (i + 1) :=
      fun i hi => sub_nonneg_of_le (h i hi)
    have hq := QL_nonneg D eps Z x k hadj i j (by omega) hjk
    exact le_of_sub_nonneg hq

/-- **Theorem 1 (Lorentz bisector identity).** The pair condition for
`(a, b)` tested at `x` is exactly the ε-bisector-halfspace inequality. -/
theorem bisector_identityL {F : Type} [OrdField F] (D : Nat) (eps : F)
    (a b x : Pt F) :
    (nsqL D eps (b - x) ≤ nsqL D eps (a - x))
      ↔ (nsqL D eps b - nsqL D eps a
          ≤ ipLorentz D eps (b - a) x + ipLorentz D eps (b - a) x) := by
  have key : nsqL D eps (b - x) - nsqL D eps (a - x)
      = nsqL D eps b - nsqL D eps a
        - (ipLorentz D eps (b - a) x + ipLorentz D eps (b - a) x) := by
    rw [nsqL_sub D eps b x, nsqL_sub D eps a x,
        ipLorentz_sub_left D eps b a x]
    exact bis_key (nsqL D eps b) (nsqL D eps a) (ipLorentz D eps b x)
      (ipLorentz D eps a x) (nsqL D eps x)
  constructor
  · intro h
    have h0 : nsqL D eps (b - x) - nsqL D eps (a - x) ≤ 0 :=
      sub_nonpos_of_le h
    rw [key] at h0
    exact le_of_sub_nonpos h0
  · intro h
    have h0 : nsqL D eps b - nsqL D eps a
        - (ipLorentz D eps (b - a) x + ipLorentz D eps (b - a) x) ≤ 0 :=
      sub_nonpos_of_le h
    rw [← key] at h0
    exact le_of_sub_nonpos h0

/-- Vertex-ε-self-approaching: for all `i < j < k`, the ε-quadratic form of
`z_j − z_k` is at most that of `z_i − z_k`. -/
def SAvL {F : Type} [OrdField F] (D : Nat) (eps : F) (Z : List (Pt F)) : Prop :=
  ∀ i j k : Nat, i < j → j < k → k < Z.length →
    nsqL D eps (Z.getD j dfltPt - Z.getD k dfltPt)
      ≤ nsqL D eps (Z.getD i dfltPt - Z.getD k dfltPt)

/-- ε-quadratic forms of distances from `q` to the points of `Z` are
non-increasing along `Z`. -/
def NonIncrSqL {F : Type} [OrdField F] (D : Nat) (eps : F) (q : Pt F)
    (Z : List (Pt F)) : Prop :=
  ∀ i j : Nat, i < j → j < Z.length →
    nsqL D eps (Z.getD j dfltPt - q)
      ≤ nsqL D eps (Z.getD i dfltPt - q)

/-- **Theorem 1 (Lorentz append rule).** Appending `q` preserves vertex
ε-self-approachingness if and only if the prefix is vertex-ε-self-
approaching and the `k - 1` adjacent-pair ε-halfspace tests at `q` hold,
where `k` is the length of the prefix; verbatim from the Euclidean case. -/
theorem lorentz_append_rule {F : Type} [OrdField F] (D : Nat) (eps : F)
    (L : List (Pt F)) (q : Pt F) :
    SAvL D eps (L ++ [q]) ↔ SAvL D eps L
      ∧ ∀ i, i + 1 < L.length →
          HalfL D eps (L.getD i dfltPt) (L.getD (i + 1) dfltPt) q := by
  have core : SAvL D eps (L ++ [q]) ↔ SAvL D eps L ∧ NonIncrSqL D eps q L := by
    constructor
    · intro h
      constructor
      · intro i j k hi hj hk
        have h' := h i j k hi hj (by rw [len_snoc]; omega)
        rw [getD_snoc_left (show i < L.length by omega),
            getD_snoc_left (show j < L.length by omega),
            getD_snoc_left (show k < L.length by omega)] at h'
        exact h'
      · intro i j hi hj
        have h' := h i j L.length hi hj (by rw [len_snoc]; omega)
        rw [getD_snoc_last, getD_snoc_left (show i < L.length by omega),
            getD_snoc_left (show j < L.length by omega)] at h'
        exact h'
    · intro h
      rcases h with ⟨hL, hq⟩
      intro i j k hi hj hk
      rcases Nat.lt_or_ge k L.length with hk' | hk'
      · rw [getD_snoc_left (show i < L.length by omega),
          getD_snoc_left (show j < L.length by omega),
          getD_snoc_left (show k < L.length by omega)]
        exact hL i j k hi hj hk'
      · rw [len_snoc] at hk
        have hke : k = L.length := by omega
        rw [hke, getD_snoc_last, getD_snoc_left (show i < L.length by omega),
            getD_snoc_left (show j < L.length by omega)]
        exact hq i j hi (by omega)
  have hpair : NonIncrSqL D eps q L ↔ ∀ i j, i < j → j < L.length →
      HalfL D eps (L.getD i dfltPt) (L.getD j dfltPt) q := by
    constructor
    · intro h i j hi hj
      exact (bisector_identityL D eps (L.getD i dfltPt) (L.getD j dfltPt) q).mp
        (h i j hi hj)
    · intro h i j hi hj
      exact (bisector_identityL D eps (L.getD i dfltPt) (L.getD j dfltPt) q).mpr
        (h i j hi hj)
  have hcol : (∀ i j, i < j → j < L.length →
      HalfL D eps (L.getD i dfltPt) (L.getD j dfltPt) q)
      ↔ (∀ i, i + 1 < L.length →
          HalfL D eps (L.getD i dfltPt) (L.getD (i + 1) dfltPt) q) :=
    lorentz_halfspace_collapse D eps L q L.length (Nat.le_refl L.length)
  rw [core, hpair, hcol]

/-! ## The algebraic lattice-reduction predicate -/

/-- Canonical embedding of `Fin (D + 1) → F` into points: the coordinates
`0, …, D` are copied, all further coordinates are zero. -/
def toPt {F : Type} [OrdField F] {D : Nat} (u : Fin (D + 1) → F) : Pt F :=
  fun i => if h : i < D + 1 then u ⟨i, h⟩ else 0

/-- Algebraic lattice reduction in the ε-indefinite form: `v` reduces `u`
iff the ε-quadratic form strictly decreases along `u − v`, equivalently
`ipLorentz v v < ipLorentz u v + ipLorentz u v`.  The predicate uses only
`ipLorentz`: no norm, no angle, no transcendental function. -/
def IsLorentzReduced {F : Type} [OrdField F] {D : Nat} (eps : F)
    (u v : Fin (D + 1) → F) : Prop :=
  ¬ (ipLorentz D eps (toPt u) (toPt v) + ipLorentz D eps (toPt u) (toPt v)
      ≤ ipLorentz D eps (toPt v) (toPt v))

/-- The reduction predicate in difference form: the ε-quadratic form of
`u − v` is strictly smaller than that of `u`. -/
theorem isLorentzReduced_iff {F : Type} [OrdField F] {D : Nat} (eps : F)
    (u v : Fin (D + 1) → F) :
    IsLorentzReduced eps u v ↔
      ¬ (nsqL D eps (toPt u) ≤ nsqL D eps (toPt u - toPt v)) := by
  have e : nsqL D eps (toPt u - toPt v)
      = nsqL D eps (toPt u)
        + (nsqL D eps (toPt v)
          - (ipLorentz D eps (toPt u) (toPt v)
            + ipLorentz D eps (toPt u) (toPt v))) := by
    rw [nsqL_sub D eps (toPt u) (toPt v)]
    lnorm
    ac_rfl
  constructor
  · intro h hcontra
    apply h
    rw [e] at hcontra
    exact le_of_sub_nonneg (nonneg_of_le_add_self _ _ hcontra)
  · intro h hcontra
    apply h
    rw [e]
    exact le_of_sub_nonneg
      (by rw [add_sub_cancel_left]; exact sub_nonneg_of_le hcontra)

/-- At `eps = 0` the predicate is exactly Euclidean shortening:
`v` reduces `u` iff `‖u − v‖² < ‖u‖²`. -/
theorem isLorentzReduced_zero {F : Type} [OrdField F] {D : Nat}
    (u v : Fin (D + 1) → F) :
    IsLorentzReduced 0 u v ↔
      ¬ (nsq D (toPt u) ≤ nsq D (toPt u - toPt v)) := by
  rw [isLorentzReduced_iff]
  unfold nsqL nsq
  simp only [ipLorentz_zero]

/-! ## The ε-bridge and the algebraic soundness lemmas -/

/-- **Euclidean content of the halfspace slack.** The Euclidean slack of
the pair `(z_i, z_j)` tested at `x` is exactly the drop of the squared
distance from `z_i` to `x` down to the distance from `z_j` to `x`. -/
theorem Qsl_eq_nsq {F : Type} [OrdField F] (D : Nat) (Z : List (Pt F))
    (x : Pt F) (i j : Nat) :
    Qsl D Z x i j
      = nsq D (Z.getD i dfltPt - x) - nsq D (Z.getD j dfltPt - x) := by
  have key : nsq D (Z.getD i dfltPt - x) - nsq D (Z.getD j dfltPt - x)
      = nsq D (Z.getD i dfltPt) - nsq D (Z.getD j dfltPt)
        - (ip D (Z.getD i dfltPt) x - ip D (Z.getD j dfltPt) x
          + (ip D (Z.getD i dfltPt) x - ip D (Z.getD j dfltPt) x)) := by
    rw [nsq_sub D (Z.getD i dfltPt) x, nsq_sub D (Z.getD j dfltPt) x]
    exact bis_key (nsq D (Z.getD i dfltPt)) (nsq D (Z.getD j dfltPt))
      (ip D (Z.getD i dfltPt) x) (ip D (Z.getD j dfltPt) x) (nsq D x)
  unfold Qsl
  rw [key, ip_sub_left D (Z.getD j dfltPt) (Z.getD i dfltPt) x]
  lnorm
  rw [perm6 (ip D (Z.getD j dfltPt) x) (-(ip D (Z.getD i dfltPt) x))
      (-(nsq D (Z.getD j dfltPt))) (nsq D (Z.getD i dfltPt))]

/-- Product expansion of the ε-correction factor. -/
theorem corr_expand {F : Type} [OrdField F] (a b c : F) :
    (a - b) * (c + c - b - a)
      = (a * c + a * c - (b * c + b * c)) - (a * a - b * b) := by
  have e0 : c + c - b - a = c + c - a - b := by
    rw [OrdField.sub_eq (c + c) b, OrdField.sub_eq ((c + c) + -(b)) a,
        OrdField.add_assoc (c + c) (-(b)) (-(a)),
        OrdField.sub_eq (c + c) a, OrdField.sub_eq ((c + c) + -(a)) b,
        OrdField.add_assoc (c + c) (-(a)) (-(b)),
        OrdField.add_comm (-(b)) (-(a))]
  have e1 : c + c - a - b = (c + c) - (a + b) := by lnorm
  rw [e0, e1, mul_sub, ← sub_sq, mul_add_l, sub_mul]
  rw [sub_pair_split (a * c) (b * c) (a * c) (b * c)]

/-- The ε-correction in distributed form. -/
theorem corr_factor {F : Type} [OrdField F] (eps a b c : F) :
    eps * ((a - b) * (c + c - b - a))
      = (eps * (a * c) + eps * (a * c) - (eps * (b * c) + eps * (b * c)))
        - (eps * (a * a) - eps * (b * b)) := by
  rw [corr_expand]
  have d1 : eps * ((a * c + a * c - (b * c + b * c)) - (a * a - b * b))
      = eps * (a * c + a * c - (b * c + b * c)) - eps * (a * a - b * b) :=
    mul_sub _ _ _
  have d2 : eps * (a * c + a * c - (b * c + b * c))
      = eps * (a * c + a * c) - eps * (b * c + b * c) := mul_sub _ _ _
  have d3 : eps * (a * c + a * c) = eps * (a * c) + eps * (a * c) :=
    mul_add_l _ _ _
  have d4 : eps * (b * c + b * c) = eps * (b * c) + eps * (b * c) :=
    mul_add_l _ _ _
  have d5 : eps * (a * a - b * b) = eps * (a * a) - eps * (b * b) :=
    mul_sub _ _ _
  rw [d1, d2, d3, d4, d5]

/-- **The ε-bridge identity.** The Euclidean halfspace slack equals the
Lorentz slack plus the explicit correction
`ε · (τ_j − τ_i) · (2τ_x − τ_i − τ_j)`, where `τ_p` is the time coordinate
(index `D`) of `z_p` and `τ_x` that of `x`. -/
theorem QL_Qsl {F : Type} [OrdField F] (D : Nat) (eps : F) (Z : List (Pt F))
    (x : Pt F) (i j : Nat) :
    Qsl D Z x i j = QL D eps Z x i j
      + eps * (((Z.getD j dfltPt) D - (Z.getD i dfltPt) D)
        * (x D + x D - (Z.getD i dfltPt) D - (Z.getD j dfltPt) D)) := by
  have key : QL D eps Z x i j = Qsl D Z x i j
      - ((eps * ((Z.getD j dfltPt) D * x D)
            + eps * ((Z.getD j dfltPt) D * x D)
            - (eps * ((Z.getD i dfltPt) D * x D)
              + eps * ((Z.getD i dfltPt) D * x D)))
          - (eps * ((Z.getD j dfltPt) D * (Z.getD j dfltPt) D)
              - eps * ((Z.getD i dfltPt) D * (Z.getD i dfltPt) D))) := by
    unfold Qsl QL nsqL nsq ipLorentz
    rw [sub_apply, sub_mul, mul_sub]
    lnorm
    ac_rfl
  rw [key, corr_factor]
  rw [OrdField.sub_eq, add_neg_neg]

/-- Time coordinates along a forward trajectory are non-decreasing. -/
theorem tau_chain {F : Type} [OrdField F] (D : Nat) (Z : List (Pt F))
    (k : Nat)
    (hmon : ∀ i, i + 1 < k →
      (Z.getD i dfltPt) D ≤ (Z.getD (i + 1) dfltPt) D) :
    ∀ n i, i + n < k → (Z.getD i dfltPt) D ≤ (Z.getD (i + n) dfltPt) D := by
  intro n
  induction n with
  | zero =>
    intro i _
    rw [Nat.add_zero]
    exact OrdField.le_refl _
  | succ m ih =>
    intro i hi
    have h1 := ih i (by omega)
    have h2 := hmon (i + m) (by omega)
    have hidx : i + m + 1 = i + (m + 1) := by omega
    rw [hidx] at h2
    exact Trans.trans h1 h2

/-- **Algebraic soundness (the ε-budget).** If a lifted trajectory
satisfies the adjacent Lorentz halfspace inequalities, with time
coordinates `0 ≤ τ_0 ≤ τ_1 ≤ … ≤ τ_{k-1} ≤ τ_H` and `0 ≤ τ_x ≤ τ_H`,
then the global cumulative Euclidean norm regression across the whole
trajectory is bounded by the explicit polynomial `ε · τ_H · (τ_H + τ_H)`
in `ε` and `τ_H`: for all `i ≤ j < k`,
`‖z_j − x‖² ≤ ‖z_i − x‖² + ε τ_H (2τ_H)`. -/
theorem lorentz_soundness {F : Type} [OrdField F] (D : Nat) (eps : F)
    (Z : List (Pt F)) (x : Pt F) (k : Nat) (hk : k ≤ Z.length)
    (tauH : F) (hT0 : 0 ≤ tauH)
    (hti : ∀ i, i < k → 0 ≤ (Z.getD i dfltPt) D)
    (htH : ∀ i, i < k → (Z.getD i dfltPt) D ≤ tauH)
    (hmon : ∀ i, i + 1 < k →
      (Z.getD i dfltPt) D ≤ (Z.getD (i + 1) dfltPt) D)
    (hx0 : 0 ≤ x D) (hxH : x D ≤ tauH) (hE : 0 ≤ eps)
    (hadj : ∀ i, i + 1 < k → 0 ≤ QL D eps Z x i (i + 1)) :
    ∀ i j, i ≤ j → j < k →
      nsq D (Z.getD j dfltPt - x)
        ≤ nsq D (Z.getD i dfltPt - x) + eps * (tauH * (tauH + tauH)) := by
  intro i j hij hjk
  have hQLij : 0 ≤ QL D eps Z x i j :=
    QL_nonneg D eps Z x k hadj i j hij hjk
  have hu0 : 0 ≤ (Z.getD j dfltPt) D - (Z.getD i dfltPt) D := by
    have h1 := tau_chain D Z k hmon (j - i) i (by omega)
    have heq : i + (j - i) = j := by omega
    rw [heq] at h1
    exact sub_nonneg_of_le h1
  have huH : (Z.getD j dfltPt) D - (Z.getD i dfltPt) D ≤ tauH := by
    have s1 : (Z.getD j dfltPt) D - (Z.getD i dfltPt) D
        ≤ (Z.getD j dfltPt) D :=
      sub_le_of_nonneg (hti i (by omega))
    exact Trans.trans s1 (htH j (by omega))
  have hv : -(tauH + tauH)
      ≤ x D + x D - (Z.getD i dfltPt) D - (Z.getD j dfltPt) D := by
    have hvpos : 0 ≤ (x D + x D - (Z.getD i dfltPt) D - (Z.getD j dfltPt) D)
        + (tauH + tauH) := by
      have e : (x D + x D - (Z.getD i dfltPt) D - (Z.getD j dfltPt) D)
          + (tauH + tauH)
          = (x D + x D)
            + ((tauH - (Z.getD i dfltPt) D) + (tauH - (Z.getD j dfltPt) D)) := by
        lnorm
        ac_rfl
      rw [e]
      have h := add_le_add (add_le_add hx0 hx0)
        (add_le_add (sub_nonneg_of_le (htH i (by omega)))
          (sub_nonneg_of_le (htH j (by omega))))
      rw [OrdField.zero_add, OrdField.zero_add] at h
      exact h
    have e2 : (x D + x D - (Z.getD i dfltPt) D - (Z.getD j dfltPt) D)
        - (-(tauH + tauH))
        = (x D + x D - (Z.getD i dfltPt) D - (Z.getD j dfltPt) D)
          + (tauH + tauH) := by
      rw [OrdField.sub_eq, OrdField.neg_neg]
    exact le_of_sub_nonneg (by rw [e2]; exact hvpos)
  have h2T : 0 ≤ tauH + tauH := by
    have h := add_le_add hT0 hT0
    rw [OrdField.zero_add] at h
    exact h
  have m1 : ((Z.getD j dfltPt) D - (Z.getD i dfltPt) D) * (tauH + tauH)
      ≤ tauH * (tauH + tauH) := mul_le_mul_right huH h2T
  have m2 : (tauH + tauH) * ((Z.getD j dfltPt) D - (Z.getD i dfltPt) D)
      ≤ (tauH + tauH) * tauH := by
    rw [OrdField.mul_comm (tauH + tauH) ((Z.getD j dfltPt) D - (Z.getD i dfltPt) D),
        OrdField.mul_comm (tauH + tauH) tauH]
    exact m1
  have m3 : -((tauH + tauH) * tauH)
      ≤ -((tauH + tauH) * ((Z.getD j dfltPt) D - (Z.getD i dfltPt) D)) :=
    neg_le_neg m2
  have s1 : -((tauH + tauH) * ((Z.getD j dfltPt) D - (Z.getD i dfltPt) D))
      ≤ (x D + x D - (Z.getD i dfltPt) D - (Z.getD j dfltPt) D)
        * ((Z.getD j dfltPt) D - (Z.getD i dfltPt) D) := by
    rw [← neg_mul (tauH + tauH)
        ((Z.getD j dfltPt) D - (Z.getD i dfltPt) D)]
    exact mul_le_mul_right hv hu0
  have hprod : -((tauH + tauH) * tauH)
      ≤ ((Z.getD j dfltPt) D - (Z.getD i dfltPt) D)
        * (x D + x D - (Z.getD i dfltPt) D - (Z.getD j dfltPt) D) := by
    rw [OrdField.mul_comm ((Z.getD j dfltPt) D - (Z.getD i dfltPt) D)
        (x D + x D - (Z.getD i dfltPt) D - (Z.getD j dfltPt) D)]
    exact Trans.trans m3 s1
  have hEprod : eps * (-((tauH + tauH) * tauH))
      ≤ eps * (((Z.getD j dfltPt) D - (Z.getD i dfltPt) D)
        * (x D + x D - (Z.getD i dfltPt) D - (Z.getD j dfltPt) D)) := by
    rw [OrdField.mul_comm eps (-((tauH + tauH) * tauH)),
        OrdField.mul_comm eps (((Z.getD j dfltPt) D - (Z.getD i dfltPt) D)
          * (x D + x D - (Z.getD i dfltPt) D - (Z.getD j dfltPt) D))]
    exact mul_le_mul_right hprod hE
  have hQsl : eps * (-((tauH + tauH) * tauH)) ≤ Qsl D Z x i j := by
    rw [QL_Qsl]
    have hsum : (0 : F)
        + eps * (-((tauH + tauH) * tauH))
        ≤ QL D eps Z x i j
          + eps * (((Z.getD j dfltPt) D - (Z.getD i dfltPt) D)
            * (x D + x D - (Z.getD i dfltPt) D - (Z.getD j dfltPt) D)) :=
      add_le_add hQLij hEprod
    rw [OrdField.zero_add] at hsum
    exact hsum
  have hEdef : eps * (-((tauH + tauH) * tauH))
      = -(eps * (tauH * (tauH + tauH))) := by
    rw [OrdField.mul_comm (tauH + tauH) tauH, mul_neg_l]
  have hQsl' : -(eps * (tauH * (tauH + tauH))) ≤ Qsl D Z x i j := by
    rw [← hEdef]
    exact hQsl
  have hneg : -(Qsl D Z x i j) ≤ eps * (tauH * (tauH + tauH)) := by
    have h := neg_le_neg hQsl'
    rw [OrdField.neg_neg] at h
    exact h
  have hzj : nsq D (Z.getD j dfltPt - x)
      = nsq D (Z.getD i dfltPt - x) - Qsl D Z x i j := by
    rw [Qsl_eq_nsq, OrdField.sub_eq, OrdField.sub_eq, neg_add_dist,
      OrdField.neg_neg, neg_add_sub2]
  rw [hzj]
  have hfinal : nsq D (Z.getD i dfltPt - x) - Qsl D Z x i j
      ≤ nsq D (Z.getD i dfltPt - x) + eps * (tauH * (tauH + tauH)) := by
    have e : nsq D (Z.getD i dfltPt - x) - Qsl D Z x i j
        = nsq D (Z.getD i dfltPt - x) + (-(Qsl D Z x i j)) := by
      rw [OrdField.sub_eq]
    rw [e]
    exact add_le_add (OrdField.le_refl _) hneg
  exact hfinal

/-- **Algebraic soundness (future-target exactness).** If additionally
the target's time coordinate is beyond the whole trajectory
(`τ_H ≤ τ_x`), the Euclidean norm regression is exactly zero: the
squared distance to the target is non-increasing along the entire
trajectory. -/
theorem lorentz_future_monotone {F : Type} [OrdField F] (D : Nat)
    (eps : F) (Z : List (Pt F)) (x : Pt F) (k : Nat)
    (hk : k ≤ Z.length) (tauH : F) (hT0 : 0 ≤ tauH)
    (hti : ∀ i, i < k → 0 ≤ (Z.getD i dfltPt) D)
    (htH : ∀ i, i < k → (Z.getD i dfltPt) D ≤ tauH)
    (hmon : ∀ i, i + 1 < k →
      (Z.getD i dfltPt) D ≤ (Z.getD (i + 1) dfltPt) D)
    (hxt : tauH ≤ x D) (hE : 0 ≤ eps)
    (hadj : ∀ i, i + 1 < k → 0 ≤ QL D eps Z x i (i + 1)) :
    ∀ i j, i ≤ j → j < k →
      nsq D (Z.getD j dfltPt - x) ≤ nsq D (Z.getD i dfltPt - x) := by
  intro i j hij hjk
  have hQLij : 0 ≤ QL D eps Z x i j :=
    QL_nonneg D eps Z x k hadj i j hij hjk
  have hu0 : 0 ≤ (Z.getD j dfltPt) D - (Z.getD i dfltPt) D := by
    have h1 := tau_chain D Z k hmon (j - i) i (by omega)
    have heq : i + (j - i) = j := by omega
    rw [heq] at h1
    exact sub_nonneg_of_le h1
  have hv0 : 0 ≤ x D + x D - (Z.getD i dfltPt) D - (Z.getD j dfltPt) D := by
    have h1 : (Z.getD i dfltPt) D + (Z.getD j dfltPt) D ≤ tauH + tauH :=
      add_le_add (htH i (by omega)) (htH j (by omega))
    have h2 : tauH + tauH ≤ x D + x D := add_le_add hxt hxt
    have e : x D + x D - (Z.getD i dfltPt) D - (Z.getD j dfltPt) D
        = (x D + x D)
          - ((Z.getD i dfltPt) D + (Z.getD j dfltPt) D) := by
      lnorm
    rw [e]
    exact sub_nonneg_of_le (Trans.trans h1 h2)
  have hprod : 0 ≤ ((Z.getD j dfltPt) D - (Z.getD i dfltPt) D)
      * (x D + x D - (Z.getD i dfltPt) D - (Z.getD j dfltPt) D) :=
    mul_nonneg hu0 hv0
  have hQsl : 0 ≤ Qsl D Z x i j := by
    rw [QL_Qsl]
    have hsum : (0 : F) + (0 : F)
        ≤ QL D eps Z x i j
          + eps * (((Z.getD j dfltPt) D - (Z.getD i dfltPt) D)
            * (x D + x D - (Z.getD i dfltPt) D - (Z.getD j dfltPt) D)) :=
      add_le_add hQLij (mul_nonneg hE hprod)
    rw [OrdField.zero_add] at hsum
    exact hsum
  have h4 : 0 ≤ nsq D (Z.getD i dfltPt - x)
      - nsq D (Z.getD j dfltPt - x) := by
    rw [← Qsl_eq_nsq D Z x i j]
    exact hQsl
  exact le_of_sub_nonneg h4

/-! ## Axiom checks -/

#print axioms ipLorentz_comm
#print axioms ipLorentz_add_left
#print axioms nsqL_sub
#print axioms QL_split
#print axioms QL_nonneg
#print axioms lorentz_halfspace_collapse
#print axioms bisector_identityL
#print axioms lorentz_append_rule
#print axioms isLorentzReduced_iff
#print axioms isLorentzReduced_zero
#print axioms Qsl_eq_nsq
#print axioms corr_expand
#print axioms corr_factor
#print axioms QL_Qsl
#print axioms tau_chain
#print axioms lorentz_soundness
#print axioms lorentz_future_monotone
