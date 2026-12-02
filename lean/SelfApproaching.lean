/-
SelfApproaching.lean — machine-checked proofs for
"A Halfspace Calculus for Self-Approaching Sequences:
Incremental Verification, Metric-Independent Collapse, and Sharp
Acute-Turn Relaxations".

Lean 4.37.0-rc1, core libraries only (no Mathlib, no external packages).
Check with:  lean SelfApproaching.lean
The file must elaborate with no errors and no warnings.

Design. The development is parameterized by an abstract ordered field with
a square-root operation, the class OrdField below. Its fields are exactly
the usual ordered-field laws (ring, order, division, no zero divisors)
together with the two square-root laws; all of them are theorems of the
real numbers, so every statement in this file specializes to Euclidean
space over ℝ (and to any ordered field in which nonnegative elements have
square roots). Points are functions ℕ → F; the ambient dimension D enters
only through the inner product, a sum over List.range D. Chain positions
are accessed with the total function List.getD (out-of-range positions
give the origin); bridge lemmas connect it to indexed access. Square
roots appear only as sqr (nsq D x), the norm; no other analytic fact is
used anywhere.

Strict order statements are spelled ¬ (b ≤ a); for an ordered field this
is exactly a < b.
-/

import Init.Tactics

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Ordered fields with a square root, as an interface -/

/-- An ordered field with a square-root operation. The fields of this class
are precisely the ordered-field laws (ring, order, division, no zero
divisors) plus the two square-root laws; all of them are theorems of ℝ. -/
class OrdField (F : Type) extends
    Add F, Sub F, Neg F, Mul F, Inv F, Div F, Zero F, One F, LE F where
  /-- Ring laws. -/
  protected add_assoc : ∀ a b c : F, a + b + c = a + (b + c)
  protected add_comm : ∀ a b : F, a + b = b + a
  protected zero_add : ∀ a : F, 0 + a = a
  protected neg_add_cancel : ∀ a : F, -a + a = 0
  protected mul_assoc : ∀ a b c : F, a * b * c = a * (b * c)
  protected mul_comm : ∀ a b : F, a * b = b * a
  protected one_mul : ∀ a : F, 1 * a = a
  protected mul_zero : ∀ a : F, a * 0 = 0
  protected add_mul : ∀ a b c : F, a * (b + c) = a * b + a * c
  protected sub_eq : ∀ a b : F, a - b = a + -b
  protected neg_neg : ∀ a : F, -(-a) = a
  protected mul_neg : ∀ a b : F, a * -b = -(a * b)
  protected mul_eq_zero : ∀ a b : F, a * b = 0 → a = 0 ∨ b = 0
  /-- Division laws. -/
  protected inv_mul_cancel : ∀ a : F, a ≠ 0 → a⁻¹ * a = 1
  protected inv_zero : (0 : F)⁻¹ = 0
  protected div_eq : ∀ a b : F, a / b = a * b⁻¹
  /-- Order laws. -/
  protected le_refl : ∀ a : F, a ≤ a
  protected le_trans : ∀ a b c : F, a ≤ b → b ≤ c → a ≤ c
  protected le_antisymm : ∀ a b : F, a ≤ b → b ≤ a → a = b
  protected le_total : ∀ a b : F, a ≤ b ∨ b ≤ a
  protected add_le_add_left : ∀ a b c : F, a ≤ b → c + a ≤ c + b
  protected mul_le_mul_left : ∀ a b c : F, a ≤ b → 0 ≤ c → c * a ≤ c * b
  protected zero_le_one : (0 : F) ≤ 1
  protected zero_ne_one : (0 : F) ≠ 1
  /-- Square-root laws. -/
  protected sqrt : F → F
  protected sqrt_nonneg : ∀ a : F, 0 ≤ sqrt a
  protected sq_sqrt : ∀ a : F, 0 ≤ a → sqrt a * sqrt a = a

instance {F : Type} [h : OrdField F] : Add F := h.toAdd
instance {F : Type} [h : OrdField F] : Sub F := h.toSub
instance {F : Type} [h : OrdField F] : Neg F := h.toNeg
instance {F : Type} [h : OrdField F] : Mul F := h.toMul
instance {F : Type} [h : OrdField F] : Inv F := h.toInv
instance {F : Type} [h : OrdField F] : Div F := h.toDiv
instance {F : Type} [h : OrdField F] : Zero F := h.toZero
instance {F : Type} [h : OrdField F] : One F := h.toOne
instance {F : Type} [h : OrdField F] : LE F := h.toLE


/-- The square-root operation of an ordered field. -/
def sqr {F : Type} [OrdField F] (a : F) : F := OrdField.sqrt a

/-! ### Derived field algebra -/

section Field

variable {F : Type} [OrdField F]

theorem add_zero (a : F) : a + 0 = a := by
  rw [OrdField.add_comm, OrdField.zero_add]

theorem mul_one (a : F) : a * 1 = a := by
  rw [OrdField.mul_comm, OrdField.one_mul]

theorem zero_mul (a : F) : 0 * a = 0 := by
  rw [OrdField.mul_comm, OrdField.mul_zero]

theorem neg_add (a : F) : a + -a = 0 := by
  rw [OrdField.add_comm, OrdField.neg_add_cancel]

theorem neg_zero_eq : (-0 : F) = (0 : F) := by
  have h : (-0 : F) + 0 = 0 := OrdField.neg_add_cancel 0
  rw [add_zero] at h
  exact h

theorem sub_self (a : F) : a - a = 0 := by
  rw [OrdField.sub_eq, neg_add]

theorem sub_zero (a : F) : a - 0 = a := by
  rw [OrdField.sub_eq, neg_zero_eq, add_zero]

theorem right_distrib (a b c : F) : (a + b) * c = a * c + b * c := by
  rw [OrdField.mul_comm, OrdField.add_mul, OrdField.mul_comm b c,
    OrdField.mul_comm a c]

theorem neg_mul (a b : F) : -a * b = -(a * b) := by
  rw [OrdField.mul_comm (-a) b, OrdField.mul_neg, OrdField.mul_comm b a]

theorem mul_sub (a b c : F) : a * (b - c) = a * b - a * c := by
  rw [OrdField.sub_eq, OrdField.add_mul, OrdField.mul_neg, ← OrdField.sub_eq]

theorem sub_mul (a b c : F) : (a - b) * c = a * c - b * c := by
  rw [OrdField.sub_eq, right_distrib, neg_mul, ← OrdField.sub_eq]

theorem neg_mul_neg (a b : F) : -a * -b = a * b := by
  have h1 : -a * -b = -(a * -b) := neg_mul a (-b)
  have h2 : a * -b = -(a * b) := OrdField.mul_neg a b
  rw [h1, h2, OrdField.neg_neg]

/-- The cancellation identity behind every telescoping argument. -/
theorem sub_add_sub_cancel (a b c : F) : a - b + (b - c) = a - c := by
  rw [OrdField.sub_eq, OrdField.sub_eq, OrdField.sub_eq]
  rw [← OrdField.add_assoc, OrdField.add_assoc a (-b) b,
    OrdField.neg_add_cancel b, add_zero]

theorem add_sub_cancel (a b : F) : a + b - b = a := by
  rw [OrdField.sub_eq, OrdField.add_assoc, neg_add, add_zero]

theorem add_eq_of_add_eq (a b c : F) (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := by rw [h]
  rw [← OrdField.add_assoc, OrdField.neg_add_cancel, OrdField.zero_add,
    ← OrdField.add_assoc, OrdField.neg_add_cancel, OrdField.zero_add] at h1
  exact h1

theorem eq_of_sub_eq_zero {a b : F} (h : a - b = 0) : a = b := by
  have h1 : a + -b = 0 := by rw [← OrdField.sub_eq]; exact h
  calc a = a + 0 := (add_zero a).symm
    _ = a + (-b + b) := by rw [OrdField.neg_add_cancel]
    _ = (a + -b) + b := (OrdField.add_assoc a (-b) b).symm
    _ = 0 + b := by rw [h1]
    _ = b := OrdField.zero_add b

theorem add_shuffle (w x y z : F) : w + x + (y + z) = w + y + (x + z) := by
  rw [OrdField.add_assoc w x (y + z), ← OrdField.add_assoc x y z,
    OrdField.add_comm x y, OrdField.add_assoc,
    ← OrdField.add_assoc w y (x + z)]

theorem neg_add_dist (x y : F) : -(x + y) = -x + -y := by
  have h : x + y + (-x + -y) = 0 := by
    rw [add_shuffle x y (-x) (-y), neg_add x, neg_add y, add_zero]
  apply add_eq_of_add_eq (x + y) (-(x + y)) (-x + -y)
  rw [neg_add (x + y), h]

theorem neg_sub (a b : F) : -(a - b) = -a + b := by
  rw [OrdField.sub_eq, neg_add_dist, OrdField.neg_neg]

/-- Three-term telescoping identity; used for norm expansions. -/
theorem sub_sub_eq (A B C : F) : A - B - (B - C) = A - (B + B) + C := by
  rw [OrdField.sub_eq (A - B) (B - C), OrdField.sub_eq A B, OrdField.sub_eq B C,
      neg_add_dist, OrdField.neg_neg, OrdField.sub_eq A (B + B), OrdField.add_assoc,
      ← OrdField.add_assoc (-B) (-B) C, ← OrdField.add_assoc A (-B + -B) C,
      neg_add_dist]

/-- Signed-cancellation lemmas in both orders; these drive the AC
normalization below. -/
theorem neg_add_sub (b c : F) : -b + (b + -c) = -c := by
  rw [← OrdField.add_assoc, OrdField.neg_add_cancel, OrdField.zero_add]

theorem neg_add_sub2 (b c : F) : b + (-b + c) = c := by
  rw [← OrdField.add_assoc, neg_add, OrdField.zero_add]

theorem add_neg_neg (a b : F) : a + -b + b = a := by
  rw [OrdField.add_assoc, OrdField.neg_add_cancel, add_zero]

theorem add_neg_neg3 (a b : F) : a + b + -b = a := by
  rw [OrdField.add_assoc, neg_add, add_zero]

/-- Three-way split; `a - c` factors through any intermediate `b`. -/
theorem sub_split3 (a b c : F) : a - c = (b - c) + (a - b) := by
  rw [OrdField.sub_eq a c, OrdField.sub_eq b c, OrdField.sub_eq a b,
      OrdField.add_assoc b (-c) (a + -b), OrdField.add_comm (-c) (a + -b),
      ← OrdField.add_assoc b (a + -b) (-c), ← OrdField.add_assoc b a (-b),
      OrdField.add_comm b a, OrdField.add_assoc a b (-b), neg_add b, add_zero]

/-- Subtraction distributes over pairing. -/
theorem sub_pair_split (A1 A2 B1 B2 : F) :
    A1 + B1 - (A2 + B2) = A1 - A2 + (B1 - B2) := by
  rw [OrdField.sub_eq (A1 + B1) (A2 + B2), neg_add_dist, OrdField.sub_eq A1 A2,
      OrdField.sub_eq B1 B2, add_shuffle A1 B1 (-A2) (-B2)]

/-- Signed-sum AC normalization: closes every identity between sums whose
terms form equal multisets of signed atoms. All uses are pure ordered-field
identities. -/
macro "fieldac" : tactic =>
  `(tactic| simp only [OrdField.sub_eq, neg_add_dist, OrdField.neg_neg, neg_add,
    ← OrdField.add_assoc, OrdField.add_comm, neg_add_sub, neg_add_sub2,
    add_neg_neg, add_neg_neg3, add_zero, OrdField.zero_add])

/-- Cancelling a shared summand on both sides of a subtraction. -/
theorem sub_pair_cancel (P Q X : F) : P + X - (Q + X) = P - Q := by
  rw [OrdField.sub_eq (P + X) (Q + X), OrdField.sub_eq P Q, neg_add_dist Q X,
      add_shuffle P X (-Q) (-X), neg_add X, add_zero]

/-- The key identity behind the halfspace calculus. -/
theorem bis_key (B A β α X : F) :
    B - (β + β) + X - (A - (α + α) + X) = B - A - ((β - α) + (β - α)) := by
  rw [sub_pair_cancel (B - (β + β)) (A - (α + α)) X,
      OrdField.sub_eq (B - (β + β)) (A - (α + α)), neg_sub,
      OrdField.sub_eq B (β + β), neg_add_dist β β,
      add_shuffle B (-β + -β) (-A) (α + α),
      add_shuffle (-β) (-β) α α,
      OrdField.sub_eq B A, OrdField.sub_eq (B + -A) ((β - α) + (β - α)),
      OrdField.sub_eq β α,
      neg_add_dist (β + -α) (β + -α), neg_add_dist β (-α),
      OrdField.neg_neg α]

theorem mul_inv_cancel {a : F} (h : a ≠ 0) : a * a⁻¹ = 1 := by
  rw [OrdField.mul_comm]
  exact OrdField.inv_mul_cancel a h

theorem div_mul_cancel {a b : F} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [OrdField.div_eq, OrdField.mul_comm b (a * b⁻¹), OrdField.mul_assoc,
    OrdField.inv_mul_cancel b hb, mul_one]

end Field

/-! ### Derived order and cancellation lemmas -/

section Order

variable {F : Type} [OrdField F]

theorem add_le_add_right {a b : F} (h : a ≤ b) (c : F) : a + c ≤ b + c := by
  rw [OrdField.add_comm a c, OrdField.add_comm b c]
  exact OrdField.add_le_add_left a b c h

theorem add_le_add {a b c d : F} (h1 : a ≤ c) (h2 : b ≤ d) : a + b ≤ c + d :=
  OrdField.le_trans (a + b) (c + b) (c + d)
    (add_le_add_right h1 b) (OrdField.add_le_add_left b d c h2)

theorem le_of_eq {a b : F} (h : a = b) : a ≤ b := by
  rw [h]; exact OrdField.le_refl b

theorem neg_le_neg {a b : F} (h : a ≤ b) : -b ≤ -a := by
  have h1 : -b + a ≤ -b + b := OrdField.add_le_add_left a b (-b) h
  rw [OrdField.neg_add_cancel b] at h1
  have h2 : (-b + a) + -a ≤ 0 + -a := add_le_add_right h1 (-a)
  rw [OrdField.add_assoc, neg_add, add_zero, OrdField.zero_add] at h2
  exact h2

theorem sub_nonneg_of_le {a b : F} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 : -a + a ≤ -a + b := OrdField.add_le_add_left a b (-a) h
  rw [OrdField.add_comm (-a) b, ← OrdField.sub_eq] at h1
  rw [OrdField.neg_add_cancel a] at h1
  exact h1

theorem le_of_sub_nonneg {a b : F} (h : 0 ≤ b - a) : a ≤ b := by
  have h1 : a + 0 ≤ a + (b - a) := OrdField.add_le_add_left 0 (b - a) a h
  rw [add_zero, OrdField.sub_eq, ← OrdField.add_assoc, OrdField.add_comm a b,
    OrdField.add_assoc, neg_add, add_zero] at h1
  exact h1

theorem le_sub_of_add_le {a b c : F} (h : a + c ≤ b) : a ≤ b - c := by
  have h1 : a + c + -c ≤ b + -c := add_le_add_right h (-c)
  rw [OrdField.add_assoc, neg_add, add_zero] at h1
  rw [OrdField.sub_eq]
  exact h1

theorem add_le_of_le_sub {a b c : F} (h : a ≤ b - c) : a + c ≤ b := by
  have h1 : a + c ≤ b - c + c := add_le_add_right h c
  rw [OrdField.sub_eq, OrdField.add_assoc, OrdField.neg_add_cancel c, add_zero] at h1
  exact h1

theorem mul_le_mul_right {a b c : F} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [OrdField.mul_comm a c, OrdField.mul_comm b c]
  exact OrdField.mul_le_mul_left a b c h hc

theorem mul_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have h : b * 0 ≤ b * a := OrdField.mul_le_mul_left 0 a b ha hb
  rw [OrdField.mul_zero] at h
  rw [OrdField.mul_comm b a] at h
  exact h

theorem nonneg_of_not_le_zero {a : F} (h : ¬ (a ≤ 0)) : 0 ≤ a := by
  cases OrdField.le_total a 0 with
  | inl h1 => exact absurd h1 h
  | inr h2 => exact h2

theorem le_of_not_le {a b : F} (h : ¬ (b ≤ a)) : a ≤ b := by
  cases OrdField.le_total a b with
  | inl h1 => exact h1
  | inr h2 => exact absurd h2 h

theorem zero_lt_one : ¬ ((1 : F) ≤ 0) := by
  intro h
  exact OrdField.zero_ne_one (OrdField.le_antisymm 1 0 h OrdField.zero_le_one).symm

theorem mul_pos {a b : F} (ha : ¬ (a ≤ 0)) (hb : ¬ (b ≤ 0)) : ¬ (a * b ≤ 0) := by
  intro h
  have h1 : 0 ≤ a * b := mul_nonneg (nonneg_of_not_le_zero ha)
    (nonneg_of_not_le_zero hb)
  have h2 : a * b = 0 := OrdField.le_antisymm (a * b) 0 h h1
  cases OrdField.mul_eq_zero a b h2 with
  | inl h3 => rw [h3] at ha; exact ha (OrdField.le_refl 0)
  | inr h3 => rw [h3] at hb; exact hb (OrdField.le_refl 0)

theorem add_cancel_le {a b c : F} (h : c + a ≤ c + b) : a ≤ b := by
  cases OrdField.le_total a b with
  | inl h1 => exact h1
  | inr h2 =>
    have h3 : c + b ≤ c + a := OrdField.add_le_add_left b a c h2
    have h4 : a = b := add_eq_of_add_eq c a b (OrdField.le_antisymm (c + a) (c + b) h h3)
    exact le_of_eq h4

theorem sub_pos_of_not_le {a b : F} (h : ¬ (b ≤ a)) : ¬ (b - a ≤ 0) := by
  intro h0
  have hle : a ≤ b := le_of_not_le h
  have h1 : b - a = 0 := OrdField.le_antisymm (b - a) 0 h0 (sub_nonneg_of_le hle)
  exact h (le_of_eq (eq_of_sub_eq_zero h1))

theorem mul_lt_mul {a b c : F} (h : ¬ (b ≤ a)) (hc : ¬ (c ≤ 0)) :
    ¬ (c * b ≤ c * a) := by
  intro hcb
  have hpos : ¬ (c * (b - a) ≤ 0) :=
    mul_pos hc (sub_pos_of_not_le h)
  have hsplit : c * b = c * a + c * (b - a) := by
    rw [mul_sub, OrdField.add_comm, OrdField.sub_eq, OrdField.add_assoc,
      OrdField.neg_add_cancel (c * a), add_zero]
  rw [hsplit] at hcb
  have h2 : c * a + c * (b - a) ≤ c * a + 0 := by
    rw [add_zero]
    exact hcb
  exact hpos (add_cancel_le h2)

theorem le_mul_cancel {a b c : F} (hc : ¬ (c ≤ 0)) (h : c * a ≤ c * b) :
    a ≤ b := by
  cases OrdField.le_total a b with
  | inl h1 => exact h1
  | inr h2 =>
    have hnn : 0 ≤ c := nonneg_of_not_le_zero hc
    have h3 : c * b ≤ c * a := OrdField.mul_le_mul_left b a c h2 hnn
    have h4 : c * a = c * b := OrdField.le_antisymm (c * a) (c * b) h h3
    have hne : c ≠ 0 := by
      intro hc0
      exact hc (le_of_eq hc0)
    have h5 : c * (a - b) = 0 := by
      rw [mul_sub, OrdField.sub_eq, h4, neg_add]
    have h6 : a - b = 0 := by
      cases OrdField.mul_eq_zero c (a - b) h5 with
      | inl h7 => exact absurd h7 hne
      | inr h7 => exact h7
    exact le_of_eq (eq_of_sub_eq_zero h6)

theorem mul_le_cancel {a b c : F} (hc : ¬ (c ≤ 0)) (h : a * c ≤ b * c) :
    a ≤ b := by
  apply le_mul_cancel (c := c) hc
  rw [OrdField.mul_comm c a, OrdField.mul_comm c b]
  exact h

end Order

/-! ### Derived division lemmas -/

section Division

variable {F : Type} [OrdField F]

theorem inv_nonneg_of_ne_zero {b : F} (hb0 : b ≠ 0) (hb : 0 ≤ b) : 0 ≤ b⁻¹ := by
  have h1 : b⁻¹ * b = 1 := OrdField.inv_mul_cancel b hb0
  cases OrdField.le_total b⁻¹ 0 with
  | inl h2 =>
    exfalso
    have h3 : b⁻¹ * b ≤ 0 * b := mul_le_mul_right h2 hb
    rw [zero_mul, h1] at h3
    exact zero_lt_one h3
  | inr h4 => exact h4

theorem div_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by
  by_cases hb0 : b = 0
  · rw [OrdField.div_eq, hb0, OrdField.inv_zero, OrdField.mul_zero]
    exact OrdField.le_refl 0
  · rw [OrdField.div_eq]
    exact mul_nonneg ha (inv_nonneg_of_ne_zero hb0 hb)

end Division

/-! ### Derived square and square-root lemmas -/

section Sqrt

variable {F : Type} [OrdField F]

theorem sq_nonneg (a : F) : 0 ≤ a * a := by
  cases OrdField.le_total a 0 with
  | inl h =>
    have h1 : 0 ≤ -a := by
      have h2 : -0 ≤ -a := neg_le_neg h
      rw [neg_zero_eq] at h2
      exact h2
    have h3 : -a * -a = a * a := neg_mul_neg a a
    rw [← h3]
    exact mul_nonneg h1 h1
  | inr h => exact mul_nonneg h h

theorem sq_le_sq_of_le {a b : F} (h : a ≤ b) (ha : 0 ≤ a) : a * a ≤ b * b :=
  have hb : 0 ≤ b := OrdField.le_trans 0 a b ha h
  OrdField.le_trans (a * a) (a * b) (b * b)
    (OrdField.mul_le_mul_left a b a h ha)
    (by rw [OrdField.mul_comm a b]; exact OrdField.mul_le_mul_left a b b h hb)

theorem sub_sq (u v : F) : u * u - v * v = (u - v) * (u + v) := by
  have h1 : (u - v) * (u + v) = (u - v) * u + (u - v) * v :=
    OrdField.add_mul (u - v) u v
  have h2 : (u - v) * u = u * u - v * u := sub_mul u v u
  have h3 : (u - v) * v = u * v - v * v := sub_mul u v v
  rw [h1, h2, h3, OrdField.sub_eq, OrdField.sub_eq, OrdField.sub_eq]
  rw [OrdField.mul_comm u v,
    OrdField.add_assoc (u * u) (-(v * u)) (v * u + -(v * v)),
    ← OrdField.add_assoc (-(v * u)) (v * u) (-(v * v)),
    OrdField.neg_add_cancel (v * u), OrdField.zero_add]

theorem eq_of_sq_eq_sq {u v : F} (h : u * u = v * v) (hu : 0 ≤ u)
    (hv : 0 ≤ v) : u = v := by
  have h1 : (u - v) * (u + v) = 0 := by
    rw [← sub_sq, h, sub_self]
  cases OrdField.mul_eq_zero (u - v) (u + v) h1 with
  | inl h2 => exact eq_of_sub_eq_zero h2
  | inr h2 =>
    have h3 : u = -v := by
      rw [← OrdField.zero_add (-v), ← h2, OrdField.add_assoc, neg_add, add_zero]
    have h4 : u ≤ 0 := by
      rw [h3]
      have h5 : -v ≤ -0 := neg_le_neg hv
      rw [neg_zero_eq] at h5
      exact h5
    have h5 : u = 0 := OrdField.le_antisymm u 0 h4 hu
    have h6 : v = 0 := by
      have h7 : u + v = 0 := h2
      rw [h5, OrdField.zero_add] at h7
      exact h7
    rw [h5, h6]

theorem le_of_sq_le_sq {u v : F} (h : u * u ≤ v * v) (hv : 0 ≤ v) : u ≤ v := by
  cases OrdField.le_total u v with
  | inl h1 => exact h1
  | inr h2 =>
    have hvu : 0 ≤ u := OrdField.le_trans 0 v u hv h2
    have h3 : v * v ≤ u * u := sq_le_sq_of_le h2 hv
    have h4 : u = v := eq_of_sq_eq_sq (OrdField.le_antisymm (u * u) (v * v) h h3) hvu hv
    rw [h4]
    exact OrdField.le_refl v

theorem sqr_nonneg (a : F) : 0 ≤ sqr a := OrdField.sqrt_nonneg a

theorem sqr_sq {a : F} (h : 0 ≤ a) : sqr a * sqr a = a :=
  OrdField.sq_sqrt a h

theorem sqr_le_sqr {a b : F} (ha : 0 ≤ a) (h : a ≤ b) : sqr a ≤ sqr b := by
  have hb : 0 ≤ b := OrdField.le_trans 0 a b ha h
  cases OrdField.le_total (sqr a) (sqr b) with
  | inl h1 => exact h1
  | inr h2 =>
    have h3 : sqr b * sqr b ≤ sqr a * sqr a := sq_le_sq_of_le h2 (sqr_nonneg b)
    rw [sqr_sq hb, sqr_sq ha] at h3
    have h4 : a = b := OrdField.le_antisymm a b h h3
    rw [h4]
    exact OrdField.le_refl (sqr b)

theorem sqr_lt_of_sq_lt {u v : F} (h0 : 0 ≤ u) (hv : 0 ≤ v)
    (h : ¬ (u * u ≤ v)) : ¬ (u ≤ sqr v) := by
  intro hcon
  exact h (OrdField.le_trans (u * u) (sqr v * sqr v) v
    (sq_le_sq_of_le hcon h0) (le_of_eq (sqr_sq hv)))

theorem sqr_mul_self {a : F} (h : 0 ≤ a) : sqr (a * a) = a :=
  eq_of_sq_eq_sq (sqr_sq (sq_nonneg a)) (sqr_nonneg (a * a)) h

end Sqrt
/-! ## Points and inner products -/

abbrev Pt (F : Type) [OrdField F] := Nat → F

instance {F : Type} [OrdField F] : Add (Pt F) :=
  ⟨fun x y => fun i => x i + y i⟩
instance {F : Type} [OrdField F] : Sub (Pt F) :=
  ⟨fun x y => fun i => x i - y i⟩
instance {F : Type} [OrdField F] : Neg (Pt F) :=
  ⟨fun x => fun i => -(x i)⟩
instance {F : Type} [OrdField F] : Zero (Pt F) := ⟨fun _ => 0⟩

theorem add_apply {F : Type} [OrdField F] (x y : Pt F) (i : Nat) :
    (x + y) i = x i + y i := rfl

theorem sub_apply {F : Type} [OrdField F] (x y : Pt F) (i : Nat) :
    (x - y) i = x i - y i := rfl

theorem neg_apply {F : Type} [OrdField F] (x : Pt F) (i : Nat) :
    (-x) i = -(x i) := rfl

theorem zero_apply {F : Type} [OrdField F] (i : Nat) : (0 : Pt F) i = 0 := rfl

theorem pt_neg_add {F : Type} [OrdField F] (x : Pt F) : -x + x = 0 := by
  funext i
  rw [add_apply, neg_apply, OrdField.neg_add_cancel (x i), zero_apply]

theorem pt_add_zero {F : Type} [OrdField F] (x : Pt F) : x + 0 = x := by
  funext i
  rw [add_apply, zero_apply, add_zero (x i)]

theorem pt_add_comm {F : Type} [OrdField F] (x y : Pt F) : x + y = y + x := by
  funext i
  rw [add_apply, add_apply, OrdField.add_comm]

theorem pt_sub_self {F : Type} [OrdField F] (x : Pt F) : x - x = 0 := by
  funext i
  rw [sub_apply, sub_self (x i), zero_apply]

theorem pt_ext {F : Type} [OrdField F] {x y : Pt F}
    (h : ∀ i, x i = y i) : x = y := funext h

/-- The Euclidean inner product: a sum over the first `D` coordinates. -/
def ip {F : Type} [OrdField F] (D : Nat) (x y : Pt F) : F :=
  ((List.range D).map (fun i => x i * y i)).sum

/-- The squared norm. -/
def nsq {F : Type} [OrdField F] (D : Nat) (x : Pt F) : F := ip D x x

/-- The Euclidean norm. -/
def nrm {F : Type} [OrdField F] (D : Nat) (x : Pt F) : F := sqr (nsq D x)

/-! ### List sum helpers -/

theorem list_map_congr {α β : Type} (f g : α → β) : ∀ (l : List α),
    (∀ a ∈ l, f a = g a) → l.map f = l.map g := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a t ih =>
    intro h
    rw [List.map_cons, List.map_cons, h a (by simp),
      ih (fun b hb => h b (by simp [hb]))]

theorem sum_map_add {F : Type} [OrdField F] {α : Type} (f g : α → F) :
    ∀ (l : List α), (l.map (fun a => f a + g a)).sum
      = (l.map f).sum + (l.map g).sum := by
  intro l
  induction l with
  | nil => rw [List.map_nil, List.sum_nil, List.map_nil, List.sum_nil,
      List.map_nil, List.sum_nil, add_zero]
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        List.map_cons, List.sum_cons, ih]
    exact add_shuffle (f a) (g a) (List.sum (List.map f t)) (List.sum (List.map g t))

theorem sum_map_neg {F : Type} [OrdField F] {α : Type} (f : α → F) :
    ∀ (l : List α), (l.map (fun a => -(f a))).sum = -((l.map f).sum) := by
  intro l
  induction l with
  | nil => rw [List.map_nil, List.sum_nil, List.map_nil, List.sum_nil,
      neg_zero_eq]
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih,
      ← neg_add_dist (f a) (List.sum (List.map f t))]

theorem sum_map_sub {F : Type} [OrdField F] {α : Type} (f g : α → F) :
    ∀ (l : List α), (l.map (fun a => f a - g a)).sum
      = (l.map f).sum - (l.map g).sum := by
  intro l
  have h1 : (l.map (fun a => f a - g a)).sum
      = (l.map (fun a => f a + -(g a))).sum :=
    congrArg (fun t => t.sum)
      (list_map_congr (fun a => f a - g a) (fun a => f a + -(g a)) l
        (fun a _ => OrdField.sub_eq (f a) (g a)))
  have h2 : (l.map (fun a => f a + -(g a))).sum
      = (l.map f).sum + (l.map (fun a => -(g a))).sum :=
    sum_map_add f (fun a => -(g a)) l
  rw [h1, h2, sum_map_neg g l, ← OrdField.sub_eq]

/-! ### Bilinearity of the inner product -/

theorem ip_comm {F : Type} [OrdField F] (D : Nat) (x y : Pt F) :
    ip D x y = ip D y x := by
  unfold ip
  have h : ∀ i ∈ List.range D,
      (fun i => x i * y i) i = (fun i => y i * x i) i :=
    fun i _ => by simp only [OrdField.mul_comm]
  rw [list_map_congr _ _ _ h]

theorem ip_add_left {F : Type} [OrdField F] (D : Nat) (x y z : Pt F) :
    ip D (x + y) z = ip D x z + ip D y z := by
  unfold ip
  have h1 : ∀ i ∈ List.range D,
      (fun i => (x + y) i * z i) i = (fun i => x i * z i + y i * z i) i :=
    fun i _ => by simp only [add_apply, right_distrib]
  have h2 : ((List.range D).map (fun i => x i * z i + y i * z i)).sum
      = ((List.range D).map (fun i => x i * z i)).sum
        + ((List.range D).map (fun i => y i * z i)).sum :=
    sum_map_add (fun i => x i * z i) (fun i => y i * z i) (List.range D)
  rw [list_map_congr _ _ _ h1]
  exact h2

theorem ip_add_right {F : Type} [OrdField F] (D : Nat) (x y z : Pt F) :
    ip D x (y + z) = ip D x y + ip D x z := by
  rw [ip_comm, ip_add_left, ip_comm D x y, ip_comm D x z]

theorem ip_neg_left {F : Type} [OrdField F] (D : Nat) (x y : Pt F) :
    ip D (-x) y = -(ip D x y) := by
  unfold ip
  have h1 : ∀ i ∈ List.range D,
      (fun i => (-x) i * y i) i = (fun i => -(x i * y i)) i :=
    fun i _ => by simp only [neg_apply, neg_mul]
  have h2 : ((List.range D).map (fun i => -(x i * y i))).sum
      = -(((List.range D).map (fun i => x i * y i)).sum) :=
    sum_map_neg (fun i => x i * y i) (List.range D)
  rw [list_map_congr _ _ _ h1]
  exact h2

theorem ip_neg_right {F : Type} [OrdField F] (D : Nat) (x y : Pt F) :
    ip D x (-y) = -(ip D x y) := by
  rw [ip_comm, ip_neg_left, ip_comm D y x]

theorem ip_sub_left {F : Type} [OrdField F] (D : Nat) (x y z : Pt F) :
    ip D (x - y) z = ip D x z - ip D y z := by
  unfold ip
  have h1 : ∀ i ∈ List.range D,
      (fun i => (x - y) i * z i) i = (fun i => x i * z i - y i * z i) i :=
    fun i _ => by simp only [sub_apply, sub_mul]
  have h2 : ((List.range D).map (fun i => x i * z i - y i * z i)).sum
      = ((List.range D).map (fun i => x i * z i)).sum
        - ((List.range D).map (fun i => y i * z i)).sum :=
    sum_map_sub (fun i => x i * z i) (fun i => y i * z i) (List.range D)
  rw [list_map_congr _ _ _ h1]
  exact h2

theorem ip_sub_right {F : Type} [OrdField F] (D : Nat) (x y z : Pt F) :
    ip D x (y - z) = ip D x y - ip D x z := by
  rw [ip_comm, ip_sub_left, ip_comm D y x, ip_comm D z x]

theorem ip_zero_left {F : Type} [OrdField F] (D : Nat) (y : Pt F) :
    ip D (0 : Pt F) y = 0 := by
  have h1 : ip D 0 y + ip D 0 y = ip D (0 + (0 : Pt F)) y :=
    (ip_add_left D 0 0 y).symm
  rw [pt_add_zero] at h1
  have h2 : ip D 0 y + 0 = ip D 0 y := add_zero (ip D 0 y)
  exact add_eq_of_add_eq (ip D 0 y) (ip D 0 y) 0 (by rw [h1, h2])

theorem ip_zero_right {F : Type} [OrdField F] (D : Nat) (x : Pt F) :
    ip D x (0 : Pt F) = 0 := by
  rw [ip_comm, ip_zero_left]

/-! ### Norm expansions -/

theorem nsq_neg {F : Type} [OrdField F] (D : Nat) (x : Pt F) :
    nsq D (-x) = nsq D x := by
  unfold nsq
  rw [ip_neg_left, ip_neg_right, OrdField.neg_neg]

theorem nsq_sub {F : Type} [OrdField F] (D : Nat) (x y : Pt F) :
    nsq D (x - y) = nsq D x - (ip D x y + ip D x y) + nsq D y := by
  unfold nsq
  rw [ip_sub_left, ip_sub_right, ip_sub_right, ip_comm D y x]
  exact sub_sub_eq (ip D x x) (ip D x y) (ip D y y)

theorem nsq_add {F : Type} [OrdField F] (D : Nat) (x y : Pt F) :
    nsq D (x + y) = nsq D x + (ip D x y + ip D x y) + nsq D y := by
  have h1 : x + y = x - (-y) := by
    funext i
    rw [add_apply, sub_apply, neg_apply, OrdField.sub_eq, OrdField.neg_neg]
  rw [h1, nsq_sub, nsq_neg, ip_neg_right,
      ← neg_add_dist (ip D x y) (ip D x y),
      OrdField.sub_eq (nsq D x) (-(ip D x y + ip D x y)), OrdField.neg_neg]

theorem nsq_zero {F : Type} [OrdField F] (D : Nat) : nsq D (0 : Pt F) = 0 :=
  ip_zero_left D 0

/-! ### Small dimensions -/

theorem range_zero_eq : List.range 0 = [] := rfl

-- The lawful-additivity structure required by the core `List.sum_append`
-- API, provided by the ordered-field laws; kept local so that the AC
-- normalization below is unaffected.
section SumLaws

local instance {F : Type} [OrdField F] :
    Std.Associative (fun x y : F => x + y) := ⟨OrdField.add_assoc⟩
local instance {F : Type} [OrdField F] :
    Std.LeftIdentity (fun x y : F => x + y) 0 := ⟨⟩
local instance {F : Type} [OrdField F] :
    Std.LawfulLeftIdentity (fun x y : F => x + y) 0 :=
  ⟨fun a => OrdField.zero_add a⟩

theorem ip_two {F : Type} [OrdField F] (x y : Pt F) :
    ip 2 x y = x 0 * y 0 + x 1 * y 1 := by
  unfold ip
  rw [List.range_succ, List.range_succ, range_zero_eq, List.nil_append,
      List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, List.map_nil,
      List.sum_nil, add_zero, add_zero]

theorem ip_one {F : Type} [OrdField F] (x y : Pt F) :
    ip 1 x y = x 0 * y 0 := by
  unfold ip
  rw [List.range_succ, range_zero_eq, List.nil_append, List.map_cons,
      List.sum_cons, List.map_nil, List.sum_nil, add_zero]

end SumLaws
/-! ## Chains -/

def dfltPt {F : Type} [OrdField F] : Pt F := 0

theorem getD_of_lt {α : Type} (i : Nat) {l : List α}
    (h : i < l.length) (d : α) : l.getD i d = l[i] := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => simp only [List.length_nil] at h; omega
    | cons a t => rfl
  | succ n ih =>
    cases l with
    | nil => simp only [List.length_nil] at h; omega
    | cons a t =>
      simp only [List.getD, List.getElem_cons_succ]
      exact ih (by simpa using h)

theorem len_snoc {α : Type} (L : List α) (q : α) :
    (L ++ [q]).length = L.length + 1 := by
  rw [List.length_append, List.length_singleton]

theorem getD_snoc_left {α : Type} {L : List α} {q : α} {i : Nat}
    (h : i < L.length) (d : α) : (L ++ [q]).getD i d = L.getD i d := by
  rw [getD_of_lt i (by rw [len_snoc]; omega), getD_of_lt i h,
      List.getElem_append_left h]

theorem getElem_snoc_last {α : Type} (L : List α) (q : α) :
    (L ++ [q])[L.length] = q := by
  rw [List.getElem_append_right (Nat.le_refl L.length)]
  simp

theorem getD_snoc_last {α : Type} (L : List α) (q : α) (d : α) :
    (L ++ [q]).getD L.length d = q := by
  rw [getD_of_lt L.length (by rw [len_snoc]; omega)]
  exact getElem_snoc_last L q

/-- Vertex-self-approaching: for all `i < j < k`, the squared distance from
`z_j` to `z_k` is at most the squared distance from `z_i` to `z_k`. -/
def SAv {F : Type} [OrdField F] (D : Nat) (Z : List (Pt F)) : Prop :=
  ∀ i j k : Nat, i < j → j < k → k < Z.length →
    nsq D (Z.getD j dfltPt - Z.getD k dfltPt)
      ≤ nsq D (Z.getD i dfltPt - Z.getD k dfltPt)

/-- Membership in the bisector halfspace `H+(a, b)`. -/
def Half {F : Type} [OrdField F] (D : Nat) (a b x : Pt F) : Prop :=
  nsq D b - nsq D a ≤ ip D (b - a) x + ip D (b - a) x

/-- Squared distances from a point `q` to the points of `Z` are
non-increasing along `Z`. -/
def NonIncrSq {F : Type} [OrdField F] (D : Nat) (q : Pt F) (Z : List (Pt F)) : Prop :=
  ∀ i j : Nat, i < j → j < Z.length →
    nsq D (Z.getD j dfltPt - q) ≤ nsq D (Z.getD i dfltPt - q)

/-! ## The halfspace calculus (Theorem 1) -/

section HalfCalc
variable {F : Type} [OrdField F]

theorem sub_nonpos_of_le {a b : F} (h : a ≤ b) : a - b ≤ 0 := by
  have h1 : -(b - a) ≤ -0 := neg_le_neg (sub_nonneg_of_le h)
  rw [neg_zero_eq, neg_sub] at h1
  rw [OrdField.sub_eq, OrdField.add_comm a (-b)]
  exact h1

theorem le_of_sub_nonpos {a b : F} (h : a - b ≤ 0) : a ≤ b := by
  have h1 : -0 ≤ -(a - b) := neg_le_neg h
  rw [neg_zero_eq, neg_sub, OrdField.add_comm (-a) b, ← OrdField.sub_eq] at h1
  exact le_of_sub_nonneg h1

end HalfCalc

/-- Pointwise three-way split of differences. -/
theorem vsub_split {F : Type} [OrdField F] (a b c : Pt F) :
    a - c = (a - b) + (b - c) := by
  funext i
  simp only [sub_apply, add_apply]
  fieldac

/-- **Theorem 1 (halfspace identity), step 1.** The pair condition for
`(a, b)` tested at `x` is exactly the bisector-halfspace inequality. -/
theorem bisector_identity {F : Type} [OrdField F] (D : Nat) (a b x : Pt F) :
    (nsq D (b - x) ≤ nsq D (a - x))
      ↔ (nsq D b - nsq D a ≤ ip D (b - a) x + ip D (b - a) x) := by
  have key : nsq D (b - x) - nsq D (a - x)
      = nsq D b - nsq D a - (ip D (b - a) x + ip D (b - a) x) := by
    rw [nsq_sub D b x, nsq_sub D a x, ip_sub_left D b a x]
    exact bis_key (nsq D b) (nsq D a) (ip D b x) (ip D a x) (nsq D x)
  constructor
  · intro h
    have h0 : nsq D (b - x) - nsq D (a - x) ≤ 0 := sub_nonpos_of_le h
    rw [key] at h0
    exact le_of_sub_nonpos h0
  · intro h
    have h0 : nsq D b - nsq D a - (ip D (b - a) x + ip D (b - a) x) ≤ 0 :=
      sub_nonpos_of_le h
    rw [← key] at h0
    exact le_of_sub_nonpos h0

/-- The halfspace slack of the pair `(z_i, z_j)` tested at `x`: the amount
by which the pair inequality holds. -/
def Qsl {F : Type} [OrdField F] (D : Nat) (Z : List (Pt F)) (x : Pt F)
    (i j : Nat) : F :=
  ip D (Z.getD j dfltPt - Z.getD i dfltPt) x
    + ip D (Z.getD j dfltPt - Z.getD i dfltPt) x
    - (nsq D (Z.getD j dfltPt) - nsq D (Z.getD i dfltPt))

theorem Qsl_split {F : Type} [OrdField F] (D : Nat) (Z : List (Pt F)) (x : Pt F)
    (i m j : Nat) :
    Qsl D Z x i j = Qsl D Z x i m + Qsl D Z x m j := by
  have h1 : Z.getD j dfltPt - Z.getD i dfltPt
      = (Z.getD m dfltPt - Z.getD i dfltPt)
        + (Z.getD j dfltPt - Z.getD m dfltPt) := by
    rw [vsub_split (Z.getD j dfltPt) (Z.getD m dfltPt) (Z.getD i dfltPt),
        pt_add_comm]
  have h2 : nsq D (Z.getD j dfltPt) - nsq D (Z.getD i dfltPt)
      = (nsq D (Z.getD m dfltPt) - nsq D (Z.getD i dfltPt))
        + (nsq D (Z.getD j dfltPt) - nsq D (Z.getD m dfltPt)) :=
    sub_split3 _ _ _
  unfold Qsl
  rw [h1, ip_add_left, h2]
  rw [add_shuffle (ip D (Z.getD m dfltPt - Z.getD i dfltPt) x)
    (ip D (Z.getD j dfltPt - Z.getD m dfltPt) x)
    (ip D (Z.getD m dfltPt - Z.getD i dfltPt) x)
    (ip D (Z.getD j dfltPt - Z.getD m dfltPt) x)]
  exact sub_pair_split _ _ _ _

theorem Qsl_self {F : Type} [OrdField F] (D : Nat) (Z : List (Pt F)) (x : Pt F)
    (i : Nat) : Qsl D Z x i i = 0 := by
  have h1 : Z.getD i dfltPt - Z.getD i dfltPt = (0 : Pt F) := pt_sub_self _
  have h2 : nsq D (Z.getD i dfltPt) - nsq D (Z.getD i dfltPt) = 0 :=
    sub_self _
  unfold Qsl
  rw [h1, ip_zero_left, h2, add_zero, sub_zero]

theorem Qsl_nonneg {F : Type} [OrdField F] (D : Nat) (Z : List (Pt F)) (x : Pt F)
    (k : Nat) (hadj : ∀ i, i + 1 < k → 0 ≤ Qsl D Z x i (i + 1)) :
    ∀ i j, i ≤ j → j < k → 0 ≤ Qsl D Z x i j := by
  have main : ∀ n i, i + n < k → 0 ≤ Qsl D Z x i (i + n) := by
    intro n
    induction n with
    | zero =>
      intro i _
      rw [Nat.add_zero, Qsl_self D Z x i]
      exact OrdField.le_refl 0
    | succ m ih =>
      intro i hi
      have h1 : Qsl D Z x i (i + (m + 1))
          = Qsl D Z x i (i + m) + Qsl D Z x (i + m) (i + (m + 1)) :=
        Qsl_split D Z x i (i + m) (i + (m + 1))
      rw [h1]
      have h2 : 0 ≤ Qsl D Z x i (i + m) := ih i (by omega)
      have h3 : 0 ≤ Qsl D Z x (i + m) (i + (m + 1)) := hadj (i + m) (by omega)
      have h4 := add_le_add h2 h3
      rw [OrdField.zero_add] at h4
      exact h4
  intro i j hij hjk
  have heq : i + (j - i) = j := by omega
  have h := main (j - i) i (by omega)
  rw [heq] at h
  exact h

/-- **Theorem 1 (halfspace collapse).** A point `x` satisfies all pair
halfspaces of the first `k` points of `Z` if and only if it satisfies the
adjacent-pair halfspaces; the proof is the telescoping of `Qsl`. -/
theorem halfspace_collapse {F : Type} [OrdField F] (D : Nat) (Z : List (Pt F))
    (x : Pt F) (k : Nat) (hk : k ≤ Z.length) :
    (∀ i j, i < j → j < k → Half D (Z.getD i dfltPt) (Z.getD j dfltPt) x)
      ↔ (∀ i, i + 1 < k → Half D (Z.getD i dfltPt) (Z.getD (i + 1) dfltPt) x) := by
  constructor
  · intro h i hi
    exact h i (i + 1) (Nat.lt_succ_self i) hi
  · intro h i j _ hjk
    have hadj : ∀ i, i + 1 < k → 0 ≤ Qsl D Z x i (i + 1) :=
      fun i hi => sub_nonneg_of_le (h i hi)
    have hq := Qsl_nonneg D Z x k hadj i j (by omega) hjk
    exact le_of_sub_nonneg hq

/-- **Theorem 1 (append rule).** Appending `q` preserves vertex
self-approachingness if and only if the prefix is vertex-self-approaching
and the `k - 1` adjacent-pair halfspace tests at `q` hold, where `k` is the
length of the prefix. -/
theorem append_rule {F : Type} [OrdField F] (D : Nat) (L : List (Pt F))
    (q : Pt F) :
    SAv D (L ++ [q]) ↔ SAv D L
      ∧ ∀ i, i + 1 < L.length →
          Half D (L.getD i dfltPt) (L.getD (i + 1) dfltPt) q := by
  have core : SAv D (L ++ [q]) ↔ SAv D L ∧ NonIncrSq D q L := by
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
  have hpair : NonIncrSq D q L ↔ ∀ i j, i < j → j < L.length →
      Half D (L.getD i dfltPt) (L.getD j dfltPt) q := by
    constructor
    · intro h i j hi hj
      exact (bisector_identity D (L.getD i dfltPt) (L.getD j dfltPt) q).mp
        (h i j hi hj)
    · intro h i j hi hj
      exact (bisector_identity D (L.getD i dfltPt) (L.getD j dfltPt) q).mpr
        (h i j hi hj)
  have hcol : (∀ i j, i < j → j < L.length →
      Half D (L.getD i dfltPt) (L.getD j dfltPt) q)
      ↔ (∀ i, i + 1 < L.length →
          Half D (L.getD i dfltPt) (L.getD (i + 1) dfltPt) q) :=
    halfspace_collapse D L q L.length (Nat.le_refl L.length)
  rw [core, hpair, hcol]

/-- The append test family is indexed by the adjacent index pairs of the
prefix: `k - 1` tests for a `k`-point prefix. -/
theorem append_test_count (k : Nat) (hk : 1 ≤ k) :
    (List.range (k - 1)).length = k - 1 := by
  rw [List.length_range]

/-! ## Metric-independent collapse (Theorem 2) -/

/-- Order consistency with respect to an arbitrary real dissimilarity `d`. -/
def SAd {F : Type} [OrdField F] (d : Pt F → Pt F → F) (Z : List (Pt F)) : Prop :=
  ∀ i j k : Nat, i < j → j < k → k < Z.length →
    d (Z.getD j dfltPt) (Z.getD k dfltPt)
      ≤ d (Z.getD i dfltPt) (Z.getD k dfltPt)

/-- **Theorem 2 (adjacent reduction).** Order consistency is equivalent to
its restriction to consecutive-pair chains; the proof is a monotone
telescoping along the chain. -/
theorem adjacent_reduction {F : Type} [OrdField F] (d : Pt F → Pt F → F)
    (Z : List (Pt F)) :
    SAd d Z ↔ ∀ i k, i + 1 < k → k < Z.length →
      d (Z.getD (i + 1) dfltPt) (Z.getD k dfltPt)
        ≤ d (Z.getD i dfltPt) (Z.getD k dfltPt) := by
  constructor
  · intro h i k hik hk
    exact h i (i + 1) k (Nat.lt_succ_self i) hik hk
  · intro h i j k hi hj hk
    have main : ∀ n t, t + n < k →
        d (Z.getD (t + n) dfltPt) (Z.getD k dfltPt)
          ≤ d (Z.getD t dfltPt) (Z.getD k dfltPt) := by
      intro n
      induction n with
      | zero => intro t _; rw [Nat.add_zero]; exact OrdField.le_refl _
      | succ m ih =>
        intro t ht
        have h1 : d (Z.getD (t + m + 1) dfltPt) (Z.getD k dfltPt)
            ≤ d (Z.getD (t + m) dfltPt) (Z.getD k dfltPt) :=
          h (t + m) k (by omega) hk
        exact OrdField.le_trans _ _ _ h1 (ih t (by omega))
    have heq : i + (j - i) = j := by omega
    have hmain := main (j - i) i (by omega)
    rw [heq] at hmain
    exact hmain

theorem mem_getD_lt {α : Type} (d : α) : ∀ (l : List α) (i : Nat),
    i < l.length → l.getD i d ∈ l := by
  intro l
  induction l with
  | nil => intro i h; simp only [List.length_nil] at h; omega
  | cons a t ih =>
    intro i h
    cases i with
    | zero => exact List.Mem.head _
    | succ i' =>
      apply List.Mem.tail
      have h' : i' < t.length := by
        simp only [List.length_cons] at h
        omega
      exact ih i' h'

theorem getD_map_lt {α β : Type} (f : α → β) (dα : α) (dβ : β) :
    ∀ (l : List α) (i : Nat), i < l.length →
    (l.map f).getD i dβ = f (l.getD i dα) := by
  intro l
  induction l with
  | nil => intro i h; simp only [List.length_nil] at h; omega
  | cons a t ih =>
    intro i
    cases i with
    | zero => intro _; rfl
    | succ i' =>
      intro h
      have h' : i' < t.length := by
        simp only [List.length_cons] at h
        omega
      show (t.map f).getD i' dβ = f (t.getD i' dα)
      exact ih i' h'

theorem pairwise_get_lt : ∀ (r : List Nat), r.Pairwise (fun a b => a < b) →
    ∀ p q : Nat, p < q → q < r.length → r.getD p 0 < r.getD q 0 := by
  intro r
  induction r with
  | nil => intro hs p q hpq hq; simp only [List.length_nil] at hq; omega
  | cons a t ih =>
    intro hs p q hpq hq
    rw [List.pairwise_cons] at hs
    simp only [List.length_cons] at hq
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q' =>
        show a < t.getD q' 0
        exact hs.1 _ (mem_getD_lt 0 t q' (by omega))
    | succ p' =>
      cases q with
      | zero => omega
      | succ q' =>
        show t.getD p' 0 < t.getD q' 0
        exact ih hs.2 p' q' (by omega) (by omega)

/-- **Theorem 2 (hereditary closure).** Order consistency passes to
strictly increasing subsequences. -/
theorem hereditary_closure {F : Type} [OrdField F] (d : Pt F → Pt F → F)
    (Z : List (Pt F)) (r : List Nat)
    (hsorted : r.Pairwise (fun a b => a < b))
    (hlen : ∀ m ∈ r, m < Z.length) (h : SAd d Z) :
    SAd d (r.map (fun m => Z.getD m dfltPt)) := by
  intro i j k hi hj hk
  rw [List.length_map] at hk
  rw [getD_map_lt (fun m => Z.getD m dfltPt) 0 dfltPt r i (by omega),
      getD_map_lt (fun m => Z.getD m dfltPt) 0 dfltPt r j (by omega),
      getD_map_lt (fun m => Z.getD m dfltPt) 0 dfltPt r k (by omega)]
  exact h _ _ _
    (pairwise_get_lt r hsorted i j hi (by omega))
    (pairwise_get_lt r hsorted j k hj (by omega))
    (hlen _ (mem_getD_lt 0 r k hk))

/-- **Theorem 2 (monotone invariance).** Strictly rescaling a dissimilarity
by a monotone order embedding does not change order consistency. -/
theorem monotone_invariance {F : Type} [OrdField F] (d : Pt F → Pt F → F)
    (g : F → F) (hg : ∀ a b : F, a ≤ b ↔ g a ≤ g b) (Z : List (Pt F)) :
    SAd d Z ↔ SAd (fun x y => g (d x y)) Z := by
  constructor
  · intro h i j k hi hj hk
    exact (hg _ _).mp (h i j k hi hj hk)
  · intro h i j k hi hj hk
    exact (hg _ _).mpr (h i j k hi hj hk)

/-- **Corollary (composition form).** For a dissimilarity that factors
through a monotone order embedding, order consistency is decided on the
inner dissimilarity; this is the arcosh-free comparison reduction for
dissimilarities given by a monotone transform of a bilinear form. -/
theorem monotone_composition {F : Type} [OrdField F] (p : Pt F → Pt F → F)
    (g : F → F) (hg : ∀ a b : F, a ≤ b ↔ g a ≤ g b) (Z : List (Pt F)) :
    SAd p Z ↔ SAd (fun x y => g (p x y)) Z :=
  monotone_invariance p g hg Z


/-! ## The acute-turn relaxation (Theorem 3) -/

section RelaxField
variable {F : Type} [OrdField F]

instance : Trans (fun x y : F => x ≤ y) (fun x y : F => x ≤ y)
    (fun x y : F => x ≤ y) :=
  ⟨fun h1 h2 => OrdField.le_trans _ _ _ h1 h2⟩

theorem sub_le_sub_right {a b : F} (h : a ≤ b) (c : F) : a - c ≤ b - c := by
  have h1 : a + -c ≤ b + -c := add_le_add_right h (-c)
  rw [OrdField.sub_eq, OrdField.sub_eq]
  exact h1

theorem sub_le_of_nonneg {x z : F} (hz : 0 ≤ z) : x - z ≤ x := by
  have h1 : -z ≤ 0 := by
    have h1' := neg_le_neg hz
    rw [neg_zero_eq] at h1'
    exact h1'
  have h2 : -z + x ≤ 0 + x := add_le_add_right h1 x
  rw [OrdField.add_comm (-z) x, OrdField.zero_add] at h2
  rw [OrdField.sub_eq]
  exact h2

theorem add_pos {a b : F} (ha : ¬ (a ≤ 0)) (hb : ¬ (b ≤ 0)) : ¬ (a + b ≤ 0) := by
  intro h
  have hp : 0 ≤ a + b := by
    have h := add_le_add (nonneg_of_not_le_zero ha) (nonneg_of_not_le_zero hb)
    rw [add_zero] at h
    exact h
  have h1 : a + b = 0 := OrdField.le_antisymm (a + b) 0 h hp
  have h2 : b ≤ 0 := by
    have h4 : b = -a := by
      calc b = 0 + b := (OrdField.zero_add b).symm
        _ = -a + a + b := by rw [OrdField.neg_add_cancel a]
        _ = -a + (a + b) := OrdField.add_assoc (-a) a b
        _ = -a + 0 := by rw [h1]
        _ = -a := add_zero (-a)
    rw [h4]
    have h5 := neg_le_neg (nonneg_of_not_le_zero ha)
    rw [neg_zero_eq] at h5
    exact h5
  exact hb h2

end RelaxField

theorem add_sq_expand {F : Type} [OrdField F] (A B : F) :
    (A + B) * (A + B) = A * A + (A * B + A * B) + B * B := by
  rw [right_distrib, OrdField.add_mul, OrdField.add_mul, OrdField.mul_comm B A,
      OrdField.add_assoc (A * A) (A * B) (A * B + B * B),
      ← OrdField.add_assoc (A * B) (A * B) (B * B),
      OrdField.add_assoc (A * A) (A * B + A * B) (B * B)]

theorem sub_sq_expand {F : Type} [OrdField F] (B A : F) :
    (B - A) * (B - A) = B * B - (A * B + A * B) + A * A := by
  rw [sub_mul, mul_sub, mul_sub, OrdField.mul_comm B A,
      sub_sub_eq (B * B) (A * B) (A * A)]

theorem mul_shuffle_cb {F : Type} [OrdField F] (c B : F) :
    (c * B) * (c * B) = B * B * (c * c) := by
  rw [OrdField.mul_assoc c B (c * B), OrdField.mul_comm B (c * B),
      OrdField.mul_assoc c B B, ← OrdField.mul_assoc c c (B * B),
      OrdField.mul_comm (c * c) (B * B)]

theorem sq_pair_sum {F : Type} [OrdField F] (B u v : F)
    (huv : u * u + v * v = 1) :
    (B * u) * (B * u) + (B * v) * (B * v) = B * B := by
  rw [OrdField.mul_assoc B u (B * u), OrdField.mul_comm u (B * u),
      OrdField.mul_assoc B u u, OrdField.mul_assoc B v (B * v),
      OrdField.mul_comm v (B * v), OrdField.mul_assoc B v v,
      ← OrdField.add_mul, ← OrdField.add_mul B (u * u) (v * v), huv, mul_one]

theorem sum_map_sq_nonneg {F : Type} [OrdField F] {α : Type} (f : α → F) :
    ∀ (l : List α), 0 ≤ (l.map (fun a => f a * f a)).sum := by
  intro l
  induction l with
  | nil => rw [List.map_nil, List.sum_nil]; exact OrdField.le_refl (0:F)
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons]
    have h := add_le_add (sq_nonneg (f a)) ih
    rw [add_zero] at h
    exact h

theorem nsq_nonneg {F : Type} [OrdField F] (D : Nat) (x : Pt F) : 0 ≤ nsq D x :=
  sum_map_sq_nonneg x (List.range D)

theorem nrm_swap {F : Type} [OrdField F] (D : Nat) (x y : Pt F) :
    nrm D (x - y) = nrm D (y - x) := by
  have h1 : nsq D (x - y) = nsq D (y - x) := by
    rw [nsq_sub, nsq_sub, ip_comm D x y, OrdField.sub_eq, OrdField.sub_eq,
        OrdField.add_assoc (nsq D x) (-(ip D y x + ip D y x)) (nsq D y),
        OrdField.add_comm (-(ip D y x + ip D y x)) (nsq D y),
        ← OrdField.add_assoc (nsq D x) (nsq D y) (-(ip D y x + ip D y x)),
        OrdField.add_assoc (nsq D y) (-(ip D y x + ip D y x)) (nsq D x),
        OrdField.add_comm (-(ip D y x + ip D y x)) (nsq D x),
        ← OrdField.add_assoc (nsq D y) (nsq D x) (-(ip D y x + ip D y x)),
        OrdField.add_comm (nsq D y) (nsq D x)]
  unfold nrm
  rw [h1]

/-- The edge at position `i`. -/
def eAt {F : Type} [OrdField F] (Z : List (Pt F)) (i : Nat) : Pt F :=
  Z.getD (i + 1) dfltPt - Z.getD i dfltPt

theorem vadd_telescope {F : Type} [OrdField F] (Z : List (Pt F)) (t k : Nat) :
    eAt Z t + (Z.getD k dfltPt - Z.getD (t + 1) dfltPt)
      = Z.getD k dfltPt - Z.getD t dfltPt := by
  funext i
  simp only [eAt, add_apply, sub_apply, OrdField.sub_eq]
  rw [add_shuffle (Z.getD (t + 1) dfltPt i) (-Z.getD t dfltPt i)
        (Z.getD k dfltPt i) (-Z.getD (t + 1) dfltPt i),
      OrdField.add_comm (Z.getD (t + 1) dfltPt i) (Z.getD k dfltPt i),
      add_shuffle (Z.getD k dfltPt i) (Z.getD (t + 1) dfltPt i)
        (-Z.getD t dfltPt i) (-Z.getD (t + 1) dfltPt i),
      neg_add (Z.getD (t + 1) dfltPt i),
      add_zero]

/-- φ-self-approaching, algebraic form (Definition 5.1 of the paper): for
every pair `(i, k)` with `i + 1 < k`, the turn at `z_{i+1}` satisfies
`⟨e_i, z_k - z_{i+1}⟩ ≥ -‖e_i‖ ‖z_k - z_{i+1}‖ sin φ`. -/
def PhiSA {F : Type} [OrdField F] (D : Nat) (s : F) (Z : List (Pt F)) : Prop :=
  ∀ i k : Nat, i + 1 < k → k < Z.length →
    -(nrm D (eAt Z i) * nrm D (Z.getD k dfltPt - Z.getD (i + 1) dfltPt) * s)
      ≤ ip D (eAt Z i) (Z.getD k dfltPt - Z.getD (i + 1) dfltPt)

/-- Law of cosines with an obtuse turn. -/
theorem loc_lower {F : Type} [OrdField F] (D : Nat) (a b : Pt F) (s : F)
    (h : -(nrm D a * nrm D b * s) ≤ ip D a b) :
    nrm D a * nrm D a + nrm D b * nrm D b
      - (nrm D a * nrm D b * s + nrm D a * nrm D b * s) ≤ nsq D (a + b) := by
  have hA : nrm D a * nrm D a = nsq D a := sqr_sq (nsq_nonneg D a)
  have hB : nrm D b * nrm D b = nsq D b := sqr_sq (nsq_nonneg D b)
  have h2 : -(nrm D a * nrm D b * s) + -(nrm D a * nrm D b * s)
      ≤ ip D a b + ip D a b := add_le_add h h
  have h5 : nrm D a * nrm D a + (ip D a b + ip D a b) + nrm D b * nrm D b
      = nsq D (a + b) := by
    rw [hA, hB, nsq_add D a b]
  have h6 : nrm D a * nrm D a + nrm D b * nrm D b
      - (nrm D a * nrm D b * s + nrm D a * nrm D b * s)
      = nrm D a * nrm D a
        + (-(nrm D a * nrm D b * s) + -(nrm D a * nrm D b * s))
        + nrm D b * nrm D b := by
    rw [OrdField.sub_eq, neg_add_dist,
        OrdField.add_assoc (nrm D a * nrm D a) (nrm D b * nrm D b)
          (-(nrm D a * nrm D b * s) + -(nrm D a * nrm D b * s)),
        OrdField.add_comm (nrm D b * nrm D b)
          (-(nrm D a * nrm D b * s) + -(nrm D a * nrm D b * s)),
        ← OrdField.add_assoc (nrm D a * nrm D a)
          (-(nrm D a * nrm D b * s) + -(nrm D a * nrm D b * s))
          (nrm D b * nrm D b)]
  have hmid : nrm D a * nrm D a
      + (-(nrm D a * nrm D b * s) + -(nrm D a * nrm D b * s))
      + nrm D b * nrm D b
      ≤ nrm D a * nrm D a + (ip D a b + ip D a b) + nrm D b * nrm D b :=
    add_le_add (add_le_add (OrdField.le_refl _) h2) (OrdField.le_refl _)
  exact OrdField.le_trans _ _ _ (le_of_eq h6)
    (OrdField.le_trans _ _ _ hmid (le_of_eq h5))

/-- **Theorem 3, single additive step.** -/
theorem single_step_add {F : Type} [OrdField F] (D : Nat) (a b : Pt F)
    (s c : F) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hsc : s * s + c * c = 1)
    (h : -(nrm D a * nrm D b * s) ≤ ip D a b) :
    nrm D b - nrm D (a + b) ≤ nrm D a * s := by
  have hn : 0 ≤ nrm D (a + b) := sqr_nonneg _
  have hnN : nrm D (a + b) * nrm D (a + b) = nsq D (a + b) :=
    sqr_sq (nsq_nonneg D (a + b))
  have hloc := loc_lower D a b s h
  rw [← hnN] at hloc
  have hAs1 : nrm D a * s ≤ nrm D a := by
    have h1 := OrdField.mul_le_mul_left s 1 (nrm D a) hs1 (sqr_nonneg (nsq D a))
    rw [mul_one (nrm D a)] at h1
    exact h1
  have hAA : (nrm D a * s) * (nrm D a * s) ≤ nrm D a * nrm D a :=
    sq_le_sq_of_le hAs1 (mul_nonneg (sqr_nonneg (nsq D a)) hs)
  cases OrdField.le_total (nrm D b) (nrm D a * s) with
  | inl hcase =>
    have h1 : nrm D b - nrm D (a + b) ≤ nrm D b := sub_le_of_nonneg hn
    exact OrdField.le_trans _ _ _ h1 hcase
  | inr hcase2 =>
    have hsq : (nrm D b - nrm D a * s) * (nrm D b - nrm D a * s)
        ≤ nrm D (a + b) * nrm D (a + b) := by
      have e1 : (nrm D b - nrm D a * s) * (nrm D b - nrm D a * s)
          = nrm D b * nrm D b
            - (nrm D a * nrm D b * s + nrm D a * nrm D b * s)
            + (nrm D a * s) * (nrm D a * s) := by
        rw [sub_sq_expand (nrm D b) (nrm D a * s),
            OrdField.mul_assoc (nrm D a) s (nrm D b),
            OrdField.mul_comm s (nrm D b),
            ← OrdField.mul_assoc (nrm D a) (nrm D b) s]
      rw [e1]
      have h4 := add_le_add (OrdField.le_refl
        (nrm D b * nrm D b
          - (nrm D a * nrm D b * s + nrm D a * nrm D b * s))) hAA
      have h5 : nrm D b * nrm D b
          - (nrm D a * nrm D b * s + nrm D a * nrm D b * s)
          + nrm D a * nrm D a
          = nrm D a * nrm D a + nrm D b * nrm D b
            - (nrm D a * nrm D b * s + nrm D a * nrm D b * s) := by
        rw [OrdField.sub_eq,
            OrdField.add_assoc (nrm D b * nrm D b)
              (-(nrm D a * nrm D b * s + nrm D a * nrm D b * s))
              (nrm D a * nrm D a),
            OrdField.add_comm (-(nrm D a * nrm D b * s + nrm D a * nrm D b * s))
              (nrm D a * nrm D a),
            ← OrdField.add_assoc (nrm D b * nrm D b) (nrm D a * nrm D a)
              (-(nrm D a * nrm D b * s + nrm D a * nrm D b * s)),
            OrdField.add_comm (nrm D b * nrm D b) (nrm D a * nrm D a),
            ← OrdField.sub_eq]
      rw [h5] at h4
      exact OrdField.le_trans _ _ _ h4 hloc
    have hle : nrm D b - nrm D a * s ≤ nrm D (a + b) :=
      le_of_sq_le_sq hsq hn
    have h2 : nrm D b ≤ nrm D a * s + nrm D (a + b) := by
      have h3 : nrm D b - nrm D a * s + nrm D a * s
          ≤ nrm D (a + b) + nrm D a * s :=
        add_le_add hle (OrdField.le_refl _)
      rw [OrdField.sub_eq,
          OrdField.add_assoc (nrm D b) (-(nrm D a * s)) (nrm D a * s),
          OrdField.neg_add_cancel (nrm D a * s), add_zero,
          OrdField.add_comm] at h3
      exact h3
    have h4 : nrm D b - nrm D (a + b)
        ≤ nrm D a * s + nrm D (a + b) - nrm D (a + b) :=
      sub_le_sub_right h2 (nrm D (a + b))
    rw [add_sub_cancel] at h4
    exact h4

/-- **Theorem 3, single multiplicative step.** -/
theorem single_step_mult {F : Type} [OrdField F] (D : Nat) (a b : Pt F)
    (s c : F) (hsc : s * s + c * c = 1)
    (h : -(nrm D a * nrm D b * s) ≤ ip D a b) :
    c * nrm D b ≤ nrm D (a + b) := by
  have hn : 0 ≤ nrm D (a + b) := sqr_nonneg _
  have hnN : nrm D (a + b) * nrm D (a + b) = nsq D (a + b) :=
    sqr_sq (nsq_nonneg D (a + b))
  have hloc := loc_lower D a b s h
  rw [← hnN] at hloc
  have key : (nrm D a - nrm D b * s) * (nrm D a - nrm D b * s)
      + (nrm D b * c) * (nrm D b * c)
      = nrm D a * nrm D a + nrm D b * nrm D b
        - (nrm D a * nrm D b * s + nrm D a * nrm D b * s) := by
    have e1 : (nrm D a - nrm D b * s) * (nrm D a - nrm D b * s)
        = nrm D a * nrm D a
          - (nrm D a * nrm D b * s + nrm D a * nrm D b * s)
          + (nrm D b * s) * (nrm D b * s) := by
      rw [sub_sq_expand (nrm D a) (nrm D b * s),
          OrdField.mul_assoc (nrm D b) s (nrm D a),
          OrdField.mul_comm s (nrm D a),
          ← OrdField.mul_assoc (nrm D b) (nrm D a) s,
          OrdField.mul_comm (nrm D b) (nrm D a)]
    have e2 : (nrm D b * s) * (nrm D b * s) + (nrm D b * c) * (nrm D b * c)
        = nrm D b * nrm D b := sq_pair_sum (nrm D b) s c hsc
    rw [e1, OrdField.add_assoc, e2,
        OrdField.sub_eq,
        OrdField.add_assoc (nrm D a * nrm D a)
          (-(nrm D a * nrm D b * s + nrm D a * nrm D b * s)) (nrm D b * nrm D b),
        OrdField.add_comm (-(nrm D a * nrm D b * s + nrm D a * nrm D b * s))
          (nrm D b * nrm D b),
        ← OrdField.add_assoc (nrm D a * nrm D a) (nrm D b * nrm D b)
          (-(nrm D a * nrm D b * s + nrm D a * nrm D b * s)),
        ← OrdField.sub_eq]
  apply le_of_sq_le_sq _ hn
  have h1 : nrm D b * nrm D b * (c * c)
      ≤ (nrm D a - nrm D b * s) * (nrm D a - nrm D b * s)
        + (nrm D b * c) * (nrm D b * c) := by
    have hz : nrm D b * nrm D b * (c * c)
        = 0 + (nrm D b * c) * (nrm D b * c) := by
      rw [OrdField.zero_add, OrdField.mul_assoc (nrm D b) c (nrm D b * c),
          OrdField.mul_comm c (nrm D b * c),
          OrdField.mul_assoc (nrm D b) c c,
          OrdField.mul_assoc (nrm D b) (nrm D b) (c * c)]
    exact OrdField.le_trans _ _ _ (le_of_eq hz)
      (add_le_add (sq_nonneg _) (OrdField.le_refl _))
  rw [key] at h1
  exact OrdField.le_trans _ _ _ (le_of_eq (mul_shuffle_cb c (nrm D b)))
    (OrdField.le_trans _ _ _ h1 hloc)

/-- Sum of the edge lengths from position `i` over `n` steps. -/
def edgeSum {F : Type} [OrdField F] (D : Nat) (Z : List (Pt F)) (i n : Nat) : F :=
  match n with
  | 0 => 0
  | n + 1 => edgeSum D Z i n + nrm D (eAt Z (i + n))

/-- **Theorem 3 (additive reversal bound).** -/
theorem additive_bound {F : Type} [OrdField F] (D : Nat) (s c : F)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hsc : s * s + c * c = 1)
    (Z : List (Pt F)) (hphi : PhiSA D s Z) :
    ∀ i n k : Nat, i + n < k → k < Z.length →
      nrm D (Z.getD (i + n) dfltPt - Z.getD k dfltPt)
        - nrm D (Z.getD i dfltPt - Z.getD k dfltPt)
        ≤ s * edgeSum D Z i n := by
  intro i n
  induction n with
  | zero =>
    intro k _ _
    rw [Nat.add_zero]
    show nrm D (Z.getD i dfltPt - Z.getD k dfltPt)
        - nrm D (Z.getD i dfltPt - Z.getD k dfltPt) ≤ s * 0
    rw [sub_self, OrdField.mul_zero]
    exact OrdField.le_refl (0:F)
  | succ m ih =>
    intro k hnk hk
    have hstep : nrm D (Z.getD (i + m + 1) dfltPt - Z.getD k dfltPt)
        - nrm D (Z.getD (i + m) dfltPt - Z.getD k dfltPt)
        ≤ nrm D (eAt Z (i + m)) * s := by
      have hphi' := hphi (i + m) k (by omega) hk
      have hss := single_step_add D (eAt Z (i + m))
        (Z.getD k dfltPt - Z.getD (i + m + 1) dfltPt) s c hs hs1 hsc hphi'
      rw [vadd_telescope Z (i + m) k] at hss
      rw [nrm_swap D (Z.getD k dfltPt) (Z.getD (i + m + 1) dfltPt),
          nrm_swap D (Z.getD k dfltPt) (Z.getD (i + m) dfltPt)] at hss
      exact hss
    have hih := ih k (by omega) hk
    calc nrm D (Z.getD (i + (m + 1)) dfltPt - Z.getD k dfltPt)
        - nrm D (Z.getD i dfltPt - Z.getD k dfltPt)
        = (nrm D (Z.getD (i + m + 1) dfltPt - Z.getD k dfltPt)
            - nrm D (Z.getD (i + m) dfltPt - Z.getD k dfltPt))
          + (nrm D (Z.getD (i + m) dfltPt - Z.getD k dfltPt)
            - nrm D (Z.getD i dfltPt - Z.getD k dfltPt)) :=
          (sub_add_sub_cancel _ _ _).symm
      _ ≤ nrm D (eAt Z (i + m)) * s + s * edgeSum D Z i m :=
          add_le_add hstep hih
      _ = s * (edgeSum D Z i m + nrm D (eAt Z (i + m))) := by
          rw [OrdField.mul_comm (nrm D (eAt Z (i + m))) s,
              OrdField.add_comm (s * nrm D (eAt Z (i + m)))
                (s * edgeSum D Z i m),
              ← OrdField.add_mul s (edgeSum D Z i m)
                (nrm D (eAt Z (i + m)))]
      _ = s * edgeSum D Z i (m + 1) := rfl

/-- Powers for the multiplicative bound. -/
def npow {F : Type} [OrdField F] (c : F) : Nat → F
  | 0 => 1
  | n + 1 => npow c n * c

theorem npow_nonneg {F : Type} [OrdField F] {c : F} (hc : 0 ≤ c) :
    ∀ n : Nat, 0 ≤ npow c n := by
  intro n
  induction n with
  | zero => exact OrdField.zero_le_one
  | succ m ih => exact mul_nonneg ih hc

/-- **Theorem 3 (multiplicative reversal bound).** -/
theorem multiplicative_bound {F : Type} [OrdField F] (D : Nat) (s c : F)
    (hsc : s * s + c * c = 1) (hc : 0 ≤ c)
    (Z : List (Pt F)) (hphi : PhiSA D s Z) :
    ∀ n i k : Nat, i + n < k → k < Z.length →
      npow c n * nrm D (Z.getD (i + n) dfltPt - Z.getD k dfltPt)
        ≤ nrm D (Z.getD i dfltPt - Z.getD k dfltPt) := by
  intro n
  induction n with
  | zero =>
    intro i k _ _
    show 1 * nrm D (Z.getD (i + 0) dfltPt - Z.getD k dfltPt)
        ≤ nrm D (Z.getD i dfltPt - Z.getD k dfltPt)
    rw [Nat.add_zero, OrdField.one_mul]
    exact OrdField.le_refl _
  | succ m ih =>
    intro i k hik hk
    have hstep : c * nrm D (Z.getD (i + m + 1) dfltPt - Z.getD k dfltPt)
        ≤ nrm D (Z.getD (i + m) dfltPt - Z.getD k dfltPt) := by
      have hphi' := hphi (i + m) k (by omega) hk
      have hss := single_step_mult D (eAt Z (i + m))
        (Z.getD k dfltPt - Z.getD (i + m + 1) dfltPt) s c hsc hphi'
      rw [vadd_telescope Z (i + m) k] at hss
      rw [nrm_swap D (Z.getD k dfltPt) (Z.getD (i + m + 1) dfltPt),
          nrm_swap D (Z.getD k dfltPt) (Z.getD (i + m) dfltPt)] at hss
      exact hss
    have hih := ih i k (by omega) hk
    calc npow c (m + 1)
          * nrm D (Z.getD (i + (m + 1)) dfltPt - Z.getD k dfltPt)
        = npow c m * (c * nrm D (Z.getD (i + (m + 1)) dfltPt - Z.getD k dfltPt)) := by
          show npow c m * c * nrm D (Z.getD (i + (m + 1)) dfltPt - Z.getD k dfltPt)
              = npow c m * (c * nrm D (Z.getD (i + (m + 1)) dfltPt - Z.getD k dfltPt))
          rw [OrdField.mul_assoc]
      _ ≤ npow c m * nrm D (Z.getD (i + m) dfltPt - Z.getD k dfltPt) :=
          OrdField.mul_le_mul_left _ _ (npow c m) hstep (npow_nonneg hc m)
      _ ≤ nrm D (Z.getD i dfltPt - Z.getD k dfltPt) := hih

/-! ### Sharpness and the φ = 0 landscape -/

def ptConst {F : Type} [OrdField F] (t : F) : Pt F := fun _ => t

theorem ptConst_apply {F : Type} [OrdField F] (t : F) (i : Nat) :
    ptConst t i = t := rfl

theorem nsq_one {F : Type} [OrdField F] (x : Pt F) : nsq 1 x = x 0 * x 0 := by
  unfold nsq
  rw [ip_one]

/-- The sharpness witness for the multiplicative constant. -/
def sharpA {F : Type} [OrdField F] (s : F) : Pt F := fun i => if i = 0 then s else 0

def sharpB {F : Type} [OrdField F] (s c : F) : Pt F :=
  fun i => if i = 0 then -s else if i = 1 then c else 0

theorem sharpA_0 {F : Type} [OrdField F] (s : F) : sharpA s 0 = s := rfl

theorem sharpA_1 {F : Type} [OrdField F] (s : F) : sharpA s 1 = 0 := rfl

theorem sharpB_0 {F : Type} [OrdField F] (s c : F) : sharpB s c 0 = -s := rfl

theorem sharpB_1 {F : Type} [OrdField F] (s c : F) : sharpB s c 1 = c := rfl

theorem root_one {F : Type} [OrdField F] : sqr (1:F) = (1:F) := by
  have h1 : sqr (1:F) * sqr (1:F) = (1:F) * (1:F) := by
    rw [sqr_sq (a := (1:F)) OrdField.zero_le_one, OrdField.one_mul (1:F)]
  exact eq_of_sq_eq_sq h1 (sqr_nonneg (1:F)) OrdField.zero_le_one

/-- **Sharpness of the multiplicative constant**: the planar configuration
`a = (s, 0)`, `b = (-s, c)` satisfies the hypothesis with equality and
attains `‖a + b‖ = cos φ = sec φ · ‖b‖ · cos φ`, i.e. the single-step
multiplicative bound with equality. -/
theorem sharp_multiplicative {F : Type} [OrdField F] (s c : F)
    (hs : 0 ≤ s) (hc : 0 ≤ c) (hsc : s * s + c * c = 1) :
    ∃ a b : Pt F,
      -(nrm 2 a * nrm 2 b * s) ≤ ip 2 a b
        ∧ nrm 2 (a + b) = c * nrm 2 b := by
  have eA : nrm 2 (sharpA s) = s := by
    have e1 : nsq 2 (sharpA s) = s * s := by
      unfold nsq
      rw [ip_two, sharpA_0, sharpA_1, OrdField.mul_zero, add_zero]
    unfold nrm
    rw [e1, sqr_mul_self hs]
  have eB : nrm 2 (sharpB s c) = 1 := by
    have e1 : nsq 2 (sharpB s c) = s * s + c * c := by
      unfold nsq
      rw [ip_two, sharpB_0, sharpB_1, neg_mul_neg s s]
    unfold nrm
    rw [e1, hsc, root_one]
  have eip : ip 2 (sharpA s) (sharpB s c) = -(s * s) := by
    rw [ip_two, sharpA_0, sharpB_0, sharpA_1, sharpB_1, OrdField.mul_neg,
        zero_mul, add_zero]
  have eC : nrm 2 (sharpA s + sharpB s c) = c := by
    have hab0 : (sharpA s + sharpB s c) 0 = 0 := by
      rw [add_apply, sharpA_0, sharpB_0, neg_add]
    have hab1 : (sharpA s + sharpB s c) 1 = c := by
      rw [add_apply, sharpA_1, sharpB_1, OrdField.zero_add]
    have e1 : nsq 2 (sharpA s + sharpB s c) = c * c := by
      unfold nsq
      rw [ip_two, hab0, hab1, OrdField.mul_zero, OrdField.zero_add]
    unfold nrm
    rw [e1, sqr_mul_self hc]
  refine ⟨sharpA s, sharpB s c, ?_, ?_⟩
  · rw [eA, eB, eip, mul_one s]
    exact OrdField.le_refl _
  · rw [eC, eB, mul_one]

/-- **Proposition (φ = 0 landscape), part 2.** The exact consecutive-pair
criterion in turn coordinates: the pair test for `(i, k)` is
`⟨e_i, z_k - z_{i+1}⟩ ≥ -½‖e_i‖²`. -/
theorem consecutive_pair_char {F : Type} [OrdField F] (D : Nat) (a u : Pt F) :
    (nsq D u ≤ nsq D (a + u)) ↔ (-(nsq D a) ≤ ip D a u + ip D a u) := by
  have e1 : nsq D (a + u) = nsq D a + (ip D a u + ip D a u) + nsq D u :=
    nsq_add D a u
  rw [e1]
  constructor
  · intro h
    have h1 : nsq D u - nsq D u
        ≤ (nsq D a + (ip D a u + ip D a u) + nsq D u) - nsq D u :=
      sub_le_sub_right h (nsq D u)
    rw [sub_self, add_sub_cancel] at h1
    apply le_of_sub_nonneg
    rw [OrdField.sub_eq, OrdField.neg_neg, OrdField.add_comm]
    exact h1
  · intro h
    apply le_of_sub_nonneg
    have h3 := sub_nonneg_of_le h
    rw [OrdField.sub_eq, OrdField.neg_neg, OrdField.add_comm] at h3
    rw [add_sub_cancel]
    exact h3

/-- **Proposition (φ = 0 landscape), part 1.** Locally obtuse chains are
vertex-self-approaching. -/
theorem obtuse_implies_pair {F : Type} [OrdField F] (D : Nat)
    (Z : List (Pt F))
    (hobt : ∀ i k : Nat, i + 1 < k → k < Z.length →
      0 ≤ ip D (eAt Z i) (Z.getD k dfltPt - Z.getD (i + 1) dfltPt)) :
    ∀ i k : Nat, i + 1 < k → k < Z.length →
      -(nsq D (eAt Z i))
        ≤ ip D (eAt Z i) (Z.getD k dfltPt - Z.getD (i + 1) dfltPt)
          + ip D (eAt Z i) (Z.getD k dfltPt - Z.getD (i + 1) dfltPt) := by
  intro i k hik hk
  have h := hobt i k hik hk
  have h1 : -(nsq D (eAt Z i)) ≤ 0 := by
    have h2 := neg_le_neg (nsq_nonneg D (eAt Z i))
    rw [neg_zero_eq] at h2
    exact h2
  have h3 := add_le_add h h
  rw [add_zero] at h3
  exact OrdField.le_trans _ _ _ h1 h3

/-- **Proposition (φ = 0 landscape), separator.** The chain `(0, 1, w)`
with `2w = 1` in one dimension is vertex-self-approaching but not locally
obtuse; the two notions are genuinely different. -/
theorem witness_sa_not_obtuse {F : Type} [OrdField F] (w : F) (hw : w + w = 1) :
    ∃ Z : List (Pt F),
      (∀ i j k : Nat, i < j → j < k → k < Z.length →
        nsq 1 (Z.getD j dfltPt - Z.getD k dfltPt)
          ≤ nsq 1 (Z.getD i dfltPt - Z.getD k dfltPt))
      ∧ ¬ (∀ i k : Nat, i + 1 < k → k < Z.length →
          0 ≤ ip 1 (eAt Z i) (Z.getD k dfltPt - Z.getD (i + 1) dfltPt)) := by
  have hw0 : 0 ≤ w := by
    cases OrdField.le_total w 0 with
    | inl h =>
      exfalso
      have h1 : w + w ≤ 0 + 0 := add_le_add h h
      rw [add_zero] at h1
      rw [hw] at h1
      exact zero_lt_one h1
    | inr h2 => exact h2
  have hw1 : w ≤ 1 := by
    have h1 : w + 0 ≤ w + w := OrdField.add_le_add_left 0 w w hw0
    rw [add_zero, hw] at h1
    exact h1
  have hw2 : 1 - w ≤ w := by
    rw [← hw, add_sub_cancel w w]
    exact OrdField.le_refl w
  have hw3 : 0 ≤ 1 - w := sub_nonneg_of_le hw1
  have hwne : w ≠ 1 := by
    intro he
    rw [he] at hw
    have h2 : (1:F) + (1:F) = (1:F) + 0 := by rw [hw, add_zero]
    have h3 : (1:F) = 0 := add_eq_of_add_eq (1:F) (1:F) 0 h2
    exact OrdField.zero_ne_one h3.symm
  have hcontra : ¬(0 ≤ w - 1) := by
    intro h0
    have h1 : w - 1 ≤ 0 := sub_nonpos_of_le hw1
    have h2 : w - 1 = 0 := OrdField.le_antisymm (w - 1) 0 h1 h0
    exact hwne (eq_of_sub_eq_zero h2)
  have hz0 : ([ptConst 0, ptConst 1, ptConst w] : List (Pt F)).getD 0 dfltPt
      = ptConst 0 := by
    rw [getD_of_lt 0 (by simp) dfltPt]
    rfl
  have hz1 : ([ptConst 0, ptConst 1, ptConst w] : List (Pt F)).getD 1 dfltPt
      = ptConst 1 := by
    rw [getD_of_lt 1 (by simp) dfltPt]
    rfl
  have hz2 : ([ptConst 0, ptConst 1, ptConst w] : List (Pt F)).getD 2 dfltPt
      = ptConst w := by
    rw [getD_of_lt 2 (by simp) dfltPt]
    rfl
  have hlen : ([ptConst 0, ptConst 1, ptConst w] : List (Pt F)).length = 3 := rfl
  refine ⟨[ptConst 0, ptConst 1, ptConst w], ?_, ?_⟩
  · intro i j k hi hj hk
    rw [hlen] at hk
    have hijk : i = 0 ∧ j = 1 ∧ k = 2 := by omega
    rw [hijk.1, hijk.2.1, hijk.2.2]
    have e12 : nsq 1
        (([ptConst 0, ptConst 1, ptConst w] : List (Pt F)).getD 1 dfltPt
          - ([ptConst 0, ptConst 1, ptConst w] : List (Pt F)).getD 2 dfltPt)
        = (1 - w) * (1 - w) := by
      rw [hz1, hz2, nsq_one, sub_apply, ptConst_apply, ptConst_apply]
    have e02 : nsq 1
        (([ptConst 0, ptConst 1, ptConst w] : List (Pt F)).getD 0 dfltPt
          - ([ptConst 0, ptConst 1, ptConst w] : List (Pt F)).getD 2 dfltPt)
        = w * w := by
      rw [hz0, hz2, nsq_one, sub_apply, ptConst_apply, ptConst_apply,
          OrdField.sub_eq, OrdField.zero_add, neg_mul_neg w w]
    rw [e12, e02]
    exact sq_le_sq_of_le hw2 hw3
  · intro hall
    have h02 := hall 0 2 (by simp) (by rw [hlen]; simp)
    have he0 : eAt [ptConst 0, ptConst 1, ptConst w] 0
        = ptConst 1 - ptConst 0 := rfl
    rw [he0, hz2, hz1] at h02
    rw [ip_one] at h02
    simp only [sub_apply, ptConst_apply] at h02
    rw [sub_zero, OrdField.one_mul] at h02
    exact hcontra h02


/-! ### Far-pair cancellation family (right-nested sums) -/

section CancelFamily
variable {F : Type} [OrdField F]

theorem cr0 (a y : F) : a + (-a + y) = y := by
  rw [← OrdField.add_assoc, neg_add, OrdField.zero_add]

theorem cr1 (a x y : F) : a + (x + (-a + y)) = x + y := by
  rw [OrdField.add_comm a (x + (-a + y)),
      OrdField.add_assoc x (-a + y) a,
      OrdField.add_comm (-a + y) a, cr0 a y]

theorem cr2 (a x1 x y : F) : a + (x1 + (x + (-a + y))) = x1 + (x + y) := by
  rw [OrdField.add_comm a (x1 + (x + (-a + y))),
      OrdField.add_assoc x1 (x + (-a + y)) a,
      OrdField.add_comm (x + (-a + y)) a, cr1 a x y]

theorem cr3 (a x1 x2 x y : F) :
    a + (x1 + (x2 + (x + (-a + y)))) = x1 + (x2 + (x + y)) := by
  rw [OrdField.add_comm a (x1 + (x2 + (x + (-a + y)))),
      OrdField.add_assoc x1 (x2 + (x + (-a + y))) a,
      OrdField.add_comm (x2 + (x + (-a + y))) a, cr2 a x2 x y]

theorem cr4 (a x1 x2 x3 x y : F) :
    a + (x1 + (x2 + (x3 + (x + (-a + y))))) = x1 + (x2 + (x3 + (x + y))) := by
  rw [OrdField.add_comm a (x1 + (x2 + (x3 + (x + (-a + y))))),
      OrdField.add_assoc x1 (x2 + (x3 + (x + (-a + y)))) a,
      OrdField.add_comm (x2 + (x3 + (x + (-a + y)))) a, cr3 a x2 x3 x y]

theorem cr5 (a x1 x2 x3 x4 x y : F) :
    a + (x1 + (x2 + (x3 + (x4 + (x + (-a + y))))))
      = x1 + (x2 + (x3 + (x4 + (x + y)))) := by
  rw [OrdField.add_comm a (x1 + (x2 + (x3 + (x4 + (x + (-a + y)))))),
      OrdField.add_assoc x1 (x2 + (x3 + (x4 + (x + (-a + y))))) a,
      OrdField.add_comm (x2 + (x3 + (x4 + (x + (-a + y))))) a, cr4 a x2 x3 x4 x y]

theorem cl0 (a y : F) : -a + (a + y) = y := by
  rw [← OrdField.add_assoc, OrdField.neg_add_cancel, OrdField.zero_add]

theorem cl1 (a x y : F) : -a + (x + (a + y)) = x + y := by
  rw [OrdField.add_comm (-a) (x + (a + y)),
      OrdField.add_assoc x (a + y) (-a),
      OrdField.add_comm (a + y) (-a), cl0 a y]

theorem cl2 (a x1 x y : F) : -a + (x1 + (x + (a + y))) = x1 + (x + y) := by
  rw [OrdField.add_comm (-a) (x1 + (x + (a + y))),
      OrdField.add_assoc x1 (x + (a + y)) (-a),
      OrdField.add_comm (x + (a + y)) (-a), cl1 a x y]

theorem cl3 (a x1 x2 x y : F) :
    -a + (x1 + (x2 + (x + (a + y)))) = x1 + (x2 + (x + y)) := by
  rw [OrdField.add_comm (-a) (x1 + (x2 + (x + (a + y)))),
      OrdField.add_assoc x1 (x2 + (x + (a + y))) (-a),
      OrdField.add_comm (x2 + (x + (a + y))) (-a), cl2 a x2 x y]

theorem cl4 (a x1 x2 x3 x y : F) :
    -a + (x1 + (x2 + (x3 + (x + (a + y))))) = x1 + (x2 + (x3 + (x + y))) := by
  rw [OrdField.add_comm (-a) (x1 + (x2 + (x3 + (x + (a + y))))),
      OrdField.add_assoc x1 (x2 + (x3 + (x + (a + y)))) (-a),
      OrdField.add_comm (x2 + (x3 + (x + (a + y)))) (-a), cl3 a x2 x3 x y]

theorem cl5 (a x1 x2 x3 x4 x y : F) :
    -a + (x1 + (x2 + (x3 + (x4 + (x + (a + y))))))
      = x1 + (x2 + (x3 + (x4 + (x + y)))) := by
  rw [OrdField.add_comm (-a) (x1 + (x2 + (x3 + (x4 + (x + (a + y)))))),
      OrdField.add_assoc x1 (x2 + (x3 + (x4 + (x + (a + y))))) (-a),
      OrdField.add_comm (x2 + (x3 + (x4 + (x + (a + y))))) (-a),
      cl4 a x2 x3 x4 x y]

theorem crT1 (a x1 : F) : a + (x1 + -a) = x1 := by
  rw [OrdField.add_comm x1 (-a), cr0 a x1]

theorem crT2 (a x1 x2 : F) : a + (x1 + (x2 + -a)) = x1 + x2 := by
  rw [OrdField.add_comm x2 (-a), cr1 a x1 x2]

theorem clT1 (a x1 : F) : -a + (x1 + a) = x1 := by
  rw [OrdField.add_comm x1 a, cl0 a x1]

theorem gather2 (a x y : F) : a + (x + (a + y)) = a + a + (x + y) := by
  rw [← OrdField.add_assoc a x (a + y), add_shuffle a x a y]

end CancelFamily

/-- The scaled sharpness witness for the additive constant. -/
def sharpC {F : Type} [OrdField F] (B s c : F) : Pt F :=
  fun i => if i = 0 then -B * s else if i = 1 then B * c else 0

theorem sharpC_0 {F : Type} [OrdField F] (B s c : F) :
    sharpC B s c 0 = -B * s := rfl

theorem sharpC_1 {F : Type} [OrdField F] (B s c : F) :
    sharpC B s c 1 = B * c := rfl

theorem sharp_additive {F : Type} [OrdField F] (s c ε B : F)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hε : ¬(ε ≤ 0)) (hsc : s * s + c * c = 1)
    (hB : B * (ε + ε) = 1 - s * s + (ε + ε)) (hB0 : 0 ≤ B) :
    ∃ a b : Pt F,
      -(nrm 2 a * nrm 2 b * s) ≤ ip 2 a b
        ∧ ¬(nrm 2 b - nrm 2 (a + b) ≤ nrm 2 a * s - ε) := by
  have hεp : 0 ≤ ε := nonneg_of_not_le_zero hε
  have hss1 : s * s ≤ 1 := by
    have h := add_le_add (OrdField.le_refl (s * s)) (sq_nonneg c)
    rw [add_zero] at h
    exact OrdField.le_trans (s * s) (s * s + c * c) 1 h (le_of_eq hsc)
  have hp1 : 0 ≤ 1 - s * s := sub_nonneg_of_le hss1
  have hB1 : 1 ≤ B := by
    have h1 : (ε + ε) * 1 ≤ (ε + ε) * B := by
      rw [OrdField.mul_comm (ε + ε) B, hB, mul_one (ε + ε)]
      have h2 := add_le_add hp1 (OrdField.le_refl (ε + ε))
      rw [OrdField.zero_add] at h2
      exact h2
    exact le_mul_cancel (add_pos hε hε) h1
  have hse : s * ε ≤ ε := by
    have h1 := OrdField.mul_le_mul_left s 1 ε hs1 hεp
    rw [mul_one ε, OrdField.mul_comm ε s] at h1
    exact h1
  have h1s : 0 ≤ 1 - s := sub_nonneg_of_le hs1
  have hBsep : 0 ≤ B - s + ε := by
    have h1 : 1 - s ≤ B - s := sub_le_sub_right hB1 s
    have h2 : 0 ≤ B - s := OrdField.le_trans 0 (1 - s) (B - s) h1s h1
    have h3 := add_le_add h2 hεp
    rw [add_zero] at h3
    exact h3
  -- norms of the witness pieces
  have eA1 : nrm 2 (sharpA (1:F)) = 1 := by
    have e1 : nsq 2 (sharpA (1:F)) = 1 * 1 := by
      unfold nsq
      rw [ip_two, sharpA_0, sharpA_1, OrdField.mul_zero, add_zero]
    unfold nrm
    rw [e1, OrdField.one_mul (1:F), root_one]
  have eB : nrm 2 (sharpC B s c) = B := by
    have e1 : nsq 2 (sharpC B s c) = B * B := by
      unfold nsq
      rw [ip_two, sharpC_0, sharpC_1, neg_mul B s, neg_mul_neg (B * s) (B * s),
          sq_pair_sum B s c hsc]
    unfold nrm
    rw [e1, sqr_mul_self hB0]
  have eip : ip 2 (sharpA (1:F)) (sharpC B s c) = -(B * s) := by
    rw [ip_two, sharpA_0, sharpC_0, sharpA_1, sharpC_1, neg_mul B s,
        OrdField.one_mul (-(B * s)), zero_mul (B * c), add_zero]
  have hab0 : (sharpA (1:F) + sharpC B s c) 0 = 1 - B * s := by
    rw [add_apply, sharpA_0, sharpC_0, neg_mul B s, ← OrdField.sub_eq]
  have hab1 : (sharpA (1:F) + sharpC B s c) 1 = B * c := by
    rw [add_apply, sharpA_1, sharpC_1, OrdField.zero_add]
  have eC : nsq 2 (sharpA (1:F) + sharpC B s c)
      = 1 - (B * s + B * s) + B * B := by
    have e1 : nsq 2 (sharpA (1:F) + sharpC B s c)
        = (1 - B * s) * (1 - B * s) + (B * c) * (B * c) := by
      unfold nsq
      rw [ip_two, hab0, hab1]
    rw [e1, sub_sq_expand (1:F) (B * s), OrdField.one_mul (1:F),
        mul_one (B * s), OrdField.add_assoc, sq_pair_sum B s c hsc]
  have eN : nrm 2 (sharpA (1:F) + sharpC B s c)
      = sqr (1 - (B * s + B * s) + B * B) := by
    unfold nrm
    rw [eC]
  refine ⟨sharpA (1:F), sharpC B s c, ?_, ?_⟩
  · rw [eA1, eB, eip, OrdField.one_mul B]
    exact OrdField.le_refl _
  · rw [eB, eN, eA1, OrdField.one_mul s]
    -- goal: ¬(B - sqr R ≤ s - ε)
    -- key: sqr R < B - s + ε
    have hkey : ¬((B - s + ε) * (B - s + ε)
        ≤ 1 - (B * s + B * s) + B * B) := by
      have hB2 : B * ε + B * ε = 1 + -(s * s) + (ε + ε) := by
        rw [← OrdField.add_mul B ε ε, hB, OrdField.sub_eq]
      have hdiff : (B - s + ε) * (B - s + ε)
          - (1 - (B * s + B * s) + B * B)
          = ε * ε + (ε + ε) - (s * ε + s * ε) := by
        rw [add_sq_expand (B - s) ε, sub_sq_expand B s, sub_mul B s ε,
            OrdField.mul_comm s B]
        simp only [OrdField.sub_eq, neg_add_dist, OrdField.neg_neg,
          OrdField.add_assoc, OrdField.add_comm]
        simp only [gather2, hB2]
        simp only [cr0, cr1, cr2, cr3, cr4, cr5, crT1, crT2,
          cl0, cl1, cl2, cl3, cl4, cl5, clT1, neg_add]
        simp only [OrdField.add_assoc, OrdField.add_comm]
        simp only [cr0, cr1, cr2, cr3, cr4, cr5, crT1, crT2,
          cl0, cl1, cl2, cl3, cl4, cl5, clT1, neg_add]
        rw [OrdField.add_comm (ε * ε) (ε + (ε + (-(s * ε) + -(s * ε)))),
            OrdField.add_assoc ε (ε + (-(s * ε) + -(s * ε))) (ε * ε),
            OrdField.add_assoc ε (-(s * ε) + -(s * ε)) (ε * ε),
            OrdField.add_comm (-(s * ε) + -(s * ε)) (ε * ε)]
      have hDpos : ¬(ε * ε + (ε + ε) - (s * ε + s * ε) ≤ 0) := by
        intro h0
        have h1 : s * ε + s * ε ≤ ε + ε := add_le_add hse hse
        have h3 : ε + ε - (s * ε + s * ε) ≥ 0 := sub_nonneg_of_le h1
        have h4 : (ε * ε + (ε + ε)) - (s * ε + s * ε)
            = ε * ε + ((ε + ε) - (s * ε + s * ε)) := by
          rw [OrdField.sub_eq, OrdField.sub_eq, OrdField.add_assoc]
        rw [h4] at h0
        have h5 := add_le_add (OrdField.le_refl (ε * ε)) h3
        rw [add_zero] at h5
        exact mul_pos hε hε (OrdField.le_trans (ε * ε) _ 0 h5 h0)
      intro hcon
      apply hDpos
      have h1 : (B - s + ε) * (B - s + ε)
          - (1 - (B * s + B * s) + B * B) ≤ 0 := sub_nonpos_of_le hcon
      rw [hdiff] at h1
      exact h1
    have hRnn : 0 ≤ 1 - (B * s + B * s) + B * B := by
      rw [← eC]
      exact nsq_nonneg 2 _
    have hsqr : ¬(B - s + ε
        ≤ sqr (1 - (B * s + B * s) + B * B)) :=
      sqr_lt_of_sq_lt hBsep hRnn hkey
    intro hgoal
    apply hsqr
    have h1 : B ≤ (s - ε) + sqr (1 - (B * s + B * s) + B * B) := by
      have h2 : B - sqr (1 - (B * s + B * s) + B * B)
          + sqr (1 - (B * s + B * s) + B * B)
          ≤ (s - ε) + sqr (1 - (B * s + B * s) + B * B) :=
        add_le_add_right hgoal
          (sqr (1 - (B * s + B * s) + B * B))
      rw [OrdField.sub_eq, OrdField.add_assoc, OrdField.neg_add_cancel,
          add_zero] at h2
      exact h2
    have h3 : B + ε
        ≤ ((s - ε) + sqr (1 - (B * s + B * s) + B * B)) + ε :=
      add_le_add_right h1 ε
    rw [OrdField.add_assoc (s - ε) (sqr (1 - (B * s + B * s) + B * B)) ε,
        OrdField.add_comm (sqr (1 - (B * s + B * s) + B * B)) ε,
        ← OrdField.add_assoc (s - ε) ε (sqr (1 - (B * s + B * s) + B * B)),
        OrdField.sub_eq,
        OrdField.add_assoc s (-(ε)) ε,
        OrdField.neg_add_cancel ε,
        add_zero s,
        OrdField.add_comm s (sqr (1 - (B * s + B * s) + B * B))] at h3
    have h5 : (B - s + ε) + s = B + ε := by
      rw [OrdField.sub_eq, OrdField.add_assoc (B + -s) ε s,
          OrdField.add_comm ε s, ← OrdField.add_assoc (B + -s) s ε,
          OrdField.add_assoc B (-s) s, OrdField.neg_add_cancel s, add_zero B]
    have h6 : B + ε
        ≤ sqr (1 - (B * s + B * s) + B * B) + s := h3
    have h7 := le_sub_of_add_le (a := B - s + ε) (c := s)
      (b := sqr (1 - (B * s + B * s) + B * B) + s) (by rw [h5]; exact h6)
    rw [add_sub_cancel] at h7
    exact h7

/-! ## Cauchy–Schwarz, the triangle inequality, and the margin -/

def vsmul {F : Type} [OrdField F] (t : F) (x : Pt F) : Pt F := fun i => t * x i

theorem vsmul_apply {F : Type} [OrdField F] (t : F) (x : Pt F) (i : Nat) :
    vsmul t x i = t * x i := rfl

theorem sum_map_smul {F : Type} [OrdField F] {α : Type} (t : F) (f : α → F) :
    ∀ (l : List α), (l.map (fun a => t * f a)).sum = t * (l.map f).sum := by
  intro l
  induction l with
  | nil =>
    rw [List.map_nil, List.sum_nil, List.map_nil, List.sum_nil, OrdField.mul_zero]
  | cons a u ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih,
        ← OrdField.add_mul]

theorem ip_vsmul_left {F : Type} [OrdField F] (D : Nat) (t : F) (x y : Pt F) :
    ip D (vsmul t x) y = t * ip D x y := by
  unfold ip
  simp only [vsmul]
  have h : ∀ i ∈ List.range D,
      (fun i => t * x i * y i) i = (fun i => t * (x i * y i)) i :=
    fun i _ => OrdField.mul_assoc t (x i) (y i)
  rw [list_map_congr _ _ _ h, sum_map_smul t (fun i => x i * y i)]

theorem ip_vsmul_right {F : Type} [OrdField F] (D : Nat) (t : F) (x y : Pt F) :
    ip D x (vsmul t y) = t * ip D x y := by
  rw [ip_comm, ip_vsmul_left, ip_comm D y x]

theorem sum_map_zero {F : Type} [OrdField F] {α : Type} (f : α → F) :
    ∀ (l : List α), (∀ a ∈ l, f a = 0) → (l.map f).sum = 0 := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a u ih =>
    intro h
    rw [List.map_cons, List.sum_cons, h a (by simp), OrdField.zero_add,
        ih (fun b hb => h b (by simp [hb]))]

theorem sum_sq_zero {F : Type} [OrdField F] {α : Type} (f : α → F) :
    ∀ (l : List α), (l.map (fun a => f a * f a)).sum = 0 → ∀ a ∈ l, f a = 0 := by
  intro l
  induction l with
  | nil => intro _ a ha; nomatch ha
  | cons b u ih =>
    intro h a ha
    rw [List.map_cons, List.sum_cons] at h
    have hrest : 0 ≤ (List.map (fun a => f a * f a) u).sum :=
      sum_map_sq_nonneg f u
    have hhead : f b * f b = 0 := by
      have h1 : f b * f b ≤ f b * f b + (List.map (fun a => f a * f a) u).sum := by
        have h2 := add_le_add (OrdField.le_refl (f b * f b)) hrest
        rw [add_zero] at h2
        exact h2
      have h3 : f b * f b ≤ 0 := OrdField.le_trans _ _ _ h1 (le_of_eq h)
      exact OrdField.le_antisymm (f b * f b) 0 h3 (sq_nonneg (f b))
    rw [hhead, OrdField.zero_add] at h
    rcases List.mem_cons.mp ha with heq | hatail
    · rw [heq]
      exact (OrdField.mul_eq_zero (f b) (f b) hhead).elim id id
    · exact ih h a hatail

theorem nrm_sq {F : Type} [OrdField F] (D : Nat) (x : Pt F) :
    nrm D x * nrm D x = nsq D x := sqr_sq (nsq_nonneg D x)

theorem mul_three {F : Type} [OrdField F] (A B C D' : F) :
    A * (B - (C + C) + D') = A * B - (A * C + A * C) + A * D' := by
  rw [OrdField.add_mul A (B - (C + C)) D',
      OrdField.mul_comm A (B - (C + C)), sub_mul B (C + C) A,
      right_distrib C C A, OrdField.mul_comm B A, OrdField.mul_comm C A]

theorem cauchy_schwarz {F : Type} [OrdField F] (D : Nat) (x y : Pt F) :
    ip D x y * ip D x y ≤ nsq D x * nsq D y := by
  by_cases hnle : nsq D y ≤ 0
  · have hny : nsq D y = 0 :=
      OrdField.le_antisymm (nsq D y) 0 hnle (nsq_nonneg D y)
    have hy0 : ∀ i ∈ List.range D, y i = 0 := sum_sq_zero y (List.range D) hny
    have hip0 : ip D x y = 0 := by
      unfold ip
      exact sum_map_zero (fun i => x i * y i) (List.range D)
        (fun i hi => by rw [hy0 i hi, OrdField.mul_zero])
    rw [hip0, OrdField.mul_zero, hny, OrdField.mul_zero]
    exact OrdField.le_refl (0:F)
  · have hnn : nsq D y ≠ 0 := by
      intro he0
      exact hnle (le_of_eq he0)
    have ht : (ip D x y / nsq D y) * nsq D y = ip D x y := by
      rw [OrdField.mul_comm]
      exact div_mul_cancel hnn
    have e1 : nsq D (vsmul (ip D x y / nsq D y) y)
        = (ip D x y / nsq D y) * ((ip D x y / nsq D y) * nsq D y) := by
      unfold nsq
      rw [ip_vsmul_left, ip_vsmul_right]
    have e2 : ip D x (vsmul (ip D x y / nsq D y) y)
        = (ip D x y / nsq D y) * ip D x y := ip_vsmul_right D _ x y
    have hq : 0 ≤ nsq D y * nsq D (x - vsmul (ip D x y / nsq D y) y) :=
      mul_nonneg (nsq_nonneg D y) (nsq_nonneg D _)
    have hexp : nsq D y * nsq D (x - vsmul (ip D x y / nsq D y) y)
        = nsq D y * nsq D x - (ip D x y * ip D x y + ip D x y * ip D x y)
          + ip D x y * ip D x y := by
      rw [nsq_sub D x (vsmul (ip D x y / nsq D y) y), e2, e1, mul_three,
          ← OrdField.mul_assoc (nsq D y) (ip D x y / nsq D y)
            ((ip D x y / nsq D y) * nsq D y),
          OrdField.mul_comm (nsq D y) (ip D x y / nsq D y), ht,
          ← OrdField.mul_assoc (nsq D y) (ip D x y / nsq D y) (ip D x y),
          OrdField.mul_comm (nsq D y) (ip D x y / nsq D y), ht]
    have hfin : nsq D y * nsq D x - (ip D x y * ip D x y + ip D x y * ip D x y)
        + ip D x y * ip D x y
        = nsq D y * nsq D x - ip D x y * ip D x y := by
      rw [OrdField.sub_eq, neg_add_dist,
          ← OrdField.add_assoc (nsq D y * nsq D x)
            (-(ip D x y * ip D x y)) (-(ip D x y * ip D x y)),
          OrdField.add_assoc
            (nsq D y * nsq D x + -(ip D x y * ip D x y))
            (-(ip D x y * ip D x y)) (ip D x y * ip D x y),
          OrdField.neg_add_cancel (ip D x y * ip D x y),
          add_zero, ← OrdField.sub_eq]
    rw [hexp, hfin] at hq
    have h1 := le_of_sub_nonneg hq
    rw [OrdField.mul_comm (nsq D x) (nsq D y)]
    exact h1

theorem ip_abs_le {F : Type} [OrdField F] (D : Nat) (a b : Pt F) :
    ip D a b ≤ nrm D a * nrm D b := by
  cases OrdField.le_total (ip D a b) 0 with
  | inl h1 =>
    exact OrdField.le_trans _ _ _ h1
      (mul_nonneg (sqr_nonneg (nsq D a)) (sqr_nonneg (nsq D b)))
  | inr h2 =>
    have hcs := cauchy_schwarz D a b
    have hAB2 : (nrm D a * nrm D b) * (nrm D a * nrm D b)
        = nsq D a * nsq D b := by
      rw [OrdField.mul_assoc (nrm D a) (nrm D b) (nrm D a * nrm D b),
          OrdField.mul_comm (nrm D b) (nrm D a * nrm D b),
          OrdField.mul_assoc (nrm D a) (nrm D b) (nrm D b),
          ← OrdField.mul_assoc (nrm D a) (nrm D a) (nrm D b * nrm D b),
          nrm_sq D a, nrm_sq D b]
    rw [← hAB2] at hcs
    exact le_of_sq_le_sq hcs
      (mul_nonneg (sqr_nonneg (nsq D a)) (sqr_nonneg (nsq D b)))

theorem triangle {F : Type} [OrdField F] (D : Nat) (a b : Pt F) :
    nrm D (a + b) ≤ nrm D a + nrm D b := by
  have h1 : nsq D (a + b) ≤ (nrm D a + nrm D b) * (nrm D a + nrm D b) := by
    rw [nsq_add D a b, add_sq_expand (nrm D a) (nrm D b), nrm_sq D a,
        nrm_sq D b]
    exact add_le_add (add_le_add (OrdField.le_refl _)
      (add_le_add (ip_abs_le D a b) (ip_abs_le D a b))) (OrdField.le_refl _)
  have hp : 0 ≤ nrm D a + nrm D b := by
    have h := add_le_add (sqr_nonneg (nsq D a)) (sqr_nonneg (nsq D b))
    rw [add_zero] at h
    exact h
  rw [← sqr_mul_self hp]
  exact sqr_le_sqr (nsq_nonneg D (a + b)) h1

theorem reverse_triangle1 {F : Type} [OrdField F] (D : Nat) (a u : Pt F) :
    nrm D (a + u) - nrm D u ≤ nrm D a := by
  have h1 : nrm D (a + u) ≤ nrm D a + nrm D u := triangle D a u
  have h2 : nrm D (a + u) - nrm D u ≤ nrm D a + nrm D u - nrm D u :=
    sub_le_sub_right h1 (nrm D u)
  rw [add_sub_cancel] at h2
  exact h2

theorem nrm_neg {F : Type} [OrdField F] (D : Nat) (x : Pt F) :
    nrm D (-(x)) = nrm D x := by
  unfold nrm
  rw [nsq_neg]

theorem reverse_triangle2 {F : Type} [OrdField F] (D : Nat) (a u : Pt F) :
    nrm D u - nrm D (a + u) ≤ nrm D a := by
  have hpt : (a + u) + (-(a)) = u := by
    funext i
    rw [add_apply, add_apply, neg_apply,
        OrdField.add_assoc (a i) (u i) (-(a i)),
        OrdField.add_comm (u i) (-(a i)),
        ← OrdField.add_assoc (a i) (-(a i)) (u i),
        neg_add (a i), OrdField.zero_add]
  have h2 := triangle D (a + u) (-(a))
  rw [nrm_neg D a] at h2
  rw [hpt] at h2
  have h3 : nrm D u - nrm D (a + u)
      ≤ nrm D (a + u) + nrm D a - nrm D (a + u) :=
    sub_le_sub_right h2 (nrm D (a + u))
  rw [OrdField.add_comm (nrm D (a + u)) (nrm D a), add_sub_cancel] at h3
  exact h3

/-- Division cancellation for positive denominators. -/
theorem div_le_one {F : Type} [OrdField F] (A X : F) (hA : ¬(A ≤ 0))
    (h : X ≤ A) : X / A ≤ 1 := by
  have hAne : A ≠ 0 := by
    intro he0
    exact hA (le_of_eq he0)
  apply mul_le_cancel hA
  rw [OrdField.mul_comm (X / A) A, div_mul_cancel (b := A) hAne,
      OrdField.one_mul]
  exact h

theorem neg_one_le_div {F : Type} [OrdField F] (A X : F) (hA : ¬(A ≤ 0))
    (h : -(A) ≤ X) : -(1:F) ≤ X / A := by
  have hAne : A ≠ 0 := by
    intro he0
    exact hA (le_of_eq he0)
  apply mul_le_cancel hA
  rw [OrdField.mul_comm (X / A) A, div_mul_cancel (b := A) hAne,
      neg_mul (1:F) A, OrdField.one_mul]
  exact h

theorem div_nonneg_iff {F : Type} [OrdField F] (A X : F) (hA : ¬(A ≤ 0)) :
    0 ≤ X / A ↔ 0 ≤ X := by
  have hAne : A ≠ 0 := by
    intro he0
    exact hA (le_of_eq he0)
  constructor
  · intro h0
    have h1 : A * 0 ≤ A * (X / A) := OrdField.mul_le_mul_left (0:F) (X / A) A h0
        (nonneg_of_not_le_zero hA)
    rw [OrdField.mul_zero, div_mul_cancel (b := A) hAne] at h1
    exact h1
  · intro h0
    apply mul_le_cancel hA
    rw [zero_mul, OrdField.mul_comm (X / A) A,
        div_mul_cancel (b := A) hAne]
    exact h0

theorem div_le_iff' {F : Type} [OrdField F] (A X Y : F) (hA : ¬(A ≤ 0)) :
    Y ≤ X / A ↔ Y * A ≤ X := by
  have hAne : A ≠ 0 := by
    intro he0
    exact hA (le_of_eq he0)
  constructor
  · intro h0
    have h1 := mul_le_mul_right h0 (nonneg_of_not_le_zero hA)
    rw [OrdField.mul_comm (X / A) A, div_mul_cancel (b := A) hAne] at h1
    exact h1
  · intro h0
    apply mul_le_cancel hA
    rw [OrdField.mul_comm (X / A) A, div_mul_cancel (b := A) hAne]
    exact h0

/-- Sign flip through a subtraction. -/
theorem sub_le_flip_iff {F : Type} [OrdField F] (X Y Z : F) :
    -(Z) ≤ X - Y ↔ Y ≤ X + Z := by
  constructor
  · intro h0
    have h1 : -(Z) + (Y + Z) ≤ (X + -Y) + (Y + Z) :=
      add_le_add (by rw [← OrdField.sub_eq]; exact h0) (OrdField.le_refl (Y + Z))
    rw [OrdField.add_comm Y Z, ← OrdField.add_assoc (-(Z)) Z Y,
        OrdField.neg_add_cancel Z, OrdField.zero_add,
        OrdField.add_assoc X (-(Y)) (Z + Y), OrdField.add_comm Z Y,
        ← OrdField.add_assoc (-(Y)) Y Z, OrdField.neg_add_cancel Y,
        OrdField.zero_add] at h1
    exact h1
  · intro h0
    have h1 : Y + -(Y) ≤ (X + Z) + -(Y) := add_le_add_right h0 (-(Y))
    rw [neg_add Y, OrdField.add_assoc X Z (-(Y)), OrdField.add_comm Z (-(Y)),
        ← OrdField.add_assoc X (-(Y)) Z] at h1
    apply le_of_sub_nonneg
    rw [OrdField.sub_eq, OrdField.sub_eq X Y, OrdField.neg_neg Z]
    exact h1

/-- **Proposition (dimensionless margin).** With `c = ‖a + u‖`,
`b = ‖u‖`, `A = ‖a‖ ≠ 0`, the margin `μ = (c - b)/A` (the collapsed form
of `(c² - b²)/(A(c + b))`) lies in `[-1, 1]`; it is non-negative exactly on
the pair test; and `μ ≥ -s` exactly on the single-step relaxed test
`c ≤ b + A·s`. -/
theorem mu_margin {F : Type} [OrdField F] (D : Nat) (a u : Pt F)
    (ha : nrm D a ≠ 0) :
    -(1:F) ≤ (nrm D (a + u) - nrm D u) / nrm D a
      ∧ (nrm D (a + u) - nrm D u) / nrm D a ≤ 1
      ∧ (0 ≤ (nrm D (a + u) - nrm D u) / nrm D a
            ↔ nsq D u ≤ nsq D (a + u))
      ∧ (∀ s : F, (-(s) ≤ (nrm D (a + u) - nrm D u) / nrm D a
            ↔ nrm D u ≤ nrm D (a + u) + nrm D a * s)) := by
  have hA : ¬(nrm D a ≤ 0) := by
    intro h0
    exact ha (OrdField.le_antisymm (nrm D a) 0 h0 (sqr_nonneg (nsq D a)))
  have h1 := reverse_triangle1 D a u
  have h2 := reverse_triangle2 D a u
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hneg : -(nrm D a) ≤ nrm D (a + u) - nrm D u := by
      have h3 := neg_le_neg h2
      rw [OrdField.sub_eq, neg_add_dist, OrdField.neg_neg, OrdField.add_comm,
          ← OrdField.sub_eq] at h3
      exact h3
    exact neg_one_le_div (nrm D a) (nrm D (a + u) - nrm D u) hA hneg
  · exact div_le_one (nrm D a) (nrm D (a + u) - nrm D u) hA h1
  · rw [div_nonneg_iff (nrm D a) (nrm D (a + u) - nrm D u) hA]
    constructor
    · intro h0
      have hb : nrm D u ≤ nrm D (a + u) := le_of_sub_nonneg h0
      have h1 := sq_le_sq_of_le hb (sqr_nonneg (nsq D u))
      rw [nrm_sq D u, nrm_sq D (a + u)] at h1
      exact h1
    · intro h0
      have hb : nrm D u ≤ nrm D (a + u) :=
        le_of_sq_le_sq (by rw [nrm_sq D u, nrm_sq D (a + u)]; exact h0)
          (sqr_nonneg (nsq D (a + u)))
      exact sub_nonneg_of_le hb
  · intro s
    rw [div_le_iff' (nrm D a) (nrm D (a + u) - nrm D u) (-(s)) hA]
    rw [OrdField.mul_comm (-(s)) (nrm D a), OrdField.mul_neg (nrm D a) s]
    rw [sub_le_flip_iff]

/-! ## Branch capacity: the cross-polytope lower bound -/

/-- The j-th unit vector. -/
def unitPt {F : Type} [OrdField F] (j : Nat) : Pt F :=
  fun i => if i = j then (1:F) else 0

theorem unitPt_self {F : Type} [OrdField F] (j : Nat) :
    unitPt j j = (1:F) := by simp only [unitPt, ite_true]

theorem unitPt_ne {F : Type} [OrdField F] (j k : Nat) (h : k ≠ j) :
    unitPt j k = (0:F) := by simp only [unitPt, h, ite_false]

theorem unitPt_inj {F : Type} [OrdField F] {j k : Nat}
    (h : ∀ i, (unitPt j i : F) = unitPt k i) : j = k := by
  by_cases hkj : k = j
  · rw [hkj]
  · have h1 := h j
    rw [unitPt_self, unitPt_ne k j (by omega)] at h1
    exact absurd h1.symm OrdField.zero_ne_one

section SumLaws2

local instance {F : Type} [OrdField F] :
    Std.Associative (fun x y : F => x + y) := ⟨OrdField.add_assoc⟩
local instance {F : Type} [OrdField F] :
    Std.LeftIdentity (fun x y : F => x + y) 0 := ⟨⟩
local instance {F : Type} [OrdField F] :
    Std.LawfulLeftIdentity (fun x y : F => x + y) 0 :=
  ⟨fun a => OrdField.zero_add a⟩

theorem sum_one_hot {F : Type} [OrdField F] (j : Nat) :
    ∀ D : Nat, j < D →
      ((List.range D).map (fun i => (unitPt j i * unitPt j i : F))).sum = (1:F) := by
  intro D
  induction D with
  | zero => intro h; omega
  | succ m ih =>
    intro h
    rw [List.range_succ, List.map_append, List.sum_append,
        List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
    cases Nat.lt_or_ge j m with
    | inl hjm =>
      rw [unitPt_ne j m (by omega), OrdField.mul_zero, add_zero]
      exact ih hjm
    | inr hmj =>
      have hje : j = m := by omega
      have hz : ((List.range m).map
          (fun i => (unitPt j i * unitPt j i : F))).sum = (0:F) :=
        sum_map_zero (fun i => (unitPt j i * unitPt j i : F)) (List.range m)
          (fun i hi => by
            have him : i < m := List.mem_range.mp hi
            rw [unitPt_ne j i (by omega), zero_mul])
      rw [hz, hje, unitPt_self, mul_one, OrdField.zero_add]

theorem sum_cross_zero {F : Type} [OrdField F] (j k : Nat) (hjk : j ≠ k) :
    ∀ D : Nat,
      ((List.range D).map (fun i => (unitPt j i * unitPt k i : F))).sum = (0:F) :=
  fun D => sum_map_zero (fun i => unitPt j i * unitPt k i) (List.range D)
    (fun i _ => by
      by_cases hij : i = j
      · rw [hij, unitPt_self, unitPt_ne k j (by omega), OrdField.mul_zero]
      · rw [unitPt_ne j i (by omega), zero_mul])

theorem unit_nsq {F : Type} [OrdField F] {j D : Nat} (hj : j < D) :
    nsq D (unitPt j) = (1:F) := by
  unfold nsq ip
  exact sum_one_hot j D hj

theorem unit_cross_ip {F : Type} [OrdField F] {j k D : Nat} (hjk : j ≠ k) :
    ip D (unitPt j) (unitPt k) = (0:F) := by
  unfold ip
  exact sum_cross_zero j k hjk D

end SumLaws2

/-- **Proposition (cross-polytope lower bound).** In dimension `D` there
are `2D` unit vectors with pairwise inner products at most zero (angles at
least `π/2`): the signed coordinate vectors `±e_1, …, ±e_D`. -/
theorem cross_polytope {F : Type} [OrdField F] (D : Nat) :
    ∃ U : List (Pt F), U.length = D + D ∧ (∀ p ∈ U, nsq D p = 1)
      ∧ (∀ p ∈ U, ∀ q ∈ U, p ≠ q → ip D p q ≤ 0) := by
  have hlen1 : ((List.range D).map (fun j => (unitPt j : Pt F))).length = D := by
    rw [List.length_map, List.length_range]
  have hlen2 : ((List.range D).map (fun j => (-(unitPt j) : Pt F))).length = D := by
    rw [List.length_map, List.length_range]
  have hneg1 : -(1:F) ≤ 0 := by
    have h := neg_le_neg (OrdField.zero_le_one : (0:F) ≤ (1:F))
    rw [neg_zero_eq] at h
    exact h
  refine ⟨(List.range D).map (fun j => unitPt j)
      ++ (List.range D).map (fun j => -(unitPt j)), ?_, ?_, ?_⟩
  · rw [List.length_append, hlen1, hlen2]
  · intro p hp
    rcases List.mem_append.mp hp with h1 | h1
    · rcases List.mem_map.mp h1 with ⟨j, hj, hfp⟩
      rw [← hfp]
      exact unit_nsq (List.mem_range.mp hj)
    · rcases List.mem_map.mp h1 with ⟨j, hj, hfp⟩
      rw [← hfp, nsq_neg]
      exact unit_nsq (List.mem_range.mp hj)
  · intro p hp q hq hpq
    rcases List.mem_append.mp hp with h1 | h1
    · rcases List.mem_map.mp h1 with ⟨j, hj, hfp⟩
      rcases List.mem_append.mp hq with h2 | h2
      · rcases List.mem_map.mp h2 with ⟨k, hk, hfq⟩
        rw [← hfp, ← hfq]
        have hjk : j ≠ k := by
          intro hcon
          apply hpq
          rw [← hfp, ← hfq, hcon]
        rw [unit_cross_ip hjk]
        exact OrdField.le_refl (0:F)
      · rcases List.mem_map.mp h2 with ⟨k, hk, hfq⟩
        rw [← hfp, ← hfq, ip_neg_right]
        cases Nat.lt_trichotomy j k with
        | inl _ => rw [unit_cross_ip (by omega), neg_zero_eq]; exact OrdField.le_refl (0:F)
        | inr h3 =>
          cases h3 with
          | inl heq =>
            rw [heq]
            show -(nsq D (unitPt k)) ≤ (0:F)
            rw [unit_nsq (List.mem_range.mp hk)]
            exact hneg1
          | inr _ => rw [unit_cross_ip (by omega), neg_zero_eq]; exact OrdField.le_refl (0:F)
    · rcases List.mem_map.mp h1 with ⟨j, hj, hfp⟩
      rcases List.mem_append.mp hq with h2 | h2
      · rcases List.mem_map.mp h2 with ⟨k, hk, hfq⟩
        rw [← hfp, ← hfq, ip_neg_left]
        cases Nat.lt_trichotomy j k with
        | inl _ => rw [unit_cross_ip (by omega), neg_zero_eq]; exact OrdField.le_refl (0:F)
        | inr h3 =>
          cases h3 with
          | inl heq =>
            rw [heq]
            show -(nsq D (unitPt k)) ≤ (0:F)
            rw [unit_nsq (List.mem_range.mp hk)]
            exact hneg1
          | inr _ => rw [unit_cross_ip (by omega), neg_zero_eq]; exact OrdField.le_refl (0:F)
      · rcases List.mem_map.mp h2 with ⟨k, hk, hfq⟩
        rw [← hfp, ← hfq, ip_neg_left, ip_neg_right, OrdField.neg_neg]
        have hjk : j ≠ k := by
          intro hcon
          apply hpq
          rw [← hfp, ← hfq, hcon]
        rw [unit_cross_ip hjk]
        exact OrdField.le_refl (0:F)


/-! ## Incomparability of the relaxation and the exact property (v2) -/

/-- Point `(0, c)`: the terminal point of the m=3 spiral witness. -/
def wSpiralC {F : Type} [OrdField F] (c : F) : Pt F :=
  fun i => if i = 0 then 0 else if i = 1 then c else 0

theorem wSpiralC_zero {F : Type} [OrdField F] (c : F) : wSpiralC c 0 = 0 := rfl

theorem wSpiralC_one {F : Type} [OrdField F] (c : F) : wSpiralC c 1 = c := rfl

theorem pt_sub_zero {F : Type} [OrdField F] (x : Pt F) : x - 0 = x := by
  funext i
  rw [sub_apply, zero_apply, sub_zero]

theorem pt_sub_eq_neg_sub {F : Type} [OrdField F] (x y : Pt F) :
    x - y = -(y - x) := by
  funext i
  rw [sub_apply, neg_apply, sub_apply, OrdField.sub_eq, OrdField.sub_eq,
      neg_add_dist, OrdField.neg_neg (x i),
      OrdField.add_comm (x i) (-(y i))]

/-- **Incomparability, direction 1.** For every phi in (0, pi/2) the
chain `(0,0),(s,0),(0,c)` in R^2 (the m=3 spiral) is phi-self-approaching
(the pair (0,2) holds with equality) but not vertex-self-approaching:
`d(z1,z2) = 1 > c = d(z0,z2)`. -/
theorem witness_phi_sa_not_sa {F : Type} [OrdField F] (s c : F)
    (hs : ¬ (s ≤ 0)) (hc : 0 ≤ c) (hsc : s * s + c * c = 1) :
    ∃ Z : List (Pt F),
      PhiSA 2 s Z ∧
      ¬ (∀ i j k : Nat, i < j → j < k → k < Z.length →
        nsq 2 (Z.getD j dfltPt - Z.getD k dfltPt)
          ≤ nsq 2 (Z.getD i dfltPt - Z.getD k dfltPt)) := by
  have eBnsq : nsq 2 (sharpB s c) = 1 := by
    have e1 : nsq 2 (sharpB s c) = s * s + c * c := by
      unfold nsq
      rw [ip_two, sharpB_0, sharpB_1, neg_mul_neg s s]
    rw [e1, hsc]
  have eA : nrm 2 (sharpA s) = s := by
    have e1 : nsq 2 (sharpA s) = s * s := by
      unfold nsq
      rw [ip_two, sharpA_0, sharpA_1, OrdField.mul_zero, add_zero]
    unfold nrm
    rw [e1, sqr_mul_self (nonneg_of_not_le_zero hs)]
  have eB : nrm 2 (sharpB s c) = 1 := by
    unfold nrm
    rw [eBnsq, root_one]
  have eip : ip 2 (sharpA s) (sharpB s c) = -(s * s) := by
    rw [ip_two, sharpA_0, sharpB_0, sharpA_1, sharpB_1, OrdField.mul_neg,
        zero_mul, add_zero]
  have hlen : ([0, sharpA s, wSpiralC c] : List (Pt F)).length = 3 := rfl
  have hz0 : ([0, sharpA s, wSpiralC c] : List (Pt F)).getD 0 dfltPt
      = 0 := by
    rw [getD_of_lt 0 (by simp) dfltPt]; rfl
  have hz1 : ([0, sharpA s, wSpiralC c] : List (Pt F)).getD 1 dfltPt
      = sharpA s := by
    rw [getD_of_lt 1 (by simp) dfltPt]; rfl
  have hz2 : ([0, sharpA s, wSpiralC c] : List (Pt F)).getD 2 dfltPt
      = wSpiralC c := by
    rw [getD_of_lt 2 (by simp) dfltPt]; rfl
  have he0 : eAt [0, sharpA s, wSpiralC c] 0 = sharpA s := by
    unfold eAt
    rw [hz1, hz0, pt_sub_zero]
  have hz2m1 : wSpiralC c - sharpA s = sharpB s c := by
    funext i
    rw [sub_apply]
    cases i with
    | zero =>
      rw [wSpiralC_zero, sharpA_0, sharpB_0, OrdField.sub_eq,
          OrdField.zero_add]
    | succ n =>
      cases n with
      | zero =>
        rw [wSpiralC_one, sharpA_1, sharpB_1, sub_zero]
      | succ m =>
        show (0:F) - 0 = 0
        rw [OrdField.sub_eq, neg_zero_eq, add_zero]
  refine ⟨[0, sharpA s, wSpiralC c], ?_, ?_⟩
  · intro i k hik hk
    rw [hlen] at hk
    have hik2 : i = 0 ∧ k = 2 := by omega
    rw [hik2.1, hik2.2, he0, hz2, hz1, hz2m1, eA, eB, eip, mul_one s]
    exact OrdField.le_refl _
  · intro hsa
    have h012 := hsa 0 1 2 (by simp) (by simp) (by rw [hlen]; simp)
    rw [hz1, hz2] at h012
    rw [pt_sub_eq_neg_sub (sharpA s) (wSpiralC c), hz2m1, nsq_neg,
        eBnsq] at h012
    have hz0m2 : nsq 2 (0 - wSpiralC c) = c * c := by
      have e1 : 0 - wSpiralC c = -(wSpiralC c) := by
        funext i
        rw [sub_apply, zero_apply, neg_apply, OrdField.sub_eq,
            OrdField.zero_add]
      rw [e1, nsq_neg]
      have e2 : nsq 2 (wSpiralC c) = c * c := by
        unfold nsq
        rw [ip_two, wSpiralC_zero, wSpiralC_one, OrdField.mul_zero,
            OrdField.zero_add]
      rw [e2]
    rw [hz0, hz0m2] at h012
    exact absurd h012 (by
      intro h1
      have h2 : s * s + (1:F) ≤ s * s + c * c :=
        add_le_add (OrdField.le_refl _) h1
      rw [hsc] at h2
      have h3 : (1:F) + s * s ≤ (1:F) + 0 := by
        rw [add_zero (1:F)]
        rw [OrdField.add_comm (s * s) (1:F)] at h2
        exact h2
      have h4 : s * s ≤ 0 := add_cancel_le h3
      have h5 : s * s = 0 := OrdField.le_antisymm _ _ h4 (sq_nonneg s)
      rcases OrdField.mul_eq_zero s s h5 with hs0 | hs0
      · exact hs (by rw [hs0]; exact OrdField.le_refl 0)
      · exact hs (by rw [hs0]; exact OrdField.le_refl 0))


/-! ## Axiom check -/

#print axioms bisector_identity
#print axioms halfspace_collapse
#print axioms append_rule
#print axioms adjacent_reduction
#print axioms hereditary_closure
#print axioms monotone_invariance
#print axioms monotone_composition
#print axioms single_step_add
#print axioms single_step_mult
#print axioms additive_bound
#print axioms multiplicative_bound
#print axioms sharp_multiplicative
#print axioms sharp_additive
#print axioms consecutive_pair_char
#print axioms obtuse_implies_pair
#print axioms witness_sa_not_obtuse
#print axioms cauchy_schwarz
#print axioms triangle
#print axioms mu_margin
#print axioms cross_polytope
#print axioms witness_phi_sa_not_sa
