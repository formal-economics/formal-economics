/-
`exams/pdf/mit-14121/MIT14121-PS3.pdf` — MIT 14.121 Problem Set 3, Question 3: quasi-linear
preferences and the consumer's demand. Externally authored problem set; not a Rubinstein book
item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P3-T1`.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic

namespace Exams.MIT14121.PS3

/-- **The consumption set**, as a set of bundles `Fin n → ℝ`: good `j` of the document is
coordinate `j - 1`; the first good (coordinate `0`) is unrestricted and every other good is
non-negative. Printed text: `ledger/exam-reference/MIT14121-PS3.md`, entry `MIT3-P3-T1`, the
carrier row. -/
def consumptionSet (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ k : Fin n, k.val ≠ 0 → 0 ≤ x k}

/-- **The first-good shift** `x + εe₁` of a bundle `x` by a real `ε`: `ε` is added to the first
good (coordinate `0`) and every other good is unchanged. Vocabulary of
`IsQuasiLinearInFirstGood`; not a registered item. -/
def shiftFirst {n : ℕ} (ε : ℝ) (x : ↥(consumptionSet n)) : ↥(consumptionSet n) :=
  ⟨fun k => if k.val = 0 then x.val k + ε else x.val k, fun k hk => by
    simp only [hk, if_false]
    exact x.property k hk⟩

/-- **The convex combination** `αa + (1 - α)b` of two bundles, for `0 ≤ α ≤ 1`. Vocabulary of
`IsStrictlyConvex`; not a registered item. -/
def convexCombination {n : ℕ} (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (a b : ↥(consumptionSet n)) : ↥(consumptionSet n) :=
  ⟨fun k => α * a.val k + (1 - α) * b.val k, fun k hk =>
    add_nonneg (mul_nonneg hα0 (a.property k hk))
      (mul_nonneg (sub_nonneg.mpr hα1) (b.property k hk))⟩

/-- **Strict convexity** of the relation `r` (`r a b` read as "`a` is at least as good as
`b`"): for all bundles `a, b, y` and every `α` with `0 < α < 1`, if `r a y`, `r b y` and
`a ≠ b`, then `r` holds from `αa + (1 - α)b` to `y` and fails from `y` to it. Printed text:
`ledger/exam-reference/MIT14121-PS3.md`, entry `MIT3-P3-T1`, the `— (definiens) —` row for
`IsStrictlyConvex`. -/
def IsStrictlyConvex {n : ℕ} (r : ↥(consumptionSet n) → ↥(consumptionSet n) → Prop) : Prop :=
  ∀ (a b y : ↥(consumptionSet n)) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1),
    r a y → r b y → a ≠ b →
      r (convexCombination α hα0.le hα1.le a b) y ∧
        ¬ r y (convexCombination α hα0.le hα1.le a b)

/-- **Quasi-linearity in the first good** of the relation `r`: for all bundles `x, y` and every
real `ε`, `r x y` implies `r (x + εe₁) (y + εe₁)`. Printed text:
`ledger/exam-reference/MIT14121-PS3.md`, entry `MIT3-P3-T1`, the `— (definiens) —` row for
`IsQuasiLinearInFirstGood`. -/
def IsQuasiLinearInFirstGood {n : ℕ}
    (r : ↥(consumptionSet n) → ↥(consumptionSet n) → Prop) : Prop :=
  ∀ (x y : ↥(consumptionSet n)) (ε : ℝ), r x y → r (shiftFirst ε x) (shiftFirst ε y)

/-- **The budget set** at prices `p` and wealth `w`: the bundles `x` of the consumption set with
`∑ k, p k * x k ≤ w`. Vocabulary of `IsMarshallianDemand`; not a registered item. -/
def budgetSet {n : ℕ} (p : Fin n → ℝ) (w : ℝ) : Set ↥(consumptionSet n) :=
  {x | ∑ k, p k * x.val k ≤ w}

/-- **`x` is a Marshallian demand at `(p, w)`** for the relation `r`: `x` lies in the budget set
at `(p, w)` and `r x y` holds for every `y` in it. Printed text:
`ledger/exam-reference/MIT14121-PS3.md`, entry `MIT3-P3-T1`, the `— (definiens) —` row for
`IsMarshallianDemand`. -/
def IsMarshallianDemand {n : ℕ} (r : ↥(consumptionSet n) → ↥(consumptionSet n) → Prop)
    (p : Fin n → ℝ) (w : ℝ) (x : ↥(consumptionSet n)) : Prop :=
  x ∈ budgetSet p w ∧ ∀ y ∈ budgetSet p w, r x y

/-- (Internal helper, not a book item.) -/
theorem shiftFirst_val {n : ℕ} (ε : ℝ) (x : ↥(consumptionSet n)) (k : Fin n) :
    (shiftFirst ε x).val k = if k.val = 0 then x.val k + ε else x.val k :=
  rfl

/-- (Internal helper, not a book item.) -/
theorem shiftFirst_val_of_val_ne_zero {n : ℕ} (ε : ℝ) (x : ↥(consumptionSet n)) {k : Fin n}
    (hk : k.val ≠ 0) : (shiftFirst ε x).val k = x.val k := by
  rw [shiftFirst_val, if_neg hk]

/-- (Internal helper, not a book item.) -/
theorem shiftFirst_shiftFirst_neg {n : ℕ} (ε : ℝ) (y : ↥(consumptionSet n)) :
    shiftFirst ε (shiftFirst (-ε) y) = y := by
  apply Subtype.ext
  funext k
  rw [shiftFirst_val, shiftFirst_val]
  split_ifs
  · exact neg_add_cancel_right (y.val k) ε
  · rfl

/-- (Internal helper, not a book item.) -/
theorem sum_mul_shiftFirst {n : ℕ} (p : Fin n → ℝ) (ε : ℝ) (y : ↥(consumptionSet n))
    {i0 : Fin n} (hi0 : i0.val = 0) :
    ∑ k, p k * (shiftFirst ε y).val k = ∑ k, p k * y.val k + p i0 * ε := by
  have h : ∀ k : Fin n, p k * (shiftFirst ε y).val k
      = p k * y.val k + (if k.val = 0 then p k * ε else 0) := by
    intro k
    rw [shiftFirst_val]
    split_ifs
    · rw [mul_add]
    · rw [add_zero]
  have h2 : ∑ k : Fin n, (if k.val = 0 then p k * ε else 0) = p i0 * ε := by
    rw [Finset.sum_eq_single_of_mem i0 (Finset.mem_univ i0)
      (fun b _ hb => if_neg (fun h => hb (Fin.ext (h.trans hi0.symm))))]
    exact if_pos hi0
  rw [Finset.sum_congr rfl (fun k _ => h k), Finset.sum_add_distrib, h2]

/-- (Internal helper, not a book item.) -/
theorem convexCombination_mem_budgetSet {n : ℕ} {p : Fin n → ℝ} {w : ℝ} (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {a b : ↥(consumptionSet n)}
    (ha : a ∈ budgetSet p w) (hb : b ∈ budgetSet p w) :
    convexCombination α hα0 hα1 a b ∈ budgetSet p w := by
  have ha' : ∑ k, p k * a.val k ≤ w := ha
  have hb' : ∑ k, p k * b.val k ≤ w := hb
  change ∑ k, p k * (α * a.val k + (1 - α) * b.val k) ≤ w
  have h : ∀ k : Fin n, p k * (α * a.val k + (1 - α) * b.val k)
      = α * (p k * a.val k) + (1 - α) * (p k * b.val k) := by
    intro k
    rw [mul_add, mul_left_comm, mul_left_comm (p k)]
  have hsa : ∑ k, α * (p k * a.val k) = α * ∑ k, p k * a.val k :=
    (map_sum (AddMonoidHom.mulLeft α) (fun k => p k * a.val k) Finset.univ).symm
  have hsb : ∑ k, (1 - α) * (p k * b.val k) = (1 - α) * ∑ k, p k * b.val k :=
    (map_sum (AddMonoidHom.mulLeft (1 - α)) (fun k => p k * b.val k) Finset.univ).symm
  rw [Finset.sum_congr rfl (fun k _ => h k), Finset.sum_add_distrib, hsa, hsb]
  calc α * ∑ k, p k * a.val k + (1 - α) * ∑ k, p k * b.val k
      ≤ α * w + (1 - α) * w :=
        add_le_add (mul_le_mul_of_nonneg_left ha' hα0)
          (mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr hα1))
    _ = w := by rw [← add_mul, add_sub_cancel, one_mul]

/-- (Internal helper, not a book item.) -/
theorem eq_of_isMarshallianDemand {n : ℕ}
    {r : ↥(consumptionSet n) → ↥(consumptionSet n) → Prop} (hsc : IsStrictlyConvex r)
    {p : Fin n → ℝ} {w : ℝ} {a b : ↥(consumptionSet n)}
    (ha : IsMarshallianDemand r p w a) (hb : IsMarshallianDemand r p w b) : a = b := by
  by_contra hne
  exact (hsc a b a (1 / 2) one_half_pos one_half_lt_one (ha.2 a ha.1) (hb.2 a ha.1) hne).2
    (ha.2 _ (convexCombination_mem_budgetSet _ _ _ ha.1 hb.1))

/-- (Internal helper, not a book item.) -/
theorem isMarshallianDemand_shiftFirst {n : ℕ}
    {r : ↥(consumptionSet n) → ↥(consumptionSet n) → Prop} (hql : IsQuasiLinearInFirstGood r)
    {p : Fin n → ℝ} {w w' ε : ℝ} {i0 : Fin n} (hi0 : i0.val = 0) (hε : p i0 * ε = w' - w)
    {x : ↥(consumptionSet n)} (hx : IsMarshallianDemand r p w x) :
    IsMarshallianDemand r p w' (shiftFirst ε x) := by
  refine ⟨?_, fun y hy => ?_⟩
  · have h1 : ∑ k, p k * x.val k ≤ w := hx.1
    change ∑ k, p k * (shiftFirst ε x).val k ≤ w'
    rw [sum_mul_shiftFirst p ε x hi0, hε]
    calc ∑ k, p k * x.val k + (w' - w) ≤ w + (w' - w) := add_le_add h1 le_rfl
      _ = w' := add_sub_cancel w w'
  · have h1 : ∑ k, p k * y.val k ≤ w' := hy
    have hy' : shiftFirst (-ε) y ∈ budgetSet p w := by
      change ∑ k, p k * (shiftFirst (-ε) y).val k ≤ w
      rw [sum_mul_shiftFirst p (-ε) y hi0, mul_neg, hε]
      calc ∑ k, p k * y.val k + -(w' - w) ≤ w' + -(w' - w) := add_le_add h1 le_rfl
        _ = w := by rw [← sub_eq_add_neg, sub_sub_cancel]
    have h := hql x (shiftFirst (-ε) y) ε (hx.2 _ hy')
    rwa [shiftFirst_shiftFirst_neg] at h

/-- **`exams/pdf/mit-14121/MIT14121-PS3.pdf` — MIT 14.121 Problem Set 3, Question 3(a).** For a
strictly convex relation that is quasi-linear in the first good, at prices whose first entry is
`1`, any Marshallian demand at `(p, w)` and any Marshallian demand at `(p, w')` agree on every
good but the first.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P3-T1`. -/
theorem marshallianDemand_otherGoods_independent_of_wealth {n : ℕ} (hn : 0 < n)
    {r : ↥(consumptionSet n) → ↥(consumptionSet n) → Prop}
    (hsc : IsStrictlyConvex r) (hql : IsQuasiLinearInFirstGood r)
    {p : Fin n → ℝ} (hp : ∀ k : Fin n, k.val = 0 → p k = 1)
    {w w' : ℝ} {x x' : ↥(consumptionSet n)}
    (hx : IsMarshallianDemand r p w x) (hx' : IsMarshallianDemand r p w' x') :
    ∀ k : Fin n, k.val ≠ 0 → x.val k = x'.val k := by
  intro k hk
  have hi0 : (⟨0, hn⟩ : Fin n).val = 0 := rfl
  have hε : p ⟨0, hn⟩ * (w' - w) = w' - w := by rw [hp _ hi0, one_mul]
  rw [← eq_of_isMarshallianDemand hsc (isMarshallianDemand_shiftFirst hql hi0 hε hx) hx',
    shiftFirst_val_of_val_ne_zero _ _ hk]

end Exams.MIT14121.PS3
