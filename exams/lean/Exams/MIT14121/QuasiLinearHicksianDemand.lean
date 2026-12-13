/-
`exams/pdf/mit-14121/MIT14121-PS3.pdf` — MIT 14.121 Problem Set 3, Question 3: Hicksian demand
under quasi-linear preferences. Externally authored problem set; not a Rubinstein book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P3-T2`.
-/

import Exams.MIT14121.QuasiLinearDemand
import Mathlib.Analysis.Real.Cardinality

namespace Exams.MIT14121.PS3

/-- **`h` is a Hicksian demand at `(p, ū)`** for the utility function `u`: `ū ≤ u h`, and no
bundle `y` with `ū ≤ u y` costs less than `h` at prices `p`. Printed text:
`ledger/exam-reference/MIT14121-PS3.md`, entry `MIT3-P3-T2`, the `— (definiens) —` row for
`IsHicksianDemand`. -/
def IsHicksianDemand {n : ℕ} (u : ↥(consumptionSet n) → ℝ) (p : Fin n → ℝ) (ū : ℝ)
    (h : ↥(consumptionSet n)) : Prop :=
  ū ≤ u h ∧ ∀ y : ↥(consumptionSet n), ū ≤ u y → ∑ k, p k * h.val k ≤ ∑ k, p k * y.val k

/-- (Internal helper, not a book item.) -/
theorem shiftFirst_zero {n : ℕ} (y : ↥(consumptionSet n)) : shiftFirst 0 y = y := by
  apply Subtype.ext
  funext k
  rw [shiftFirst_val]
  split_ifs
  · exact add_zero (y.val k)
  · rfl

/-- (Internal helper, not a book item.) -/
theorem shiftFirst_shiftFirst {n : ℕ} (a b : ℝ) (y : ↥(consumptionSet n)) :
    shiftFirst a (shiftFirst b y) = shiftFirst (b + a) y := by
  apply Subtype.ext
  funext k
  simp only [shiftFirst_val]
  split_ifs
  · exact add_assoc (y.val k) b a
  · rfl

/-- (Internal helper, not a book item.) -/
theorem rel_of_rel_shiftFirst {n : ℕ}
    {r : ↥(consumptionSet n) → ↥(consumptionSet n) → Prop} (hql : IsQuasiLinearInFirstGood r)
    {x y : ↥(consumptionSet n)} (t : ℝ) (h : r (shiftFirst t x) (shiftFirst t y)) : r x y := by
  have h' := hql _ _ (-t) h
  rwa [shiftFirst_shiftFirst, shiftFirst_shiftFirst, add_neg_cancel, shiftFirst_zero,
    shiftFirst_zero] at h'

/-- (Internal helper, not a book item.) -/
theorem shiftFirst_lt_shiftFirst_of_lt {n : ℕ}
    {r : ↥(consumptionSet n) → ↥(consumptionSet n) → Prop} (hql : IsQuasiLinearInFirstGood r)
    {u : ↥(consumptionSet n) → ℝ} (hu : ∀ x y, r x y ↔ u x ≥ u y)
    {x y : ↥(consumptionSet n)} (hxy : u x < u y) (t : ℝ) :
    u (shiftFirst t x) < u (shiftFirst t y) :=
  not_le.mp fun hle =>
    not_le.mpr hxy ((hu x y).mp (rel_of_rel_shiftFirst hql t ((hu _ _).mpr hle)))

/-- (Internal helper, not a book item.) -/
theorem false_of_ordered_intervals (f g : ℝ → ℝ) (hfg : ∀ t, f t < g t)
    (hgf : ∀ s t, s < t → g s < f t) : False := by
  choose q hq using fun t => exists_rat_btwn (hfg t)
  have hqmono : StrictMono q := by
    intro s t hst
    have h : (q s : ℝ) < (q t : ℝ) := lt_trans (lt_trans (hq s).2 (hgf s t hst)) (hq t).1
    exact_mod_cast h
  exact not_injective_uncountable_countable q hqmono.injective

/-- (Internal helper, not a book item.) -/
theorem exists_le_shiftFirst_neg_of_lt {n : ℕ}
    {r : ↥(consumptionSet n) → ↥(consumptionSet n) → Prop} (hql : IsQuasiLinearInFirstGood r)
    {u : ↥(consumptionSet n) → ℝ} (hu : ∀ x y, r x y ↔ u x ≥ u y)
    {x y : ↥(consumptionSet n)} (hxy : u x < u y) :
    ∃ η : ℝ, 0 < η ∧ u x ≤ u (shiftFirst (-η) y) := by
  by_contra hne
  refine false_of_ordered_intervals (fun t => u (shiftFirst t x))
    (fun t => u (shiftFirst t y)) (shiftFirst_lt_shiftFirst_of_lt hql hu hxy)
    (fun s t hst => ?_)
  have h := shiftFirst_lt_shiftFirst_of_lt hql hu
    (not_le.mp fun hle => hne ⟨t - s, sub_pos.mpr hst, hle⟩) t
  rwa [shiftFirst_shiftFirst, neg_sub, sub_add_cancel] at h

/-- (Internal helper, not a book item.) -/
theorem isMarshallianDemand_of_isHicksianDemand {n : ℕ}
    {r : ↥(consumptionSet n) → ↥(consumptionSet n) → Prop} (hql : IsQuasiLinearInFirstGood r)
    {u : ↥(consumptionSet n) → ℝ} (hu : ∀ x y, r x y ↔ u x ≥ u y)
    {p : Fin n → ℝ} {i0 : Fin n} (hi0 : i0.val = 0) (hp0 : p i0 = 1)
    {ū : ℝ} {h : ↥(consumptionSet n)} (hh : IsHicksianDemand u p ū h) :
    IsMarshallianDemand r p (∑ k, p k * h.val k) h := by
  refine ⟨le_refl (∑ k, p k * h.val k), fun y hy => (hu h y).mpr ?_⟩
  have hy' : ∑ k, p k * y.val k ≤ ∑ k, p k * h.val k := hy
  by_contra hlt
  obtain ⟨η, hη, hle⟩ := exists_le_shiftFirst_neg_of_lt hql hu (not_le.mp hlt)
  have hcost := hh.2 _ (hh.1.trans hle)
  rw [sum_mul_shiftFirst p (-η) y hi0, hp0, one_mul] at hcost
  have h2 : ∑ k, p k * h.val k ≤ ∑ k, p k * h.val k + -η := hcost.trans (add_le_add hy' le_rfl)
  exact not_le.mpr hη (neg_nonneg.mp ((le_add_iff_nonneg_right _).mp h2))

/-- **`exams/pdf/mit-14121/MIT14121-PS3.pdf` — MIT 14.121 Problem Set 3, Question 3(b).** For a
strictly convex relation that is quasi-linear in the first good and represented by the utility
function `u`, at prices whose first entry is `1`, any Hicksian demand at target `ū` and any
Hicksian demand at target `ū'` agree on every good but the first.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P3-T2`. -/
theorem hicksianDemand_otherGoods_independent_of_targetUtility {n : ℕ} (hn : 0 < n)
    {r : ↥(consumptionSet n) → ↥(consumptionSet n) → Prop}
    (hsc : IsStrictlyConvex r) (hql : IsQuasiLinearInFirstGood r)
    {u : ↥(consumptionSet n) → ℝ} (hu : ∀ x y, r x y ↔ u x ≥ u y)
    {p : Fin n → ℝ} (hp : ∀ k : Fin n, k.val = 0 → p k = 1)
    {ū ū' : ℝ} {h h' : ↥(consumptionSet n)}
    (hh : IsHicksianDemand u p ū h) (hh' : IsHicksianDemand u p ū' h') :
    ∀ k : Fin n, k.val ≠ 0 → h.val k = h'.val k := by
  intro k hk
  have hi0 : (⟨0, hn⟩ : Fin n).val = 0 := rfl
  exact marshallianDemand_otherGoods_independent_of_wealth hn hsc hql hp
    (isMarshallianDemand_of_isHicksianDemand hql hu hi0 (hp _ hi0) hh)
    (isMarshallianDemand_of_isHicksianDemand hql hu hi0 (hp _ hi0) hh') k hk

end Exams.MIT14121.PS3
