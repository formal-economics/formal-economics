/-
`exams/pdf/mit-14121/MIT14121-PS3.pdf` — MIT 14.121 Problem Set 3, Question 4 — the utility
function `maxAddMinUtility` and its indifference curves. Externally authored problem set; not a
Rubinstein book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P4-T1`.
-/

import Rubinstein.Lecture04.Monotonicity

namespace Exams.MIT14121.PS3

/-- **The printed utility function** at the parameter `a`: the value
`max (a * z.val 0) (a * z.val 1) + min (z.val 0) (z.val 1)` at the bundle `z`, the printed `x` at
`z.val 0` and the printed `y` at `z.val 1`. Printed text: `ledger/exam-reference/MIT14121-PS3.md`,
entry `MIT3-P4-T1`, the `— (definiens) —` row for `maxAddMinUtility`. -/
def maxAddMinUtility (a : ℝ) (z : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) : ℝ :=
  max (a * z.val 0) (a * z.val 1) + min (z.val 0) (z.val 1)

/-- **The answer form of sub-part (a)** at the parameter `a` and the level `c`: the bundles `z`
with `z.val 1 ≤ z.val 0` and `a * z.val 0 + z.val 1 = c`, together with the bundles `z` with
`z.val 0 ≤ z.val 1` and `z.val 0 + a * z.val 1 = c`.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the source's.

Printed text: `ledger/exam-reference/MIT14121-PS3.md`, entry `MIT3-P4-T1`, the
`— (answer form F) —` row. -/
def maxAddMinIndifferenceCurve (a c : ℝ) : Set ↥(Rubinstein.Lecture04.nonnegOrthant 2) :=
  {z | (z.val 1 ≤ z.val 0 ∧ a * z.val 0 + z.val 1 = c) ∨
    (z.val 0 ≤ z.val 1 ∧ z.val 0 + a * z.val 1 = c)}

/-- (Internal helper, not a book item.) -/
theorem aux_maxAddMinUtility_of_snd_le_fst {a : ℝ} (ha : 0 ≤ a)
    {z : ↥(Rubinstein.Lecture04.nonnegOrthant 2)} (h : z.val 1 ≤ z.val 0) :
    maxAddMinUtility a z = a * z.val 0 + z.val 1 := by
  rw [maxAddMinUtility, max_eq_left (mul_le_mul_of_nonneg_left h ha), min_eq_right h]

/-- (Internal helper, not a book item.) -/
theorem aux_maxAddMinUtility_of_fst_le_snd {a : ℝ} (ha : 0 ≤ a)
    {z : ↥(Rubinstein.Lecture04.nonnegOrthant 2)} (h : z.val 0 ≤ z.val 1) :
    maxAddMinUtility a z = z.val 0 + a * z.val 1 := by
  rw [maxAddMinUtility, max_eq_right (mul_le_mul_of_nonneg_left h ha), min_eq_left h,
    add_comm]

/-- (Internal helper, not a book item.) -/
theorem aux_maxAddMinUtility_eq_iff_mem_curve {a : ℝ} (ha : 0 ≤ a)
    (z : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) (c : ℝ) :
    maxAddMinUtility a z = c ↔ z ∈ maxAddMinIndifferenceCurve a c := by
  constructor
  · intro hc
    rcases le_total (z.val 1) (z.val 0) with h | h
    · exact Or.inl ⟨h, (aux_maxAddMinUtility_of_snd_le_fst ha h).symm.trans hc⟩
    · exact Or.inr ⟨h, (aux_maxAddMinUtility_of_fst_le_snd ha h).symm.trans hc⟩
  · rintro (⟨h, hc⟩ | ⟨h, hc⟩)
    · exact (aux_maxAddMinUtility_of_snd_le_fst ha h).trans hc
    · exact (aux_maxAddMinUtility_of_fst_le_snd ha h).trans hc

/-- (Internal helper, not a book item.) -/
theorem aux_indiff_iff_utility_eq {X : Type*} (u : X → ℝ) (r : X → X → Prop)
    (hu : ∀ s t, r s t ↔ u s ≥ u t) (b z : X) : (r z b ∧ r b z) ↔ u z = u b :=
  ((hu z b).and (hu b z)).trans ge_antisymm_iff.symm

/-- **Sub-part (a), the indifference curves** — MIT 14.121 Problem Set 3, Question 4, sub-target
`T1`. For a real `a` with `0 < a < 1` and the preferences `r` that `maxAddMinUtility a`
represents, a bundle `z` is indifferent to a bundle `b` — `r z b` and `r b z` — exactly when `z`
is in the answer form `maxAddMinIndifferenceCurve a (maxAddMinUtility a b)`.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P4-T1`; the consumption set is the election disclosed at that entry's carrier row, the scope
of the quantifier over `a` the election disclosed at its `(a : ℝ)` row, and the reading of
*indifference curves* the election disclosed at its `— (conclusion) —` row. -/
theorem indifferent_iff_mem_maxAddMinIndifferenceCurve (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (r : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ↥(Rubinstein.Lecture04.nonnegOrthant 2) → Prop)
    (hu : ∀ s t, r s t ↔ maxAddMinUtility a s ≥ maxAddMinUtility a t)
    (b z : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) :
    (r z b ∧ r b z) ↔ z ∈ maxAddMinIndifferenceCurve a (maxAddMinUtility a b) := by
  exact (aux_indiff_iff_utility_eq (maxAddMinUtility a) r hu b z).trans
    (aux_maxAddMinUtility_eq_iff_mem_curve ha0.le z (maxAddMinUtility a b))

end Exams.MIT14121.PS3
