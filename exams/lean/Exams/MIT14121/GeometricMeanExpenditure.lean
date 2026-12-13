/-
`exams/pdf/mit-14121/MIT14121-PS5.pdf` (sha256 `2404d780…`) — MIT 14.121 Problem Set 5,
Question 3, sub-part (a): the expenditure function of the consumer whose indirect utility
function the question's setup sentence prints. Externally authored problem set; not a Rubinstein
book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS5.md`, entry
`MIT5-P3-T1`.
-/

import Rubinstein.Lecture05.ConsumerProblem
import Mathlib.Analysis.Real.Sqrt

namespace Exams.MIT14121.PS5

/-- **The answer form `F`**, at the prices `p`, the utility level `ū` and the real `E`: `ū` is
positive and `E = ū * √(p 0 * p 1)`.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the source's.

Printed text: `ledger/exam-reference/MIT14121-PS5.md`, entry `MIT5-P3-T1`, the
`— (answer form F) —` row. -/
def IsGeometricMeanExpenditure (p : Fin 2 → ℝ) (ū E : ℝ) : Prop :=
  0 < ū ∧ E = ū * Real.sqrt (p 0 * p 1)

/-- (Internal helper, not a book item.) -/
theorem aux_gme_eq_zero_of_cost_le_zero (p : Fin 2 → ℝ) (hp : ∀ k, 0 < p k)
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) (hx : ∑ k, p k * x.val k ≤ 0) :
    x = ⟨0, fun _ => le_refl 0⟩ := by
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ p k * x.val k := fun k _ => mul_nonneg (hp k).le (x.2 k)
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm hx (Finset.sum_nonneg hnn))
  apply Subtype.ext
  funext k
  exact (mul_eq_zero_iff_left (hp k).ne').mp (hterm k (Finset.mem_univ k))

/-- (Internal helper, not a book item.) -/
theorem aux_gme_cost_pos_of_le (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (p : Fin 2 → ℝ) (hp : ∀ k, 0 < p k) (ū : ℝ) (hū : u ⟨0, fun _ => le_refl 0⟩ < ū)
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) (hx : ū ≤ u x) :
    0 < ∑ k, p k * x.val k := by
  by_contra h
  rw [aux_gme_eq_zero_of_cost_le_zero p hp x (not_lt.mp h)] at hx
  exact absurd hx (not_le.mpr hū)

/-- (Internal helper, not a book item.) -/
theorem aux_gme_mul_sqrt_le_cost (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hv : ∀ p : Fin 2 → ℝ, (∀ k, 0 < p k) → ∀ I : ℝ, 0 < I →
      IsGreatest (u '' Rubinstein.Lecture05.budgetSet p I) (I / Real.sqrt (p 0 * p 1)))
    (p : Fin 2 → ℝ) (hp : ∀ k, 0 < p k) (ū : ℝ) (hū : u ⟨0, fun _ => le_refl 0⟩ < ū)
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) (hx : ū ≤ u x) :
    ū * Real.sqrt (p 0 * p 1) ≤ ∑ k, p k * x.val k := by
  have hs : 0 < Real.sqrt (p 0 * p 1) := Real.sqrt_pos.mpr (mul_pos (hp 0) (hp 1))
  have hmem : x ∈ Rubinstein.Lecture05.budgetSet p (∑ k, p k * x.val k) :=
    le_refl (∑ k, p k * x.val k)
  have hub : u x ≤ (∑ k, p k * x.val k) / Real.sqrt (p 0 * p 1) :=
    (hv p hp _ (aux_gme_cost_pos_of_le u p hp ū hū x hx)).2 (Set.mem_image_of_mem u hmem)
  rw [← le_div_iff₀ hs]
  exact hx.trans hub

/-- (Internal helper, not a book item.) -/
theorem aux_gme_isLeast (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hv : ∀ p : Fin 2 → ℝ, (∀ k, 0 < p k) → ∀ I : ℝ, 0 < I →
      IsGreatest (u '' Rubinstein.Lecture05.budgetSet p I) (I / Real.sqrt (p 0 * p 1)))
    (p : Fin 2 → ℝ) (hp : ∀ k, 0 < p k) (ū : ℝ) (hū : u ⟨0, fun _ => le_refl 0⟩ < ū)
    (hpos : 0 < ū) :
    IsLeast ((fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 2) => ∑ k, p k * x.val k) ''
      {x | ū ≤ u x}) (ū * Real.sqrt (p 0 * p 1)) := by
  have hs : 0 < Real.sqrt (p 0 * p 1) := Real.sqrt_pos.mpr (mul_pos (hp 0) (hp 1))
  obtain ⟨x, hx, hux⟩ := (hv p hp _ (mul_pos hpos hs)).1
  rw [mul_div_cancel_right₀ ū hs.ne'] at hux
  have hcost : ∑ k, p k * x.val k ≤ ū * Real.sqrt (p 0 * p 1) := hx
  refine ⟨⟨x, hux.ge, le_antisymm hcost (aux_gme_mul_sqrt_le_cost u hv p hp ū hū x hux.ge)⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact aux_gme_mul_sqrt_le_cost u hv p hp ū hū y hy

/-- (Internal helper, not a book item.) -/
theorem aux_gme_not_isLeast_of_nonpos (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hv : ∀ p : Fin 2 → ℝ, (∀ k, 0 < p k) → ∀ I : ℝ, 0 < I →
      IsGreatest (u '' Rubinstein.Lecture05.budgetSet p I) (I / Real.sqrt (p 0 * p 1)))
    (p : Fin 2 → ℝ) (hp : ∀ k, 0 < p k) (ū : ℝ) (hū : u ⟨0, fun _ => le_refl 0⟩ < ū)
    (hneg : ū ≤ 0) (E : ℝ) :
    ¬ IsLeast ((fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 2) => ∑ k, p k * x.val k) ''
      {x | ū ≤ u x}) E := by
  rintro ⟨⟨x₀, hx₀, rfl⟩, hlb⟩
  have hs : 0 < Real.sqrt (p 0 * p 1) := Real.sqrt_pos.mpr (mul_pos (hp 0) (hp 1))
  have hE : 0 < ∑ k, p k * x₀.val k := aux_gme_cost_pos_of_le u p hp ū hū x₀ hx₀
  obtain ⟨x₁, hx₁, hux₁⟩ := (hv p hp _ (half_pos hE)).1
  have hx₁S : ū ≤ u x₁ := by
    rw [hux₁]
    exact hneg.trans (div_pos (half_pos hE) hs).le
  have h1 : ∑ k, p k * x₀.val k ≤ ∑ k, p k * x₁.val k := hlb ⟨x₁, hx₁S, rfl⟩
  have h2 : ∑ k, p k * x₁.val k ≤ (∑ k, p k * x₀.val k) / 2 := hx₁
  linarith [half_lt_self hE]

/-- **The expenditure function of the consumer whose indirect utility function is
`I / √(p 0 * p 1)`** — sub-target `T1` of `MIT5-P3`: for a utility function `u` on the nonnegative
orthant of two goods whose greatest value on the budget set `Rubinstein.Lecture05.budgetSet p I`
is `I / √(p 0 * p 1)` at every price vector `p` with both prices positive and every positive
income `I`, at prices `p` with both prices positive and a level `ū` above the value of `u` at the
zero bundle, the real `E` is the least expenditure `∑ k, p k * x.val k` over the bundles `x` with
`ū ≤ u x` exactly when the answer form `IsGeometricMeanExpenditure` holds.

**Added conditions, stated openly:** `hp`, both prices positive, and `hū`, the level `ū` above
the value of `u` at the zero bundle — the two `BOOK-ISSUE` rows of the entry named below.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS5.md`, entry
`MIT5-P3-T1`; the elections of this rendering are disclosed at that entry's carrier, `u`, `hv`
and `— (conclusion) —` rows. -/
theorem isLeast_expenditure_iff_isGeometricMeanExpenditure
    (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hv : ∀ p : Fin 2 → ℝ, (∀ k, 0 < p k) → ∀ I : ℝ, 0 < I →
      IsGreatest (u '' Rubinstein.Lecture05.budgetSet p I) (I / Real.sqrt (p 0 * p 1)))
    (p : Fin 2 → ℝ) (hp : ∀ k, 0 < p k)
    (ū : ℝ) (hū : u ⟨0, fun _ => le_refl 0⟩ < ū)
    (E : ℝ) :
    IsLeast ((fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 2) => ∑ k, p k * x.val k) ''
      {x | ū ≤ u x}) E ↔ IsGeometricMeanExpenditure p ū E := by
  constructor
  · intro hE
    have hpos : 0 < ū := by
      by_contra h
      exact aux_gme_not_isLeast_of_nonpos u hv p hp ū hū (not_lt.mp h) E hE
    exact ⟨hpos, hE.unique (aux_gme_isLeast u hv p hp ū hū hpos)⟩
  · rintro ⟨hpos, rfl⟩
    exact aux_gme_isLeast u hv p hp ū hū hpos

end Exams.MIT14121.PS5
