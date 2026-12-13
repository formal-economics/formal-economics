/-
`exams/pdf/mit-14121/MIT14121-PS5.pdf` (sha256 `2404d780…`) — MIT 14.121 Problem Set 5,
Question 3, sub-part (c): the compensating variation of the consumer whose indirect utility
function the question's setup sentence prints, at the data that sub-part prints. Externally
authored problem set; not a Rubinstein book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS5.md`, entry
`MIT5-P3-T3`.
-/

import Exams.MIT14121.GeometricMeanExpenditure

namespace Exams.MIT14121.PS5

/-- **The answer form `F`**, at the real `c`: `c = -400`.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the source's.

Printed text: `ledger/exam-reference/MIT14121-PS5.md`, entry `MIT5-P3-T3`, the
`— (answer form F) —` row. -/
def IsNegFourHundred (c : ℝ) : Prop :=
  c = -400

/-- (Internal helper, not a book item.) -/
theorem aux_gmcv_pos_old : ∀ k, 0 < (![100, 100] : Fin 2 → ℝ) k :=
  Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩

/-- (Internal helper, not a book item.) -/
theorem aux_gmcv_pos_new : ∀ k, 0 < (![400, 100] : Fin 2 → ℝ) k :=
  Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩

/-- (Internal helper, not a book item.) -/
theorem aux_gmcv_sqrt_old :
    Real.sqrt ((![100, 100] : Fin 2 → ℝ) 0 * (![100, 100] : Fin 2 → ℝ) 1) = 100 :=
  (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)

/-- (Internal helper, not a book item.) -/
theorem aux_gmcv_sqrt_new :
    Real.sqrt ((![400, 100] : Fin 2 → ℝ) 0 * (![400, 100] : Fin 2 → ℝ) 1) = 200 :=
  (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)

/-- (Internal helper, not a book item.) -/
theorem aux_gmcv_isGreatest_old (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hv : ∀ p : Fin 2 → ℝ, (∀ k, 0 < p k) → ∀ I : ℝ, 0 < I →
      IsGreatest (u '' Rubinstein.Lecture05.budgetSet p I) (I / Real.sqrt (p 0 * p 1))) :
    IsGreatest (u '' Rubinstein.Lecture05.budgetSet ![100, 100] 400) 4 := by
  have h := hv ![100, 100] aux_gmcv_pos_old 400 (by norm_num)
  rwa [aux_gmcv_sqrt_old, show (400 : ℝ) / 100 = 4 by norm_num] at h

/-- (Internal helper, not a book item.) -/
theorem aux_gmcv_zero_lt (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hv : ∀ p : Fin 2 → ℝ, (∀ k, 0 < p k) → ∀ I : ℝ, 0 < I →
      IsGreatest (u '' Rubinstein.Lecture05.budgetSet p I) (I / Real.sqrt (p 0 * p 1))) :
    u ⟨0, fun _ => le_refl 0⟩ < 4 := by
  have hz : (⟨0, fun _ => le_refl 0⟩ : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) ∈
      Rubinstein.Lecture05.budgetSet ![100, 100] 200 := by
    simp [Rubinstein.Lecture05.budgetSet]
  have h := (hv ![100, 100] aux_gmcv_pos_old 200 (by norm_num)).2 (Set.mem_image_of_mem u hz)
  rw [aux_gmcv_sqrt_old] at h
  linarith

/-- (Internal helper, not a book item.) -/
theorem aux_gmcv_isLeast_new (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hv : ∀ p : Fin 2 → ℝ, (∀ k, 0 < p k) → ∀ I : ℝ, 0 < I →
      IsGreatest (u '' Rubinstein.Lecture05.budgetSet p I) (I / Real.sqrt (p 0 * p 1))) :
    IsLeast ((fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 2) =>
        ∑ k, (![400, 100] : Fin 2 → ℝ) k * x.val k) '' {x | (4 : ℝ) ≤ u x}) 800 :=
  (isLeast_expenditure_iff_isGeometricMeanExpenditure u hv ![400, 100] aux_gmcv_pos_new 4
      (aux_gmcv_zero_lt u hv) 800).mpr
    ⟨by norm_num, by rw [aux_gmcv_sqrt_new]; norm_num⟩

/-- **The compensating variation of the consumer of Question 3, at the data of its sub-part
(c)** — sub-target `T3` of `MIT5-P3`: for a utility function `u` on the nonnegative orthant of
two goods whose greatest value on the budget set `Rubinstein.Lecture05.budgetSet p I` is
`I / √(p 0 * p 1)` at every price vector `p` with both prices positive and every positive income
`I`, a real `c` is `400 - E`, with `u0` the greatest value of `u` on the budget set at the prices
`![100, 100]` and the income `400` and `E` the least value of `∑ k, ![400, 100] k * x.val k` over
the bundles `x` with `u0 ≤ u x`, exactly when the answer form `IsNegFourHundred` holds.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS5.md`, entry
`MIT5-P3-T3`; the elections of this rendering are disclosed at that entry's `u` and
`— (conclusion) —` rows and at entry `MIT5-P3-T1`'s carrier, `hv` and `— (conclusion) —` rows. -/
theorem compensatingVariation_iff_isNegFourHundred
    (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hv : ∀ p : Fin 2 → ℝ, (∀ k, 0 < p k) → ∀ I : ℝ, 0 < I →
      IsGreatest (u '' Rubinstein.Lecture05.budgetSet p I) (I / Real.sqrt (p 0 * p 1)))
    (c : ℝ) :
    (∃ u0, IsGreatest (u '' Rubinstein.Lecture05.budgetSet ![100, 100] 400) u0 ∧
      ∃ E, IsLeast ((fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 2) =>
          ∑ k, (![400, 100] : Fin 2 → ℝ) k * x.val k) '' {x | u0 ≤ u x}) E ∧
        c = 400 - E) ↔ IsNegFourHundred c := by
  constructor
  · rintro ⟨u0, hu0, E, hE, hc⟩
    obtain rfl : u0 = 4 := hu0.unique (aux_gmcv_isGreatest_old u hv)
    obtain rfl : E = 800 := hE.unique (aux_gmcv_isLeast_new u hv)
    change c = -400
    linarith
  · intro hc
    have hc' : c = -400 := hc
    exact ⟨4, aux_gmcv_isGreatest_old u hv, 800, aux_gmcv_isLeast_new u hv, by linarith⟩

end Exams.MIT14121.PS5
