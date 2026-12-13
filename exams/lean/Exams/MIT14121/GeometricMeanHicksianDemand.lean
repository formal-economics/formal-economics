/-
`exams/pdf/mit-14121/MIT14121-PS5.pdf` (sha256 `2404d780…`) — MIT 14.121 Problem Set 5,
Question 3, sub-part (b): the Hicksian demand of the consumer whose indirect utility function the
question's setup sentence prints. Externally authored problem set; not a Rubinstein book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS5.md`, entry
`MIT5-P3-T2`.
-/

import Exams.MIT14121.DeadweightLoss
import Exams.MIT14121.GeometricMeanExpenditure

namespace Exams.MIT14121.PS5

/-- **The answer form `F`**, at the prices `p`, the utility level `ū` and the vector `x`: `ū` is
positive, `x 0 = ū / 2 * √(p 1 / p 0)` and `x 1 = ū / 2 * √(p 0 / p 1)`.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the source's.

Printed text: `ledger/exam-reference/MIT14121-PS5.md`, entry `MIT5-P3-T2`, the
`— (answer form F) —` row. -/
def IsGeometricMeanHicksianDemand (p : Fin 2 → ℝ) (ū : ℝ) (x : Fin 2 → ℝ) : Prop :=
  0 < ū ∧ x 0 = ū / 2 * Real.sqrt (p 1 / p 0) ∧ x 1 = ū / 2 * Real.sqrt (p 0 / p 1)

/-- (Internal helper, not a book item.) -/
theorem aux_gmhd_isLeast_of_isHicksianDemand (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (p : Fin 2 → ℝ) (ū : ℝ) (h : ↥(Rubinstein.Lecture04.nonnegOrthant 2))
    (hh : IsHicksianDemand u p ū h) :
    IsLeast ((fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 2) => ∑ k, p k * x.val k) ''
      {x | ū ≤ u x}) (∑ k, p k * h.val k) :=
  ⟨Set.mem_image_of_mem _ hh.1, Set.forall_mem_image.mpr fun _ hx => isMinOn_iff.mp hh.2 _ hx⟩

/-- (Internal helper, not a book item.) -/
theorem aux_gmhd_closed_form (a b ū y : ℝ) (ha : 0 < a)
    (h : a * y = ū * Real.sqrt (a * b) / 2) :
    y = ū / 2 * Real.sqrt (b / a) := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have haa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  rw [Real.sqrt_div' b ha.le]
  rw [Real.sqrt_mul ha.le] at h
  have h' : Real.sqrt a * (Real.sqrt a * y) = Real.sqrt a * (ū * Real.sqrt b / 2) := by
    rw [← mul_assoc, haa, h]
    ring
  have h'' := mul_left_cancel₀ hsa.ne' h'
  field_simp
  linarith [h'']

/-- (Internal helper, not a book item.) -/
theorem aux_gmhd_coord_pos (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hv : ∀ p : Fin 2 → ℝ, (∀ k, 0 < p k) → ∀ I : ℝ, 0 < I →
      IsGreatest (u '' Rubinstein.Lecture05.budgetSet p I) (I / Real.sqrt (p 0 * p 1)))
    (p : Fin 2 → ℝ) (hp : ∀ k, 0 < p k) (ū : ℝ) (hū : u ⟨0, fun _ => le_refl 0⟩ < ū)
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) (hx : ū ≤ u x)
    (hcost : ∑ k, p k * x.val k ≤ ū * Real.sqrt (p 0 * p 1)) :
    0 < x.val 0 ∧ 0 < x.val 1 := by
  have hus : 0 < ū * Real.sqrt (p 0 * p 1) :=
    (aux_gme_cost_pos_of_le u p hp ū hū x hx).trans_le hcost
  rw [Fin.sum_univ_two] at hcost
  have hq₁ : ∀ k, 0 < (![2 * p 0, p 1 / 2] : Fin 2 → ℝ) k :=
    Fin.forall_fin_two.mpr ⟨by simpa using hp 0, by simpa using hp 1⟩
  have h₁ := aux_gme_mul_sqrt_le_cost u hv _ hq₁ ū hū x hx
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h₁
  rw [show 2 * p 0 * (p 1 / 2) = p 0 * p 1 by ring] at h₁
  have hq₂ : ∀ k, 0 < (![p 0 / 2, 2 * p 1] : Fin 2 → ℝ) k :=
    Fin.forall_fin_two.mpr ⟨by simpa using hp 0, by simpa using hp 1⟩
  have h₂ := aux_gme_mul_sqrt_le_cost u hv _ hq₂ ū hū x hx
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h₂
  rw [show p 0 / 2 * (2 * p 1) = p 0 * p 1 by ring] at h₂
  have hA : 0 < p 0 * x.val 0 := by linarith
  have hB : 0 < p 1 * x.val 1 := by linarith
  exact ⟨pos_of_mul_pos_right hA (hp 0).le, pos_of_mul_pos_right hB (hp 1).le⟩

/-- (Internal helper, not a book item.) -/
theorem aux_gmhd_sq_le (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hv : ∀ p : Fin 2 → ℝ, (∀ k, 0 < p k) → ∀ I : ℝ, 0 < I →
      IsGreatest (u '' Rubinstein.Lecture05.budgetSet p I) (I / Real.sqrt (p 0 * p 1)))
    (ū : ℝ) (hū : u ⟨0, fun _ => le_refl 0⟩ < ū)
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) (hx : ū ≤ u x)
    (h₀ : 0 < x.val 0) (h₁ : 0 < x.val 1) (hpos : 0 < ū) :
    ū ^ 2 ≤ 4 * (x.val 0 * x.val 1) := by
  have hq : ∀ k, 0 < (![x.val 1, x.val 0] : Fin 2 → ℝ) k :=
    Fin.forall_fin_two.mpr ⟨by simpa using h₁, by simpa using h₀⟩
  have h := aux_gme_mul_sqrt_le_cost u hv _ hq ū hū x hx
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have hxx : 0 < x.val 1 * x.val 0 := mul_pos h₁ h₀
  have ht : 0 < Real.sqrt (x.val 1 * x.val 0) := Real.sqrt_pos.mpr hxx
  have htt : Real.sqrt (x.val 1 * x.val 0) ^ 2 = x.val 1 * x.val 0 := Real.sq_sqrt hxx.le
  have hle : ū ≤ 2 * Real.sqrt (x.val 1 * x.val 0) := by
    have hm : ū * Real.sqrt (x.val 1 * x.val 0) ≤
        2 * Real.sqrt (x.val 1 * x.val 0) * Real.sqrt (x.val 1 * x.val 0) := by
      nlinarith [htt]
    exact le_of_mul_le_mul_right hm ht
  nlinarith [hle, htt]

/-- (Internal helper, not a book item.) -/
theorem aux_gmhd_of_cost_le (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hv : ∀ p : Fin 2 → ℝ, (∀ k, 0 < p k) → ∀ I : ℝ, 0 < I →
      IsGreatest (u '' Rubinstein.Lecture05.budgetSet p I) (I / Real.sqrt (p 0 * p 1)))
    (p : Fin 2 → ℝ) (hp : ∀ k, 0 < p k) (ū : ℝ) (hū : u ⟨0, fun _ => le_refl 0⟩ < ū)
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) (hx : ū ≤ u x)
    (hcost : ∑ k, p k * x.val k ≤ ū * Real.sqrt (p 0 * p 1)) :
    IsGeometricMeanHicksianDemand p ū x.val := by
  have hpp : 0 < p 0 * p 1 := mul_pos (hp 0) (hp 1)
  have hs : 0 < Real.sqrt (p 0 * p 1) := Real.sqrt_pos.mpr hpp
  have hss : Real.sqrt (p 0 * p 1) ^ 2 = p 0 * p 1 := Real.sq_sqrt hpp.le
  have hpos : 0 < ū :=
    pos_of_mul_pos_left ((aux_gme_cost_pos_of_le u p hp ū hū x hx).trans_le hcost) hs.le
  obtain ⟨h₀, h₁⟩ := aux_gmhd_coord_pos u hv p hp ū hū x hx hcost
  have hsq := aux_gmhd_sq_le u hv ū hū x hx h₀ h₁ hpos
  have hlow := aux_gme_mul_sqrt_le_cost u hv p hp ū hū x hx
  rw [Fin.sum_univ_two] at hcost hlow
  have hsum : p 0 * x.val 0 + p 1 * x.val 1 = ū * Real.sqrt (p 0 * p 1) :=
    le_antisymm hcost hlow
  have hAB : (p 0 * x.val 0 + p 1 * x.val 1) ^ 2 ≤
      4 * (p 0 * x.val 0) * (p 1 * x.val 1) := by
    rw [hsum, mul_pow, hss]
    have hm := mul_le_mul_of_nonneg_right hsq hpp.le
    linarith [hm]
  have heq : p 0 * x.val 0 = p 1 * x.val 1 := by
    nlinarith [sq_nonneg (p 0 * x.val 0 - p 1 * x.val 1)]
  have hA : p 0 * x.val 0 = ū * Real.sqrt (p 0 * p 1) / 2 := by linarith
  have hB : p 1 * x.val 1 = ū * Real.sqrt (p 1 * p 0) / 2 := by
    rw [mul_comm (p 1) (p 0)]
    linarith
  exact ⟨hpos, aux_gmhd_closed_form _ _ _ _ (hp 0) hA, aux_gmhd_closed_form _ _ _ _ (hp 1) hB⟩

/-- **The Hicksian demand of the consumer whose indirect utility function is `I / √(p 0 * p 1)`** —
sub-target `T2` of `MIT5-P3`: for a utility function `u` on the nonnegative orthant of two goods
whose greatest value on the budget set `Rubinstein.Lecture05.budgetSet p I` is
`I / √(p 0 * p 1)` at every price vector `p` with both prices positive and every positive income
`I`, at prices `p` with both prices positive and a level `ū` above the value of `u` at the zero
bundle, a bundle `h` is a solution of the expenditure minimization problem at `p` and `ū`
(`IsHicksianDemand`) exactly when the answer form `IsGeometricMeanHicksianDemand` holds at the
quantities `h.val` of `h`.

**Added conditions, stated openly:** `hp`, both prices positive, and `hū`, the level `ū` above
the value of `u` at the zero bundle — the two `BOOK-ISSUE` rows of the entry named below.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS5.md`, entry
`MIT5-P3-T2`; the elections of this rendering are disclosed at that entry's `u` and
`— (conclusion) —` rows and at entry `MIT5-P3-T1`'s carrier and `hv` rows. -/
theorem isHicksianDemand_iff_isGeometricMeanHicksianDemand
    (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hv : ∀ p : Fin 2 → ℝ, (∀ k, 0 < p k) → ∀ I : ℝ, 0 < I →
      IsGreatest (u '' Rubinstein.Lecture05.budgetSet p I) (I / Real.sqrt (p 0 * p 1)))
    (p : Fin 2 → ℝ) (hp : ∀ k, 0 < p k)
    (ū : ℝ) (hū : u ⟨0, fun _ => le_refl 0⟩ < ū)
    (h : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) :
    IsHicksianDemand u p ū h ↔ IsGeometricMeanHicksianDemand p ū h.val := by
  constructor
  · intro hh
    obtain ⟨-, hval⟩ := (isLeast_expenditure_iff_isGeometricMeanExpenditure u hv p hp ū hū _).mp
      (aux_gmhd_isLeast_of_isHicksianDemand u p ū h hh)
    exact aux_gmhd_of_cost_le u hv p hp ū hū h hh.1 hval.le
  · intro hF
    obtain ⟨⟨y, hy, hcy⟩, hlb⟩ := aux_gme_isLeast u hv p hp ū hū hF.1
    have hFy := aux_gmhd_of_cost_le u hv p hp ū hū y hy hcy.le
    have hyh : y = h := Subtype.ext (funext (Fin.forall_fin_two.mpr
      ⟨hFy.2.1.trans hF.2.1.symm, hFy.2.2.trans hF.2.2.symm⟩))
    rw [← hyh]
    exact ⟨hy, isMinOn_iff.mpr fun x hx => hcy.le.trans (hlb (Set.mem_image_of_mem _ hx))⟩

end Exams.MIT14121.PS5
