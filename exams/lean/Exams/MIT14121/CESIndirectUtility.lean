/-
`exams/pdf/mit-14121/MIT14121-PS3.pdf` — MIT 14.121 Problem Set 3, Question 1: Mas-Colell,
Whinston and Green, *Microeconomic Theory*, Exercise 3.D.5 — the indirect utility function of the
CES utility function. Externally authored problem set; not a Rubinstein book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P1-T1-v`.
-/

import Exams.MIT14121.CESDemand

namespace Exams.MIT14121.PS3

/-- **The utility value of the UMP** of the utility function `u` at prices `p` and wealth `w`:
`v` is the greatest value of `u` on the budget set `Rubinstein.Lecture05.budgetSet p w`. Printed
text: `ledger/exam-reference/MIT14121-PS3.md`, entry `MIT3-P1-T1-v`, the `— (definiens) —` row
for `IsUMPValue`. -/
def IsUMPValue {K : ℕ} (u : ↥(Rubinstein.Lecture04.nonnegOrthant K) → ℝ) (p : Fin K → ℝ)
    (w v : ℝ) : Prop :=
  IsGreatest (u '' Rubinstein.Lecture05.budgetSet p w) v

/-- **The CES indirect utility function** at the parameter `ρ`, prices `p` and wealth `w`: for
`ρ < 1`, the value `w * (p₁ ^ (ρ / (ρ - 1)) + p₂ ^ (ρ / (ρ - 1))) ^ ((1 - ρ) / ρ)`; for `1 ≤ ρ`,
the value `w / min p₁ p₂`. Good `ℓ` is coordinate `ℓ - 1`.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the source's.

Printed text: `ledger/exam-reference/MIT14121-PS3.md`, entry `MIT3-P1-T1-v`, the
`— (answer form F) —` row. -/
noncomputable def cesIndirectUtility (ρ : ℝ) (p : Fin 2 → ℝ) (w : ℝ) : ℝ :=
  if ρ < 1 then w * (p 0 ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1))) ^ ((1 - ρ) / ρ)
  else w / min (p 0) (p 1)

/-- (Internal helper, not a book item.) -/
theorem aux_isUMPValue_of_mem_walrasianDemand {K : ℕ}
    {u : ↥(Rubinstein.Lecture04.nonnegOrthant K) → ℝ} {p : Fin K → ℝ} {w : ℝ}
    {z : ↥(Rubinstein.Lecture04.nonnegOrthant K)} (hz : z ∈ walrasianDemand u p w) :
    IsUMPValue u p w (u z) :=
  ⟨Set.mem_image_of_mem u hz.1, mem_upperBounds.mpr (Set.forall_mem_image.mpr hz.2)⟩

/-- (Internal helper, not a book item.) -/
theorem aux_isUMPValue_iff_eq {K : ℕ} {u : ↥(Rubinstein.Lecture04.nonnegOrthant K) → ℝ}
    {p : Fin K → ℝ} {w G : ℝ} (hG : IsUMPValue u p w G) (v : ℝ) :
    IsUMPValue u p w v ↔ v = G :=
  hG.isGreatest_iff_eq.trans eq_comm

/-- (Internal helper, not a book item.) -/
theorem aux_cesValue_formula {ρ : ℝ} (hρ : ρ ≠ 0) {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k) {w : ℝ}
    (hw : 0 < w) :
    ((w * p 0 ^ (1 / (ρ - 1)) / (p 0 ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1)))) ^ ρ +
        (w * p 1 ^ (1 / (ρ - 1)) / (p 0 ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1)))) ^ ρ) ^ (1 / ρ) =
      w * (p 0 ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1))) ^ ((1 - ρ) / ρ) := by
  have hS := aux_ces_denom_pos ρ hp
  have hc := div_pos hw hS
  have key : ∀ k : Fin 2,
      (w * p k ^ (1 / (ρ - 1)) / (p 0 ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1)))) ^ ρ =
        (w / (p 0 ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1)))) ^ ρ * p k ^ (ρ / (ρ - 1)) := by
    intro k
    rw [mul_div_right_comm, Real.mul_rpow hc.le (Real.rpow_pos_of_pos (hp k) _).le,
      ← Real.rpow_mul (hp k).le, one_div_mul_eq_div]
  rw [key 0, key 1, ← mul_add, Real.mul_rpow (Real.rpow_pos_of_pos hc _).le hS.le,
    ← Real.rpow_mul hc.le, mul_one_div_cancel hρ, Real.rpow_one, sub_div, div_self hρ,
    Real.rpow_sub hS, Real.rpow_one]
  ring

/-- (Internal helper, not a book item.) -/
theorem aux_cesValue_of_lt_one {ρ : ℝ} (hρ : ρ ≠ 0) (hρ1 : ρ < 1) {p : Fin 2 → ℝ}
    (hp : ∀ k, 0 < p k) {w : ℝ} (hw : 0 < w) :
    IsUMPValue (cesUtility ρ) p w (cesIndirectUtility ρ p w) := by
  have h0 := aux_ces_formula_pos ρ hp hw 0
  have h1 := aux_ces_formula_pos ρ hp hw 1
  obtain ⟨z, hz0, hz1⟩ : ∃ z : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
      z.val 0 = w * p 0 ^ (1 / (ρ - 1)) / (p 0 ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1))) ∧
      z.val 1 = w * p 1 ^ (1 / (ρ - 1)) / (p 0 ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1))) :=
    ⟨auxCesBundle _ _ h0.le h1.le, rfl, rfl⟩
  have hzpos0 : 0 < z.val 0 := by
    rw [hz0]
    exact h0
  have hzpos1 : 0 < z.val 1 := by
    rw [hz1]
    exact h1
  have hval : cesUtility ρ z = cesIndirectUtility ρ p w := by
    rw [aux_cesUtility_eq z (fun h => h.2.elim hzpos0.ne' hzpos1.ne'), hz0, hz1,
      cesIndirectUtility, if_pos hρ1]
    exact aux_cesValue_formula hρ hp hw
  rw [← hval]
  exact aux_isUMPValue_of_mem_walrasianDemand
    ((mem_walrasianDemand_cesUtility_iff_mem_cesDemand ρ hρ p hp w hw z).mpr
      ((aux_mem_cesDemand_of_lt_one hρ1 p w z).mpr ⟨hz0, hz1⟩))

/-- (Internal helper, not a book item.) -/
theorem aux_cesValue_of_one_le {ρ : ℝ} (hρ1 : 1 ≤ ρ) {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k)
    {w : ℝ} (hw : 0 < w) :
    IsUMPValue (cesUtility ρ) p w (cesIndirectUtility ρ p w) := by
  have hρ0 : ρ ≠ 0 := (zero_lt_one.trans_le hρ1).ne'
  rw [cesIndirectUtility, if_neg (not_lt.mpr hρ1)]
  rcases le_total (p 0) (p 1) with h | h
  · have hc : 0 ≤ w / p 0 := (div_pos hw (hp 0)).le
    obtain ⟨z, hz0, hz1⟩ : ∃ z : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
        z.val 0 = w / p 0 ∧ z.val 1 = 0 :=
      ⟨auxCesBundle _ _ hc le_rfl, rfl, rfl⟩
    have hz : z ∈ cesDemand ρ p w := by
      rcases hρ1.eq_or_lt with h1 | h1
      · subst h1
        refine (aux_mem_cesDemand_one p w z).mpr
          ⟨?_, fun _ => hz1, fun h' => absurd h' (not_lt.mpr h)⟩
        rw [hz0, hz1, mul_div_cancel₀ _ (hp 0).ne', mul_zero, add_zero]
      · exact (aux_mem_cesDemand_of_one_lt h1 p w z).mpr (Or.inl ⟨h, hz0, hz1⟩)
    have hval : cesUtility ρ z = w / min (p 0) (p 1) := by
      rw [aux_cesUtility_eq_of_nonneg (zero_le_one.trans hρ1) z, hz0, hz1,
        aux_ces_rpow_add_zero_rpow hρ0 hc, min_eq_left h]
    rw [← hval]
    exact aux_isUMPValue_of_mem_walrasianDemand
      ((mem_walrasianDemand_cesUtility_iff_mem_cesDemand ρ hρ0 p hp w hw z).mpr hz)
  · have hc : 0 ≤ w / p 1 := (div_pos hw (hp 1)).le
    obtain ⟨z, hz0, hz1⟩ : ∃ z : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
        z.val 0 = 0 ∧ z.val 1 = w / p 1 :=
      ⟨auxCesBundle _ _ le_rfl hc, rfl, rfl⟩
    have hz : z ∈ cesDemand ρ p w := by
      rcases hρ1.eq_or_lt with h1 | h1
      · subst h1
        refine (aux_mem_cesDemand_one p w z).mpr
          ⟨?_, fun h' => absurd h' (not_lt.mpr h), fun _ => hz0⟩
        rw [hz0, hz1, mul_div_cancel₀ _ (hp 1).ne', mul_zero, zero_add]
      · exact (aux_mem_cesDemand_of_one_lt h1 p w z).mpr (Or.inr ⟨h, hz0, hz1⟩)
    have hval : cesUtility ρ z = w / min (p 0) (p 1) := by
      rw [aux_cesUtility_eq_of_nonneg (zero_le_one.trans hρ1) z, hz0, hz1, add_comm ((0 : ℝ) ^ ρ),
        aux_ces_rpow_add_zero_rpow hρ0 hc, min_eq_right h]
    rw [← hval]
    exact aux_isUMPValue_of_mem_walrasianDemand
      ((mem_walrasianDemand_cesUtility_iff_mem_cesDemand ρ hρ0 p hp w hw z).mpr hz)

/-- **MWG Exercise 3.D.5(a), the indirect utility function** — MIT 14.121 Problem Set 3,
Question 1, sub-target `T1`. For the CES utility function `cesUtility ρ` at a parameter `ρ ≠ 0`,
at prices `p` with every entry positive and at wealth `w > 0`, a real `v` is the utility value of
the UMP exactly when `v = cesIndirectUtility ρ p w`.

`hρ : ρ ≠ 0` is a condition the printed text does not carry, added here and stated openly: without
it the statement is false — entry `MIT3-P1-T1-v`, the `hρ` row.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P1-T1-v`; the class `ρ` ranges over is the election disclosed at that entry's `ρ` row. -/
theorem isUMPValue_cesUtility_iff_eq_cesIndirectUtility (ρ : ℝ) (hρ : ρ ≠ 0)
    (p : Fin 2 → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w) (v : ℝ) :
    IsUMPValue (cesUtility ρ) p w v ↔ v = cesIndirectUtility ρ p w := by
  by_cases h1 : ρ < 1
  · exact aux_isUMPValue_iff_eq (aux_cesValue_of_lt_one hρ h1 hp hw) v
  · exact aux_isUMPValue_iff_eq (aux_cesValue_of_one_le (not_lt.mp h1) hp hw) v

end Exams.MIT14121.PS3
