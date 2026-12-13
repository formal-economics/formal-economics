/-
`exams/pdf/mit-14121/MIT14121-PS3.pdf` — MIT 14.121 Problem Set 3, Question 1: Mas-Colell,
Whinston and Green, *Microeconomic Theory*, Exercise 3.D.5 — the Walrasian demand correspondence
and the indirect utility function for linear utility and for Leontief utility. Externally authored
problem set; not a Rubinstein book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entries
`MIT3-P1-T2-linear`, `MIT3-P1-T2-linear-v`, `MIT3-P1-T2-leontief` and `MIT3-P1-T2-leontief-v`.
-/

import Exams.MIT14121.CESIndirectUtility

namespace Exams.MIT14121.PS3

/-- **The Walrasian demand correspondence for linear utility** — MIT 14.121 Problem Set 3,
Question 1, sub-target `T2`. For the CES utility function at `ρ = 1`, at prices `p` with every
entry positive and at wealth `w > 0`, a bundle is in the Walrasian demand exactly when it is in the
answer form `cesDemand 1 p w`.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P1-T2-linear`; the reading of *linear utility* is the election disclosed at that entry's
`— (conclusion) —` row. -/
theorem mem_walrasianDemand_cesUtility_one_iff_mem_cesDemand_one
    (p : Fin 2 → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w)
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) :
    x ∈ walrasianDemand (cesUtility 1) p w ↔ x ∈ cesDemand 1 p w := by
  exact mem_walrasianDemand_cesUtility_iff_mem_cesDemand 1 one_ne_zero p hp w hw x

/-- **The indirect utility function for linear utility** — MIT 14.121 Problem Set 3, Question 1,
sub-target `T2`. For the CES utility function at `ρ = 1`, at prices `p` with every entry positive
and at wealth `w > 0`, a real `v` is the utility value of the UMP exactly when
`v = cesIndirectUtility 1 p w`.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P1-T2-linear-v`; the reading of *linear utility* is the election disclosed at entry
`MIT3-P1-T2-linear`'s `— (conclusion) —` row. -/
theorem isUMPValue_cesUtility_one_iff_eq_cesIndirectUtility_one
    (p : Fin 2 → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w) (v : ℝ) :
    IsUMPValue (cesUtility 1) p w v ↔ v = cesIndirectUtility 1 p w := by
  exact isUMPValue_cesUtility_iff_eq_cesIndirectUtility 1 one_ne_zero p hp w hw v

/-- **The Leontief utility function**: the value `min x₁ x₂`, with good `ℓ` at coordinate `ℓ - 1`.
Printed text: `ledger/exam-reference/MIT14121-PS3.md`, entry `MIT3-P1-T2-leontief`, the
`— (definiens) —` row for `leontiefUtility`. -/
def leontiefUtility (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) : ℝ :=
  min (x.val 0) (x.val 1)

/-- **The Leontief Walrasian demand** at prices `p` and wealth `w`: the single bundle `x` with
`x₁ = w / (p₁ + p₂)` and `x₂ = w / (p₁ + p₂)`. Good `ℓ` is coordinate `ℓ - 1`.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the source's.

Printed text: `ledger/exam-reference/MIT14121-PS3.md`, entry `MIT3-P1-T2-leontief`, the
`— (answer form F) —` row. -/
def leontiefDemand (p : Fin 2 → ℝ) (w : ℝ) : Set ↥(Rubinstein.Lecture04.nonnegOrthant 2) :=
  {x | x.val 0 = w / (p 0 + p 1) ∧ x.val 1 = w / (p 0 + p 1)}

/-- **The Leontief indirect utility function** at prices `p` and wealth `w`: the value
`w / (p₁ + p₂)`. Good `ℓ` is coordinate `ℓ - 1`.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the source's.

Printed text: `ledger/exam-reference/MIT14121-PS3.md`, entry `MIT3-P1-T2-leontief-v`, the
`— (answer form F) —` row. -/
noncomputable def leontiefIndirectUtility (p : Fin 2 → ℝ) (w : ℝ) : ℝ :=
  w / (p 0 + p 1)

/-- (Internal helper, not a book item.) -/
theorem aux_leontief_budget_eq {p₀ p₁ : ℝ} (w : ℝ) (hs : p₀ + p₁ ≠ 0) :
    p₀ * (w / (p₀ + p₁)) + p₁ * (w / (p₀ + p₁)) = w := by
  rw [← add_mul, mul_div_cancel₀ w hs]

/-- (Internal helper, not a book item.) -/
theorem aux_leontief_min_le_div {p₀ p₁ a b w : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (hab : p₀ * a + p₁ * b ≤ w) : min a b ≤ w / (p₀ + p₁) := by
  rw [le_div_iff₀' (add_pos hp₀ hp₁)]
  have h1 : p₀ * min a b ≤ p₀ * a := mul_le_mul_of_nonneg_left (min_le_left a b) hp₀.le
  have h2 : p₁ * min a b ≤ p₁ * b := mul_le_mul_of_nonneg_left (min_le_right a b) hp₁.le
  linarith

/-- (Internal helper, not a book item.) -/
theorem aux_leontief_eq_of_div_le_min {p₀ p₁ a b w : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (hab : p₀ * a + p₁ * b ≤ w) (hmin : w / (p₀ + p₁) ≤ min a b) :
    a = w / (p₀ + p₁) ∧ b = w / (p₀ + p₁) := by
  have hm := aux_leontief_budget_eq w (add_pos hp₀ hp₁).ne'
  have h1 : p₀ * (w / (p₀ + p₁)) ≤ p₀ * a :=
    mul_le_mul_of_nonneg_left (hmin.trans (min_le_left a b)) hp₀.le
  have h2 : p₁ * (w / (p₀ + p₁)) ≤ p₁ * b :=
    mul_le_mul_of_nonneg_left (hmin.trans (min_le_right a b)) hp₁.le
  exact ⟨mul_left_cancel₀ hp₀.ne' (by linarith), mul_left_cancel₀ hp₁.ne' (by linarith)⟩

/-- **The Walrasian demand correspondence for Leontief utility** — MIT 14.121 Problem Set 3,
Question 1, sub-target `T2`. For the Leontief utility function, at prices `p` with every entry
positive and at wealth `w > 0`, a bundle is in the Walrasian demand exactly when it is in the
answer form `leontiefDemand p w`.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P1-T2-leontief`. -/
theorem mem_walrasianDemand_leontiefUtility_iff_mem_leontiefDemand
    (p : Fin 2 → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w)
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) :
    x ∈ walrasianDemand leontiefUtility p w ↔ x ∈ leontiefDemand p w := by
  have hm : 0 ≤ w / (p 0 + p 1) := (div_pos hw (add_pos (hp 0) (hp 1))).le
  have hbud := aux_leontief_budget_eq (p₀ := p 0) (p₁ := p 1) w (add_pos (hp 0) (hp 1)).ne'
  constructor
  · rintro ⟨hxB, hxmax⟩
    have hc : min (w / (p 0 + p 1)) (w / (p 0 + p 1)) ≤ min (x.val 0) (x.val 1) :=
      hxmax (auxCesBundle _ _ hm hm) ((aux_ces_mem_budgetSet_iff p w _).mpr hbud.le)
    rw [min_self] at hc
    exact aux_leontief_eq_of_div_le_min (hp 0) (hp 1) ((aux_ces_mem_budgetSet_iff p w x).mp hxB) hc
  · rintro ⟨h0, h1⟩
    refine ⟨(aux_ces_mem_budgetSet_iff p w x).mpr ?_, fun y hy => ?_⟩
    · rw [h0, h1]
      exact hbud.le
    · change min (y.val 0) (y.val 1) ≤ min (x.val 0) (x.val 1)
      rw [h0, h1, min_self]
      exact aux_leontief_min_le_div (hp 0) (hp 1) ((aux_ces_mem_budgetSet_iff p w y).mp hy)

/-- **The indirect utility function for Leontief utility** — MIT 14.121 Problem Set 3,
Question 1, sub-target `T2`. For the Leontief utility function, at prices `p` with every entry
positive and at wealth `w > 0`, a real `v` is the utility value of the UMP exactly when
`v = leontiefIndirectUtility p w`.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P1-T2-leontief-v`. -/
theorem isUMPValue_leontiefUtility_iff_eq_leontiefIndirectUtility
    (p : Fin 2 → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w) (v : ℝ) :
    IsUMPValue leontiefUtility p w v ↔ v = leontiefIndirectUtility p w := by
  have hm : 0 ≤ w / (p 0 + p 1) := (div_pos hw (add_pos (hp 0) (hp 1))).le
  obtain ⟨z, hz0, hz1⟩ : ∃ z : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
      z.val 0 = w / (p 0 + p 1) ∧ z.val 1 = w / (p 0 + p 1) :=
    ⟨auxCesBundle _ _ hm hm, rfl, rfl⟩
  have hval : leontiefUtility z = leontiefIndirectUtility p w := by
    rw [leontiefUtility, hz0, hz1, min_self, leontiefIndirectUtility]
  rw [← hval]
  exact aux_isUMPValue_iff_eq (aux_isUMPValue_of_mem_walrasianDemand
    ((mem_walrasianDemand_leontiefUtility_iff_mem_leontiefDemand p hp w hw z).mpr ⟨hz0, hz1⟩)) v

end Exams.MIT14121.PS3
