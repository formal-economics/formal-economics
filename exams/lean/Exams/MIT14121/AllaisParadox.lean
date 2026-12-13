/-
Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 3. The
exercise it names is in Mas-Colell, Whinston and Green, *Microeconomic Theory*
(`[MWG 1995]`), Exercise 6.B.5, sub-part (d).

The four lotteries of the Allais paradox, and the existence of a binary relation on the lotteries
over three outcomes that satisfies the betweenness axiom and yields the two choices of the Allais
paradox.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS2.md`, entry
`MIT2-P3(d)`.
-/

import Exams.MIT14121.Betweenness

namespace Exams.MIT14121.PS2

open Rubinstein.Lecture07

/-- **The lottery `L₁` of the Allais paradox.** Printed text:
`ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P3(d)`, the `— (definiens) —` row for
`allaisL₁`. -/
def allaisL₁ : Lottery (Fin 3) :=
  ⟨![0, 1, 0], fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]⟩

/-- **The lottery `L₁′` of the Allais paradox.** Printed text:
`ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P3(d)`, the `— (definiens) —` row for
`allaisL₁'`. -/
noncomputable def allaisL₁' : Lottery (Fin 3) :=
  ⟨![0.10, 0.89, 0.01], fun i => by fin_cases i <;> norm_num, by
    simp [Fin.sum_univ_three]; norm_num⟩

/-- **The lottery `L₂` of the Allais paradox.** Printed text:
`ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P3(d)`, the `— (definiens) —` row for
`allaisL₂`. -/
noncomputable def allaisL₂ : Lottery (Fin 3) :=
  ⟨![0, 0.11, 0.89], fun i => by fin_cases i <;> norm_num, by
    simp [Fin.sum_univ_three]; norm_num⟩

/-- **The lottery `L₂′` of the Allais paradox.** Printed text:
`ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P3(d)`, the `— (definiens) —` row for
`allaisL₂'`. -/
noncomputable def allaisL₂' : Lottery (Fin 3) :=
  ⟨![0.10, 0, 0.90], fun i => by fin_cases i <;> norm_num, by
    simp [Fin.sum_univ_three]; norm_num⟩

/-- (Internal helper for MIT2-P3(d), not a registered item.) The coordinates of `allaisL₁`. -/
lemma aux_allaisL₁_val : allaisL₁.val 0 = 0 ∧ allaisL₁.val 1 = 1 ∧ allaisL₁.val 2 = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- (Internal helper for MIT2-P3(d), not a registered item.) The coordinates of `allaisL₁'`. -/
lemma aux_allaisL₁'_val :
    allaisL₁'.val 0 = 0.10 ∧ allaisL₁'.val 1 = 0.89 ∧ allaisL₁'.val 2 = 0.01 :=
  ⟨rfl, rfl, rfl⟩

/-- (Internal helper for MIT2-P3(d), not a registered item.) The coordinates of `allaisL₂`. -/
lemma aux_allaisL₂_val :
    allaisL₂.val 0 = 0 ∧ allaisL₂.val 1 = 0.11 ∧ allaisL₂.val 2 = 0.89 :=
  ⟨rfl, rfl, rfl⟩

/-- (Internal helper for MIT2-P3(d), not a registered item.) The coordinates of `allaisL₂'`. -/
lemma aux_allaisL₂'_val :
    allaisL₂'.val 0 = 0.10 ∧ allaisL₂'.val 1 = 0 ∧ allaisL₂'.val 2 = 0.90 :=
  ⟨rfl, rfl, rfl⟩

/-- (Internal helper for MIT2-P3(d), not a registered item.) The linear form `2 * x 0 + x 1`. -/
def dNum (x : Fin 3 → ℝ) : ℝ := 2 * x 0 + x 1

/-- (Internal helper for MIT2-P3(d), not a registered item.) The linear form
`x 0 + x 1 + 11 * x 2`. -/
def dDen (x : Fin 3 → ℝ) : ℝ := x 0 + x 1 + 11 * x 2

/-- (Internal helper for MIT2-P3(d), not a registered item.) `dRel L L'` holds iff
`dNum L'.val * dDen L.val ≤ dNum L.val * dDen L'.val`. -/
def dRel (L L' : Lottery (Fin 3)) : Prop :=
  dNum L'.val * dDen L.val ≤ dNum L.val * dDen L'.val

/-- (Internal helper for MIT2-P3(d), not a registered item.) `dNum` of a mixture. -/
lemma aux_dNum_mix (L L' : Lottery (Fin 3)) (α : ℝ) (h₀ : 0 ≤ α) (h₁ : α ≤ 1) :
    dNum (L.mix L' α h₀ h₁).val = α * dNum L.val + (1 - α) * dNum L'.val := by
  simp only [dNum, aux_b3_mix_val]
  ring

/-- (Internal helper for MIT2-P3(d), not a registered item.) `dDen` of a mixture. -/
lemma aux_dDen_mix (L L' : Lottery (Fin 3)) (α : ℝ) (h₀ : 0 ≤ α) (h₁ : α ≤ 1) :
    dDen (L.mix L' α h₀ h₁).val = α * dDen L.val + (1 - α) * dDen L'.val := by
  simp only [dDen, aux_b3_mix_val]
  ring

/-- (Internal helper for MIT2-P3(d), not a registered item.) Indifference under `dRel`. -/
lemma aux_dRel_antisymmRel_iff {L L' : Lottery (Fin 3)} :
    AntisymmRel dRel L L' ↔ dNum L.val * dDen L'.val = dNum L'.val * dDen L.val :=
  ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.symm.le, h.le⟩⟩

/-- (Internal helper for MIT2-P3(d), not a registered item.) `dRel` satisfies the betweenness
axiom. -/
lemma aux_dRel_satisfiesBetweennessAxiom : SatisfiesBetweennessAxiom dRel := by
  intro L L' lam h₀ h₁ h
  rw [aux_dRel_antisymmRel_iff] at h ⊢
  rw [aux_dNum_mix, aux_dDen_mix]
  linear_combination (lam - 1) * h

/-- (Internal helper for MIT2-P3(d), not a registered item.) `dRel allaisL₁ allaisL₁'` holds and
`dRel allaisL₁' allaisL₁` does not. -/
lemma aux_dRel_allaisL₁_allaisL₁' : dRel allaisL₁ allaisL₁' ∧ ¬ dRel allaisL₁' allaisL₁ := by
  obtain ⟨a0, a1, a2⟩ := aux_allaisL₁_val
  obtain ⟨b0, b1, b2⟩ := aux_allaisL₁'_val
  simp only [dRel, dNum, dDen, a0, a1, a2, b0, b1, b2]
  norm_num

/-- (Internal helper for MIT2-P3(d), not a registered item.) `dRel allaisL₂' allaisL₂` holds and
`dRel allaisL₂ allaisL₂'` does not. -/
lemma aux_dRel_allaisL₂'_allaisL₂ : dRel allaisL₂' allaisL₂ ∧ ¬ dRel allaisL₂ allaisL₂' := by
  obtain ⟨a0, a1, a2⟩ := aux_allaisL₂_val
  obtain ⟨b0, b1, b2⟩ := aux_allaisL₂'_val
  simp only [dRel, dNum, dDen, a0, a1, a2, b0, b1, b2]
  norm_num

/-- **MIT2-P3(d).** Some binary relation `R` on the lotteries over three outcomes, `R L L'` read as
`L ≿ L'`, satisfies the betweenness axiom and yields the two choices of the Allais paradox, each
as a strict preference. Printed text and hypothesis correspondence:
`ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P3(d)`; the reading of the printed choices
is the election disclosed at that entry's `— (conclusion) —` row. -/
theorem exists_satisfiesBetweennessAxiom_and_allaisChoices :
    ∃ R : Lottery (Fin 3) → Lottery (Fin 3) → Prop,
      SatisfiesBetweennessAxiom R ∧
        (R allaisL₁ allaisL₁' ∧ ¬ R allaisL₁' allaisL₁) ∧
          (R allaisL₂' allaisL₂ ∧ ¬ R allaisL₂ allaisL₂') := by
  exact ⟨dRel, aux_dRel_satisfiesBetweennessAxiom, aux_dRel_allaisL₁_allaisL₁',
    aux_dRel_allaisL₂'_allaisL₂⟩

/-- (Internal helper for MIT2-P3(d), not a registered item.) `dDen` is positive on lotteries. -/
lemma aux_dDen_pos (L : Lottery (Fin 3)) : 0 < dDen L.val := by
  have hs := aux_b3_sum L
  have h2 := L.2.1 2
  simp only [dDen]
  linarith

/-- (Internal helper for MIT2-P3(d), not a registered item.) `dRel` is transitive. -/
lemma aux_dRel_trans {L L' L'' : Lottery (Fin 3)} (h₁ : dRel L L') (h₂ : dRel L' L'') :
    dRel L L'' := by
  have a := mul_le_mul_of_nonneg_right h₁ (aux_dDen_pos L'').le
  have b := mul_le_mul_of_nonneg_right h₂ (aux_dDen_pos L).le
  refine le_of_mul_le_mul_right ?_ (aux_dDen_pos L')
  linarith

/-- (Internal helper for MIT2-P3(d), not a registered item.) `dRel` satisfies the continuity
axiom. -/
lemma aux_dRel_satisfiesContinuityAxiom : SatisfiesContinuityAxiom dRel := by
  intro L L' L''
  have hn : Continuous fun α : unitInterval =>
      dNum (L.mix L' α (unitInterval.nonneg α) (unitInterval.le_one α)).val := by
    simp only [aux_dNum_mix]
    fun_prop
  have hd : Continuous fun α : unitInterval =>
      dDen (L.mix L' α (unitInterval.nonneg α) (unitInterval.le_one α)).val := by
    simp only [aux_dDen_mix]
    fun_prop
  exact ⟨isClosed_le (continuous_const.mul hd) (hn.mul continuous_const),
    isClosed_le (hn.mul continuous_const) (continuous_const.mul hd)⟩

/-- (Internal helper for MIT2-P3(d), not a registered item.) The lottery `(11/12, 0, 1/12)`. -/
noncomputable def dT : Lottery (Fin 3) :=
  ⟨![11 / 12, 0, 1 / 12], fun i => by fin_cases i <;> norm_num, by
    simp [Fin.sum_univ_three]; norm_num⟩

/-- (Internal helper for MIT2-P3(d), not a registered item.) The coordinates of `dT`. -/
lemma aux_dT_val : dT.val 0 = 11 / 12 ∧ dT.val 1 = 0 ∧ dT.val 2 = 1 / 12 := ⟨rfl, rfl, rfl⟩

/-- (Internal helper for MIT2-P3(d), not a registered item.) `dT ≠ allaisL₁` and
`AntisymmRel dRel dT allaisL₁`. -/
lemma aux_dT_ne_allaisL₁_and_antisymmRel : dT ≠ allaisL₁ ∧ AntisymmRel dRel dT allaisL₁ := by
  obtain ⟨t0, t1, t2⟩ := aux_dT_val
  obtain ⟨a0, a1, a2⟩ := aux_allaisL₁_val
  refine ⟨fun h => ?_, ?_⟩
  · have h0 := congrArg (fun L : Lottery (Fin 3) => L.val 0) h
    simp only [t0, a0] at h0
    norm_num at h0
  · rw [aux_dRel_antisymmRel_iff]
    simp only [dNum, dDen, t0, t1, t2, a0, a1, a2]
    norm_num

/-- (Internal helper for MIT2-P3(d), not a registered item.) Some
`Rubinstein.Lecture01.WeakPreference` on the lotteries over three outcomes has a relation `w.rel`
that satisfies the continuity axiom and the betweenness axiom, with `w.rel allaisL₁ allaisL₁'` and
not `w.rel allaisL₁' allaisL₁`, with `w.rel allaisL₂' allaisL₂` and not `w.rel allaisL₂ allaisL₂'`,
and with `AntisymmRel w.rel L L'` for some lotteries `L ≠ L'`. -/
lemma aux_d_exists_weakPreference_witness :
    ∃ w : Rubinstein.Lecture01.WeakPreference (Lottery (Fin 3)),
      SatisfiesContinuityAxiom w.rel ∧ SatisfiesBetweennessAxiom w.rel ∧
        (w.rel allaisL₁ allaisL₁' ∧ ¬ w.rel allaisL₁' allaisL₁) ∧
          (w.rel allaisL₂' allaisL₂ ∧ ¬ w.rel allaisL₂ allaisL₂') ∧
            ∃ L L' : Lottery (Fin 3), L ≠ L' ∧ AntisymmRel w.rel L L' :=
  ⟨⟨dRel, fun _ => le_refl _, fun _ _ _ => le_total _ _, fun _ _ _ => aux_dRel_trans⟩,
    aux_dRel_satisfiesContinuityAxiom, aux_dRel_satisfiesBetweennessAxiom,
    aux_dRel_allaisL₁_allaisL₁', aux_dRel_allaisL₂'_allaisL₂, dT, allaisL₁,
    aux_dT_ne_allaisL₁_and_antisymmRel⟩

end Exams.MIT14121.PS2
