/-
`exams/pdf/mit-14121/MIT14121-PS4.pdf` — MIT 14.121 Problem Set 4, Question 2: an economy of
consumers with fixed wealth shares that admits no positive representative consumer. Externally
authored problem set; not a Rubinstein book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS4.md`, entry
`MIT4-P2-T1`.
-/

import Rubinstein.Lecture01.Indifference
import Rubinstein.Lecture05.ConsumerProblem

namespace Exams.MIT14121.PS4

/-- **Aggregate demand under fixed wealth shares**: the bundle whose coordinate `k` is
`∑ i, (x i p (α i * w)).val k`, the sum over the consumers `i` of consumer `i`'s demand
`x i` at the prices `p` and the wealth `α i * w`.

Printed text: `ledger/exam-reference/MIT14121-PS4.md`, entry `MIT4-P2-T1`, the
`aggregateDemand α x` row. -/
def aggregateDemand {L I : ℕ} (α : Fin I → ℝ)
    (x : Fin I → (Fin L → ℝ) → ℝ → ↥(Rubinstein.Lecture04.nonnegOrthant L))
    (p : Fin L → ℝ) (w : ℝ) : ↥(Rubinstein.Lecture04.nonnegOrthant L) :=
  ⟨fun k => ∑ i, (x i p (α i * w)).val k,
    fun k => Finset.sum_nonneg fun i _ => (x i p (α i * w)).property k⟩

section Witness

open Rubinstein.Lecture04 (nonnegOrthant)
open Rubinstein.Lecture05 (budgetSet)

/-- (Internal helper, not a book item.) -/
noncomputable def auxUtilityA (z : ↥(nonnegOrthant 2)) : ℝ :=
  min (z.val 0 / 2) (z.val 1 - 6)

/-- (Internal helper, not a book item.) -/
noncomputable def auxUtilityB (z : ↥(nonnegOrthant 2)) : ℝ :=
  min (z.val 0 - 6) (z.val 1 / 2)

/-- (Internal helper, not a book item.) -/
noncomputable def auxUtility : Fin 2 → ↥(nonnegOrthant 2) → ℝ :=
  ![auxUtilityA, auxUtilityB]

/-- (Internal helper, not a book item.) -/
noncomputable def auxDemandFormulaA (p : Fin 2 → ℝ) (w : ℝ) : Fin 2 → ℝ :=
  if w ≤ 6 * p 1 then ![0, w / p 1]
  else ![2 * ((w - 6 * p 1) / (2 * p 0 + p 1)), 6 + (w - 6 * p 1) / (2 * p 0 + p 1)]

/-- (Internal helper, not a book item.) -/
noncomputable def auxDemandFormulaB (p : Fin 2 → ℝ) (w : ℝ) : Fin 2 → ℝ :=
  if w ≤ 6 * p 0 then ![w / p 0, 0]
  else ![6 + (w - 6 * p 0) / (p 0 + 2 * p 1), 2 * ((w - 6 * p 0) / (p 0 + 2 * p 1))]

/-- (Internal helper, not a book item.) -/
noncomputable def auxDemandA (p : Fin 2 → ℝ) (w : ℝ) : ↥(nonnegOrthant 2) :=
  ⟨fun k => max (auxDemandFormulaA p w k) 0, fun _ => le_max_right _ _⟩

/-- (Internal helper, not a book item.) -/
noncomputable def auxDemandB (p : Fin 2 → ℝ) (w : ℝ) : ↥(nonnegOrthant 2) :=
  ⟨fun k => max (auxDemandFormulaB p w k) 0, fun _ => le_max_right _ _⟩

/-- (Internal helper, not a book item.) -/
noncomputable def auxDemand : Fin 2 → (Fin 2 → ℝ) → ℝ → ↥(nonnegOrthant 2) :=
  ![auxDemandA, auxDemandB]

/-- (Internal helper, not a book item.) -/
noncomputable def auxShares : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- (Internal helper, not a book item.) -/
noncomputable def auxPriceP : Fin 2 → ℝ := ![1, 2]

/-- (Internal helper, not a book item.) -/
noncomputable def auxPriceQ : Fin 2 → ℝ := ![2, 1]

/-- (Internal helper, not a book item.) -/
theorem aux_bundle_eq_of_coords {a b : ↥(nonnegOrthant 2)} (h0 : a.val 0 = b.val 0)
    (h1 : a.val 1 = b.val 1) : a = b :=
  Subtype.ext (funext (Fin.forall_fin_two.2 ⟨h0, h1⟩))

/-- (Internal helper, not a book item.) -/
theorem aux_mem_budgetSet_two_iff {p : Fin 2 → ℝ} {w : ℝ} (z : ↥(nonnegOrthant 2)) :
    z ∈ budgetSet p w ↔ p 0 * z.val 0 + p 1 * z.val 1 ≤ w := by
  change (∑ k, p k * z.val k ≤ w) ↔ _
  rw [Fin.sum_univ_two]

/-- (Internal helper, not a book item.) -/
theorem aux_argmax_eq_singleton {L : ℕ} {u : ↥(nonnegOrthant L) → ℝ}
    {B : Set ↥(nonnegOrthant L)} {c : ↥(nonnegOrthant L)} (hc : c ∈ B)
    (hmax : ∀ y ∈ B, u y ≤ u c) (huniq : ∀ z ∈ B, u c ≤ u z → z = c) :
    {z | z ∈ B ∧ ∀ y ∈ B, u y ≤ u z} = {c} :=
  Set.eq_singleton_iff_unique_mem.2 ⟨⟨hc, hmax⟩, fun z hz => huniq z hz.1 (hz.2 c hc)⟩

/-- (Internal helper, not a book item.) -/
theorem aux_not_exists_pref_of_twoCycle {L : ℕ} (d : (Fin L → ℝ) → ℝ → ↥(nonnegOrthant L))
    {p q : Fin L → ℝ} {w v : ℝ} (hp : ∀ k, 0 < p k) (hq : ∀ k, 0 < q k) (hw : 0 < w)
    (hv : 0 < v) (hne : d q v ≠ d p w) (hqp : d q v ∈ budgetSet p w)
    (hpq : d p w ∈ budgetSet q v) :
    ¬ ∃ pref : Rubinstein.Lecture01.WeakPreference ↥(nonnegOrthant L),
      ∀ p : Fin L → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
        ∀ y : ↥(nonnegOrthant L), y ≠ d p w → y ∈ budgetSet p w → pref.Strict (d p w) y := by
  rintro ⟨pref, h⟩
  exact Rubinstein.Lecture01.WeakPreference.Strict.asymm pref (h p hp w hw _ hne hqp)
    (h q hq v hv _ (Ne.symm hne) hpq)

/-- (Internal helper, not a book item.) -/
theorem aux_demandA_val_of_le {p : Fin 2 → ℝ} {w : ℝ} (hp1 : 0 < p 1) (hw : 0 ≤ w)
    (h : w ≤ 6 * p 1) : (auxDemandA p w).val 0 = 0 ∧ (auxDemandA p w).val 1 = w / p 1 := by
  have hf : auxDemandFormulaA p w = ![0, w / p 1] := if_pos h
  refine ⟨?_, ?_⟩
  · change max (auxDemandFormulaA p w 0) 0 = 0
    rw [hf, Matrix.cons_val_zero, max_self]
  · change max (auxDemandFormulaA p w 1) 0 = w / p 1
    rw [hf, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact max_eq_left (div_nonneg hw hp1.le)

/-- (Internal helper, not a book item.) -/
theorem aux_demandA_val_of_lt {p : Fin 2 → ℝ} {w : ℝ} (hp : ∀ k, 0 < p k) (h : 6 * p 1 < w) :
    (auxDemandA p w).val 0 = 2 * ((w - 6 * p 1) / (2 * p 0 + p 1)) ∧
      (auxDemandA p w).val 1 = 6 + (w - 6 * p 1) / (2 * p 0 + p 1) := by
  have hf : auxDemandFormulaA p w =
      ![2 * ((w - 6 * p 1) / (2 * p 0 + p 1)), 6 + (w - 6 * p 1) / (2 * p 0 + p 1)] :=
    if_neg (not_le.2 h)
  have hs : 0 < (w - 6 * p 1) / (2 * p 0 + p 1) :=
    div_pos (by linarith) (by linarith [hp 0, hp 1])
  refine ⟨?_, ?_⟩
  · change max (auxDemandFormulaA p w 0) 0 = _
    rw [hf, Matrix.cons_val_zero]
    exact max_eq_left (by linarith)
  · change max (auxDemandFormulaA p w 1) 0 = _
    rw [hf, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact max_eq_left (by linarith)

/-- (Internal helper, not a book item.) -/
theorem aux_demandB_val_of_le {p : Fin 2 → ℝ} {w : ℝ} (hp0 : 0 < p 0) (hw : 0 ≤ w)
    (h : w ≤ 6 * p 0) : (auxDemandB p w).val 0 = w / p 0 ∧ (auxDemandB p w).val 1 = 0 := by
  have hf : auxDemandFormulaB p w = ![w / p 0, 0] := if_pos h
  refine ⟨?_, ?_⟩
  · change max (auxDemandFormulaB p w 0) 0 = w / p 0
    rw [hf, Matrix.cons_val_zero]
    exact max_eq_left (div_nonneg hw hp0.le)
  · change max (auxDemandFormulaB p w 1) 0 = 0
    rw [hf, Matrix.cons_val_one, Matrix.cons_val_zero, max_self]

/-- (Internal helper, not a book item.) -/
theorem aux_demandB_val_of_lt {p : Fin 2 → ℝ} {w : ℝ} (hp : ∀ k, 0 < p k) (h : 6 * p 0 < w) :
    (auxDemandB p w).val 0 = 6 + (w - 6 * p 0) / (p 0 + 2 * p 1) ∧
      (auxDemandB p w).val 1 = 2 * ((w - 6 * p 0) / (p 0 + 2 * p 1)) := by
  have hf : auxDemandFormulaB p w =
      ![6 + (w - 6 * p 0) / (p 0 + 2 * p 1), 2 * ((w - 6 * p 0) / (p 0 + 2 * p 1))] :=
    if_neg (not_le.2 h)
  have hs : 0 < (w - 6 * p 0) / (p 0 + 2 * p 1) :=
    div_pos (by linarith) (by linarith [hp 0, hp 1])
  refine ⟨?_, ?_⟩
  · change max (auxDemandFormulaB p w 0) 0 = _
    rw [hf, Matrix.cons_val_zero]
    exact max_eq_left (by linarith)
  · change max (auxDemandFormulaB p w 1) 0 = _
    rw [hf, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact max_eq_left (by linarith)

/-- (Internal helper, not a book item.) -/
theorem aux_demandA_argmax (p : Fin 2 → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 ≤ w) :
    {z | z ∈ budgetSet p w ∧ ∀ y ∈ budgetSet p w, auxUtilityA y ≤ auxUtilityA z} =
      {auxDemandA p w} := by
  have hp0 := hp 0
  have hp1 := hp 1
  by_cases hc : w ≤ 6 * p 1
  · obtain ⟨hx0, hx1⟩ := aux_demandA_val_of_le hp1 hw hc
    have hwp : w / p 1 ≤ 6 := by rw [div_le_iff₀ hp1]; linarith
    have hpw : p 1 * (w / p 1) = w := mul_div_cancel₀ w hp1.ne'
    have hval : auxUtilityA (auxDemandA p w) = w / p 1 - 6 := by
      unfold auxUtilityA
      rw [hx0, hx1, zero_div]
      exact min_eq_right (by linarith)
    apply aux_argmax_eq_singleton
    · rw [aux_mem_budgetSet_two_iff, hx0, hx1, mul_zero, zero_add, hpw]
    · intro y hy
      rw [aux_mem_budgetSet_two_iff] at hy
      have hy0 : 0 ≤ p 0 * y.val 0 := mul_nonneg hp0.le (y.property 0)
      have hy1 : y.val 1 ≤ w / p 1 := by rw [le_div_iff₀ hp1]; linarith
      rw [hval]
      unfold auxUtilityA
      exact le_trans (min_le_right _ _) (by linarith)
    · intro z hz hle
      rw [aux_mem_budgetSet_two_iff] at hz
      rw [hval] at hle
      unfold auxUtilityA at hle
      have hz1 : w / p 1 ≤ z.val 1 := by
        have := le_trans hle (min_le_right _ _); linarith
      have hz1' : w ≤ p 1 * z.val 1 := by
        have := mul_le_mul_of_nonneg_left hz1 hp1.le
        linarith
      have hz0 : z.val 0 = 0 := by
        apply le_antisymm _ (z.property 0)
        by_contra hneg
        push Not at hneg
        have := mul_pos hp0 hneg
        linarith
      have hz1'' : z.val 1 ≤ w / p 1 := by
        rw [le_div_iff₀ hp1]
        rw [hz0, mul_zero, zero_add] at hz
        linarith
      exact aux_bundle_eq_of_coords (by rw [hz0, hx0])
        (by rw [hx1]; exact le_antisymm hz1'' hz1)
  · have hc' : 6 * p 1 < w := not_le.1 hc
    obtain ⟨hx0, hx1⟩ := aux_demandA_val_of_lt hp hc'
    set s := (w - 6 * p 1) / (2 * p 0 + p 1)
    have hden : 0 < 2 * p 0 + p 1 := by linarith
    have hsden : (2 * p 0 + p 1) * s = w - 6 * p 1 := mul_div_cancel₀ _ hden.ne'
    have hval : auxUtilityA (auxDemandA p w) = s := by
      unfold auxUtilityA
      rw [hx0, hx1]
      have e1 : 2 * s / 2 = s := by ring
      have e2 : 6 + s - 6 = s := by ring
      rw [e1, e2, min_self]
    have hcost : p 0 * (2 * s) + p 1 * (6 + s) = w := by linear_combination hsden
    apply aux_argmax_eq_singleton
    · rw [aux_mem_budgetSet_two_iff, hx0, hx1, hcost]
    · intro y hy
      rw [aux_mem_budgetSet_two_iff] at hy
      rw [hval]
      unfold auxUtilityA
      by_contra hlt
      push Not at hlt
      have h0 : s < y.val 0 / 2 := lt_of_lt_of_le hlt (min_le_left _ _)
      have h1 : s < y.val 1 - 6 := lt_of_lt_of_le hlt (min_le_right _ _)
      have e0 : p 0 * (2 * s) < p 0 * y.val 0 := mul_lt_mul_of_pos_left (by linarith) hp0
      have e1 : p 1 * (6 + s) < p 1 * y.val 1 := mul_lt_mul_of_pos_left (by linarith) hp1
      linarith
    · intro z hz hle
      rw [aux_mem_budgetSet_two_iff] at hz
      rw [hval] at hle
      unfold auxUtilityA at hle
      have h0 : 2 * s ≤ z.val 0 := by have := le_trans hle (min_le_left _ _); linarith
      have h1 : 6 + s ≤ z.val 1 := by have := le_trans hle (min_le_right _ _); linarith
      have e0 : 0 ≤ p 0 * (z.val 0 - 2 * s) := mul_nonneg hp0.le (by linarith)
      have e1 : 0 ≤ p 1 * (z.val 1 - (6 + s)) := mul_nonneg hp1.le (by linarith)
      have hsum : p 0 * (z.val 0 - 2 * s) + p 1 * (z.val 1 - (6 + s)) =
          (p 0 * z.val 0 + p 1 * z.val 1) - (p 0 * (2 * s) + p 1 * (6 + s)) := by ring
      have s0 : p 0 * (z.val 0 - 2 * s) = 0 := by linarith
      have s1 : p 1 * (z.val 1 - (6 + s)) = 0 := by linarith
      rcases mul_eq_zero.1 s0 with h | h
      · exact absurd h hp0.ne'
      rcases mul_eq_zero.1 s1 with h' | h'
      · exact absurd h' hp1.ne'
      exact aux_bundle_eq_of_coords (by rw [hx0]; linarith) (by rw [hx1]; linarith)

/-- (Internal helper, not a book item.) -/
theorem aux_demandB_argmax (p : Fin 2 → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 ≤ w) :
    {z | z ∈ budgetSet p w ∧ ∀ y ∈ budgetSet p w, auxUtilityB y ≤ auxUtilityB z} =
      {auxDemandB p w} := by
  have hp0 := hp 0
  have hp1 := hp 1
  by_cases hc : w ≤ 6 * p 0
  · obtain ⟨hx0, hx1⟩ := aux_demandB_val_of_le hp0 hw hc
    have hwp : w / p 0 ≤ 6 := by rw [div_le_iff₀ hp0]; linarith
    have hpw : p 0 * (w / p 0) = w := mul_div_cancel₀ w hp0.ne'
    have hval : auxUtilityB (auxDemandB p w) = w / p 0 - 6 := by
      unfold auxUtilityB
      rw [hx0, hx1, zero_div]
      exact min_eq_left (by linarith)
    apply aux_argmax_eq_singleton
    · rw [aux_mem_budgetSet_two_iff, hx0, hx1, mul_zero, add_zero, hpw]
    · intro y hy
      rw [aux_mem_budgetSet_two_iff] at hy
      have hy1 : 0 ≤ p 1 * y.val 1 := mul_nonneg hp1.le (y.property 1)
      have hy0 : y.val 0 ≤ w / p 0 := by rw [le_div_iff₀ hp0]; linarith
      rw [hval]
      unfold auxUtilityB
      exact le_trans (min_le_left _ _) (by linarith)
    · intro z hz hle
      rw [aux_mem_budgetSet_two_iff] at hz
      rw [hval] at hle
      unfold auxUtilityB at hle
      have hz0 : w / p 0 ≤ z.val 0 := by
        have := le_trans hle (min_le_left _ _); linarith
      have hz0' : w ≤ p 0 * z.val 0 := by
        have := mul_le_mul_of_nonneg_left hz0 hp0.le
        linarith
      have hz1 : z.val 1 = 0 := by
        apply le_antisymm _ (z.property 1)
        by_contra hneg
        push Not at hneg
        have := mul_pos hp1 hneg
        linarith
      have hz0'' : z.val 0 ≤ w / p 0 := by
        rw [le_div_iff₀ hp0]
        rw [hz1, mul_zero, add_zero] at hz
        linarith
      exact aux_bundle_eq_of_coords (by rw [hx0]; exact le_antisymm hz0'' hz0)
        (by rw [hz1, hx1])
  · have hc' : 6 * p 0 < w := not_le.1 hc
    obtain ⟨hx0, hx1⟩ := aux_demandB_val_of_lt hp hc'
    set s := (w - 6 * p 0) / (p 0 + 2 * p 1)
    have hden : 0 < p 0 + 2 * p 1 := by linarith
    have hsden : (p 0 + 2 * p 1) * s = w - 6 * p 0 := mul_div_cancel₀ _ hden.ne'
    have hval : auxUtilityB (auxDemandB p w) = s := by
      unfold auxUtilityB
      rw [hx0, hx1]
      have e1 : 2 * s / 2 = s := by ring
      have e2 : 6 + s - 6 = s := by ring
      rw [e1, e2, min_self]
    have hcost : p 0 * (6 + s) + p 1 * (2 * s) = w := by linear_combination hsden
    apply aux_argmax_eq_singleton
    · rw [aux_mem_budgetSet_two_iff, hx0, hx1, hcost]
    · intro y hy
      rw [aux_mem_budgetSet_two_iff] at hy
      rw [hval]
      unfold auxUtilityB
      by_contra hlt
      push Not at hlt
      have h0 : s < y.val 0 - 6 := lt_of_lt_of_le hlt (min_le_left _ _)
      have h1 : s < y.val 1 / 2 := lt_of_lt_of_le hlt (min_le_right _ _)
      have e0 : p 0 * (6 + s) < p 0 * y.val 0 := mul_lt_mul_of_pos_left (by linarith) hp0
      have e1 : p 1 * (2 * s) < p 1 * y.val 1 := mul_lt_mul_of_pos_left (by linarith) hp1
      linarith
    · intro z hz hle
      rw [aux_mem_budgetSet_two_iff] at hz
      rw [hval] at hle
      unfold auxUtilityB at hle
      have h0 : 6 + s ≤ z.val 0 := by have := le_trans hle (min_le_left _ _); linarith
      have h1 : 2 * s ≤ z.val 1 := by have := le_trans hle (min_le_right _ _); linarith
      have e0 : 0 ≤ p 0 * (z.val 0 - (6 + s)) := mul_nonneg hp0.le (by linarith)
      have e1 : 0 ≤ p 1 * (z.val 1 - 2 * s) := mul_nonneg hp1.le (by linarith)
      have hsum : p 0 * (z.val 0 - (6 + s)) + p 1 * (z.val 1 - 2 * s) =
          (p 0 * z.val 0 + p 1 * z.val 1) - (p 0 * (6 + s) + p 1 * (2 * s)) := by ring
      have s0 : p 0 * (z.val 0 - (6 + s)) = 0 := by linarith
      have s1 : p 1 * (z.val 1 - 2 * s) = 0 := by linarith
      rcases mul_eq_zero.1 s0 with h | h
      · exact absurd h hp0.ne'
      rcases mul_eq_zero.1 s1 with h' | h'
      · exact absurd h' hp1.ne'
      exact aux_bundle_eq_of_coords (by rw [hx0]; linarith) (by rw [hx1]; linarith)

/-- (Internal helper, not a book item.) -/
theorem aux_demand_argmax (i : Fin 2) (p : Fin 2 → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ)
    (hw : 0 ≤ w) :
    {z | z ∈ budgetSet p w ∧ ∀ y ∈ budgetSet p w, auxUtility i y ≤ auxUtility i z} =
      {auxDemand i p w} := by
  fin_cases i
  · exact aux_demandA_argmax p hp w hw
  · exact aux_demandB_argmax p hp w hw

/-- (Internal helper, not a book item.) -/
theorem aux_shares_nonneg (i : Fin 2) : 0 ≤ auxShares i := by
  fin_cases i <;> norm_num [auxShares]

/-- (Internal helper, not a book item.) -/
theorem aux_shares_sum : ∑ i, auxShares i = 1 := by
  rw [Fin.sum_univ_two]
  norm_num [auxShares]

/-- (Internal helper, not a book item.) -/
theorem aux_priceP_pos (k : Fin 2) : 0 < auxPriceP k := by
  fin_cases k <;> norm_num [auxPriceP]

/-- (Internal helper, not a book item.) -/
theorem aux_priceQ_pos (k : Fin 2) : 0 < auxPriceQ k := by
  fin_cases k <;> norm_num [auxPriceQ]

/-- (Internal helper, not a book item.) -/
theorem aux_aggregateDemand_val (p : Fin 2 → ℝ) (w : ℝ) (k : Fin 2) :
    (aggregateDemand auxShares auxDemand p w).val k =
      (auxDemandA p (1 / 2 * w)).val k + (auxDemandB p (1 / 2 * w)).val k := by
  change ∑ i, (auxDemand i p (auxShares i * w)).val k = _
  rw [Fin.sum_univ_two]
  rfl

/-- (Internal helper, not a book item.) -/
theorem aux_aggregateDemand_P :
    (aggregateDemand auxShares auxDemand auxPriceP 32).val 0 = 10 ∧
      (aggregateDemand auxShares auxDemand auxPriceP 32).val 1 = 11 := by
  have hA := aux_demandA_val_of_lt (w := 1 / 2 * 32) aux_priceP_pos (by norm_num [auxPriceP])
  have hB := aux_demandB_val_of_lt (w := 1 / 2 * 32) aux_priceP_pos (by norm_num [auxPriceP])
  rw [aux_aggregateDemand_val, aux_aggregateDemand_val, hA.1, hA.2, hB.1, hB.2]
  norm_num [auxPriceP]

/-- (Internal helper, not a book item.) -/
theorem aux_aggregateDemand_Q :
    (aggregateDemand auxShares auxDemand auxPriceQ 32).val 0 = 11 ∧
      (aggregateDemand auxShares auxDemand auxPriceQ 32).val 1 = 10 := by
  have hA := aux_demandA_val_of_lt (w := 1 / 2 * 32) aux_priceQ_pos (by norm_num [auxPriceQ])
  have hB := aux_demandB_val_of_lt (w := 1 / 2 * 32) aux_priceQ_pos (by norm_num [auxPriceQ])
  rw [aux_aggregateDemand_val, aux_aggregateDemand_val, hA.1, hA.2, hB.1, hB.2]
  norm_num [auxPriceQ]

/-- (Internal helper, not a book item.) -/
theorem aux_not_exists_pref :
    ¬ ∃ pref : Rubinstein.Lecture01.WeakPreference ↥(nonnegOrthant 2),
      ∀ p : Fin 2 → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
        ∀ y : ↥(nonnegOrthant 2), y ≠ aggregateDemand auxShares auxDemand p w →
          y ∈ budgetSet p w → pref.Strict (aggregateDemand auxShares auxDemand p w) y := by
  obtain ⟨hP0, hP1⟩ := aux_aggregateDemand_P
  obtain ⟨hQ0, hQ1⟩ := aux_aggregateDemand_Q
  refine aux_not_exists_pref_of_twoCycle (aggregateDemand auxShares auxDemand) (w := 32)
    (v := 32) aux_priceP_pos aux_priceQ_pos (by norm_num) (by norm_num) ?_ ?_ ?_
  · intro h
    have h0 := congrArg (fun z : ↥(nonnegOrthant 2) => z.val 0) h
    simp only [hP0, hQ0] at h0
    norm_num at h0
  · rw [aux_mem_budgetSet_two_iff, hQ0, hQ1]
    norm_num [auxPriceP]
  · rw [aux_mem_budgetSet_two_iff, hP0, hP1]
    norm_num [auxPriceQ]

end Witness

/-- **`exams/pdf/mit-14121/MIT14121-PS4.pdf` — MIT 14.121 Problem Set 4, Question 2.** There are
a number of goods `L`, a number of consumers `I`, utility functions `u i` on `ℝ^L₊`, functions
`x i` such that at all strictly positive prices `p` and every wealth `w ≥ 0` the set of
maximizers of `u i` on `Rubinstein.Lecture05.budgetSet p w` is `{x i p w}`, and wealth shares
`α` with `0 ≤ α i` for every `i` and `∑ i, α i = 1`, such that no
`Rubinstein.Lecture01.WeakPreference` on `ℝ^L₊` makes, at all strictly positive prices `p` and
every aggregate wealth `w > 0`, the bundle `aggregateDemand α x p w` strictly preferred to every
other bundle of `Rubinstein.Lecture05.budgetSet p w`.

Printed text, hypothesis correspondence, and the elections disclosed at the rows for `L`, `I`,
`u`, `x` and `α` and at the `— (conclusion) —` row: `ledger/exam-reference/MIT14121-PS4.md`,
entry `MIT4-P2-T1`. -/
theorem exists_utilities_fixedShares_not_exists_positiveRepresentativeConsumer :
    ∃ (L I : ℕ) (u : Fin I → ↥(Rubinstein.Lecture04.nonnegOrthant L) → ℝ)
      (x : Fin I → (Fin L → ℝ) → ℝ → ↥(Rubinstein.Lecture04.nonnegOrthant L))
      (α : Fin I → ℝ),
      (∀ i, ∀ p : Fin L → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 ≤ w →
        {z | z ∈ Rubinstein.Lecture05.budgetSet p w ∧
          ∀ y ∈ Rubinstein.Lecture05.budgetSet p w, u i y ≤ u i z} = {x i p w}) ∧
      (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 ∧
      ¬ ∃ pref : Rubinstein.Lecture01.WeakPreference ↥(Rubinstein.Lecture04.nonnegOrthant L),
        ∀ p : Fin L → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
          ∀ y : ↥(Rubinstein.Lecture04.nonnegOrthant L), y ≠ aggregateDemand α x p w →
            y ∈ Rubinstein.Lecture05.budgetSet p w →
              pref.Strict (aggregateDemand α x p w) y := by
  exact ⟨2, 2, auxUtility, auxDemand, auxShares, aux_demand_argmax, aux_shares_nonneg,
    aux_shares_sum, aux_not_exists_pref⟩

end Exams.MIT14121.PS4
