/-
Lecture 8 — Risk Aversion: the refutation of the "more risk averse" Claim.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 8, section *The "More Risk Averse" Relation*, the Claim
of printed p. 118 (PDF p. 128).

The three theorems of this file are ledger entry `L08-C3-refute`
(`ledger/book-reference/Lecture08.md`). They state that the Claim as ledger `L08-C3`
registers it — `Rubinstein.Lecture01.WeakPreference.moreRiskAverse_tfae`, in
`book/lean/Rubinstein/Lecture08/MoreRiskAverse.lean` — fails without its hypothesis
`hCE`.
-/

import Rubinstein.Lecture08.MoreRiskAverse
import Rubinstein.Lecture08.RiskAversion
import Mathlib.Topology.Algebra.Ring.Real

namespace Rubinstein.Lecture08

open Rubinstein.Lecture01 Rubinstein.Lecture02

/-- (Internal helper, not a book item.) -/
def auxNatPrizeGrid : Set ℝ := Set.range ((↑) : ℕ → ℝ)

/-- (Internal helper, not a book item.) -/
lemma aux_natPrizeGrid_infinite : auxNatPrizeGrid.Infinite :=
  Set.infinite_range_of_injective Nat.cast_injective

/-- (Internal helper, not a book item.) -/
lemma aux_natPrizeGrid_nonneg {z : ℝ} (hz : z ∈ auxNatPrizeGrid) : 0 ≤ z := by
  obtain ⟨n, rfl⟩ := hz
  exact Nat.cast_nonneg n

/-- (Internal helper, not a book item.) -/
noncomputable def auxSteepUtility (x : ℝ) : ℝ := max x (2 * x - 1)

/-- (Internal helper, not a book item.) -/
lemma aux_steepUtility_strictMono : StrictMono auxSteepUtility :=
  fun _ _ hab => max_lt_max hab (by linarith)

/-- (Internal helper, not a book item.) -/
lemma aux_steepUtility_continuous : Continuous auxSteepUtility :=
  continuous_id.max ((continuous_const.mul continuous_id).sub continuous_const)

/-- (Internal helper, not a book item.) -/
lemma aux_steep_not_moreRiskAverse :
    ¬ (euPreference auxNatPrizeGrid auxSteepUtility).MoreRiskAverse
      (euPreference auxNatPrizeGrid id) := by
  intro h
  have h0 : (0 : ℝ) ∈ auxNatPrizeGrid := ⟨0, Nat.cast_zero⟩
  have h2 : (2 : ℝ) ∈ auxNatPrizeGrid := ⟨2, Nat.cast_ofNat⟩
  have h3 : (3 : ℝ) ∈ auxNatPrizeGrid := ⟨3, Nat.cast_ofNat⟩
  have key := h (twoPointLottery 0 3 (2 / 5) (3 / 5) h0 h3 (by norm_num) (by norm_num)
    (by norm_num)) 2 h2
  rw [euPreference_represents, euPreference_represents,
    twoPointLottery_expectedUtility, twoPointLottery_expectedUtility,
    Lottery.expectedUtility_degenerate, Lottery.expectedUtility_degenerate] at key
  have e0 : auxSteepUtility 0 = 0 := by norm_num [auxSteepUtility]
  have e2 : auxSteepUtility 2 = 3 := by norm_num [auxSteepUtility]
  have e3 : auxSteepUtility 3 = 5 := by norm_num [auxSteepUtility]
  rw [e0, e2, e3] at key
  have h' := key (by norm_num)
  norm_num at h'

/-- (Internal helper, not a book item.) -/
lemma aux_expectedUtility_steepUtility_le (p : Lottery auxNatPrizeGrid) :
    p.expectedUtility auxSteepUtility ≤ 2 * p.expectedUtility id := by
  set T := p.finite_support.toFinset
  have hT : Function.support p.prob ⊆ ↑T := by simp [T]
  rw [Lottery.expectedUtility_eq_finsetSum p auxSteepUtility T hT,
    Lottery.expectedUtility_eq_finsetSum p id T hT, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hzT => ?_
  have hz0 : 0 ≤ z := aux_natPrizeGrid_nonneg (p.support_subset (by simpa [T] using hzT))
  have hle : auxSteepUtility z ≤ 2 * id z :=
    max_le (by rw [id]; linarith) (by rw [id]; linarith)
  nlinarith [mul_le_mul_of_nonneg_left hle (p.nonneg z)]

/-- (Internal helper, not a book item.) -/
lemma aux_steep_moreRiskAverseCE :
    (euPreference auxNatPrizeGrid auxSteepUtility).MoreRiskAverseCE
      (euPreference auxNatPrizeGrid id) := by
  intro p c₁ c₂ h₁ h₂
  obtain ⟨⟨n₁, rfl⟩, e₁⟩ :=
    (aux_isCE_iff _ _ (euPreference_represents _) p c₁).mp h₁
  obtain ⟨⟨n₂, rfl⟩, e₂⟩ :=
    (aux_isCE_iff _ _ (euPreference_represents _) p c₂).mp h₂
  have hle := aux_expectedUtility_steepUtility_le p
  have hu : 2 * (n₁ : ℝ) - 1 ≤ auxSteepUtility n₁ := le_max_right _ _
  rw [id] at e₂
  by_contra hlt
  have hn : n₂ < n₁ := by exact_mod_cast not_le.mp hlt
  have hn' : (n₂ : ℝ) + 1 ≤ n₁ := by exact_mod_cast hn
  linarith

/-- **Ledger `L08-C3-refute`, principal declaration.** Not every infinite prize space `Z`
satisfies the statement `WeakPreference.moreRiskAverse_tfae` (ledger `L08-C3`) with its
hypothesis `hCE` deleted. -/
theorem moreRiskAverse_tfae_without_ce_existence_is_false :
    ∃ Z : Set ℝ, Z.Infinite ∧
      ¬ ∀ (w₁ w₂ : WeakPreference (Lottery Z)) (u₁ u₂ : ℝ → ℝ),
        StrictMonoOn u₁ Z → StrictMonoOn u₂ Z →
        ContinuousOn u₁ Z → ContinuousOn u₂ Z →
        Represents w₁ (Lottery.expectedUtility u₁) →
        Represents w₂ (Lottery.expectedUtility u₂) →
          [w₁.MoreRiskAverse w₂, w₁.MoreRiskAverseCE w₂,
           IsConcaveTransformOn u₁ u₂ Z].TFAE := by
  refine ⟨auxNatPrizeGrid, aux_natPrizeGrid_infinite, fun H => ?_⟩
  have hH := H (euPreference auxNatPrizeGrid auxSteepUtility)
    (euPreference auxNatPrizeGrid id) auxSteepUtility id
    (aux_steepUtility_strictMono.strictMonoOn _) strictMonoOn_id
    aux_steepUtility_continuous.continuousOn continuousOn_id
    (euPreference_represents _) (euPreference_represents _)
  exact aux_steep_not_moreRiskAverse ((hH.out 0 1).mpr aux_steep_moreRiskAverseCE)

/-- **Ledger `L08-C3-refute`, second declaration.** Not every infinite prize space `Z`
satisfies the equivalence of list entries (1) and (2) of the statement
`WeakPreference.moreRiskAverse_tfae` (ledger `L08-C3`) with its hypothesis `hCE`
deleted. -/
theorem moreRiskAverse_iff_moreRiskAverseCE_is_false :
    ∃ Z : Set ℝ, Z.Infinite ∧
      ¬ ∀ (w₁ w₂ : WeakPreference (Lottery Z)) (u₁ u₂ : ℝ → ℝ),
        StrictMonoOn u₁ Z → StrictMonoOn u₂ Z →
        ContinuousOn u₁ Z → ContinuousOn u₂ Z →
        Represents w₁ (Lottery.expectedUtility u₁) →
        Represents w₂ (Lottery.expectedUtility u₂) →
          (w₁.MoreRiskAverse w₂ ↔ w₁.MoreRiskAverseCE w₂) := by
  refine ⟨auxNatPrizeGrid, aux_natPrizeGrid_infinite, fun H => ?_⟩
  have hH := H (euPreference auxNatPrizeGrid auxSteepUtility)
    (euPreference auxNatPrizeGrid id) auxSteepUtility id
    (aux_steepUtility_strictMono.strictMonoOn _) strictMonoOn_id
    aux_steepUtility_continuous.continuousOn continuousOn_id
    (euPreference_represents _) (euPreference_represents _)
  exact aux_steep_not_moreRiskAverse (hH.mpr aux_steep_moreRiskAverseCE)

/-- **Ledger `L08-C3-refute`, third declaration.** For every `C`, not every infinite prize
space `Z` satisfies the statement `WeakPreference.moreRiskAverse_tfae` (ledger `L08-C3`)
with its hypothesis `hCE` deleted and its list entry (3) replaced by `C u₁ u₂ Z`. -/
theorem moreRiskAverse_tfae_without_ce_existence_is_false_for_any_third_entry
    (C : (ℝ → ℝ) → (ℝ → ℝ) → Set ℝ → Prop) :
    ∃ Z : Set ℝ, Z.Infinite ∧
      ¬ ∀ (w₁ w₂ : WeakPreference (Lottery Z)) (u₁ u₂ : ℝ → ℝ),
        StrictMonoOn u₁ Z → StrictMonoOn u₂ Z →
        ContinuousOn u₁ Z → ContinuousOn u₂ Z →
        Represents w₁ (Lottery.expectedUtility u₁) →
        Represents w₂ (Lottery.expectedUtility u₂) →
          [w₁.MoreRiskAverse w₂, w₁.MoreRiskAverseCE w₂, C u₁ u₂ Z].TFAE := by
  refine ⟨auxNatPrizeGrid, aux_natPrizeGrid_infinite, fun H => ?_⟩
  have hH := H (euPreference auxNatPrizeGrid auxSteepUtility)
    (euPreference auxNatPrizeGrid id) auxSteepUtility id
    (aux_steepUtility_strictMono.strictMonoOn _) strictMonoOn_id
    aux_steepUtility_continuous.continuousOn continuousOn_id
    (euPreference_represents _) (euPreference_represents _)
  exact aux_steep_not_moreRiskAverse ((hH.out 0 1).mpr aux_steep_moreRiskAverseCE)

end Rubinstein.Lecture08
