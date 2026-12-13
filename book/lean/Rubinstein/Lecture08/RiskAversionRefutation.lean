/-
Lecture 8 — Risk Aversion: the refutation of the section's Claim.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 8, section *Risk Aversion*, the Claim of printed
p. 116 (PDF p. 126).

The two theorems of this file are ledger entry `L08-C2-refute`
(`ledger/book-reference/Lecture08.md`). They state the refutation that the book-literal
record `L08-C2-book` — `Rubinstein.Lecture01.WeakPreference.riskAverse_iff_concaveOn_book`,
in `book/lean/Rubinstein/Lecture08/RiskAversion.lean` — claims.
-/

import Rubinstein.Lecture08.RiskAversion

namespace Rubinstein.Lecture08

open Rubinstein.Lecture01 Rubinstein.Lecture02

/-- (Internal helper, not a book item.) -/
def auxIntPrizeGrid : Set ℝ := Set.range ((↑) : ℤ → ℝ)

/-- (Internal helper, not a book item.) -/
lemma aux_intPrizeGrid_infinite : auxIntPrizeGrid.Infinite :=
  Set.infinite_range_of_injective Int.cast_injective

/-- (Internal helper, not a book item.) -/
lemma aux_zero_mem_intPrizeGrid : (0 : ℝ) ∈ auxIntPrizeGrid := ⟨0, Int.cast_zero⟩

/-- (Internal helper, not a book item.) -/
lemma aux_one_mem_intPrizeGrid : (1 : ℝ) ∈ auxIntPrizeGrid := ⟨1, Int.cast_one⟩

/-- (Internal helper, not a book item.) -/
lemma aux_half_not_mem_intPrizeGrid : (1 / 2 : ℝ) ∉ auxIntPrizeGrid := by
  rintro ⟨n, hn⟩
  have h : ((2 * n : ℤ) : ℝ) = 1 := by push_cast; rw [hn]; norm_num
  have h' : 2 * n = 1 := by exact_mod_cast h
  omega

/-- (Internal helper, not a book item.) -/
lemma aux_not_concaveOn_intPrizeGrid (u : ℝ → ℝ) : ¬ ConcaveOn ℝ auxIntPrizeGrid u := by
  intro h
  apply aux_half_not_mem_intPrizeGrid
  have hmem := h.1 aux_zero_mem_intPrizeGrid aux_one_mem_intPrizeGrid
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simpa using hmem

/-- (Internal helper, not a book item.) -/
lemma aux_expectedUtility_eq_expectation_of_eqOn {Z : Set ℝ} {u : ℝ → ℝ}
    (hu : ∀ z ∈ Z, u z = z) (p : Lottery Z) : p.expectedUtility u = p.expectation := by
  unfold Lottery.expectedUtility Lottery.expectation
  refine finsum_congr fun z => ?_
  by_cases hz : p.prob z = 0
  · simp [hz]
  · rw [hu z (p.support_subset hz)]

/-- (Internal helper, not a book item.) -/
lemma aux_euPreference_riskAverse_of_eqOn {Z : Set ℝ} {u : ℝ → ℝ}
    (hu : ∀ z ∈ Z, u z = z) : (euPreference Z u).RiskAverse := by
  intro p hE
  change (Lottery.degenerate p.expectation hE).expectedUtility u ≥ p.expectedUtility u
  rw [Lottery.expectedUtility_degenerate, hu _ hE, aux_expectedUtility_eq_expectation_of_eqOn hu]

/-- **Ledger `L08-C2-refute`, principal declaration.** Not every infinite prize space `Z`
satisfies the statement registered as `WeakPreference.riskAverse_iff_concaveOn_book`
(ledger `L08-C2-book`). -/
theorem riskAverse_iff_concaveOn_book_is_false :
    ∃ Z : Set ℝ, Z.Infinite ∧ ¬ ∀ (w : WeakPreference (Lottery Z)) (u : ℝ → ℝ),
        Represents w (Lottery.expectedUtility u) → (w.RiskAverse ↔ ConcaveOn ℝ Z u) := by
  refine ⟨auxIntPrizeGrid, aux_intPrizeGrid_infinite, fun H => ?_⟩
  exact aux_not_concaveOn_intPrizeGrid id
    ((H (euPreference auxIntPrizeGrid id) id (euPreference_represents _)).mp
      (aux_euPreference_riskAverse_of_eqOn fun _ _ => rfl))

open Classical in
/-- (Internal helper, not a book item.) -/
noncomputable def auxGridDropUtility (x : ℝ) : ℝ :=
  if x ∈ auxIntPrizeGrid then x else x - 1

/-- (Internal helper, not a book item.) -/
lemma aux_gridDropUtility_of_mem {x : ℝ} (hx : x ∈ auxIntPrizeGrid) :
    auxGridDropUtility x = x := if_pos hx

/-- (Internal helper, not a book item.) -/
lemma aux_gridDropUtility_of_not_mem {x : ℝ} (hx : x ∉ auxIntPrizeGrid) :
    auxGridDropUtility x = x - 1 := if_neg hx

/-- (Internal helper, not a book item.) -/
lemma aux_gridDropUtility_not_unguarded_concave :
    ¬ ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ auxIntPrizeGrid, ∀ y ∈ auxIntPrizeGrid,
        auxGridDropUtility (α * x + (1 - α) * y) ≥
          α * auxGridDropUtility x + (1 - α) * auxGridDropUtility y := by
  intro h
  have h' := h (1 / 2) ⟨by norm_num, by norm_num⟩ 0 aux_zero_mem_intPrizeGrid 1
    aux_one_mem_intPrizeGrid
  have e : (1 / 2 : ℝ) * 0 + (1 - 1 / 2) * 1 = 1 / 2 := by norm_num
  rw [e, aux_gridDropUtility_of_not_mem aux_half_not_mem_intPrizeGrid,
    aux_gridDropUtility_of_mem aux_zero_mem_intPrizeGrid,
    aux_gridDropUtility_of_mem aux_one_mem_intPrizeGrid] at h'
  norm_num at h'

/-- **Ledger `L08-C2-refute`, second declaration.** Not every prize space `Z` satisfies the
statement registered as `WeakPreference.riskAverse_iff_concaveOn_book` (ledger
`L08-C2-book`) with `ConcaveOn ℝ Z u` replaced by the inequality written in this
signature; its printed source is transcribed in ledger entry `L08-C2-refute`, at the
`— (conclusion, second) —` row. -/
theorem riskAverse_iff_unguarded_concave_ineq_is_false :
    ¬ ∀ (Z : Set ℝ) (w : WeakPreference (Lottery Z)) (u : ℝ → ℝ),
        Represents w (Lottery.expectedUtility u) →
          (w.RiskAverse ↔
            ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Z, ∀ y ∈ Z,
              u (α * x + (1 - α) * y) ≥ α * u x + (1 - α) * u y) := by
  intro H
  exact aux_gridDropUtility_not_unguarded_concave
    ((H auxIntPrizeGrid (euPreference auxIntPrizeGrid auxGridDropUtility) auxGridDropUtility
      (euPreference_represents _)).mp
      (aux_euPreference_riskAverse_of_eqOn fun _ hz => aux_gridDropUtility_of_mem hz))

end Rubinstein.Lecture08
