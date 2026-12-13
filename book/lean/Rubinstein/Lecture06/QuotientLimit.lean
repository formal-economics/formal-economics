/-
Lecture 6 — `aux_quotient_limit_zero_of_nonneg`, an internal helper lemma (not a book
item, CLAUDE.md §2.8).

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition).
-/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Rubinstein.Lecture06

/-- (Internal helper, not a book item — CLAUDE.md §2.8.) -/
lemma aux_quotient_limit_zero_of_nonneg (φ : ℝ → ℝ) (c₀ δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hmin : ∀ ε : ℝ, |ε| < δ₀ → 0 ≤ φ ε)
    (hlim : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ ε : ℝ, ε ≠ 0 → |ε| < δ → |φ ε / ε - c₀| < η) :
    c₀ = 0 := by
  refine le_antisymm ?_ ?_
  · -- `c₀ ≤ 0`, tested with a negative `ε`: there the quotient is `≤ 0`.
    by_contra hcon
    have hpos : 0 < c₀ := not_le.mp hcon
    obtain ⟨δ, hδpos, hδspec⟩ := hlim (c₀ / 2) (by linarith)
    have hrpos : 0 < min δ δ₀ := lt_min hδpos hδ₀
    have hεneg : -(min δ δ₀ / 2) < 0 := by linarith
    have hltδ : |-(min δ δ₀ / 2)| < δ := by
      rw [abs_of_neg hεneg]; linarith [min_le_left δ δ₀]
    have hltδ₀ : |-(min δ δ₀ / 2)| < δ₀ := by
      rw [abs_of_neg hεneg]; linarith [min_le_right δ δ₀]
    have hnum : 0 ≤ φ (-(min δ δ₀ / 2)) := hmin _ hltδ₀
    have hq : φ (-(min δ δ₀ / 2)) / (-(min δ δ₀ / 2)) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos hnum (by linarith)
    have hb := hδspec (-(min δ δ₀ / 2)) (ne_of_lt hεneg) hltδ
    rw [abs_lt] at hb
    linarith [hb.1, hq]
  · -- `0 ≤ c₀`, tested with a positive `ε`: there the quotient is `≥ 0`.
    by_contra hcon
    have hneg : c₀ < 0 := not_le.mp hcon
    obtain ⟨δ, hδpos, hδspec⟩ := hlim (-c₀ / 2) (by linarith)
    have hrpos : 0 < min δ δ₀ := lt_min hδpos hδ₀
    have hεpos : 0 < min δ δ₀ / 2 := by linarith
    have hltδ : |min δ δ₀ / 2| < δ := by
      rw [abs_of_pos hεpos]; linarith [min_le_left δ δ₀]
    have hltδ₀ : |min δ δ₀ / 2| < δ₀ := by
      rw [abs_of_pos hεpos]; linarith [min_le_right δ δ₀]
    have hnum : 0 ≤ φ (min δ δ₀ / 2) := hmin _ hltδ₀
    have hq : 0 ≤ φ (min δ δ₀ / 2) / (min δ δ₀ / 2) := div_nonneg hnum (by linarith)
    have hb := hδspec (min δ δ₀ / 2) (ne_of_gt hεpos) hltδ
    rw [abs_lt] at hb
    linarith [hb.2, hq]

end Rubinstein.Lecture06
