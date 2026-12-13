/-
`exams/pdf/mit-14121/MIT14121-PS6.pdf` — MIT 14.121 Problem Set 6, Question 1: increasing
differences. Externally authored problem set; not a Rubinstein book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS6.md`, entries
`MIT6-P1-T1` and `MIT6-P1-T4`.
-/

import Mathlib.Data.Real.Basic
import Mathlib.Order.Monotone.Defs
import Mathlib.Analysis.Convex.Deriv

namespace Exams.MIT14121.PS6

/-- **`exams/pdf/mit-14121/MIT14121-PS6.pdf` — MIT 14.121 Problem Set 6, Question 1(a).** If
`g : ℝ → ℝ` is monotone and, for all `x ≤ x'`, `y ↦ f (x', y) - f (x, y)` is monotone, then for
all `x ≤ x'`, `y ↦ f (g x', y) - f (g x, y)` is monotone.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS6.md`, entry
`MIT6-P1-T1`; the reading of increasing differences is the election disclosed at that entry's
`(hf : …)` row. -/
theorem increasingDifferences_comp_fst (g : ℝ → ℝ) (hg : Monotone g) (f : ℝ × ℝ → ℝ)
    (hf : ∀ x x' : ℝ, x ≤ x' → Monotone (fun y : ℝ => f (x', y) - f (x, y))) :
    ∀ x x' : ℝ, x ≤ x' → Monotone (fun y : ℝ => f (g x', y) - f (g x, y)) := by
  intro x x' hxx'
  exact hf (g x) (g x') (hg hxx')

-- (Internal helper, not a book item.)
theorem aux_incDiff_comp_sub_iff_increments (h : ℝ → ℝ) :
    (∀ x x' : ℝ, x ≤ x' → Monotone (fun θ : ℝ => h (x' - θ) - h (x - θ))) ↔
      ∀ a d e : ℝ, 0 ≤ d → 0 ≤ e → h (a + d + e) + h a ≤ h (a + d) + h (a + e) := by
  constructor
  · intro hID a d e hd he
    have hmono := hID (a + e) (a + d + e) (by linarith) he
    dsimp only at hmono
    have e1 : h (a + d + e - 0) = h (a + d + e) := congrArg h (by ring)
    have e2 : h (a + e - 0) = h (a + e) := congrArg h (by ring)
    have e3 : h (a + d + e - e) = h (a + d) := congrArg h (by ring)
    have e4 : h (a + e - e) = h a := congrArg h (by ring)
    linarith
  · intro hinc x x' hxx' θ θ' hθ
    dsimp only
    have key := hinc (x - θ') (x' - x) (θ' - θ) (by linarith) (by linarith)
    have e1 : h (x - θ' + (x' - x) + (θ' - θ)) = h (x' - θ) := congrArg h (by ring)
    have e2 : h (x - θ' + (x' - x)) = h (x' - θ') := congrArg h (by ring)
    have e3 : h (x - θ' + (θ' - θ)) = h (x - θ) := congrArg h (by ring)
    linarith

-- (Internal helper, not a book item.)
theorem aux_increments_of_concaveOn {h : ℝ → ℝ} (hc : ConcaveOn ℝ Set.univ h)
    (a d e : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e) :
    h (a + d + e) + h a ≤ h (a + d) + h (a + e) := by
  rcases (add_nonneg hd he).eq_or_lt with hde | hde
  · have hd0 : d = 0 := by linarith
    have he0 : e = 0 := by linarith
    subst hd0 he0
    simp
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = d / (d + e) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg hd hde.le
  have htd : t * (d + e) = d := by rw [ht]; exact div_mul_cancel₀ d hde.ne'
  have ht1 : 0 ≤ 1 - t := by nlinarith
  have h1 := hc.2 (Set.mem_univ a) (Set.mem_univ (a + d + e)) ht1 ht0 (by ring)
  have h2 := hc.2 (Set.mem_univ a) (Set.mem_univ (a + d + e)) ht0 ht1 (by ring)
  simp only [smul_eq_mul] at h1 h2
  have e1 : (1 - t) * a + t * (a + d + e) = a + d := by linear_combination htd
  have e2 : t * a + (1 - t) * (a + d + e) = a + e := by linear_combination -htd
  rw [e1] at h1
  rw [e2] at h2
  linarith

-- (Internal helper, not a book item.)
theorem aux_antitone_shiftIncrement {h : ℝ → ℝ}
    (hinc : ∀ a d e : ℝ, 0 ≤ d → 0 ≤ e → h (a + d + e) + h a ≤ h (a + d) + h (a + e))
    (e : ℝ) (he : 0 ≤ e) : Antitone (fun u : ℝ => h (u + e) - h u) := by
  intro t s hts
  dsimp only
  have key := hinc t (s - t) e (by linarith) he
  have e1 : h (t + (s - t) + e) = h (s + e) := congrArg h (by ring)
  have e2 : h (t + (s - t)) = h s := congrArg h (by ring)
  linarith

-- (Internal helper, not a book item.)
theorem aux_antitone_deriv_of_increments {h : ℝ → ℝ} (hd : Differentiable ℝ h)
    (hinc : ∀ a d e : ℝ, 0 ≤ d → 0 ≤ e → h (a + d + e) + h a ≤ h (a + d) + h (a + e)) :
    Antitone (deriv h) := by
  intro t s hts
  obtain ⟨e, rfl⟩ : ∃ e : ℝ, s = t + e := ⟨s - t, by ring⟩
  have hg := aux_antitone_shiftIncrement hinc e (by linarith)
  have hderiv : deriv (fun u => h (u + e) - h u) t = deriv h (t + e) - deriv h t := by
    rw [deriv_fun_sub ((differentiableAt_comp_add_right e).mpr (hd (t + e))) (hd t)]
    simp only [deriv, fderiv_comp_add_right]
  have hneg : deriv (fun u => h (u + e) - h u) t ≤ 0 := hg.deriv_nonpos
  rw [hderiv] at hneg
  linarith

/-- **`exams/pdf/mit-14121/MIT14121-PS6.pdf` — MIT 14.121 Problem Set 6, Question 1(b).** If
`h : ℝ → ℝ` is differentiable and `deriv h` is differentiable, then: for all `x ≤ x'`,
`θ ↦ h (x' - θ) - h (x - θ)` is monotone, if and only if `ConcaveOn ℝ Set.univ h`.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS6.md`, entry
`MIT6-P1-T4`; the reading of increasing differences is the election disclosed at that entry's
`— (conclusion) —` row. -/
theorem increasingDifferences_comp_sub_iff_concaveOn (h : ℝ → ℝ)
    (hh : Differentiable ℝ h ∧ Differentiable ℝ (deriv h)) :
    (∀ x x' : ℝ, x ≤ x' → Monotone (fun θ : ℝ => h (x' - θ) - h (x - θ))) ↔
      ConcaveOn ℝ Set.univ h := by
  rw [aux_incDiff_comp_sub_iff_increments]
  constructor
  · intro hinc
    exact Antitone.concaveOn_univ_of_deriv hh.1 (aux_antitone_deriv_of_increments hh.1 hinc)
  · intro hc
    exact aux_increments_of_concaveOn hc

end Exams.MIT14121.PS6
