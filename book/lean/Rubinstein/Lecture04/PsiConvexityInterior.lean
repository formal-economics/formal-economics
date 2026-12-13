/-
Lecture 4 — Consumer Preferences: a critical ordering in `Ψ` at an interior bundle, the
corrected forward direction of the Claim of printed p. 56 (PDF p. 66), and the book-literal
record of that Claim.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition).

This file registers `L04-C7-interior` and `L04-C7-book`. Book text, added conditions and
classification: the `L04-C7-interior` and `L04-C7-book` entries of
`ledger/book-reference/Lecture04.md`.
-/

import Rubinstein.Lecture04.PsiConvexity
import Mathlib.Analysis.LocallyConvex.Separation
import Rubinstein.Lecture02.ContourContinuity

namespace Rubinstein.Lecture04

open Rubinstein.Lecture01

/-! ## Proof-internal helpers

Internal helpers for `exists_isCriticalOrderingAt_psi_of_interior`; none is a book item. -/

/-- (Internal helper, not a book item.) Under `IsConvex1`, the strict upper contour set of
`y` is closed under convex combinations with weight in `(0, 1)`. -/
theorem aux_strict_convexCombination_psiInt {K : ℕ} (w : WeakPreference ↥(nonnegOrthant K))
    (hconv : w.IsConvex1) {y c d : ↥(nonnegOrthant K)} (hc : w.Strict c y)
    (hd : w.Strict d y) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    w.Strict (convexCombination α hα0.le hα1.le c d) y := by
  have h3 : w.IsConvex3 := ((WeakPreference.isConvex_tfae w).out 0 2).mp hconv
  by_cases hcd : w.rel c d
  · have hab := h3 d c d α hα0 hα1 hcd (w.refl d)
    exact Rubinstein.Lecture02.aux_rel_strict_trans w hab hd
  · have hdc : w.rel d c := ((aux_strict_iff_not_rel_orthant w d c).mpr hcd).1
    have hab := h3 c c d α hα0 hα1 (w.refl c) hdc
    exact Rubinstein.Lecture02.aux_rel_strict_trans w hab hc

/-- (Internal helper, not a book item.) The explicit Euclidean distance from
`t·y + (1 − t)·x` to `x` is `t` times the distance from `y` to `x`. -/
theorem aux_sqrt_dist_convexCombination_psiInt {K : ℕ} (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (y x : ↥(nonnegOrthant K)) :
    Real.sqrt (∑ k, ((convexCombination t ht0 ht1 y x).val k - x.val k) ^ 2)
      = t * Real.sqrt (∑ k, (y.val k - x.val k) ^ 2) := by
  have hk : ∀ k, (convexCombination t ht0 ht1 y x).val k - x.val k
      = t * (y.val k - x.val k) := fun k => by
    change t * y.val k + (1 - t) * x.val k - x.val k = _
    ring
  simp only [hk, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0]

/-- (Internal helper, not a book item.) Under `IsContinuous`, every bundle within some
explicit Euclidean radius of a bundle `x ≻ y` is itself `≻ y`. -/
theorem aux_exists_ball_strict_psiInt {K : ℕ} (w : WeakPreference ↥(nonnegOrthant K))
    (hcont : w.IsContinuous) {x y : ↥(nonnegOrthant K)} (hxy : w.Strict x y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x' : ↥(nonnegOrthant K),
      Real.sqrt (∑ k, (x'.val k - x.val k) ^ 2) < ε → w.Strict x' y := by
  obtain ⟨ε, hε, h⟩ := hcont x y hxy
  refine ⟨ε, hε, fun x' hx' => h x' y ⟨hx', ?_⟩⟩
  simpa using hε

/-- (Internal helper, not a book item.) For an interior `y` and `x ≻ y`, some
`t·y + (1 − t)·x` with `t ∈ (0, 1)` is interior and still `≻ y`. -/
theorem aux_exists_interior_strict_psiInt {K : ℕ} (w : WeakPreference ↥(nonnegOrthant K))
    (hcont : w.IsContinuous) {x y : ↥(nonnegOrthant K)} (hy : ∀ k, 0 < y.val k)
    (hxy : w.Strict x y) :
    ∃ (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1),
      (∀ k, 0 < (convexCombination t ht0.le ht1.le y x).val k) ∧
      w.Strict (convexCombination t ht0.le ht1.le y x) y := by
  obtain ⟨ε, hε, hball⟩ := aux_exists_ball_strict_psiInt w hcont hxy
  set D := Real.sqrt (∑ k, (y.val k - x.val k) ^ 2) with hD
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  set t := min (1 / 2) (ε / (2 * (D + 1))) with ht
  have hpos : 0 < ε / (2 * (D + 1)) := by positivity
  have ht0 : 0 < t := lt_min (by norm_num) hpos
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨t, ht0, ht1, fun k => ?_, hball _ ?_⟩
  · change 0 < t * y.val k + (1 - t) * x.val k
    have := mul_pos ht0 (hy k)
    have := mul_nonneg (sub_nonneg.mpr ht1.le) (x.property k)
    linarith
  · rw [aux_sqrt_dist_convexCombination_psiInt]
    have hle : t ≤ ε / (2 * (D + 1)) := min_le_right _ _
    have h1 : t * D ≤ ε / (2 * (D + 1)) * D := mul_le_mul_of_nonneg_right hle hD0
    have h2 : ε / (2 * (D + 1)) * D < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith

/-- (Internal helper, not a book item.) A continuous linear functional on `Fin K → ℝ`,
read as the value vector `k ↦ f (Pi.single k 1)`. -/
theorem aux_linearValue_eq_apply_psiInt {K : ℕ} (f : (Fin K → ℝ) →L[ℝ] ℝ)
    (z : ↥(nonnegOrthant K)) :
    linearValue (fun k => f (Pi.single k 1)) z = f z.val := by
  conv_rhs => rw [pi_eq_sum_univ' z.val]
  simp only [map_sum, map_smul, smul_eq_mul, linearValue]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- (Internal helper, not a book item.) The strict upper contour set of `y`, cut down to
the bundles with every coordinate positive, as a subset of the ambient `Fin K → ℝ`. -/
def interiorStrictUpperSet {K : ℕ} (w : WeakPreference ↥(nonnegOrthant K))
    (y : ↥(nonnegOrthant K)) : Set (Fin K → ℝ) :=
  (Subtype.val '' {x | w.Strict x y}) ∩ {c | ∀ k, 0 < c k}

/-- (Internal helper, not a book item.) `interiorStrictUpperSet w y` is convex. -/
theorem aux_convex_interiorStrictUpperSet {K : ℕ} (w : WeakPreference ↥(nonnegOrthant K))
    (hconv : w.IsConvex1) (y : ↥(nonnegOrthant K)) :
    Convex ℝ (interiorStrictUpperSet w y) := by
  rw [convex_iff_forall_pos]
  rintro _ ⟨⟨c, hc, rfl⟩, hcpos⟩ _ ⟨⟨d, hd, rfl⟩, hdpos⟩ a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  have ha1 : a < 1 := by linarith
  refine ⟨⟨convexCombination a ha.le ha1.le c d,
    aux_strict_convexCombination_psiInt w hconv hc hd a ha ha1, rfl⟩, ?_⟩
  intro k
  change 0 < a * c.val k + (1 - a) * d.val k
  have := mul_pos ha (hcpos k)
  have := mul_pos hb (hdpos k)
  linarith

/-- (Internal helper, not a book item.) `interiorStrictUpperSet w y` is open in
`Fin K → ℝ`. -/
theorem aux_isOpen_interiorStrictUpperSet {K : ℕ} (w : WeakPreference ↥(nonnegOrthant K))
    (hcont : w.IsContinuous) (y : ↥(nonnegOrthant K)) :
    IsOpen (interiorStrictUpperSet w y) := by
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨⟨x, hx, rfl⟩, hxpos⟩
  obtain ⟨ε, hε, hball⟩ := aux_exists_ball_strict_psiInt w hcont hx
  refine ⟨{c | Real.sqrt (∑ k, (c k - x.val k) ^ 2) < ε} ∩ {c | ∀ k, 0 < c k}, ?_, ?_, ?_⟩
  · rintro c ⟨hcε, hcpos⟩
    exact ⟨⟨⟨c, fun k => (hcpos k).le⟩, hball _ hcε, rfl⟩, hcpos⟩
  · refine IsOpen.inter (isOpen_lt (by fun_prop) continuous_const) ?_
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (continuous_apply k)
  · exact ⟨by simpa using hε, hxpos⟩

/-- (Internal helper, not a book item.) `y` itself is not in
`interiorStrictUpperSet w y`. -/
theorem aux_val_notMem_interiorStrictUpperSet {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) (y : ↥(nonnegOrthant K)) :
    y.val ∉ interiorStrictUpperSet w y := by
  rintro ⟨⟨x, hx, hxy⟩, -⟩
  rw [Subtype.val_injective hxy] at hx
  exact WeakPreference.Strict.irrefl w y hx

/-- (Internal helper, not a book item.) For an interior `y`, some value vector `v`
(possibly `0`) has `v·y < v·x` for every `x ≻ y`. -/
theorem aux_exists_separating_value_psiInt {K : ℕ} (w : WeakPreference ↥(nonnegOrthant K))
    (hcont : w.IsContinuous) (hconv : w.IsConvex1)
    (y : ↥(nonnegOrthant K)) (hy : ∀ k, 0 < y.val k) :
    ∃ v : Fin K → ℝ, ∀ x, w.Strict x y → linearValue v y < linearValue v x := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open
    (aux_convex_interiorStrictUpperSet w hconv y) (aux_isOpen_interiorStrictUpperSet w hcont y)
    (aux_val_notMem_interiorStrictUpperSet w y)
  refine ⟨fun k => f (Pi.single k 1), fun x hxy => ?_⟩
  obtain ⟨t, ht0, ht1, hzpos, hz⟩ := aux_exists_interior_strict_psiInt w hcont hy hxy
  have hlt : linearValue (fun k => f (Pi.single k 1)) y
      < linearValue (fun k => f (Pi.single k 1)) (convexCombination t ht0.le ht1.le y x) := by
    rw [aux_linearValue_eq_apply_psiInt, aux_linearValue_eq_apply_psiInt]
    exact hf _ ⟨⟨_, hz, rfl⟩, hzpos⟩
  rw [linearValue_convexCombination] at hlt
  have h1t : 0 < 1 - t := by linarith
  nlinarith

/-- `L04-C7-interior` (Lecture 4, printed p. 56) — the corrected self-set target paired with
the book-literal record `L04-C7-book`.
Added conditions, book-absent, each rowed `BOOK-ISSUE`: `hK : 0 < K` and
`hy : ∀ k, 0 < y.val k`. Book text and classification: entry `L04-C7-interior`,
`ledger/book-reference/Lecture04.md`. -/
theorem exists_isCriticalOrderingAt_psi_of_interior {K : ℕ} (hK : 0 < K)
    (w : WeakPreference ↥(nonnegOrthant K)) (hcont : w.IsContinuous) (hconv : w.IsConvex1)
    (y : ↥(nonnegOrthant K)) (hy : ∀ k, 0 < y.val k) :
    ∃ r, w.IsCriticalOrderingAt (Psi K) r y := by
  obtain ⟨v, hv⟩ := aux_exists_separating_value_psiInt w hcont hconv y hy
  by_cases hv0 : v = 0
  · subst hv0
    refine ⟨algLinearStrictOrder (fun _ => 1), ⟨fun _ => 1, fun h => ?_, rfl⟩, fun x hx => ?_⟩
    · have := congrFun h ⟨0, hK⟩
      simp at this
    · have := hv x hx
      simp [linearValue] at this
  · exact ⟨algLinearStrictOrder v, ⟨v, hv0, rfl⟩, fun x hx => hv x hx⟩

/-- `L04-C7-book` (Lecture 4, printed p. 56) — the book-literal record of the two-entry
discipline (CLAUDE.md §2.8), paired with the corrected self-set target `L04-C7-interior`
(`exists_isCriticalOrderingAt_psi_of_interior`). Book text, falsity and classification: entry
`L04-C7-book`, `ledger/book-reference/Lecture04.md`. -/
theorem isConvex1_iff_psiConvex_book {K : ℕ} (w : WeakPreference ↥(nonnegOrthant K))
    (hcont : w.IsContinuous) : w.IsConvex1 ↔ w.IsLambdaConvex (Psi K) := by
  sorry

end Rubinstein.Lecture04
