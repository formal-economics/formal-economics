/-
Lecture 8 — Risk Aversion: the refutation of the invariance-to-wealth Claim.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 8, section *Invariance to Wealth*, the Claim of printed
p. 122 (PDF p. 132).

The six theorems of this file are ledger entry `L08-C4-refute`
(`ledger/book-reference/Lecture08.md`). They state that the Claim as ledger `L08-C4`
registers it — `Rubinstein.Lecture01.WeakPreference.utility_exponential_or_linear`, in
`book/lean/Rubinstein/Lecture08/InvarianceToWealth.lean` — fails without its condition
that the prize space is all of `ℝ`, stated over a prize space `Z` in its place.
-/

import Rubinstein.Lecture08.InvarianceToWealth
import Rubinstein.Lecture08.RiskAversion
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Rubinstein.Lecture08

open Rubinstein.Lecture01 Rubinstein.Lecture02

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_Eu_congr {Z : Set ℝ} (p : Lottery Z) {f g : ℝ → ℝ}
    (h : ∀ y ∈ Function.support p.prob, f y = g y) :
    p.expectedUtility f = p.expectedUtility g := by
  unfold Lottery.expectedUtility
  refine finsum_congr fun y => ?_
  by_cases hy : p.prob y = 0
  · simp [hy]
  · rw [h y hy]

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_Eu_affine {Z : Set ℝ} (p : Lottery Z) (u : ℝ → ℝ) (l κ : ℝ) :
    p.expectedUtility (fun y => l * u y + κ) = l * p.expectedUtility u + κ := by
  have hT : Function.support p.prob ⊆ ↑(p.finite_support.toFinset) :=
    (p.finite_support.coe_toFinset).ge
  rw [Lottery.expectedUtility_eq_finsetSum p _ _ hT, Lottery.expectedUtility_eq_finsetSum p u _ hT]
  have h1 := Lottery.sum_prob_eq_one p _ hT
  calc ∑ z ∈ p.finite_support.toFinset, p.prob z * (l * u z + κ)
      = l * ∑ z ∈ p.finite_support.toFinset, p.prob z * u z
          + (∑ z ∈ p.finite_support.toFinset, p.prob z) * κ := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring
    _ = _ := by rw [h1, one_mul]

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_Eu_le_line {Z : Set ℝ} (p : Lottery Z) (u : ℝ → ℝ) (s t : ℝ)
    (h : ∀ x, u x ≤ s * x + t) : p.expectedUtility u ≤ s * p.expectation + t := by
  have hT : Function.support p.prob ⊆ ↑(p.finite_support.toFinset) :=
    (p.finite_support.coe_toFinset).ge
  rw [Lottery.expectedUtility_eq_finsetSum p u _ hT, Lottery.expectation_eq_finsetSum p _ hT]
  have h1 := Lottery.sum_prob_eq_one p _ hT
  calc ∑ z ∈ p.finite_support.toFinset, p.prob z * u z
      ≤ ∑ z ∈ p.finite_support.toFinset, p.prob z * (s * z + t) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (p.nonneg z)
    _ = s * ∑ z ∈ p.finite_support.toFinset, p.prob z * z
          + (∑ z ∈ p.finite_support.toFinset, p.prob z) * t := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring
    _ = _ := by rw [h1, one_mul]

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_Eu_shiftAt {Z : Set ℝ} (p : Lottery Z) (u : ℝ → ℝ) {v : ℝ}
    (hv : p.ShiftAdmissible v) :
    (p.shiftAt hv).expectedUtility u = p.expectedUtility (fun y => u (v + y)) := by
  have h := aux_Eu_shift ⟨p.prob, p.nonneg, fun _ _ => Set.mem_univ _, p.finite_support,
    p.total_one⟩ u v
  simp only [add_comm _ v] at h
  exact h

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_Eu_shiftAt_affine {Z : Set ℝ} (p : Lottery Z) (u : ℝ → ℝ) {v : ℝ}
    (hv : p.ShiftAdmissible v) (l κ : ℝ)
    (h : ∀ x ∈ Z, v + x ∈ Z → u (v + x) = l * u x + κ) :
    (p.shiftAt hv).expectedUtility u = l * p.expectedUtility u + κ := by
  rw [aux_c4r_Eu_shiftAt, ← aux_c4r_Eu_affine]
  exact aux_c4r_Eu_congr p fun y hy => h y (p.support_subset hy) (hv y hy)

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_hciw_of_shiftAffine {Z : Set ℝ} (u : ℝ → ℝ)
    (h : ∀ v : ℝ, ∃ l > 0, ∃ κ : ℝ, ∀ x ∈ Z, v + x ∈ Z → u (v + x) = l * u x + κ) :
    ∀ (p q : Lottery Z) (v v' : ℝ)
      (hvp : p.ShiftAdmissible v) (hvq : q.ShiftAdmissible v)
      (hv'p : p.ShiftAdmissible v') (hv'q : q.ShiftAdmissible v'),
      (euPreference Z u).rel (p.shiftAt hvp) (q.shiftAt hvq)
        ↔ (euPreference Z u).rel (p.shiftAt hv'p) (q.shiftAt hv'q) := by
  have key : ∀ (p q : Lottery Z) (v : ℝ)
      (hvp : p.ShiftAdmissible v) (hvq : q.ShiftAdmissible v),
      (euPreference Z u).rel (p.shiftAt hvp) (q.shiftAt hvq)
        ↔ p.expectedUtility u ≥ q.expectedUtility u := by
    intro p q v hvp hvq
    obtain ⟨l, hl, κ, hlk⟩ := h v
    change (p.shiftAt hvp).expectedUtility u ≥ (q.shiftAt hvq).expectedUtility u ↔ _
    rw [aux_c4r_Eu_shiftAt_affine p u hvp l κ hlk, aux_c4r_Eu_shiftAt_affine q u hvq l κ hlk]
    constructor
    · intro hle; exact le_of_mul_le_mul_left (by linarith) hl
    · intro hle; have := mul_le_mul_of_nonneg_left hle hl.le; linarith
  intro p q v v' hvp hvq hv'p hv'q
  rw [key p q v hvp hvq, key p q v' hv'p hv'q]

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_riskAverse_of_supportLines {Z : Set ℝ} (u : ℝ → ℝ)
    (h : ∀ m : ℝ, ∃ s t : ℝ, (∀ x, u x ≤ s * x + t) ∧ u m = s * m + t) :
    (euPreference Z u).RiskAverse := by
  intro p hE
  change (Lottery.degenerate p.expectation hE).expectedUtility u ≥ p.expectedUtility u
  rw [Lottery.expectedUtility_degenerate]
  obtain ⟨s, t, hle, heq⟩ := h p.expectation
  rw [heq]
  exact aux_c4r_Eu_le_line p u s t hle

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_twoPoint_support {Z : Set ℝ} (x₁ y₁ a b : ℝ) (hx : x₁ ∈ Z) (hy : y₁ ∈ Z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) {x : ℝ}
    (hxs : x ∈ Function.support (twoPointLottery x₁ y₁ a b hx hy ha hb hab).prob) :
    x = x₁ ∨ x = y₁ := by
  by_contra hne
  rw [not_or] at hne
  exact hxs (by simp [twoPointLottery, hne.1, hne.2])

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_shiftAdmissible_zero {Z : Set ℝ} (R : Lottery Z) : R.ShiftAdmissible 0 :=
  fun x hx => by simpa using R.support_subset hx

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_lottery_ext {Z : Set ℝ} {P P' : Lottery Z} (h : P.prob = P'.prob) : P = P' := by
  cases P; cases P'; simp only at h; subst h; rfl

/-- (Internal helper, not a book item.) -/
def auxC4RPrizeSpace : Set ℝ := insert (-1 / 3) (Set.range ((↑) : ℕ → ℝ))

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_mem_iff {x : ℝ} : x ∈ auxC4RPrizeSpace ↔ x = -1 / 3 ∨ ∃ n : ℕ, x = n := by
  unfold auxC4RPrizeSpace
  rw [Set.mem_insert_iff, Set.mem_range]
  simp only [eq_comm]

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_mem_of_eq_nat {x : ℝ} (n : ℕ) (h : x = n) : x ∈ auxC4RPrizeSpace :=
  aux_c4r_mem_iff.2 (Or.inr ⟨n, h⟩)

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_neg_third_mem : (-1 / 3 : ℝ) ∈ auxC4RPrizeSpace :=
  aux_c4r_mem_iff.2 (Or.inl rfl)

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_prizeSpace_infinite : auxC4RPrizeSpace.Infinite :=
  (Set.infinite_range_of_injective Nat.cast_injective).mono (Set.subset_insert _ _)

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_nat_add_third_ne (a b : ℕ) : (a : ℝ) + 1/3 ≠ b := by
  intro h
  have h' : ((3 * a + 1 : ℕ) : ℝ) = ((3 * b : ℕ) : ℝ) := by push_cast; linarith
  have h'' := Nat.cast_injective h'
  omega

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_rigid {v x₀ x : ℝ} (hv : v ≠ 0) (hx₀ : x₀ ∈ auxC4RPrizeSpace)
    (hvx₀ : v + x₀ ∈ auxC4RPrizeSpace) (htouch : x₀ = -1 / 3 ∨ v + x₀ = -1 / 3)
    (hx : x ∈ auxC4RPrizeSpace) (hvx : v + x ∈ auxC4RPrizeSpace) : x = x₀ := by
  rcases htouch with h0 | h0
  · subst h0
    rcases aux_c4r_mem_iff.1 hvx₀ with h1 | ⟨m, hm⟩
    · exact absurd (by linarith : v = 0) hv
    · rcases aux_c4r_mem_iff.1 hx with h2 | ⟨n, rfl⟩
      · exact h2
      · exfalso
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        rcases aux_c4r_mem_iff.1 hvx with h3 | ⟨k, hk⟩
        · linarith
        · exact aux_c4r_nat_add_third_ne (m + n) k (by push_cast; linarith)
  · rcases aux_c4r_mem_iff.1 hx₀ with h1 | ⟨n₀, rfl⟩
    · exact absurd (by linarith : v = 0) hv
    · have hn₀ : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg n₀
      rcases aux_c4r_mem_iff.1 hx with h2 | ⟨n, rfl⟩
      · exfalso
        subst h2
        rcases aux_c4r_mem_iff.1 hvx with h3 | ⟨k, hk⟩
        · exact hv (by linarith)
        · have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          linarith
      · rcases aux_c4r_mem_iff.1 hvx with h3 | ⟨k, hk⟩
        · linarith
        · exfalso
          exact aux_c4r_nat_add_third_ne (n₀ + k) n (by push_cast; linarith)

/-- (Internal helper, not a book item.) -/
noncomputable def auxC4RCurve (x : ℝ) : ℝ := 2 - 2 * Real.exp (-(Real.log 2 * x))

/-- (Internal helper, not a book item.) -/
noncomputable def auxC4RUtil (x : ℝ) : ℝ := min (auxC4RCurve x) (3 * x)

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_curve_strictMono : StrictMono auxC4RCurve := by
  intro a b hab
  unfold auxC4RCurve
  have : -(Real.log 2 * b) < -(Real.log 2 * a) := by
    have := mul_lt_mul_of_pos_left hab aux_c4r_log_two_pos
    linarith
  have := Real.exp_lt_exp.2 this
  linarith

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_util_strictMono : StrictMono auxC4RUtil :=
  fun _ _ h => min_lt_min (aux_c4r_curve_strictMono h) (by linarith)

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_util_continuous : Continuous auxC4RUtil := by
  unfold auxC4RUtil auxC4RCurve
  fun_prop

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_util_natCast (n : ℕ) : auxC4RUtil n = auxC4RCurve n := by
  unfold auxC4RUtil
  apply min_eq_left
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [auxC4RCurve]
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h
    have := Real.exp_pos (-(Real.log 2 * n))
    unfold auxC4RCurve
    linarith

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_curve_shift (v x : ℝ) :
    auxC4RCurve (v + x) = Real.exp (-(Real.log 2 * v)) * auxC4RCurve x
      + (2 - 2 * Real.exp (-(Real.log 2 * v))) := by
  unfold auxC4RCurve
  rw [show -(Real.log 2 * (v + x)) = -(Real.log 2 * v) + -(Real.log 2 * x) by ring, Real.exp_add]
  ring

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_util_shiftAffine : ∀ v : ℝ, ∃ l > 0, ∃ κ : ℝ, ∀ x ∈ auxC4RPrizeSpace,
    v + x ∈ auxC4RPrizeSpace → auxC4RUtil (v + x) = l * auxC4RUtil x + κ := by
  intro v
  by_cases hv0 : v = 0
  · exact ⟨1, one_pos, 0, fun x _ _ => by simp [hv0]⟩
  by_cases htouch : ∃ x₀ ∈ auxC4RPrizeSpace, v + x₀ ∈ auxC4RPrizeSpace ∧
      (x₀ = -1 / 3 ∨ v + x₀ = -1 / 3)
  · obtain ⟨x₀, hx₀, hvx₀, ht⟩ := htouch
    refine ⟨1, one_pos, auxC4RUtil (v + x₀) - auxC4RUtil x₀, fun x hx hvx => ?_⟩
    rw [aux_c4r_rigid hv0 hx₀ hvx₀ ht hx hvx]
    ring
  · refine ⟨Real.exp (-(Real.log 2 * v)), Real.exp_pos _, 2 - 2 * Real.exp (-(Real.log 2 * v)),
      fun x hx hvx => ?_⟩
    have hnt : ¬ (x = -1 / 3 ∨ v + x = -1 / 3) := fun h => htouch ⟨x, hx, hvx, h⟩
    rw [not_or] at hnt
    obtain ⟨n, hn⟩ := (aux_c4r_mem_iff.1 hx).resolve_left hnt.1
    obtain ⟨m, hm⟩ := (aux_c4r_mem_iff.1 hvx).resolve_left hnt.2
    rw [hm, aux_c4r_util_natCast, ← hm, hn, aux_c4r_util_natCast, ← hn]
    exact aux_c4r_curve_shift v x

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_curve_tangent (m x : ℝ) :
    auxC4RCurve x ≤ 2 * Real.log 2 * Real.exp (-(Real.log 2 * m)) * x
      + (auxC4RCurve m - 2 * Real.log 2 * Real.exp (-(Real.log 2 * m)) * m) := by
  unfold auxC4RCurve
  have h1 := Real.add_one_le_exp (-(Real.log 2 * (x - m)))
  have h2 : Real.exp (-(Real.log 2 * x))
      = Real.exp (-(Real.log 2 * m)) * Real.exp (-(Real.log 2 * (x - m))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2]
  have he := Real.exp_pos (-(Real.log 2 * m))
  nlinarith [mul_le_mul_of_nonneg_left h1 he.le]

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_util_supportLines : ∀ m : ℝ, ∃ s t : ℝ,
    (∀ x, auxC4RUtil x ≤ s * x + t) ∧ auxC4RUtil m = s * m + t := by
  intro m
  rcases le_total (auxC4RCurve m) (3 * m) with h | h
  · refine ⟨2 * Real.log 2 * Real.exp (-(Real.log 2 * m)),
      auxC4RCurve m - 2 * Real.log 2 * Real.exp (-(Real.log 2 * m)) * m,
      fun x => (min_le_left _ _).trans (aux_c4r_curve_tangent m x), ?_⟩
    rw [auxC4RUtil, min_eq_left h]; ring
  · refine ⟨3, 0, fun x => by rw [add_zero]; exact min_le_right _ _, ?_⟩
    rw [auxC4RUtil, min_eq_right h]; ring

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_exp_third_le : Real.exp (Real.log 2 / 3) ≤ 3 / 2 := by
  have h : Real.exp (Real.log 2 / 3) ^ 3 = 2 := by
    rw [← Real.exp_nat_mul]
    push_cast
    rw [show (3 : ℝ) * (Real.log 2 / 3) = Real.log 2 by ring, Real.exp_log (by norm_num)]
  exact le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num) (by rw [h]; norm_num)

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_util_zero : auxC4RUtil 0 = 0 := by
  have := aux_c4r_util_natCast 0
  simp only [Nat.cast_zero] at this
  rw [this]; simp [auxC4RCurve]

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_util_one : auxC4RUtil 1 = 1 := by
  have := aux_c4r_util_natCast 1
  simp only [Nat.cast_one] at this
  rw [this]; unfold auxC4RCurve
  rw [mul_one, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_util_two : auxC4RUtil 2 = 3 / 2 := by
  have := aux_c4r_util_natCast 2
  simp only [Nat.cast_ofNat] at this
  rw [this]; unfold auxC4RCurve
  rw [show Real.log 2 * 2 = Real.log 2 + Real.log 2 by ring, Real.exp_neg, Real.exp_add,
    Real.exp_log (by norm_num)]; norm_num

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_util_neg_third : auxC4RUtil (-1 / 3) = -1 := by
  unfold auxC4RUtil
  rw [min_eq_right]
  · norm_num
  · unfold auxC4RCurve
    rw [show -(Real.log 2 * (-1 / 3)) = Real.log 2 / 3 by ring]
    have := aux_c4r_exp_third_le
    linarith

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_no_fit (a b T S : ℝ) (h0 : a + b = 0) (h1 : a + b * T = 1)
    (h2 : a + b * T ^ 2 = 3 / 2) (h3 : a + b * S = -1) (hST : S ^ 3 * T = 1) : False := by
  have hb : b * (T - 1) = 1 := by linarith
  have hT : T = 1 / 2 := by linear_combination (-(T + 1)) * hb + h2 - h0
  subst hT
  have hb' : b = -2 := by linarith
  subst hb'
  have hS : S = 3 / 2 := by linarith
  subst hS
  norm_num at hST

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_not_linear :
    ¬ ∃ a b : ℝ, ∀ x ∈ auxC4RPrizeSpace, auxC4RUtil x = a + b * x := by
  rintro ⟨a, b, h⟩
  have e0 := h 0 (aux_c4r_mem_of_eq_nat 0 (by norm_num))
  have e1 := h 1 (aux_c4r_mem_of_eq_nat 1 (by norm_num))
  have e2 := h 2 (aux_c4r_mem_of_eq_nat 2 (by norm_num))
  rw [aux_c4r_util_zero] at e0
  rw [aux_c4r_util_one] at e1
  rw [aux_c4r_util_two] at e2
  linarith

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_not_exponential :
    ¬ ∃ a b α : ℝ, 0 < α ∧
      ∀ x ∈ auxC4RPrizeSpace, auxC4RUtil x = a - b * Real.exp (-(α * x)) := by
  rintro ⟨a, b, α, -, h⟩
  have e0 := h 0 (aux_c4r_mem_of_eq_nat 0 (by norm_num))
  have e1 := h 1 (aux_c4r_mem_of_eq_nat 1 (by norm_num))
  have e2 := h 2 (aux_c4r_mem_of_eq_nat 2 (by norm_num))
  have e3 := h (-1 / 3) aux_c4r_neg_third_mem
  rw [aux_c4r_util_zero, mul_zero, neg_zero, Real.exp_zero] at e0
  rw [aux_c4r_util_one, mul_one] at e1
  rw [aux_c4r_util_two, show -(α * 2) = -α + -α by ring, Real.exp_add, ← sq] at e2
  rw [aux_c4r_util_neg_third, show -(α * (-1 / 3)) = α / 3 by ring] at e3
  refine aux_c4r_no_fit a (-b) (Real.exp (-α)) (Real.exp (α / 3))
    (by linarith) (by linarith) (by linarith) (by linarith) ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add,
    show ((3 : ℕ) : ℝ) * (α / 3) + -α = 0 by push_cast; ring, Real.exp_zero]

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_not_rpow :
    ¬ ∃ a b c : ℝ, 0 < c ∧ ∀ x ∈ auxC4RPrizeSpace, auxC4RUtil x = a + b * c ^ x := by
  rintro ⟨a, b, c, hc, h⟩
  have e0 := h 0 (aux_c4r_mem_of_eq_nat 0 (by norm_num))
  have e1 := h 1 (aux_c4r_mem_of_eq_nat 1 (by norm_num))
  have e2 := h 2 (aux_c4r_mem_of_eq_nat 2 (by norm_num))
  have e3 := h (-1 / 3) aux_c4r_neg_third_mem
  rw [aux_c4r_util_zero, Real.rpow_zero] at e0
  rw [aux_c4r_util_one, Real.rpow_one] at e1
  rw [aux_c4r_util_two, Real.rpow_two] at e2
  rw [aux_c4r_util_neg_third] at e3
  refine aux_c4r_no_fit a b c (c ^ (-1 / 3 : ℝ))
    (by linarith) (by linarith) (by linarith) (by linarith) ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le,
    show (-1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = -1 by push_cast; ring, Real.rpow_neg_one,
    inv_mul_cancel₀ hc.ne']

/-- (Internal helper, not a book item.) -/
noncomputable def auxC4RKinkUtil (x : ℝ) : ℝ := min x (x / 2 + 3 / 2)

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_kink_strictMono : StrictMono auxC4RKinkUtil :=
  fun _ _ h => min_lt_min h (by linarith)

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_kink_supportLines : ∀ m : ℝ, ∃ s t : ℝ,
    (∀ x, auxC4RKinkUtil x ≤ s * x + t) ∧ auxC4RKinkUtil m = s * m + t := by
  intro m
  rcases le_total m (m / 2 + 3 / 2) with h | h
  · refine ⟨1, 0, fun x => ?_, ?_⟩
    · have := min_le_left x (x / 2 + 3 / 2)
      rw [auxC4RKinkUtil]; linarith
    · rw [auxC4RKinkUtil, min_eq_left h]; ring
  · refine ⟨1 / 2, 3 / 2, fun x => ?_, ?_⟩
    · have := min_le_right x (x / 2 + 3 / 2)
      rw [auxC4RKinkUtil]; linarith
    · rw [auxC4RKinkUtil, min_eq_right h]; ring

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_kink_not_hciw :
    ¬ ∀ (p q : Lottery auxC4RPrizeSpace) (v v' : ℝ)
      (hvp : p.ShiftAdmissible v) (hvq : q.ShiftAdmissible v)
      (hv'p : p.ShiftAdmissible v') (hv'q : q.ShiftAdmissible v'),
      (euPreference auxC4RPrizeSpace auxC4RKinkUtil).rel (p.shiftAt hvp) (q.shiftAt hvq)
        ↔ (euPreference auxC4RPrizeSpace auxC4RKinkUtil).rel (p.shiftAt hv'p) (q.shiftAt hv'q) := by
  intro H
  have h1 : (1 : ℝ) ∈ auxC4RPrizeSpace := aux_c4r_mem_of_eq_nat 1 (by norm_num)
  have h2 : (2 : ℝ) ∈ auxC4RPrizeSpace := aux_c4r_mem_of_eq_nat 2 (by norm_num)
  have h3 : (3 : ℝ) ∈ auxC4RPrizeSpace := aux_c4r_mem_of_eq_nat 3 (by norm_num)
  have h4 : (4 : ℝ) ∈ auxC4RPrizeSpace := aux_c4r_mem_of_eq_nat 4 (by norm_num)
  have hp1 : (twoPointLottery 1 3 (1 / 2) (1 / 2) h1 h3 (by norm_num) (by norm_num)
      (by norm_num)).ShiftAdmissible 1 := fun x hx => by
    rcases aux_c4r_twoPoint_support _ _ _ _ _ _ _ _ _ hx with rfl | rfl
    · exact aux_c4r_mem_of_eq_nat 2 (by norm_num)
    · exact aux_c4r_mem_of_eq_nat 4 (by norm_num)
  have hq1 : (Lottery.degenerate 2 h2).ShiftAdmissible 1 := fun x hx => by
    rw [Set.mem_singleton_iff.mp (Lottery.support_degenerate_subset _ _ hx)]
    exact aux_c4r_mem_of_eq_nat 3 (by norm_num)
  have H' := H _ _ 0 1 (aux_c4r_shiftAdmissible_zero _) (aux_c4r_shiftAdmissible_zero _) hp1 hq1
  change _ ≥ _ ↔ _ ≥ _ at H'
  simp only [aux_c4r_Eu_shiftAt, twoPointLottery_expectedUtility,
    Lottery.expectedUtility_degenerate] at H'
  have k1 : auxC4RKinkUtil (0 + 1) = 1 := by
    rw [auxC4RKinkUtil, min_eq_left (by norm_num)]; norm_num
  have k2 : auxC4RKinkUtil (0 + 3) = 3 := by
    rw [auxC4RKinkUtil, min_eq_left (by norm_num)]; norm_num
  have k3 : auxC4RKinkUtil (0 + 2) = 2 := by
    rw [auxC4RKinkUtil, min_eq_left (by norm_num)]; norm_num
  have k4 : auxC4RKinkUtil (1 + 1) = 2 := by
    rw [auxC4RKinkUtil, min_eq_left (by norm_num)]; norm_num
  have k5 : auxC4RKinkUtil (1 + 3) = 7 / 2 := by
    rw [auxC4RKinkUtil, min_eq_right (by norm_num)]; norm_num
  have k6 : auxC4RKinkUtil (1 + 2) = 3 := by
    rw [auxC4RKinkUtil, min_eq_left (by norm_num)]; norm_num
  rw [k1, k2, k3, k4, k5, k6] at H'
  norm_num at H'

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_exp_not_riskAverse :
    ¬ (euPreference auxC4RPrizeSpace Real.exp).RiskAverse := by
  intro hRA
  have h0 : (0 : ℝ) ∈ auxC4RPrizeSpace := aux_c4r_mem_of_eq_nat 0 (by norm_num)
  have h2 : (2 : ℝ) ∈ auxC4RPrizeSpace := aux_c4r_mem_of_eq_nat 2 (by norm_num)
  have hE : (twoPointLottery 0 2 (1 / 2) (1 / 2) h0 h2 (by norm_num) (by norm_num)
      (by norm_num)).expectation ∈ auxC4RPrizeSpace := by
    rw [twoPointLottery_expectation]
    exact aux_c4r_mem_of_eq_nat 1 (by norm_num)
  have H := hRA _ hE
  change _ ≥ _ at H
  rw [Lottery.expectedUtility_degenerate, twoPointLottery_expectation,
    twoPointLottery_expectedUtility, show (1 / 2 : ℝ) * 0 + 1 / 2 * 2 = 1 by norm_num,
    Real.exp_zero, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add] at H
  have hgt : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  nlinarith [mul_pos (sub_pos.2 hgt) (sub_pos.2 hgt)]

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_shiftAt_eq_of_change {Z : Set ℝ} (p : Lottery (Set.univ : Set ℝ)) (v v' : ℝ)
    (P P' : Lottery Z) (hP : P.prob = (p.shift v).prob) (hP' : P'.prob = (p.shift v').prob) :
    ∃ h : P.ShiftAdmissible (v' - v), P.shiftAt h = P' := by
  have adm : P.ShiftAdmissible (v' - v) := fun x hx => by
    have hx' : P'.prob ((v' - v) + x) ≠ 0 := by
      rw [hP']
      change p.prob (v' - v + x - v') ≠ 0
      have hx2 : P.prob x ≠ 0 := hx
      rw [hP] at hx2
      change p.prob (x - v) ≠ 0 at hx2
      rwa [show v' - v + x - v' = x - v by ring]
    exact P'.support_subset hx'
  refine ⟨adm, aux_c4r_lottery_ext ?_⟩
  funext y
  simp only [Lottery.shiftAt]
  rw [hP, hP']
  change p.prob (y - (v' - v) - v) = p.prob (y - v')
  congr 1
  ring

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_shiftAt_zero {Z : Set ℝ} (P : Lottery Z) :
    P.shiftAt (aux_c4r_shiftAdmissible_zero P) = P :=
  aux_c4r_lottery_ext (by funext y; simp [Lottery.shiftAt])

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_changeLottery_of_shiftAt {Z : Set ℝ} (w : WeakPreference (Lottery Z))
    (h : ∀ (p q : Lottery Z) (v v' : ℝ)
      (hvp : p.ShiftAdmissible v) (hvq : q.ShiftAdmissible v)
      (hv'p : p.ShiftAdmissible v') (hv'q : q.ShiftAdmissible v'),
      w.rel (p.shiftAt hvp) (q.shiftAt hvq) ↔ w.rel (p.shiftAt hv'p) (q.shiftAt hv'q)) :
    ∀ (p q : Lottery (Set.univ : Set ℝ)) (v v' : ℝ) (P Q P' Q' : Lottery Z),
      P.prob = (p.shift v).prob → Q.prob = (q.shift v).prob →
      P'.prob = (p.shift v').prob → Q'.prob = (q.shift v').prob →
      (w.rel P Q ↔ w.rel P' Q') := by
  intro p q v v' P Q P' Q' hP hQ hP' hQ'
  obtain ⟨aP, eP⟩ := aux_c4r_shiftAt_eq_of_change p v v' P P' hP hP'
  obtain ⟨aQ, eQ⟩ := aux_c4r_shiftAt_eq_of_change q v v' Q Q' hQ hQ'
  have := h P Q 0 (v' - v) (aux_c4r_shiftAdmissible_zero P) (aux_c4r_shiftAdmissible_zero Q) aP aQ
  rwa [aux_c4r_shiftAt_zero, aux_c4r_shiftAt_zero, eP, eQ] at this

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_witness_hciw :
    ∀ (p q : Lottery auxC4RPrizeSpace) (v v' : ℝ)
      (hvp : p.ShiftAdmissible v) (hvq : q.ShiftAdmissible v)
      (hv'p : p.ShiftAdmissible v') (hv'q : q.ShiftAdmissible v'),
      (euPreference auxC4RPrizeSpace auxC4RUtil).rel (p.shiftAt hvp) (q.shiftAt hvq)
        ↔ (euPreference auxC4RPrizeSpace auxC4RUtil).rel (p.shiftAt hv'p) (q.shiftAt hv'q) :=
  aux_c4r_hciw_of_shiftAffine auxC4RUtil aux_c4r_util_shiftAffine

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_witness_hmono :
    ∀ (a b : ℝ) (ha : a ∈ auxC4RPrizeSpace) (hb : b ∈ auxC4RPrizeSpace), b < a →
      (euPreference auxC4RPrizeSpace auxC4RUtil).Strict
        (Lottery.degenerate a ha) (Lottery.degenerate b hb) :=
  (aux_monotone_iff_strictMonoOn _ _ (euPreference_represents _)).2
    (aux_c4r_util_strictMono.strictMonoOn _)

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_witness_riskAverse : (euPreference auxC4RPrizeSpace auxC4RUtil).RiskAverse :=
  aux_c4r_riskAverse_of_supportLines auxC4RUtil aux_c4r_util_supportLines

/-- (Internal helper, not a book item.) -/
lemma aux_c4r_witness_not_concl :
    ¬ ((∃ a b : ℝ, ∀ x ∈ auxC4RPrizeSpace, auxC4RUtil x = a + b * x) ∨
      (∃ a b α : ℝ, 0 < α ∧
        ∀ x ∈ auxC4RPrizeSpace, auxC4RUtil x = a - b * Real.exp (-(α * x)))) :=
  fun h => h.elim aux_c4r_not_linear aux_c4r_not_exponential

/-- **Ledger `L08-C4-refute`, principal declaration.** Not every infinite prize space `Z`
satisfies the Claim of `WeakPreference.utility_exponential_or_linear` (ledger `L08-C4`)
stated over `Z`, with invariance to wealth at every admissible wealth level. -/
theorem utility_exponential_or_linear_on_prize_space_is_false :
    ∃ Z : Set ℝ, Z.Infinite ∧ ¬ ∀ (w : WeakPreference (Lottery Z)) (u : ℝ → ℝ),
        Represents w (Lottery.expectedUtility u) →
        (∀ (a b : ℝ) (ha : a ∈ Z) (hb : b ∈ Z), b < a →
          w.Strict (Lottery.degenerate a ha) (Lottery.degenerate b hb)) →
        w.RiskAverse →
        (∀ (p q : Lottery Z) (v v' : ℝ)
          (hvp : p.ShiftAdmissible v) (hvq : q.ShiftAdmissible v)
          (hv'p : p.ShiftAdmissible v') (hv'q : q.ShiftAdmissible v'),
          w.rel (p.shiftAt hvp) (q.shiftAt hvq)
            ↔ w.rel (p.shiftAt hv'p) (q.shiftAt hv'q)) →
        (∃ a b : ℝ, ∀ x ∈ Z, u x = a + b * x) ∨
        (∃ a b α : ℝ, 0 < α ∧ ∀ x ∈ Z, u x = a - b * Real.exp (-(α * x))) := by
  refine ⟨auxC4RPrizeSpace, aux_c4r_prizeSpace_infinite, fun H => ?_⟩
  exact aux_c4r_witness_not_concl (H (euPreference auxC4RPrizeSpace auxC4RUtil) auxC4RUtil
    (euPreference_represents _) aux_c4r_witness_hmono aux_c4r_witness_riskAverse
    aux_c4r_witness_hciw)

/-- **Ledger `L08-C4-refute`, second declaration.** Not every infinite prize space `Z`
satisfies the statement of the principal declaration with its conclusion widened by the
third disjunct written in this signature. -/
theorem utility_exponential_or_linear_or_rpow_is_false :
    ∃ Z : Set ℝ, Z.Infinite ∧ ¬ ∀ (w : WeakPreference (Lottery Z)) (u : ℝ → ℝ),
        Represents w (Lottery.expectedUtility u) →
        (∀ (a b : ℝ) (ha : a ∈ Z) (hb : b ∈ Z), b < a →
          w.Strict (Lottery.degenerate a ha) (Lottery.degenerate b hb)) →
        w.RiskAverse →
        (∀ (p q : Lottery Z) (v v' : ℝ)
          (hvp : p.ShiftAdmissible v) (hvq : q.ShiftAdmissible v)
          (hv'p : p.ShiftAdmissible v') (hv'q : q.ShiftAdmissible v'),
          w.rel (p.shiftAt hvp) (q.shiftAt hvq)
            ↔ w.rel (p.shiftAt hv'p) (q.shiftAt hv'q)) →
        ((∃ a b : ℝ, ∀ x ∈ Z, u x = a + b * x) ∨
          (∃ a b α : ℝ, 0 < α ∧ ∀ x ∈ Z, u x = a - b * Real.exp (-(α * x)))) ∨
        (∃ a b c : ℝ, 0 < c ∧ ∀ x ∈ Z, u x = a + b * c ^ x) := by
  refine ⟨auxC4RPrizeSpace, aux_c4r_prizeSpace_infinite, fun H => ?_⟩
  rcases H (euPreference auxC4RPrizeSpace auxC4RUtil) auxC4RUtil
      (euPreference_represents _) aux_c4r_witness_hmono aux_c4r_witness_riskAverse
      aux_c4r_witness_hciw with h | h
  · exact aux_c4r_witness_not_concl h
  · exact aux_c4r_not_rpow h

/-- **Ledger `L08-C4-refute`, third declaration.** Not every infinite prize space `Z`
satisfies the statement of the principal declaration with its invariance-to-wealth
hypothesis restricted to wealth levels `v ∈ Z`, `v' ∈ Z`. -/
theorem utility_exponential_or_linear_on_prize_space_is_false_wealth_level_prize :
    ∃ Z : Set ℝ, Z.Infinite ∧ ¬ ∀ (w : WeakPreference (Lottery Z)) (u : ℝ → ℝ),
        Represents w (Lottery.expectedUtility u) →
        (∀ (a b : ℝ) (ha : a ∈ Z) (hb : b ∈ Z), b < a →
          w.Strict (Lottery.degenerate a ha) (Lottery.degenerate b hb)) →
        w.RiskAverse →
        (∀ (p q : Lottery Z) (v v' : ℝ), v ∈ Z → v' ∈ Z →
          ∀ (hvp : p.ShiftAdmissible v) (hvq : q.ShiftAdmissible v)
            (hv'p : p.ShiftAdmissible v') (hv'q : q.ShiftAdmissible v'),
            w.rel (p.shiftAt hvp) (q.shiftAt hvq)
              ↔ w.rel (p.shiftAt hv'p) (q.shiftAt hv'q)) →
        (∃ a b : ℝ, ∀ x ∈ Z, u x = a + b * x) ∨
        (∃ a b α : ℝ, 0 < α ∧ ∀ x ∈ Z, u x = a - b * Real.exp (-(α * x))) := by
  refine ⟨auxC4RPrizeSpace, aux_c4r_prizeSpace_infinite, fun H => ?_⟩
  exact aux_c4r_witness_not_concl (H (euPreference auxC4RPrizeSpace auxC4RUtil) auxC4RUtil
    (euPreference_represents _) aux_c4r_witness_hmono aux_c4r_witness_riskAverse
    (fun p q v v' _ _ => aux_c4r_witness_hciw p q v v'))

/-- **Ledger `L08-C4-refute`, fourth declaration.** Not every infinite prize space `Z`
satisfies the statement of the principal declaration with its invariance-to-wealth
hypothesis restricted to wealth levels `v`, `v'` whose translation carries `Z` into
itself. -/
theorem utility_exponential_or_linear_on_prize_space_is_false_translation_closed :
    ∃ Z : Set ℝ, Z.Infinite ∧ ¬ ∀ (w : WeakPreference (Lottery Z)) (u : ℝ → ℝ),
        Represents w (Lottery.expectedUtility u) →
        (∀ (a b : ℝ) (ha : a ∈ Z) (hb : b ∈ Z), b < a →
          w.Strict (Lottery.degenerate a ha) (Lottery.degenerate b hb)) →
        w.RiskAverse →
        (∀ (p q : Lottery Z) (v v' : ℝ), (∀ z ∈ Z, v + z ∈ Z) → (∀ z ∈ Z, v' + z ∈ Z) →
          ∀ (hvp : p.ShiftAdmissible v) (hvq : q.ShiftAdmissible v)
            (hv'p : p.ShiftAdmissible v') (hv'q : q.ShiftAdmissible v'),
            w.rel (p.shiftAt hvp) (q.shiftAt hvq)
              ↔ w.rel (p.shiftAt hv'p) (q.shiftAt hv'q)) →
        (∃ a b : ℝ, ∀ x ∈ Z, u x = a + b * x) ∨
        (∃ a b α : ℝ, 0 < α ∧ ∀ x ∈ Z, u x = a - b * Real.exp (-(α * x))) := by
  refine ⟨auxC4RPrizeSpace, aux_c4r_prizeSpace_infinite, fun H => ?_⟩
  exact aux_c4r_witness_not_concl (H (euPreference auxC4RPrizeSpace auxC4RUtil) auxC4RUtil
    (euPreference_represents _) aux_c4r_witness_hmono aux_c4r_witness_riskAverse
    (fun p q v v' _ _ => aux_c4r_witness_hciw p q v v'))

/-- **Ledger `L08-C4-refute`, fifth declaration.** Not every infinite prize space `Z`
satisfies the statement of the principal declaration with its invariance-to-wealth
hypothesis stated on lotteries over `ℝ`, each shifted by `Lottery.shift` to a lottery
over `Z`. -/
theorem utility_exponential_or_linear_on_prize_space_is_false_change_lotteries :
    ∃ Z : Set ℝ, Z.Infinite ∧ ¬ ∀ (w : WeakPreference (Lottery Z)) (u : ℝ → ℝ),
        Represents w (Lottery.expectedUtility u) →
        (∀ (a b : ℝ) (ha : a ∈ Z) (hb : b ∈ Z), b < a →
          w.Strict (Lottery.degenerate a ha) (Lottery.degenerate b hb)) →
        w.RiskAverse →
        (∀ (p q : Lottery (Set.univ : Set ℝ)) (v v' : ℝ) (P Q P' Q' : Lottery Z),
          P.prob = (p.shift v).prob → Q.prob = (q.shift v).prob →
          P'.prob = (p.shift v').prob → Q'.prob = (q.shift v').prob →
          (w.rel P Q ↔ w.rel P' Q')) →
        (∃ a b : ℝ, ∀ x ∈ Z, u x = a + b * x) ∨
        (∃ a b α : ℝ, 0 < α ∧ ∀ x ∈ Z, u x = a - b * Real.exp (-(α * x))) := by
  refine ⟨auxC4RPrizeSpace, aux_c4r_prizeSpace_infinite, fun H => ?_⟩
  exact aux_c4r_witness_not_concl (H (euPreference auxC4RPrizeSpace auxC4RUtil) auxC4RUtil
    (euPreference_represents _) aux_c4r_witness_hmono aux_c4r_witness_riskAverse
    (aux_c4r_changeLottery_of_shiftAt _ aux_c4r_witness_hciw))

/-- **Ledger `L08-C4-refute`, sixth declaration.** On one infinite prize space `Z`: the
statement of the principal declaration fails at a strictly increasing, continuous `u`; a
second preference, represented by `Eu`, monotone and risk averse, fails its
invariance-to-wealth hypothesis; and a third, represented by `Eu` and monotone, fails risk
aversion. -/
theorem exists_infinite_prize_space_utility_not_exponential_or_linear :
    ∃ Z : Set ℝ, Z.Infinite ∧
      (∃ (w : WeakPreference (Lottery Z)) (u : ℝ → ℝ),
        StrictMono u ∧ Continuous u ∧
        Represents w (Lottery.expectedUtility u) ∧
        (∀ (a b : ℝ) (ha : a ∈ Z) (hb : b ∈ Z), b < a →
          w.Strict (Lottery.degenerate a ha) (Lottery.degenerate b hb)) ∧
        w.RiskAverse ∧
        (∀ (p q : Lottery Z) (v v' : ℝ)
          (hvp : p.ShiftAdmissible v) (hvq : q.ShiftAdmissible v)
          (hv'p : p.ShiftAdmissible v') (hv'q : q.ShiftAdmissible v'),
          w.rel (p.shiftAt hvp) (q.shiftAt hvq)
            ↔ w.rel (p.shiftAt hv'p) (q.shiftAt hv'q)) ∧
        ¬ ((∃ a b : ℝ, ∀ x ∈ Z, u x = a + b * x) ∨
          (∃ a b α : ℝ, 0 < α ∧ ∀ x ∈ Z, u x = a - b * Real.exp (-(α * x))))) ∧
      (∃ (w : WeakPreference (Lottery Z)) (u : ℝ → ℝ),
        Represents w (Lottery.expectedUtility u) ∧
        (∀ (a b : ℝ) (ha : a ∈ Z) (hb : b ∈ Z), b < a →
          w.Strict (Lottery.degenerate a ha) (Lottery.degenerate b hb)) ∧
        w.RiskAverse ∧
        ¬ (∀ (p q : Lottery Z) (v v' : ℝ)
          (hvp : p.ShiftAdmissible v) (hvq : q.ShiftAdmissible v)
          (hv'p : p.ShiftAdmissible v') (hv'q : q.ShiftAdmissible v'),
          w.rel (p.shiftAt hvp) (q.shiftAt hvq)
            ↔ w.rel (p.shiftAt hv'p) (q.shiftAt hv'q))) ∧
      (∃ (w : WeakPreference (Lottery Z)) (u : ℝ → ℝ),
        Represents w (Lottery.expectedUtility u) ∧
        (∀ (a b : ℝ) (ha : a ∈ Z) (hb : b ∈ Z), b < a →
          w.Strict (Lottery.degenerate a ha) (Lottery.degenerate b hb)) ∧
        ¬ w.RiskAverse) := by
  exact ⟨auxC4RPrizeSpace, aux_c4r_prizeSpace_infinite,
    ⟨euPreference auxC4RPrizeSpace auxC4RUtil, auxC4RUtil, aux_c4r_util_strictMono,
      aux_c4r_util_continuous, euPreference_represents _, aux_c4r_witness_hmono,
      aux_c4r_witness_riskAverse, aux_c4r_witness_hciw, aux_c4r_witness_not_concl⟩,
    ⟨euPreference auxC4RPrizeSpace auxC4RKinkUtil, auxC4RKinkUtil,
      euPreference_represents _, (aux_monotone_iff_strictMonoOn _ _ (euPreference_represents _)).2
        (aux_c4r_kink_strictMono.strictMonoOn _),
      aux_c4r_riskAverse_of_supportLines _ aux_c4r_kink_supportLines, aux_c4r_kink_not_hciw⟩,
    ⟨euPreference auxC4RPrizeSpace Real.exp, Real.exp, euPreference_represents _,
      (aux_monotone_iff_strictMonoOn _ _ (euPreference_represents _)).2
        (Real.exp_strictMono.strictMonoOn _), aux_c4r_exp_not_riskAverse⟩⟩

end Rubinstein.Lecture08
