/-
`exams/pdf/mit-14121/MIT14121-PS3.pdf` — MIT 14.121 Problem Set 3, Question 1: Mas-Colell,
Whinston and Green, *Microeconomic Theory*, Exercise 3.D.5 — the CES utility function and its
Walrasian demand. Externally authored problem set; not a Rubinstein book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P1-T1`.
-/

import Rubinstein.Lecture05.ConsumerProblem
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Exams.MIT14121.PS3

/-- **The Walrasian demand correspondence** of the utility function `u` at prices `p` and wealth
`w`: the bundles `x` of the budget set `Rubinstein.Lecture05.budgetSet p w` with `u y ≤ u x` for
every bundle `y` of that set. Printed text: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P1-T1`, the `— (definiens) —` row for `walrasianDemand`. -/
def walrasianDemand {K : ℕ} (u : ↥(Rubinstein.Lecture04.nonnegOrthant K) → ℝ)
    (p : Fin K → ℝ) (w : ℝ) : Set ↥(Rubinstein.Lecture04.nonnegOrthant K) :=
  {x | x ∈ Rubinstein.Lecture05.budgetSet p w ∧
    ∀ y ∈ Rubinstein.Lecture05.budgetSet p w, u y ≤ u x}

/-- **The CES utility function** with `α₁ = α₂ = 1`, at the parameter `ρ`: the value
`(x₁ ^ ρ + x₂ ^ ρ) ^ (1 / ρ)`, with `^` Mathlib's `Real.rpow` and good `ℓ` at coordinate `ℓ - 1`,
and the value `0` at a bundle with a zero coordinate when `ρ < 0`. Printed text, and the election
of the value at such a bundle and the election of the value at `ρ = 0`:
`ledger/exam-reference/MIT14121-PS3.md`, entry `MIT3-P1-T1`, the `— (definiens) —` row for
`cesUtility`. -/
noncomputable def cesUtility (ρ : ℝ) (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) : ℝ :=
  if ρ < 0 ∧ (x.val 0 = 0 ∨ x.val 1 = 0) then 0
  else (x.val 0 ^ ρ + x.val 1 ^ ρ) ^ (1 / ρ)

/-- **The CES Walrasian demand** at the parameter `ρ`, prices `p` and wealth `w`: for `ρ < 1`, the
single bundle `x` with `xₗ = w * pₗ ^ (1 / (ρ - 1)) / (p₁ ^ (ρ / (ρ - 1)) + p₂ ^ (ρ / (ρ - 1)))`;
for `ρ = 1`, the bundles with `p₁ * x₁ + p₂ * x₂ = w`, `x₂ = 0` when `p₁ < p₂` and `x₁ = 0` when
`p₂ < p₁`; for `1 < ρ`, the bundle `(w / p₁, 0)` when `p₁ ≤ p₂` and the bundle `(0, w / p₂)` when
`p₂ ≤ p₁`. Good `ℓ` is coordinate `ℓ - 1`.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the source's.

Printed text: `ledger/exam-reference/MIT14121-PS3.md`, entry `MIT3-P1-T1`, the
`— (answer form F) —` row. -/
def cesDemand (ρ : ℝ) (p : Fin 2 → ℝ) (w : ℝ) : Set ↥(Rubinstein.Lecture04.nonnegOrthant 2) :=
  {x | (ρ < 1 ∧
          x.val 0 = w * p 0 ^ (1 / (ρ - 1)) / (p 0 ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1))) ∧
          x.val 1 = w * p 1 ^ (1 / (ρ - 1)) / (p 0 ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1)))) ∨
       (ρ = 1 ∧ p 0 * x.val 0 + p 1 * x.val 1 = w ∧
          (p 0 < p 1 → x.val 1 = 0) ∧ (p 1 < p 0 → x.val 0 = 0)) ∨
       (1 < ρ ∧ ((p 0 ≤ p 1 ∧ x.val 0 = w / p 0 ∧ x.val 1 = 0) ∨
          (p 1 ≤ p 0 ∧ x.val 0 = 0 ∧ x.val 1 = w / p 1)))}

/-- (Internal helper, not a book item.) -/
theorem aux_ces_mem_budgetSet_iff (p : Fin 2 → ℝ) (w : ℝ)
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) :
    x ∈ Rubinstein.Lecture05.budgetSet p w ↔ p 0 * x.val 0 + p 1 * x.val 1 ≤ w := by
  change (∑ k, p k * x.val k ≤ w) ↔ _
  rw [Fin.sum_univ_two]

/-- (Internal helper, not a book item.) -/
def auxCesBundle (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ↥(Rubinstein.Lecture04.nonnegOrthant 2) :=
  ⟨![a, b], Fin.forall_fin_two.mpr ⟨ha, hb⟩⟩

/-- (Internal helper, not a book item.) -/
theorem aux_cesUtility_eq {ρ : ℝ} (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2))
    (h : ¬ (ρ < 0 ∧ (x.val 0 = 0 ∨ x.val 1 = 0))) :
    cesUtility ρ x = (x.val 0 ^ ρ + x.val 1 ^ ρ) ^ (1 / ρ) :=
  if_neg h

/-- (Internal helper, not a book item.) -/
theorem aux_cesUtility_eq_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ)
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) :
    cesUtility ρ x = (x.val 0 ^ ρ + x.val 1 ^ ρ) ^ (1 / ρ) :=
  aux_cesUtility_eq x (fun h => absurd h.1 (not_lt.mpr hρ))

/-- (Internal helper, not a book item.) -/
theorem aux_cesUtility_eq_zero {ρ : ℝ} (hρ : ρ < 0) {x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)}
    (hx : x.val 0 = 0 ∨ x.val 1 = 0) : cesUtility ρ x = 0 :=
  if_pos ⟨hρ, hx⟩

/-- (Internal helper, not a book item.) -/
theorem aux_cesUtility_one (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) :
    cesUtility 1 x = x.val 0 + x.val 1 := by
  rw [aux_cesUtility_eq_of_nonneg zero_le_one, one_div_one, Real.rpow_one, Real.rpow_one,
    Real.rpow_one]

/-- (Internal helper, not a book item.) -/
theorem aux_mem_cesDemand_of_lt_one {ρ : ℝ} (hρ1 : ρ < 1) (p : Fin 2 → ℝ) (w : ℝ)
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) :
    x ∈ cesDemand ρ p w ↔
      x.val 0 = w * p 0 ^ (1 / (ρ - 1)) / (p 0 ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1))) ∧
      x.val 1 = w * p 1 ^ (1 / (ρ - 1)) / (p 0 ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1))) := by
  constructor
  · rintro (⟨-, h0, h1⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · exact ⟨h0, h1⟩
    · exact absurd h hρ1.ne
    · exact absurd h (not_lt.mpr hρ1.le)
  · rintro ⟨h0, h1⟩
    exact Or.inl ⟨hρ1, h0, h1⟩

/-- (Internal helper, not a book item.) -/
theorem aux_mem_cesDemand_one (p : Fin 2 → ℝ) (w : ℝ)
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) :
    x ∈ cesDemand 1 p w ↔ p 0 * x.val 0 + p 1 * x.val 1 = w ∧
      (p 0 < p 1 → x.val 1 = 0) ∧ (p 1 < p 0 → x.val 0 = 0) := by
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd h (lt_irrefl 1)
    · exact h
    · exact absurd h (lt_irrefl 1)
  · intro h
    exact Or.inr (Or.inl ⟨rfl, h⟩)

/-- (Internal helper, not a book item.) -/
theorem aux_mem_cesDemand_of_one_lt {ρ : ℝ} (hρ1 : 1 < ρ) (p : Fin 2 → ℝ) (w : ℝ)
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) :
    x ∈ cesDemand ρ p w ↔ (p 0 ≤ p 1 ∧ x.val 0 = w / p 0 ∧ x.val 1 = 0) ∨
      (p 1 ≤ p 0 ∧ x.val 0 = 0 ∧ x.val 1 = w / p 1) := by
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h (not_lt.mpr hρ1.le)
    · exact absurd h hρ1.ne'
    · exact h
  · intro h
    exact Or.inr (Or.inr ⟨hρ1, h⟩)

/-- (Internal helper, not a book item.) -/
theorem aux_ces_budget_eq_of_div_le_add {p q s t w : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (ht : 0 ≤ t) (hst : p * s + q * t ≤ w) (hmax : w / p ≤ s + t) :
    p * s + q * t = w ∧ (p < q → t = 0) := by
  rw [div_le_iff₀' hp] at hmax
  have h1 : p * t ≤ q * t := mul_le_mul_of_nonneg_right hpq ht
  refine ⟨by nlinarith, fun hlt => ?_⟩
  by_contra hne
  have h2 : p * t < q * t := mul_lt_mul_of_pos_right hlt (lt_of_le_of_ne ht (Ne.symm hne))
  nlinarith

/-- (Internal helper, not a book item.) -/
theorem aux_ces_add_le_add_of_budget_eq {p q s t s' t' w : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hbud : p * s + q * t = w) (himp : p < q → t = 0) (ht' : 0 ≤ t')
    (hst' : p * s' + q * t' ≤ w) : s' + t' ≤ s + t := by
  have hw : p * (s + t) = w := by
    rcases hpq.lt_or_eq with hlt | heq
    · rw [himp hlt] at hbud ⊢
      linear_combination hbud
    · subst heq
      linear_combination hbud
  have h1 : p * t' ≤ q * t' := mul_le_mul_of_nonneg_right hpq ht'
  exact le_of_mul_le_mul_left (by nlinarith) hp

/-- (Internal helper, not a book item.) -/
theorem aux_ces_rpow_eq_mul_rpow_sub_one {ρ c : ℝ} (hρ : ρ ≠ 0) (hc : 0 ≤ c) :
    c ^ ρ = c * c ^ (ρ - 1) := by
  have h := Real.rpow_one_add' hc (show 1 + (ρ - 1) ≠ 0 by rwa [add_sub_cancel])
  rwa [add_sub_cancel] at h

/-- (Internal helper, not a book item.) -/
theorem aux_ces_rpow_add_rpow_le_add {ρ a b : ℝ} (hρ : 1 ≤ ρ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ^ ρ + b ^ ρ) ^ (1 / ρ) ≤ a + b := by
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hab : 0 ≤ a + b := add_nonneg ha hb
  have h1 : a ^ ρ + b ^ ρ ≤ (a + b) ^ ρ := by
    rw [aux_ces_rpow_eq_mul_rpow_sub_one hρ0.ne' ha, aux_ces_rpow_eq_mul_rpow_sub_one hρ0.ne' hb,
      aux_ces_rpow_eq_mul_rpow_sub_one hρ0.ne' hab]
    have ha' : a ^ (ρ - 1) ≤ (a + b) ^ (ρ - 1) :=
      Real.rpow_le_rpow ha (le_add_of_nonneg_right hb) (sub_nonneg.mpr hρ)
    have hb' : b ^ (ρ - 1) ≤ (a + b) ^ (ρ - 1) :=
      Real.rpow_le_rpow hb (le_add_of_nonneg_left ha) (sub_nonneg.mpr hρ)
    nlinarith [mul_le_mul_of_nonneg_left ha' ha, mul_le_mul_of_nonneg_left hb' hb]
  calc (a ^ ρ + b ^ ρ) ^ (1 / ρ) ≤ ((a + b) ^ ρ) ^ (1 / ρ) :=
        Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg ha ρ) (Real.rpow_nonneg hb ρ)) h1
          (one_div_pos.mpr hρ0).le
    _ = a + b := by rw [one_div, Real.rpow_rpow_inv hab hρ0.ne']

/-- (Internal helper, not a book item.) -/
theorem aux_ces_rpow_add_rpow_lt_add {ρ a b : ℝ} (hρ : 1 < ρ) (ha : 0 < a) (hb : 0 < b) :
    (a ^ ρ + b ^ ρ) ^ (1 / ρ) < a + b := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hab : 0 < a + b := add_pos ha hb
  have h1 : a ^ ρ + b ^ ρ < (a + b) ^ ρ := by
    rw [aux_ces_rpow_eq_mul_rpow_sub_one hρ0.ne' ha.le,
      aux_ces_rpow_eq_mul_rpow_sub_one hρ0.ne' hb.le,
      aux_ces_rpow_eq_mul_rpow_sub_one hρ0.ne' hab.le]
    have ha' : a ^ (ρ - 1) < (a + b) ^ (ρ - 1) :=
      Real.rpow_lt_rpow ha.le (lt_add_of_pos_right a hb) (sub_pos.mpr hρ)
    have hb' : b ^ (ρ - 1) < (a + b) ^ (ρ - 1) :=
      Real.rpow_lt_rpow hb.le (lt_add_of_pos_left b ha) (sub_pos.mpr hρ)
    nlinarith [mul_lt_mul_of_pos_left ha' ha, mul_lt_mul_of_pos_left hb' hb]
  calc (a ^ ρ + b ^ ρ) ^ (1 / ρ) < ((a + b) ^ ρ) ^ (1 / ρ) :=
        Real.rpow_lt_rpow (add_nonneg (Real.rpow_nonneg ha.le ρ) (Real.rpow_nonneg hb.le ρ)) h1
          (one_div_pos.mpr hρ0)
    _ = a + b := by rw [one_div, Real.rpow_rpow_inv hab.le hρ0.ne']

/-- (Internal helper, not a book item.) -/
theorem aux_ces_rpow_add_zero_rpow {ρ c : ℝ} (hρ : ρ ≠ 0) (hc : 0 ≤ c) :
    (c ^ ρ + (0 : ℝ) ^ ρ) ^ (1 / ρ) = c := by
  rw [Real.zero_rpow hρ, add_zero, one_div, Real.rpow_rpow_inv hc hρ]

/-- (Internal helper, not a book item.) -/
theorem aux_ces_rpow_le_div_of_one_le {ρ p q s t w : ℝ} (hρ : 1 ≤ ρ) (hp : 0 < p)
    (hpq : p ≤ q) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : p * s + q * t ≤ w) :
    (s ^ ρ + t ^ ρ) ^ (1 / ρ) ≤ w / p := by
  refine (aux_ces_rpow_add_rpow_le_add hρ hs ht).trans ?_
  rw [le_div_iff₀' hp]
  nlinarith [mul_le_mul_of_nonneg_right hpq ht]

/-- (Internal helper, not a book item.) -/
theorem aux_ces_corner_of_one_lt {ρ p q s t w : ℝ} (hρ : 1 < ρ) (hp : 0 < p) (hpq : p ≤ q)
    (hw : 0 < w) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : p * s + q * t ≤ w)
    (hmax : w / p ≤ (s ^ ρ + t ^ ρ) ^ (1 / ρ)) :
    (s = w / p ∧ t = 0) ∨ (q ≤ p ∧ s = 0 ∧ t = w / q) := by
  have hle : s + t ≤ w / p := by
    rw [le_div_iff₀' hp]
    nlinarith [mul_le_mul_of_nonneg_right hpq ht]
  have hsum : s + t = w / p :=
    le_antisymm hle (hmax.trans (aux_ces_rpow_add_rpow_le_add hρ.le hs ht))
  have hzero : s = 0 ∨ t = 0 := by
    by_contra hcon
    have hlt := aux_ces_rpow_add_rpow_lt_add hρ (lt_of_le_of_ne hs (Ne.symm (not_or.mp hcon).1))
      (lt_of_le_of_ne ht (Ne.symm (not_or.mp hcon).2))
    linarith
  rcases hzero with hs0 | ht0
  · have htw : t = w / p := by linarith
    have htpos : 0 < t := by rw [htw]; exact div_pos hw hp
    have hpt : p * t = w := by rw [htw, mul_div_cancel₀ _ hp.ne']
    have hqp : q ≤ p := by
      by_contra hcon
      have h2 : p * t < q * t := mul_lt_mul_of_pos_right (not_le.mp hcon) htpos
      rw [hs0] at hst
      linarith
    exact Or.inr ⟨hqp, hs0, by rw [htw, le_antisymm hpq hqp]⟩
  · exact Or.inl ⟨by linarith, ht0⟩

/-- (Internal helper, not a book item.) -/
theorem aux_ces_rpow_le_tangent {ρ a t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a)
    (ht : 0 ≤ t) :
    t ^ ρ ≤ a ^ (ρ - 1) * (ρ * t + (1 - ρ) * a) ∧
      (t ≠ a → t ^ ρ < a ^ (ρ - 1) * (ρ * t + (1 - ρ) * a)) := by
  have hone : a ^ (1 - ρ) * a ^ (ρ - 1) = 1 := by
    rw [← Real.rpow_add ha, show 1 - ρ + (ρ - 1) = 0 by ring, Real.rpow_zero]
  have hpos : 0 < a ^ (ρ - 1) := Real.rpow_pos_of_pos ha _
  have e : t ^ ρ = t ^ ρ * a ^ (1 - ρ) * a ^ (ρ - 1) := by rw [mul_assoc, hone, mul_one]
  refine ⟨?_, fun hta => ?_⟩
  · rw [e, mul_comm (a ^ (ρ - 1))]
    exact mul_le_mul_of_nonneg_right
      (Real.geom_mean_le_arith_mean2_weighted hρ0.le (sub_nonneg.mpr hρ1.le) ht ha.le
        (add_sub_cancel ρ 1)) hpos.le
  · rw [e, mul_comm (a ^ (ρ - 1))]
    exact mul_lt_mul_of_pos_right
      ((Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos hρ0 (sub_pos.mpr hρ1) ht ha.le
        (add_sub_cancel ρ 1)).mpr hta) hpos

/-- (Internal helper, not a book item.) -/
theorem aux_ces_tangent_le_rpow {ρ a t : ℝ} (hρ : ρ < 0) (ha : 0 < a) (ht : 0 < t) :
    a ^ (ρ - 1) * (ρ * t + (1 - ρ) * a) ≤ t ^ ρ ∧
      (t ≠ a → a ^ (ρ - 1) * (ρ * t + (1 - ρ) * a) < t ^ ρ) := by
  have hs : -1 ≤ a / t - 1 := by linarith [div_pos ha ht]
  have e1 : (1 + (1 - ρ) * (a / t - 1)) * t = ρ * t + (1 - ρ) * a := by
    field_simp
    ring
  have e2 : (1 + (a / t - 1)) ^ (1 - ρ) * t = a ^ (1 - ρ) * t ^ ρ := by
    rw [add_sub_cancel, Real.div_rpow ha.le ht.le, Real.rpow_sub ht, Real.rpow_one]
    field_simp
  have hone : a ^ (ρ - 1) * a ^ (1 - ρ) = 1 := by
    rw [← Real.rpow_add ha, show ρ - 1 + (1 - ρ) = 0 by ring, Real.rpow_zero]
  have hpos : 0 < a ^ (ρ - 1) := Real.rpow_pos_of_pos ha _
  have e3 : a ^ (ρ - 1) * (a ^ (1 - ρ) * t ^ ρ) = t ^ ρ := by
    rw [← mul_assoc, hone, one_mul]
  refine ⟨?_, fun hta => ?_⟩
  · rw [← e3, ← e1, ← e2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (one_add_mul_self_le_rpow_one_add hs (by linarith : (1 : ℝ) ≤ 1 - ρ)) ht.le) hpos.le
  · have hs' : a / t - 1 ≠ 0 := by
      rw [sub_ne_zero, Ne, div_eq_one_iff_eq ht.ne']
      exact fun h => hta h.symm
    rw [← e3, ← e1, ← e2]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right
      (one_add_mul_self_lt_rpow_one_add hs hs' (by linarith : (1 : ℝ) < 1 - ρ)) ht) hpos

/-- (Internal helper, not a book item.) -/
theorem aux_ces_sum_rpow_le_of_pos {ρ p q a b s t w lam : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hlam : 0 < lam) (ha : 0 < a) (hb : 0 < b) (hfa : a ^ (ρ - 1) = lam * p)
    (hfb : b ^ (ρ - 1) = lam * q) (hbud : p * a + q * b = w) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : p * s + q * t ≤ w) :
    s ^ ρ + t ^ ρ ≤ a ^ ρ + b ^ ρ ∧ (s ≠ a ∨ t ≠ b → s ^ ρ + t ^ ρ < a ^ ρ + b ^ ρ) := by
  have ea : a ^ ρ = lam * p * a := by
    rw [aux_ces_rpow_eq_mul_rpow_sub_one hρ0.ne' ha.le, hfa, mul_comm]
  have eb : b ^ ρ = lam * q * b := by
    rw [aux_ces_rpow_eq_mul_rpow_sub_one hρ0.ne' hb.le, hfb, mul_comm]
  obtain ⟨hk1, hk1'⟩ := aux_ces_rpow_le_tangent hρ0 hρ1 ha hs
  obtain ⟨hk2, hk2'⟩ := aux_ces_rpow_le_tangent hρ0 hρ1 hb ht
  rw [hfa] at hk1 hk1'
  rw [hfb] at hk2 hk2'
  have hgap : 0 ≤ lam * ρ * (w - (p * s + q * t)) :=
    mul_nonneg (mul_nonneg hlam.le hρ0.le) (sub_nonneg.mpr hst)
  have e : lam * p * a + lam * q * b =
      lam * p * (ρ * s + (1 - ρ) * a) + lam * q * (ρ * t + (1 - ρ) * b) +
        lam * ρ * (w - (p * s + q * t)) := by
    rw [← hbud]
    ring
  rw [ea, eb]
  refine ⟨by linarith, fun hne => ?_⟩
  rcases hne with hne | hne
  · linarith [hk1' hne]
  · linarith [hk2' hne]

/-- (Internal helper, not a book item.) -/
theorem aux_ces_sum_rpow_ge_of_neg {ρ p q a b s t w lam : ℝ} (hρ : ρ < 0) (hlam : 0 < lam)
    (ha : 0 < a) (hb : 0 < b) (hfa : a ^ (ρ - 1) = lam * p) (hfb : b ^ (ρ - 1) = lam * q)
    (hbud : p * a + q * b = w) (hs : 0 < s) (ht : 0 < t) (hst : p * s + q * t ≤ w) :
    a ^ ρ + b ^ ρ ≤ s ^ ρ + t ^ ρ ∧ (s ≠ a ∨ t ≠ b → a ^ ρ + b ^ ρ < s ^ ρ + t ^ ρ) := by
  have ea : a ^ ρ = lam * p * a := by
    rw [aux_ces_rpow_eq_mul_rpow_sub_one hρ.ne ha.le, hfa, mul_comm]
  have eb : b ^ ρ = lam * q * b := by
    rw [aux_ces_rpow_eq_mul_rpow_sub_one hρ.ne hb.le, hfb, mul_comm]
  obtain ⟨hk1, hk1'⟩ := aux_ces_tangent_le_rpow hρ ha hs
  obtain ⟨hk2, hk2'⟩ := aux_ces_tangent_le_rpow hρ hb ht
  rw [hfa] at hk1 hk1'
  rw [hfb] at hk2 hk2'
  have hgap : 0 ≤ lam * (-ρ) * (w - (p * s + q * t)) :=
    mul_nonneg (mul_nonneg hlam.le (neg_nonneg.mpr hρ.le)) (sub_nonneg.mpr hst)
  have e : lam * p * (ρ * s + (1 - ρ) * a) + lam * q * (ρ * t + (1 - ρ) * b) =
      lam * p * a + lam * q * b + lam * (-ρ) * (w - (p * s + q * t)) := by
    rw [← hbud]
    ring
  rw [ea, eb]
  refine ⟨by linarith, fun hne => ?_⟩
  rcases hne with hne | hne
  · linarith [hk1' hne]
  · linarith [hk2' hne]

/-- (Internal helper, not a book item.) -/
theorem aux_cesUtility_le_of_foc {ρ : ℝ} (hρ : ρ ≠ 0) (hρ1 : ρ < 1) {p : Fin 2 → ℝ}
    {w lam : ℝ} (hlam : 0 < lam) {z : ↥(Rubinstein.Lecture04.nonnegOrthant 2)}
    (hz0 : 0 < z.val 0) (hz1 : 0 < z.val 1) (hf0 : z.val 0 ^ (ρ - 1) = lam * p 0)
    (hf1 : z.val 1 ^ (ρ - 1) = lam * p 1) (hbud : p 0 * z.val 0 + p 1 * z.val 1 = w)
    (y : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) (hy : p 0 * y.val 0 + p 1 * y.val 1 ≤ w) :
    cesUtility ρ y ≤ cesUtility ρ z ∧
      (y.val 0 ≠ z.val 0 ∨ y.val 1 ≠ z.val 1 → cesUtility ρ y < cesUtility ρ z) := by
  have hy0 : 0 ≤ y.val 0 := y.property 0
  have hy1 : 0 ≤ y.val 1 := y.property 1
  have hzu : cesUtility ρ z = (z.val 0 ^ ρ + z.val 1 ^ ρ) ^ (1 / ρ) :=
    aux_cesUtility_eq z (fun h => h.2.elim hz0.ne' hz1.ne')
  have hgz : 0 < z.val 0 ^ ρ + z.val 1 ^ ρ :=
    add_pos (Real.rpow_pos_of_pos hz0 ρ) (Real.rpow_pos_of_pos hz1 ρ)
  rcases hρ.lt_or_gt with hneg | hpos
  · have hzpos : 0 < cesUtility ρ z := by
      rw [hzu]
      exact Real.rpow_pos_of_pos hgz _
    by_cases hax : y.val 0 = 0 ∨ y.val 1 = 0
    · rw [aux_cesUtility_eq_zero hneg hax]
      exact ⟨hzpos.le, fun _ => hzpos⟩
    · obtain ⟨hle, hlt⟩ := aux_ces_sum_rpow_ge_of_neg hneg hlam hz0 hz1 hf0 hf1 hbud
        (lt_of_le_of_ne hy0 (Ne.symm (not_or.mp hax).1))
        (lt_of_le_of_ne hy1 (Ne.symm (not_or.mp hax).2)) hy
      rw [aux_cesUtility_eq y (fun h => hax h.2), hzu]
      have hexp : 1 / ρ < 0 := one_div_neg.mpr hneg
      exact ⟨Real.rpow_le_rpow_of_nonpos hgz hle hexp.le,
        fun h => Real.rpow_lt_rpow_of_neg hgz (hlt h) hexp⟩
  · obtain ⟨hle, hlt⟩ :=
      aux_ces_sum_rpow_le_of_pos hpos hρ1 hlam hz0 hz1 hf0 hf1 hbud hy0 hy1 hy
    rw [aux_cesUtility_eq_of_nonneg hpos.le y, hzu]
    have hexp : 0 < 1 / ρ := one_div_pos.mpr hpos
    have hgy : 0 ≤ y.val 0 ^ ρ + y.val 1 ^ ρ :=
      add_nonneg (Real.rpow_nonneg hy0 ρ) (Real.rpow_nonneg hy1 ρ)
    exact ⟨Real.rpow_le_rpow hgy hle hexp.le, fun h => Real.rpow_lt_rpow hgy (hlt h) hexp⟩

/-- (Internal helper, not a book item.) -/
theorem aux_ces_denom_pos (ρ : ℝ) {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k) :
    0 < p 0 ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1)) :=
  add_pos (Real.rpow_pos_of_pos (hp 0) _) (Real.rpow_pos_of_pos (hp 1) _)

/-- (Internal helper, not a book item.) -/
theorem aux_ces_formula_pos (ρ : ℝ) {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k) {w : ℝ} (hw : 0 < w)
    (k : Fin 2) :
    0 < w * p k ^ (1 / (ρ - 1)) / (p 0 ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1))) :=
  div_pos (mul_pos hw (Real.rpow_pos_of_pos (hp k) _)) (aux_ces_denom_pos ρ hp)

/-- (Internal helper, not a book item.) -/
theorem aux_ces_mul_rpow_shift {ρ c : ℝ} (hρ : ρ ≠ 1) (hc : 0 < c) :
    c * c ^ (1 / (ρ - 1)) = c ^ (ρ / (ρ - 1)) := by
  have h1 : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ
  rw [show ρ / (ρ - 1) = 1 + 1 / (ρ - 1) by field_simp; ring, Real.rpow_add hc, Real.rpow_one]

/-- (Internal helper, not a book item.) -/
theorem aux_ces_formula_budget {ρ : ℝ} (hρ : ρ ≠ 1) {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k)
    (w : ℝ) :
    p 0 * (w * p 0 ^ (1 / (ρ - 1)) / (p 0 ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1)))) +
      p 1 * (w * p 1 ^ (1 / (ρ - 1)) / (p 0 ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1)))) = w := by
  have e0 := aux_ces_mul_rpow_shift hρ (hp 0)
  have e1 := aux_ces_mul_rpow_shift hρ (hp 1)
  rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff (aux_ces_denom_pos ρ hp).ne']
  linear_combination w * e0 + w * e1

/-- (Internal helper, not a book item.) -/
theorem aux_ces_formula_foc {ρ : ℝ} (hρ : ρ ≠ 1) {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k) {w : ℝ}
    (hw : 0 < w) (k : Fin 2) :
    (w * p k ^ (1 / (ρ - 1)) / (p 0 ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1)))) ^ (ρ - 1) =
      (w / (p 0 ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1)))) ^ (ρ - 1) * p k := by
  rw [mul_div_right_comm,
    Real.mul_rpow (div_pos hw (aux_ces_denom_pos ρ hp)).le (Real.rpow_pos_of_pos (hp k) _).le,
    ← Real.rpow_mul (hp k).le, one_div_mul_cancel (sub_ne_zero.mpr hρ), Real.rpow_one]

/-- (Internal helper, not a book item.) -/
theorem aux_ces_iff_of_lt_one {ρ : ℝ} (hρ : ρ ≠ 0) (hρ1 : ρ < 1) {p : Fin 2 → ℝ}
    (hp : ∀ k, 0 < p k) {w : ℝ} (hw : 0 < w) (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) :
    x ∈ walrasianDemand (cesUtility ρ) p w ↔ x ∈ cesDemand ρ p w := by
  have hlam : 0 < (w / (p 0 ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1)))) ^ (ρ - 1) :=
    Real.rpow_pos_of_pos (div_pos hw (aux_ces_denom_pos ρ hp)) _
  obtain ⟨z, hz0, hz1⟩ : ∃ z : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
      z.val 0 = w * p 0 ^ (1 / (ρ - 1)) / (p 0 ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1))) ∧
      z.val 1 = w * p 1 ^ (1 / (ρ - 1)) / (p 0 ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1))) :=
    ⟨auxCesBundle _ _ (aux_ces_formula_pos ρ hp hw 0).le (aux_ces_formula_pos ρ hp hw 1).le,
      rfl, rfl⟩
  have hzpos0 : 0 < z.val 0 := by
    rw [hz0]
    exact aux_ces_formula_pos ρ hp hw 0
  have hzpos1 : 0 < z.val 1 := by
    rw [hz1]
    exact aux_ces_formula_pos ρ hp hw 1
  have hf0 := aux_ces_formula_foc hρ1.ne hp hw 0
  have hf1 := aux_ces_formula_foc hρ1.ne hp hw 1
  rw [← hz0] at hf0
  rw [← hz1] at hf1
  have hzbud : p 0 * z.val 0 + p 1 * z.val 1 = w := by
    rw [hz0, hz1]
    exact aux_ces_formula_budget hρ1.ne hp w
  have hzB : z ∈ Rubinstein.Lecture05.budgetSet p w :=
    (aux_ces_mem_budgetSet_iff p w z).mpr hzbud.le
  have hcore : ∀ y ∈ Rubinstein.Lecture05.budgetSet p w,
      cesUtility ρ y ≤ cesUtility ρ z ∧
        (y.val 0 ≠ z.val 0 ∨ y.val 1 ≠ z.val 1 → cesUtility ρ y < cesUtility ρ z) :=
    fun y hy => aux_cesUtility_le_of_foc hρ hρ1 hlam hzpos0 hzpos1 hf0 hf1 hzbud y
      ((aux_ces_mem_budgetSet_iff p w y).mp hy)
  rw [aux_mem_cesDemand_of_lt_one hρ1, ← hz0, ← hz1]
  constructor
  · rintro ⟨hxB, hxmax⟩
    by_contra hne
    exact absurd (hxmax z hzB) (not_le.mpr ((hcore x hxB).2 (not_and_or.mp hne)))
  · rintro ⟨h0, h1⟩
    rw [(Subtype.ext (funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)) : x = z)]
    exact ⟨hzB, fun y hy => (hcore y hy).1⟩

/-- (Internal helper, not a book item.) -/
theorem aux_ces_iff_one {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k) {w : ℝ} (hw : 0 < w)
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) :
    x ∈ walrasianDemand (cesUtility 1) p w ↔ x ∈ cesDemand 1 p w := by
  have hx0 : 0 ≤ x.val 0 := x.property 0
  have hx1 : 0 ≤ x.val 1 := x.property 1
  rw [aux_mem_cesDemand_one]
  simp only [walrasianDemand, Set.mem_setOf_eq, aux_ces_mem_budgetSet_iff, aux_cesUtility_one]
  constructor
  · rintro ⟨hx, hmax⟩
    rcases le_total (p 0) (p 1) with h | h
    · have hc : w / p 0 + 0 ≤ x.val 0 + x.val 1 :=
        hmax (auxCesBundle (w / p 0) 0 (div_pos hw (hp 0)).le le_rfl) (by
          change p 0 * (w / p 0) + p 1 * 0 ≤ w
          rw [mul_div_cancel₀ _ (hp 0).ne', mul_zero, add_zero])
      obtain ⟨hbud, himp⟩ :=
        aux_ces_budget_eq_of_div_le_add (hp 0) h hx1 hx (by rwa [add_zero] at hc)
      exact ⟨hbud, himp, fun h' => absurd h' (not_lt.mpr h)⟩
    · have hc : 0 + w / p 1 ≤ x.val 0 + x.val 1 :=
        hmax (auxCesBundle 0 (w / p 1) le_rfl (div_pos hw (hp 1)).le) (by
          change p 0 * 0 + p 1 * (w / p 1) ≤ w
          rw [mul_div_cancel₀ _ (hp 1).ne', mul_zero, zero_add])
      obtain ⟨hbud, himp⟩ := aux_ces_budget_eq_of_div_le_add (s := x.val 1) (w := w) (hp 1) h
        hx0 (by linarith) (by linarith)
      exact ⟨by linarith, fun h' => absurd h' (not_lt.mpr h), himp⟩
  · rintro ⟨hbud, h01, h10⟩
    refine ⟨hbud.le, fun y hy => ?_⟩
    rcases le_total (p 0) (p 1) with h | h
    · exact aux_ces_add_le_add_of_budget_eq (hp 0) h hbud h01 (y.property 1) hy
    · have h2 := aux_ces_add_le_add_of_budget_eq (s := x.val 1) (s' := y.val 1) (w := w) (hp 1)
        h (by linarith) h10 (y.property 0) (by linarith)
      linarith

/-- (Internal helper, not a book item.) -/
theorem aux_ces_iff_of_one_lt {ρ : ℝ} (hρ1 : 1 < ρ) {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k)
    {w : ℝ} (hw : 0 < w) (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) :
    x ∈ walrasianDemand (cesUtility ρ) p w ↔ x ∈ cesDemand ρ p w := by
  have hρ0 : ρ ≠ 0 := (zero_lt_one.trans hρ1).ne'
  have hx0 : 0 ≤ x.val 0 := x.property 0
  have hx1 : 0 ≤ x.val 1 := x.property 1
  have hc0 : 0 ≤ w / p 0 := (div_pos hw (hp 0)).le
  have hc1 : 0 ≤ w / p 1 := (div_pos hw (hp 1)).le
  rw [aux_mem_cesDemand_of_one_lt hρ1]
  simp only [walrasianDemand, Set.mem_setOf_eq, aux_ces_mem_budgetSet_iff,
    aux_cesUtility_eq_of_nonneg (zero_lt_one.trans hρ1).le]
  constructor
  · rintro ⟨hx, hmax⟩
    rcases le_total (p 0) (p 1) with h | h
    · have hc : ((w / p 0) ^ ρ + (0 : ℝ) ^ ρ) ^ (1 / ρ) ≤
          (x.val 0 ^ ρ + x.val 1 ^ ρ) ^ (1 / ρ) :=
        hmax (auxCesBundle (w / p 0) 0 hc0 le_rfl) (by
          change p 0 * (w / p 0) + p 1 * 0 ≤ w
          rw [mul_div_cancel₀ _ (hp 0).ne', mul_zero, add_zero])
      rw [aux_ces_rpow_add_zero_rpow hρ0 hc0] at hc
      rcases aux_ces_corner_of_one_lt hρ1 (hp 0) h hw hx0 hx1 hx hc with
        ⟨h0, h1⟩ | ⟨h', h0, h1⟩
      · exact Or.inl ⟨h, h0, h1⟩
      · exact Or.inr ⟨h', h0, h1⟩
    · have hc : ((0 : ℝ) ^ ρ + (w / p 1) ^ ρ) ^ (1 / ρ) ≤
          (x.val 0 ^ ρ + x.val 1 ^ ρ) ^ (1 / ρ) :=
        hmax (auxCesBundle 0 (w / p 1) le_rfl hc1) (by
          change p 0 * 0 + p 1 * (w / p 1) ≤ w
          rw [mul_div_cancel₀ _ (hp 1).ne', mul_zero, zero_add])
      rw [add_comm ((0 : ℝ) ^ ρ), aux_ces_rpow_add_zero_rpow hρ0 hc1, add_comm (x.val 0 ^ ρ)] at hc
      rcases aux_ces_corner_of_one_lt hρ1 (hp 1) h hw hx1 hx0 (by linarith) hc with
        ⟨h1, h0⟩ | ⟨h', h1, h0⟩
      · exact Or.inr ⟨h, h0, h1⟩
      · exact Or.inl ⟨h', h0, h1⟩
  · rintro (⟨h, h0, h1⟩ | ⟨h, h0, h1⟩)
    · refine ⟨?_, fun y hy => ?_⟩
      · rw [h0, h1, mul_div_cancel₀ _ (hp 0).ne', mul_zero, add_zero]
      · rw [h0, h1, aux_ces_rpow_add_zero_rpow hρ0 hc0]
        exact aux_ces_rpow_le_div_of_one_le hρ1.le (hp 0) h (y.property 0) (y.property 1) hy
    · refine ⟨?_, fun y hy => ?_⟩
      · rw [h0, h1, mul_div_cancel₀ _ (hp 1).ne', mul_zero, zero_add]
      · rw [h0, h1, add_comm ((0 : ℝ) ^ ρ), aux_ces_rpow_add_zero_rpow hρ0 hc1,
          add_comm (y.val 0 ^ ρ)]
        exact aux_ces_rpow_le_div_of_one_le hρ1.le (hp 1) h (y.property 1) (y.property 0)
          (by linarith)

/-- **MWG Exercise 3.D.5(a), the Walrasian demand** — MIT 14.121 Problem Set 3, Question 1,
sub-target `T1`. For the CES utility function `cesUtility ρ` at a parameter `ρ ≠ 0`, at prices
`p` with every entry positive and at wealth `w > 0`, a bundle is in the Walrasian demand exactly
when it is in the answer form `cesDemand ρ p w`.

`hρ : ρ ≠ 0` is a condition the printed text does not carry, added here and stated openly: without
it the statement is false — entry `MIT3-P1-T1`, the `hρ` row.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P1-T1`; the class `ρ` ranges over is the election disclosed at that entry's `ρ` row. -/
theorem mem_walrasianDemand_cesUtility_iff_mem_cesDemand (ρ : ℝ) (hρ : ρ ≠ 0)
    (p : Fin 2 → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w)
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) :
    x ∈ walrasianDemand (cesUtility ρ) p w ↔ x ∈ cesDemand ρ p w := by
  rcases lt_trichotomy ρ 1 with h1 | rfl | h1
  · exact aux_ces_iff_of_lt_one hρ h1 hp hw x
  · exact aux_ces_iff_one hp hw x
  · exact aux_ces_iff_of_one_lt h1 hp hw x

end Exams.MIT14121.PS3
