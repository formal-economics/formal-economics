/-
`exams/pdf/mit-14121/MIT14121-PS5.pdf` (sha256 `2404d780…`) — MIT 14.121 Problem Set 5,
Question 2, sub-part (d): the amount a consumer will pay to avoid being deprived of a good, with
and without a second good available. Externally authored problem set; not a Rubinstein book item.
-/

import Exams.MIT14121.Substitutes

namespace Exams.MIT14121.PS5

/-- **The amount paid to avoid being deprived of good `t`, at the level `ū`**, with the goods of
`Z` unavailable: `W = e' - e`, where `e` is the least expenditure `∑ k, p k * x.val k` over the
bundles `x` with `ū ≤ u x` and `x.val k = 0` at every good `k` of `Z`, and `e'` is the least
expenditure over those bundles with also `x.val t = 0` (Mathlib's `IsLeast`).

READING: OURS — p. 1 prints only the question and no formula; R is ours, not the source's.

Printed text: `ledger/exam-reference/MIT14121-PS5.md`, entry `MIT5-P2-T5`, the
`— (our reading R) —` row. -/
def IsDeprivationPaymentAtLevel {L : ℕ} (u : ↥(Rubinstein.Lecture04.nonnegOrthant L) → ℝ)
    (p : Fin L → ℝ) (ū : ℝ) (Z : Set (Fin L)) (t : Fin L) (W : ℝ) : Prop :=
  ∃ e e' : ℝ,
    IsLeast ((fun x : ↥(Rubinstein.Lecture04.nonnegOrthant L) => ∑ k, p k * x.val k) ''
      {x | ū ≤ u x ∧ ∀ k ∈ Z, x.val k = 0}) e ∧
    IsLeast ((fun x : ↥(Rubinstein.Lecture04.nonnegOrthant L) => ∑ k, p k * x.val k) ''
      {x | ū ≤ u x ∧ ∀ k ∈ insert t Z, x.val k = 0}) e' ∧
    W = e' - e

/-- **The amount paid to avoid being deprived of good `t`, at the wealth `w`**, with the goods of
`Z` unavailable: `A` is the greatest real `a` (Mathlib's `IsGreatest`) such that the greatest
utility `v₁` over the bundles of `Rubinstein.Lecture05.budgetSet p (w - a)` with `x.val k = 0`
at every good `k` of `Z`, and the greatest utility `v₀` over the bundles of
`Rubinstein.Lecture05.budgetSet p w` with also `x.val t = 0`, both exist and satisfy `v₀ ≤ v₁`.

READING: OURS — p. 1 prints only the question and no formula; R is ours, not the source's.

Printed text: `ledger/exam-reference/MIT14121-PS5.md`, entry `MIT5-P2-T5-w`, the
`— (our reading R) —` row. -/
def IsDeprivationPaymentAtWealth {L : ℕ} (u : ↥(Rubinstein.Lecture04.nonnegOrthant L) → ℝ)
    (p : Fin L → ℝ) (w : ℝ) (Z : Set (Fin L)) (t : Fin L) (A : ℝ) : Prop :=
  IsGreatest {a : ℝ | ∃ v₁ v₀ : ℝ,
    IsGreatest (u '' {x | x ∈ Rubinstein.Lecture05.budgetSet p (w - a) ∧
      ∀ k ∈ Z, x.val k = 0}) v₁ ∧
    IsGreatest (u '' {x | x ∈ Rubinstein.Lecture05.budgetSet p w ∧
      ∀ k ∈ insert t Z, x.val k = 0}) v₀ ∧
    v₀ ≤ v₁} A

/-- (Internal helper, not a book item.) -/
noncomputable def aux_depr_u (x : ↥(Rubinstein.Lecture04.nonnegOrthant 3)) : ℝ :=
  if x.val 1 = 0 then Real.sqrt (x.val 2)
  else Real.sqrt (x.val 0) + Real.sqrt (x.val 1) + Real.sqrt (x.val 2)

/-- (Internal helper, not a book item.) -/
theorem aux_depr_u_le (x : ↥(Rubinstein.Lecture04.nonnegOrthant 3)) :
    aux_depr_u x ≤ Real.sqrt (x.val 0) + Real.sqrt (x.val 1) + Real.sqrt (x.val 2) := by
  unfold aux_depr_u; split_ifs with h
  · have := Real.sqrt_nonneg (x.val 0); have := Real.sqrt_nonneg (x.val 1); linarith
  · exact le_rfl

/-- (Internal helper, not a book item.) -/
noncomputable def aux_depr_S (q : Fin 3 → ℝ) : ℝ := 1 / q 0 + 1 / q 1 + 1 / q 2

/-- (Internal helper, not a book item.) -/
noncomputable def aux_depr_hb (q : Fin 3 → ℝ) (v : ℝ) : ↥(Rubinstein.Lecture04.nonnegOrthant 3) :=
  if 0 < v then ⟨fun k => v ^ 2 / (q k ^ 2 * aux_depr_S q ^ 2), fun k => by positivity⟩
  else ⟨0, fun _ => le_rfl⟩

/-- (Internal helper, not a book item.) -/
theorem aux_depr_cost3 (q : Fin 3 → ℝ) (x : ↥(Rubinstein.Lecture04.nonnegOrthant 3)) :
    ∑ k, q k * x.val k = q 0 * x.val 0 + q 1 * x.val 1 + q 2 * x.val 2 := by
  simp [Fin.sum_univ_three]

/-- (Internal helper, not a book item.) -/
theorem aux_depr_S_pos (q : Fin 3 → ℝ) (hq : ∀ k, 0 < q k) : 0 < aux_depr_S q := by
  unfold aux_depr_S; have := hq 0; have := hq 1; have := hq 2; positivity

/-- (Internal helper, not a book item.) -/
theorem aux_depr_key (q : Fin 3 → ℝ) (hq : ∀ k, 0 < q k) (v a0 a1 a2 : ℝ) :
    q 0 * a0 ^ 2 + q 1 * a1 ^ 2 + q 2 * a2 ^ 2 - v ^ 2 / aux_depr_S q =
      q 0 * (a0 - v / aux_depr_S q / q 0) ^ 2 + q 1 * (a1 - v / aux_depr_S q / q 1) ^ 2 +
        q 2 * (a2 - v / aux_depr_S q / q 2) ^ 2 +
          2 * (v / aux_depr_S q) * (a0 + a1 + a2 - v) := by
  have h0 := (hq 0).ne'; have h1 := (hq 1).ne'; have h2 := (hq 2).ne'
  have hS := (aux_depr_S_pos q hq).ne'
  have hSdef : aux_depr_S q * (q 0 * q 1 * q 2) = q 1 * q 2 + q 0 * q 2 + q 0 * q 1 := by
    unfold aux_depr_S; field_simp
  field_simp
  linear_combination v ^ 2 * hSdef

/-- (Internal helper, not a book item.) -/
theorem aux_depr_sqrt_div_eq (q : Fin 3 → ℝ) (hq : ∀ k, 0 < q k) (v : ℝ) (hv : 0 < v)
    (k : Fin 3) :
    Real.sqrt (v ^ 2 / (q k ^ 2 * aux_depr_S q ^ 2)) = v / aux_depr_S q / q k := by
  have hS := aux_depr_S_pos q hq; have := hq k
  rw [show v ^ 2 / (q k ^ 2 * aux_depr_S q ^ 2) = (v / aux_depr_S q / q k) ^ 2 by field_simp]
  exact Real.sqrt_sq (by positivity)

/-- (Internal helper, not a book item.) -/
theorem aux_depr_u_hb (q : Fin 3 → ℝ) (hq : ∀ k, 0 < q k) (v : ℝ) (hv : 0 < v) :
    aux_depr_u (aux_depr_hb q v) = v := by
  have hS := aux_depr_S_pos q hq
  have h1 : (aux_depr_hb q v).val 1 ≠ 0 := by
    simp only [aux_depr_hb, if_pos hv]; have := hq 1; positivity
  unfold aux_depr_u; rw [if_neg h1]
  simp only [aux_depr_hb, if_pos hv]
  rw [aux_depr_sqrt_div_eq q hq v hv 0, aux_depr_sqrt_div_eq q hq v hv 1,
    aux_depr_sqrt_div_eq q hq v hv 2]
  have h0 := (hq 0).ne'; have h1' := (hq 1).ne'; have h2 := (hq 2).ne'
  have hSdef : aux_depr_S q = 1 / q 0 + 1 / q 1 + 1 / q 2 := rfl
  field_simp
  rw [hSdef]; field_simp

/-- (Internal helper, not a book item.) -/
theorem aux_depr_cost_hb (q : Fin 3 → ℝ) (hq : ∀ k, 0 < q k) (v : ℝ) (hv : 0 < v) :
    ∑ k, q k * (aux_depr_hb q v).val k = v ^ 2 / aux_depr_S q := by
  rw [aux_depr_cost3]; simp only [aux_depr_hb, if_pos hv]
  have h0 := (hq 0).ne'; have h1' := (hq 1).ne'; have h2 := (hq 2).ne'
  have hS := (aux_depr_S_pos q hq).ne'
  have hSdef : aux_depr_S q = 1 / q 0 + 1 / q 1 + 1 / q 2 := rfl
  field_simp
  rw [hSdef]; field_simp

/-- (Internal helper, not a book item.) -/
theorem aux_depr_lower (q : Fin 3 → ℝ) (hq : ∀ k, 0 < q k) (v : ℝ) (hv : 0 < v)
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 3)) (hx : v ≤ aux_depr_u x) :
    v ^ 2 / aux_depr_S q ≤ ∑ k, q k * x.val k ∧
      (∑ k, q k * x.val k ≤ v ^ 2 / aux_depr_S q → x = aux_depr_hb q v) := by
  have hS := aux_depr_S_pos q hq
  have hu := hx.trans (aux_depr_u_le x)
  set a0 := Real.sqrt (x.val 0); set a1 := Real.sqrt (x.val 1); set a2 := Real.sqrt (x.val 2)
  have e0 : x.val 0 = a0 ^ 2 := (Real.sq_sqrt (x.2 0)).symm
  have e1 : x.val 1 = a1 ^ 2 := (Real.sq_sqrt (x.2 1)).symm
  have e2 : x.val 2 = a2 ^ 2 := (Real.sq_sqrt (x.2 2)).symm
  have K := aux_depr_key q hq v a0 a1 a2
  rw [aux_depr_cost3, e0, e1, e2]
  have t0 : 0 ≤ q 0 * (a0 - v / aux_depr_S q / q 0) ^ 2 := mul_nonneg (hq 0).le (sq_nonneg _)
  have t1 : 0 ≤ q 1 * (a1 - v / aux_depr_S q / q 1) ^ 2 := mul_nonneg (hq 1).le (sq_nonneg _)
  have t2 : 0 ≤ q 2 * (a2 - v / aux_depr_S q / q 2) ^ 2 := mul_nonneg (hq 2).le (sq_nonneg _)
  have t3 : 0 ≤ 2 * (v / aux_depr_S q) * (a0 + a1 + a2 - v) := by
    apply mul_nonneg (by positivity); linarith
  refine ⟨by linarith, fun hle => ?_⟩
  have z : ∀ k : Fin 3, q k * (Real.sqrt (x.val k) - v / aux_depr_S q / q k) ^ 2 = 0 →
      x.val k = v ^ 2 / (q k ^ 2 * aux_depr_S q ^ 2) := by
    intro k hk
    have hk' : Real.sqrt (x.val k) = v / aux_depr_S q / q k := by
      have := (mul_eq_zero.mp hk).resolve_left (hq k).ne'
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      linarith
    rw [← Real.sq_sqrt (x.2 k), hk']; have := hq k; field_simp
  apply Subtype.ext; funext k
  simp only [aux_depr_hb, if_pos hv]
  fin_cases k
  · exact z 0 (by linarith)
  · exact z 1 (by linarith)
  · exact z 2 (by linarith)

/-- (Internal helper, not a book item.) -/
theorem aux_depr_cost_nonneg (q : Fin 3 → ℝ) (hq : ∀ k, 0 < q k)
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 3)) : 0 ≤ ∑ k, q k * x.val k := by
  rw [aux_depr_cost3]
  have := mul_nonneg (hq 0).le (x.2 0); have := mul_nonneg (hq 1).le (x.2 1)
  have := mul_nonneg (hq 2).le (x.2 2); linarith

/-- (Internal helper, not a book item.) -/
theorem aux_depr_demand (q : Fin 3 → ℝ) (hq : ∀ k, 0 < q k) (v : ℝ)
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 3)) :
    IsHicksianDemand aux_depr_u q v x ↔ x = aux_depr_hb q v := by
  unfold IsHicksianDemand
  rw [isMinOn_iff]
  by_cases hv : 0 < v
  · constructor
    · rintro ⟨hx, hmin⟩
      have h := hmin (aux_depr_hb q v) (show v ≤ aux_depr_u (aux_depr_hb q v) from
        (aux_depr_u_hb q hq v hv).ge)
      rw [aux_depr_cost_hb q hq v hv] at h
      exact (aux_depr_lower q hq v hv x hx).2 h
    · rintro rfl
      refine ⟨(aux_depr_u_hb q hq v hv).ge, fun y hy => ?_⟩
      rw [aux_depr_cost_hb q hq v hv]; exact (aux_depr_lower q hq v hv y hy).1
  · have hb0 : aux_depr_hb q v = ⟨0, fun _ => le_rfl⟩ := by simp only [aux_depr_hb, if_neg hv]
    have u0 : aux_depr_u ⟨0, fun _ => le_rfl⟩ = 0 := by simp [aux_depr_u]
    rw [hb0]
    constructor
    · rintro ⟨hx, hmin⟩
      have h := hmin ⟨0, fun _ => le_rfl⟩
        (show v ≤ aux_depr_u ⟨0, fun _ => le_rfl⟩ by rw [u0]; linarith)
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
      rw [aux_depr_cost3] at h
      have := mul_nonneg (hq 0).le (x.2 0); have := mul_nonneg (hq 1).le (x.2 1)
      have := mul_nonneg (hq 2).le (x.2 2)
      apply Subtype.ext; funext k
      fin_cases k
      · change x.val 0 = 0; nlinarith [hq 0, x.2 0]
      · change x.val 1 = 0; nlinarith [hq 1, x.2 1]
      · change x.val 2 = 0; nlinarith [hq 2, x.2 2]
    · rintro rfl
      refine ⟨by rw [u0]; linarith, fun y _ => ?_⟩
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      exact aux_depr_cost_nonneg q hq y

open Filter Topology in
/-- (Internal helper, not a book item.) -/
theorem aux_depr_hasDerivAt_inv {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun r : ℝ => r⁻¹) (-(a ^ 2)⁻¹) a := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hm : 0 < min (a / 2) (c * a ^ 3 / 2) := lt_min (by positivity) (by positivity)
  filter_upwards [Metric.ball_mem_nhds a hm] with r hr
  rw [Metric.mem_ball, Real.dist_eq, lt_min_iff] at hr
  obtain ⟨h1, h2⟩ := hr
  have hr0 : a / 2 < r := by have := (abs_lt.mp h1).1; linarith
  have hrpos : 0 < r := by linarith
  have key : r⁻¹ - a⁻¹ - (r - a) • (-(a ^ 2)⁻¹) = (r - a) ^ 2 / (a ^ 2 * r) := by
    rw [smul_eq_mul]; field_simp; ring
  rw [key, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < a ^ 2 * r),
    div_le_iff₀ (by positivity), abs_pow]
  have hab := abs_nonneg (r - a)
  have : c * a ^ 3 / 2 ≤ c * a ^ 2 * r := by
    have : a ^ 3 / 2 ≤ a ^ 2 * r := by nlinarith [sq_nonneg a]
    nlinarith
  nlinarith

/-- (Internal helper, not a book item.) -/
theorem aux_depr_hH : ∀ q : Fin 3 → ℝ, (∀ k, 0 < q k) → ∀ v : ℝ,
    AreSubstitutes (fun q' : Fin 3 → ℝ => {x | IsHicksianDemand aux_depr_u q' v x}) q 0 1 := by
  intro q hq v
  refine ⟨fun r => aux_depr_hb (Function.update q 1 r) v, ⟨q 1, hq 1, fun r hr => ?_⟩, ?_⟩
  · have hr' : 0 < r := by have := (abs_lt.mp hr).1; linarith
    have hpos : ∀ k, 0 < Function.update q 1 r k := by
      intro k; fin_cases k
      · simp [Function.update, hq 0]
      · simp [hr']
      · simp [Function.update, hq 2]
    ext x; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    exact aux_depr_demand _ hpos v x
  · by_cases hv : 0 < v
    · set A := 1 / q 0 + 1 / q 2 with hAdef
      have hfun : (fun r => (aux_depr_hb (Function.update q 1 r) v).val 0) =
          fun r => v ^ 2 * (q 0 ^ 2 * ((A + r⁻¹) * (A + r⁻¹)))⁻¹ := by
        funext r
        have e0 : Function.update q 1 r 0 = q 0 := Function.update_of_ne (by decide) _ _
        have e1 : Function.update q 1 r 1 = r := Function.update_self _ _ _
        have e2 : Function.update q 1 r 2 = q 2 := Function.update_of_ne (by decide) _ _
        simp only [aux_depr_hb, if_pos hv, aux_depr_S, e0, e1, e2, A]
        rw [div_eq_mul_inv]; congr 2; ring
      rw [hfun]
      have hq0 := hq 0; have hq1 := hq 1; have hq2 := hq 2
      have hA : 0 < A := by positivity
      have hg : HasDerivAt (fun r : ℝ => A + r⁻¹) (-((q 1) ^ 2)⁻¹) (q 1) :=
        (aux_depr_hasDerivAt_inv hq1).const_add A
      have hh := (hg.mul hg).const_mul (q 0 ^ 2)
      have hpos : 0 < q 0 ^ 2 * ((A + (q 1)⁻¹) * (A + (q 1)⁻¹)) := by positivity
      have hd := ((aux_depr_hasDerivAt_inv hpos).comp (q 1) hh).const_mul (v ^ 2)
      refine ⟨_, hd, ?_⟩
      have : 0 < A + (q 1)⁻¹ := by positivity
      have e : v ^ 2 * (-((q 0 ^ 2 * ((A + (q 1)⁻¹) * (A + (q 1)⁻¹))) ^ 2)⁻¹ *
          (q 0 ^ 2 * (-((q 1) ^ 2)⁻¹ * (A + (q 1)⁻¹) + (A + (q 1)⁻¹) * -((q 1) ^ 2)⁻¹))) =
          v ^ 2 * ((q 0 ^ 2 * ((A + (q 1)⁻¹) * (A + (q 1)⁻¹))) ^ 2)⁻¹ *
            (q 0 ^ 2 * (2 * (A + (q 1)⁻¹) * ((q 1) ^ 2)⁻¹)) := by ring
      rw [e]; positivity
    · have hfun : (fun r => (aux_depr_hb (Function.update q 1 r) v).val 0) = fun _ => 0 := by
        funext r; simp only [aux_depr_hb, if_neg hv]; rfl
      rw [hfun]
      exact ⟨0, hasDerivAt_const _ _, le_rfl⟩

/-- (Internal helper, not a book item.) -/
def aux_depr_p : Fin 3 → ℝ := fun _ => 1

/-- (Internal helper, not a book item.) -/
def aux_depr_mk (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ↥(Rubinstein.Lecture04.nonnegOrthant 3) :=
  ⟨![a, b, c], by intro k; fin_cases k <;> simpa⟩

/-- (Internal helper, not a book item.) -/
theorem aux_depr_cost_eq (x : ↥(Rubinstein.Lecture04.nonnegOrthant 3)) :
    ∑ k, aux_depr_p k * x.val k = x.val 0 + x.val 1 + x.val 2 := by
  simp [aux_depr_p, Fin.sum_univ_three]

/-- (Internal helper, not a book item.) -/
theorem aux_depr_sq_of (x : ↥(Rubinstein.Lecture04.nonnegOrthant 3)) (k : Fin 3) :
    Real.sqrt (x.val k) ^ 2 = x.val k :=
  Real.sq_sqrt (x.2 k)

/-- (Internal helper, not a book item.) -/
theorem aux_depr_e_full :
    IsLeast ((fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 3) => ∑ k, aux_depr_p k * x.val k) ''
      {x | (1 : ℝ) ≤ aux_depr_u x ∧ ∀ k ∈ (∅ : Set (Fin 3)), x.val k = 0}) (1 / 3) := by
  constructor
  · refine ⟨aux_depr_mk (1/9) (1/9) (1/9) (by norm_num) (by norm_num) (by norm_num),
      ⟨?_, by simp⟩, ?_⟩
    · have h3 : Real.sqrt (1/9 : ℝ) = 1/3 := by
        rw [show (1/9 : ℝ) = (1/3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have e : aux_depr_u (aux_depr_mk (1/9) (1/9) (1/9) (by norm_num) (by norm_num)
          (by norm_num)) = Real.sqrt (1/9) + Real.sqrt (1/9) + Real.sqrt (1/9) := by
        simp [aux_depr_u, aux_depr_mk]
      rw [e, h3]; norm_num
    · beta_reduce; rw [aux_depr_cost_eq]; simp [aux_depr_mk]; norm_num
  · rintro _ ⟨x, ⟨hx, -⟩, rfl⟩
    beta_reduce; rw [aux_depr_cost_eq]
    have h := hx.trans (aux_depr_u_le x)
    have a0 := Real.sqrt_nonneg (x.val 0); have a1 := Real.sqrt_nonneg (x.val 1)
    have a2 := Real.sqrt_nonneg (x.val 2)
    rw [← aux_depr_sq_of x 0, ← aux_depr_sq_of x 1, ← aux_depr_sq_of x 2]
    nlinarith [sq_nonneg (Real.sqrt (x.val 0) - Real.sqrt (x.val 1)),
      sq_nonneg (Real.sqrt (x.val 1) - Real.sqrt (x.val 2)),
      sq_nonneg (Real.sqrt (x.val 0) - Real.sqrt (x.val 2))]

/-- (Internal helper, not a book item.) -/
theorem aux_depr_e_noTea :
    IsLeast ((fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 3) => ∑ k, aux_depr_p k * x.val k) ''
      {x | (1 : ℝ) ≤ aux_depr_u x ∧ ∀ k ∈ insert (1 : Fin 3) (∅ : Set (Fin 3)), x.val k = 0})
      1 := by
  constructor
  · refine ⟨aux_depr_mk 0 0 1 le_rfl le_rfl (by norm_num), ⟨?_, ?_⟩, ?_⟩
    · simp [aux_depr_u, aux_depr_mk]
    · intro k hk
      simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hk
      subst hk; simp [aux_depr_mk]
    · beta_reduce; rw [aux_depr_cost_eq]; simp [aux_depr_mk]
  · rintro _ ⟨x, ⟨hx, hz⟩, rfl⟩
    beta_reduce; rw [aux_depr_cost_eq]
    have h1 : x.val 1 = 0 := hz 1 (by simp)
    have hu : aux_depr_u x = Real.sqrt (x.val 2) := by simp [aux_depr_u, h1]
    rw [hu] at hx
    have h2 : 1 ≤ x.val 2 := by
      nlinarith [aux_depr_sq_of x 2, Real.sqrt_nonneg (x.val 2)]
    linarith [x.2 0]

/-- (Internal helper, not a book item.) -/
theorem aux_depr_e_noCoffee :
    IsLeast ((fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 3) => ∑ k, aux_depr_p k * x.val k) ''
      {x | (1 : ℝ) ≤ aux_depr_u x ∧ ∀ k ∈ ({0} : Set (Fin 3)), x.val k = 0}) (1 / 2) := by
  constructor
  · refine ⟨aux_depr_mk 0 (1/4) (1/4) le_rfl (by norm_num) (by norm_num), ⟨?_, ?_⟩, ?_⟩
    · have h4 : Real.sqrt (1/4 : ℝ) = 1/2 := by
        rw [show (1/4 : ℝ) = (1/2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have e : aux_depr_u (aux_depr_mk 0 (1/4) (1/4) le_rfl (by norm_num) (by norm_num)) =
          Real.sqrt 0 + Real.sqrt (1/4) + Real.sqrt (1/4) := by
        simp [aux_depr_u, aux_depr_mk]
      rw [e, h4]; norm_num
    · intro k hk; rw [Set.mem_singleton_iff] at hk; subst hk; simp [aux_depr_mk]
    · beta_reduce; rw [aux_depr_cost_eq]; simp [aux_depr_mk]; norm_num
  · rintro _ ⟨x, ⟨hx, hz⟩, rfl⟩
    beta_reduce; rw [aux_depr_cost_eq]
    have h0 : x.val 0 = 0 := hz 0 (by simp)
    have h := hx.trans (aux_depr_u_le x)
    rw [h0, Real.sqrt_zero] at h
    have a1 := Real.sqrt_nonneg (x.val 1); have a2 := Real.sqrt_nonneg (x.val 2)
    rw [h0, ← aux_depr_sq_of x 1, ← aux_depr_sq_of x 2]
    nlinarith [sq_nonneg (Real.sqrt (x.val 1) - Real.sqrt (x.val 2))]

/-- (Internal helper, not a book item.) -/
theorem aux_depr_e_neither :
    IsLeast ((fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 3) => ∑ k, aux_depr_p k * x.val k) ''
      {x | (1 : ℝ) ≤ aux_depr_u x ∧ ∀ k ∈ insert (1 : Fin 3) ({0} : Set (Fin 3)), x.val k = 0})
      1 := by
  constructor
  · refine ⟨aux_depr_mk 0 0 1 le_rfl le_rfl (by norm_num), ⟨?_, ?_⟩, ?_⟩
    · simp [aux_depr_u, aux_depr_mk]
    · intro k hk
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
      rcases hk with rfl | rfl <;> simp [aux_depr_mk]
    · beta_reduce; rw [aux_depr_cost_eq]; simp [aux_depr_mk]
  · rintro _ ⟨x, ⟨hx, hz⟩, rfl⟩
    beta_reduce; rw [aux_depr_cost_eq]
    have h1 : x.val 1 = 0 := hz 1 (by simp)
    have hu : aux_depr_u x = Real.sqrt (x.val 2) := by simp [aux_depr_u, h1]
    rw [hu] at hx
    have h2 : 1 ≤ x.val 2 := by nlinarith [aux_depr_sq_of x 2, Real.sqrt_nonneg (x.val 2)]
    linarith [x.2 0]

/-- (Internal helper, not a book item.) -/
theorem aux_depr_W₁ : IsDeprivationPaymentAtLevel aux_depr_u aux_depr_p 1 ∅ 1 (2 / 3) :=
  ⟨1 / 3, 1, aux_depr_e_full, aux_depr_e_noTea, by norm_num⟩

/-- (Internal helper, not a book item.) -/
theorem aux_depr_W₀ : IsDeprivationPaymentAtLevel aux_depr_u aux_depr_p 1 {0} 1 (1 / 2) :=
  ⟨1 / 2, 1, aux_depr_e_noCoffee, aux_depr_e_neither, by norm_num⟩

/-- **MIT5-P2-T5.** It is not the case that, for every utility function `u` and every two goods
`c` and `t` substitutes at every price vector with every price positive and every level, the
amount `IsDeprivationPaymentAtLevel` paid at a price vector `p` and a level `ū` to avoid being
deprived of `t` with `c` available is at most that amount with `c` unavailable.

**Added condition, stated openly:** in the premise that `c` and `t` are substitutes, the
antecedent `∀ k, 0 < q k`, which confines the price vectors of *all (p, u)* to those with every
price positive — a condition the printed sub-part does not carry; without it the statement is
false — entry `MIT5-P2-T5`, its `hH` row, `BOOK-ISSUE`.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS5.md`, entry
`MIT5-P2-T5`; the elections of this rendering are disclosed at that entry's rows. -/
theorem not_forall_deprivationPaymentAtLevel_le_of_areSubstitutes :
    ¬ (∀ {L : ℕ} (u : ↥(Rubinstein.Lecture04.nonnegOrthant L) → ℝ) (c t : Fin L), c ≠ t →
      (∀ q : Fin L → ℝ, (∀ k, 0 < q k) → ∀ v : ℝ,
        AreSubstitutes (fun q' : Fin L → ℝ => {x | IsHicksianDemand u q' v x}) q c t) →
      ∀ (p : Fin L → ℝ) (ū W₁ W₀ : ℝ),
        IsDeprivationPaymentAtLevel u p ū ∅ t W₁ →
        IsDeprivationPaymentAtLevel u p ū {c} t W₀ → W₁ ≤ W₀) :=
  fun h => by
    have := h aux_depr_u 0 1 (by decide) aux_depr_hH aux_depr_p 1 (2 / 3) (1 / 2)
      aux_depr_W₁ aux_depr_W₀
    norm_num at this

/-- (Internal helper, not a book item.) -/
theorem aux_deprW_sqrt_ninth : Real.sqrt (1 / 9 : ℝ) = 1 / 3 := by
  rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- (Internal helper, not a book item.) -/
theorem aux_deprW_sqrt_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- (Internal helper, not a book item.) -/
theorem aux_deprW_noTea_great (Z : Set (Fin 3)) (hZ : Z ⊆ {0}) :
    IsGreatest (aux_depr_u '' {x | x ∈ Rubinstein.Lecture05.budgetSet aux_depr_p 1 ∧
      ∀ k ∈ insert (1 : Fin 3) Z, x.val k = 0}) 1 := by
  constructor
  · refine ⟨aux_depr_mk 0 0 1 le_rfl le_rfl (by norm_num), ⟨?_, ?_⟩, ?_⟩
    · change ∑ k, aux_depr_p k * _ ≤ _
      rw [aux_depr_cost_eq]; simp [aux_depr_mk]
    · intro k hk
      rcases Set.mem_insert_iff.mp hk with rfl | hk
      · simp [aux_depr_mk]
      · have h := hZ hk
        rw [Set.mem_singleton_iff] at h
        subst h
        simp [aux_depr_mk]
    · simp [aux_depr_u, aux_depr_mk]
  · rintro _ ⟨x, ⟨hb, hz⟩, rfl⟩
    have hb' : ∑ k, aux_depr_p k * x.val k ≤ 1 := hb
    rw [aux_depr_cost_eq] at hb'
    have h1 : x.val 1 = 0 := hz 1 (by simp)
    have hu : aux_depr_u x = Real.sqrt (x.val 2) := by simp [aux_depr_u, h1]
    rw [hu]
    exact Real.sqrt_le_one.mpr (by linarith [x.2 0, x.2 1])

/-- (Internal helper, not a book item.) -/
theorem aux_deprW_A₁ : IsDeprivationPaymentAtWealth aux_depr_u aux_depr_p 1 ∅ 1 (2 / 3) := by
  constructor
  · refine ⟨1, 1, ?_, aux_deprW_noTea_great ∅ (by simp), le_rfl⟩
    constructor
    · refine ⟨aux_depr_mk (1 / 9) (1 / 9) (1 / 9) (by norm_num) (by norm_num) (by norm_num),
        ⟨?_, by simp⟩, ?_⟩
      · change ∑ k, aux_depr_p k * _ ≤ _
        rw [aux_depr_cost_eq]; simp [aux_depr_mk]; norm_num
      · have e : aux_depr_u (aux_depr_mk (1 / 9) (1 / 9) (1 / 9) (by norm_num) (by norm_num)
            (by norm_num)) = Real.sqrt (1 / 9) + Real.sqrt (1 / 9) + Real.sqrt (1 / 9) := by
          simp [aux_depr_u, aux_depr_mk]
        rw [e, aux_deprW_sqrt_ninth]; norm_num
    · rintro _ ⟨x, ⟨hb, -⟩, rfl⟩
      have hb' : ∑ k, aux_depr_p k * x.val k ≤ 1 - 2 / 3 := hb
      rw [aux_depr_cost_eq] at hb'
      have h := aux_depr_u_le x
      have a0 := Real.sqrt_nonneg (x.val 0)
      have a1 := Real.sqrt_nonneg (x.val 1)
      have a2 := Real.sqrt_nonneg (x.val 2)
      rw [← aux_depr_sq_of x 0, ← aux_depr_sq_of x 1, ← aux_depr_sq_of x 2] at hb'
      nlinarith [sq_nonneg (Real.sqrt (x.val 0) - Real.sqrt (x.val 1)),
        sq_nonneg (Real.sqrt (x.val 1) - Real.sqrt (x.val 2)),
        sq_nonneg (Real.sqrt (x.val 0) - Real.sqrt (x.val 2)),
        sq_nonneg (Real.sqrt (x.val 0) + Real.sqrt (x.val 1) + Real.sqrt (x.val 2) - 1)]
  · rintro a ⟨v₁, v₀, ⟨⟨x, ⟨hb, -⟩, rfl⟩, -⟩, h₀, hle⟩
    have hv0 : 1 ≤ v₀ := h₀.2 (aux_deprW_noTea_great ∅ (by simp)).1
    have hb' : ∑ k, aux_depr_p k * x.val k ≤ 1 - a := hb
    rw [aux_depr_cost_eq] at hb'
    have h := aux_depr_u_le x
    have a0 := Real.sqrt_nonneg (x.val 0)
    have a1 := Real.sqrt_nonneg (x.val 1)
    have a2 := Real.sqrt_nonneg (x.val 2)
    rw [← aux_depr_sq_of x 0, ← aux_depr_sq_of x 1, ← aux_depr_sq_of x 2] at hb'
    nlinarith [sq_nonneg (Real.sqrt (x.val 0) - Real.sqrt (x.val 1)),
      sq_nonneg (Real.sqrt (x.val 1) - Real.sqrt (x.val 2)),
      sq_nonneg (Real.sqrt (x.val 0) - Real.sqrt (x.val 2))]

/-- (Internal helper, not a book item.) -/
theorem aux_deprW_A₀ : IsDeprivationPaymentAtWealth aux_depr_u aux_depr_p 1 {0} 1 (1 / 2) := by
  constructor
  · refine ⟨1, 1, ?_, aux_deprW_noTea_great {0} le_rfl, le_rfl⟩
    constructor
    · refine ⟨aux_depr_mk 0 (1 / 4) (1 / 4) le_rfl (by norm_num) (by norm_num), ⟨?_, ?_⟩, ?_⟩
      · change ∑ k, aux_depr_p k * _ ≤ _
        rw [aux_depr_cost_eq]; simp [aux_depr_mk]; norm_num
      · intro k hk
        rw [Set.mem_singleton_iff] at hk
        subst hk
        simp [aux_depr_mk]
      · have e : aux_depr_u (aux_depr_mk 0 (1 / 4) (1 / 4) le_rfl (by norm_num) (by norm_num)) =
            Real.sqrt 0 + Real.sqrt (1 / 4) + Real.sqrt (1 / 4) := by
          simp [aux_depr_u, aux_depr_mk]
        rw [e, aux_deprW_sqrt_quarter]; norm_num
    · rintro _ ⟨x, ⟨hb, hz⟩, rfl⟩
      have hb' : ∑ k, aux_depr_p k * x.val k ≤ 1 - 1 / 2 := hb
      rw [aux_depr_cost_eq] at hb'
      have h0 : x.val 0 = 0 := hz 0 (by simp)
      have h := aux_depr_u_le x
      rw [h0, Real.sqrt_zero] at h
      have a1 := Real.sqrt_nonneg (x.val 1)
      have a2 := Real.sqrt_nonneg (x.val 2)
      rw [h0, ← aux_depr_sq_of x 1, ← aux_depr_sq_of x 2] at hb'
      nlinarith [sq_nonneg (Real.sqrt (x.val 1) - Real.sqrt (x.val 2)),
        sq_nonneg (Real.sqrt (x.val 1) + Real.sqrt (x.val 2) - 1)]
  · rintro a ⟨v₁, v₀, ⟨⟨x, ⟨hb, hz⟩, rfl⟩, -⟩, h₀, hle⟩
    have hv0 : 1 ≤ v₀ := h₀.2 (aux_deprW_noTea_great {0} le_rfl).1
    have hb' : ∑ k, aux_depr_p k * x.val k ≤ 1 - a := hb
    rw [aux_depr_cost_eq] at hb'
    have h0 : x.val 0 = 0 := hz 0 (by simp)
    have h := aux_depr_u_le x
    rw [h0, Real.sqrt_zero] at h
    have a1 := Real.sqrt_nonneg (x.val 1)
    have a2 := Real.sqrt_nonneg (x.val 2)
    rw [h0, ← aux_depr_sq_of x 1, ← aux_depr_sq_of x 2] at hb'
    nlinarith [sq_nonneg (Real.sqrt (x.val 1) - Real.sqrt (x.val 2))]

/-- **MIT5-P2-T5-w.** It is not the case that, for every utility function `u` and every two goods
`c` and `t` substitutes at every price vector with every price positive and every level, the
amount `IsDeprivationPaymentAtWealth` paid at a price vector `p` and a wealth `w` to avoid being
deprived of `t` with `c` available is at most that amount with `c` unavailable.

**Added condition, stated openly:** in the premise that `c` and `t` are substitutes, the
antecedent `∀ k, 0 < q k`, which confines the price vectors of *all (p, u)* to those with every
price positive — a condition the printed sub-part does not carry; without it the statement is
false — entry `MIT5-P2-T5-w`, its `hH` row, `BOOK-ISSUE`.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS5.md`, entry
`MIT5-P2-T5-w`; the elections of this rendering are disclosed at that entry's rows. -/
theorem not_forall_deprivationPaymentAtWealth_le_of_areSubstitutes :
    ¬ (∀ {L : ℕ} (u : ↥(Rubinstein.Lecture04.nonnegOrthant L) → ℝ) (c t : Fin L), c ≠ t →
      (∀ q : Fin L → ℝ, (∀ k, 0 < q k) → ∀ v : ℝ,
        AreSubstitutes (fun q' : Fin L → ℝ => {x | IsHicksianDemand u q' v x}) q c t) →
      ∀ (p : Fin L → ℝ) (w A₁ A₀ : ℝ),
        IsDeprivationPaymentAtWealth u p w ∅ t A₁ →
        IsDeprivationPaymentAtWealth u p w {c} t A₀ → A₁ ≤ A₀) :=
  fun h => by
    have := h aux_depr_u 0 1 (by decide) aux_depr_hH aux_depr_p 1 (2 / 3) (1 / 2)
      aux_deprW_A₁ aux_deprW_A₀
    norm_num at this

/-- (Internal helper, not a book item.) -/
noncomputable def aux_deprS_u (x : ↥(Rubinstein.Lecture04.nonnegOrthant 3)) : ℝ :=
  Real.sqrt (x.val 0) + Real.sqrt (x.val 1) + Real.sqrt (x.val 2)

/-- (Internal helper, not a book item.) -/
theorem aux_deprS_u_eq (x : ↥(Rubinstein.Lecture04.nonnegOrthant 3)) (h : x.val 1 ≠ 0) :
    aux_deprS_u x = aux_depr_u x := by
  simp [aux_deprS_u, aux_depr_u, h]

/-- (Internal helper, not a book item.) -/
theorem aux_deprS_u_hb (q : Fin 3 → ℝ) (hq : ∀ k, 0 < q k) (v : ℝ) (hv : 0 < v) :
    aux_deprS_u (aux_depr_hb q v) = v := by
  have hS := aux_depr_S_pos q hq
  have h1 : (aux_depr_hb q v).val 1 ≠ 0 := by
    simp only [aux_depr_hb, if_pos hv]; have := hq 1; positivity
  rw [aux_deprS_u_eq _ h1, aux_depr_u_hb q hq v hv]

/-- (Internal helper, not a book item.) -/
theorem aux_deprS_lower (q : Fin 3 → ℝ) (hq : ∀ k, 0 < q k) (v : ℝ) (hv : 0 < v)
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 3)) (hx : v ≤ aux_deprS_u x) :
    v ^ 2 / aux_depr_S q ≤ ∑ k, q k * x.val k ∧
      (∑ k, q k * x.val k ≤ v ^ 2 / aux_depr_S q → x = aux_depr_hb q v) := by
  have hS := aux_depr_S_pos q hq
  have hu : v ≤ Real.sqrt (x.val 0) + Real.sqrt (x.val 1) + Real.sqrt (x.val 2) := hx
  set a0 := Real.sqrt (x.val 0)
  set a1 := Real.sqrt (x.val 1)
  set a2 := Real.sqrt (x.val 2)
  have e0 : x.val 0 = a0 ^ 2 := (Real.sq_sqrt (x.2 0)).symm
  have e1 : x.val 1 = a1 ^ 2 := (Real.sq_sqrt (x.2 1)).symm
  have e2 : x.val 2 = a2 ^ 2 := (Real.sq_sqrt (x.2 2)).symm
  have K := aux_depr_key q hq v a0 a1 a2
  rw [aux_depr_cost3, e0, e1, e2]
  have t0 : 0 ≤ q 0 * (a0 - v / aux_depr_S q / q 0) ^ 2 := mul_nonneg (hq 0).le (sq_nonneg _)
  have t1 : 0 ≤ q 1 * (a1 - v / aux_depr_S q / q 1) ^ 2 := mul_nonneg (hq 1).le (sq_nonneg _)
  have t2 : 0 ≤ q 2 * (a2 - v / aux_depr_S q / q 2) ^ 2 := mul_nonneg (hq 2).le (sq_nonneg _)
  have t3 : 0 ≤ 2 * (v / aux_depr_S q) * (a0 + a1 + a2 - v) := by
    apply mul_nonneg (by positivity); linarith
  refine ⟨by linarith, fun hle => ?_⟩
  have z : ∀ k : Fin 3, q k * (Real.sqrt (x.val k) - v / aux_depr_S q / q k) ^ 2 = 0 →
      x.val k = v ^ 2 / (q k ^ 2 * aux_depr_S q ^ 2) := by
    intro k hk
    have hk' : Real.sqrt (x.val k) = v / aux_depr_S q / q k := by
      have := (mul_eq_zero.mp hk).resolve_left (hq k).ne'
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      linarith
    rw [← Real.sq_sqrt (x.2 k), hk']; have := hq k; field_simp
  apply Subtype.ext; funext k
  simp only [aux_depr_hb, if_pos hv]
  fin_cases k
  · exact z 0 (by linarith)
  · exact z 1 (by linarith)
  · exact z 2 (by linarith)

/-- (Internal helper, not a book item.) -/
theorem aux_deprS_demand (q : Fin 3 → ℝ) (hq : ∀ k, 0 < q k) (v : ℝ)
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 3)) :
    IsHicksianDemand aux_deprS_u q v x ↔ x = aux_depr_hb q v := by
  unfold IsHicksianDemand
  rw [isMinOn_iff]
  by_cases hv : 0 < v
  · constructor
    · rintro ⟨hx, hmin⟩
      have h := hmin (aux_depr_hb q v) (show v ≤ aux_deprS_u (aux_depr_hb q v) from
        (aux_deprS_u_hb q hq v hv).ge)
      rw [aux_depr_cost_hb q hq v hv] at h
      exact (aux_deprS_lower q hq v hv x hx).2 h
    · rintro rfl
      refine ⟨(aux_deprS_u_hb q hq v hv).ge, fun y hy => ?_⟩
      rw [aux_depr_cost_hb q hq v hv]; exact (aux_deprS_lower q hq v hv y hy).1
  · have hb0 : aux_depr_hb q v = ⟨0, fun _ => le_rfl⟩ := by simp only [aux_depr_hb, if_neg hv]
    have u0 : aux_deprS_u ⟨0, fun _ => le_rfl⟩ = 0 := by simp [aux_deprS_u]
    rw [hb0]
    constructor
    · rintro ⟨hx, hmin⟩
      have h := hmin ⟨0, fun _ => le_rfl⟩
        (show v ≤ aux_deprS_u ⟨0, fun _ => le_rfl⟩ by rw [u0]; linarith)
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
      rw [aux_depr_cost3] at h
      have := mul_nonneg (hq 0).le (x.2 0); have := mul_nonneg (hq 1).le (x.2 1)
      have := mul_nonneg (hq 2).le (x.2 2)
      apply Subtype.ext; funext k
      fin_cases k
      · change x.val 0 = 0; nlinarith [hq 0, x.2 0]
      · change x.val 1 = 0; nlinarith [hq 1, x.2 1]
      · change x.val 2 = 0; nlinarith [hq 2, x.2 2]
    · rintro rfl
      refine ⟨by rw [u0]; linarith, fun y _ => ?_⟩
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      exact aux_depr_cost_nonneg q hq y

/-- (Internal helper, not a book item.) -/
theorem aux_deprS_demand_eq (q : Fin 3 → ℝ) (hq : ∀ k, 0 < q k) (v : ℝ) :
    {x | IsHicksianDemand aux_deprS_u q v x} = {x | IsHicksianDemand aux_depr_u q v x} := by
  ext x; simp only [Set.mem_setOf_eq]; rw [aux_deprS_demand q hq v x, aux_depr_demand q hq v x]

/-- (Internal helper, not a book item.) -/
theorem aux_deprS_hH : ∀ q : Fin 3 → ℝ, (∀ k, 0 < q k) → ∀ v : ℝ,
    AreSubstitutes (fun q' : Fin 3 → ℝ => {x | IsHicksianDemand aux_deprS_u q' v x}) q 0 1 := by
  intro q hq v
  obtain ⟨g, ⟨δ, hδ, hD⟩, hc⟩ := aux_depr_hH q hq v
  refine ⟨g, ⟨min δ (q 1), lt_min hδ (hq 1), fun r hr => ?_⟩, hc⟩
  have hr1 : |r - q 1| < δ := lt_of_lt_of_le hr (min_le_left _ _)
  have hr2 : |r - q 1| < q 1 := lt_of_lt_of_le hr (min_le_right _ _)
  have hr' : 0 < r := by have := (abs_lt.mp hr2).1; linarith
  have hpos : ∀ k, 0 < Function.update q 1 r k := by
    intro k; fin_cases k
    · simp [Function.update, hq 0]
    · simp [hr']
    · simp [Function.update, hq 2]
  beta_reduce
  rw [aux_deprS_demand_eq _ hpos v]
  exact hD r hr1

/-- (Internal helper, not a book item.) -/
theorem aux_deprS_e_full :
    IsLeast ((fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 3) => ∑ k, aux_depr_p k * x.val k) ''
      {x | (1 : ℝ) ≤ aux_deprS_u x ∧ ∀ k ∈ (∅ : Set (Fin 3)), x.val k = 0}) (1 / 3) := by
  constructor
  · refine ⟨aux_depr_mk (1/9) (1/9) (1/9) (by norm_num) (by norm_num) (by norm_num),
      ⟨?_, by simp⟩, ?_⟩
    · have e : aux_deprS_u (aux_depr_mk (1/9) (1/9) (1/9) (by norm_num) (by norm_num)
          (by norm_num)) = Real.sqrt (1/9) + Real.sqrt (1/9) + Real.sqrt (1/9) := by
        simp [aux_deprS_u, aux_depr_mk]
      rw [e, aux_deprW_sqrt_ninth]; norm_num
    · beta_reduce; rw [aux_depr_cost_eq]; simp [aux_depr_mk]; norm_num
  · rintro _ ⟨x, ⟨hx, -⟩, rfl⟩
    beta_reduce; rw [aux_depr_cost_eq]
    have h : 1 ≤ Real.sqrt (x.val 0) + Real.sqrt (x.val 1) + Real.sqrt (x.val 2) := hx
    have a0 := Real.sqrt_nonneg (x.val 0); have a1 := Real.sqrt_nonneg (x.val 1)
    have a2 := Real.sqrt_nonneg (x.val 2)
    rw [← aux_depr_sq_of x 0, ← aux_depr_sq_of x 1, ← aux_depr_sq_of x 2]
    nlinarith [sq_nonneg (Real.sqrt (x.val 0) - Real.sqrt (x.val 1)),
      sq_nonneg (Real.sqrt (x.val 1) - Real.sqrt (x.val 2)),
      sq_nonneg (Real.sqrt (x.val 0) - Real.sqrt (x.val 2))]

/-- (Internal helper, not a book item.) -/
theorem aux_deprS_e_noTea :
    IsLeast ((fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 3) => ∑ k, aux_depr_p k * x.val k) ''
      {x | (1 : ℝ) ≤ aux_deprS_u x ∧ ∀ k ∈ insert (1 : Fin 3) (∅ : Set (Fin 3)), x.val k = 0})
      (1 / 2) := by
  constructor
  · refine ⟨aux_depr_mk (1/4) 0 (1/4) (by norm_num) le_rfl (by norm_num), ⟨?_, ?_⟩, ?_⟩
    · have e : aux_deprS_u (aux_depr_mk (1/4) 0 (1/4) (by norm_num) le_rfl (by norm_num)) =
          Real.sqrt (1/4) + Real.sqrt 0 + Real.sqrt (1/4) := by
        simp [aux_deprS_u, aux_depr_mk]
      rw [e, aux_deprW_sqrt_quarter]; norm_num
    · intro k hk
      simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hk
      subst hk; simp [aux_depr_mk]
    · beta_reduce; rw [aux_depr_cost_eq]; simp [aux_depr_mk]; norm_num
  · rintro _ ⟨x, ⟨hx, hz⟩, rfl⟩
    beta_reduce; rw [aux_depr_cost_eq]
    have h1 : x.val 1 = 0 := hz 1 (by simp)
    have h : 1 ≤ Real.sqrt (x.val 0) + Real.sqrt (x.val 1) + Real.sqrt (x.val 2) := hx
    rw [h1, Real.sqrt_zero] at h
    have a0 := Real.sqrt_nonneg (x.val 0); have a2 := Real.sqrt_nonneg (x.val 2)
    rw [h1, ← aux_depr_sq_of x 0, ← aux_depr_sq_of x 2]
    nlinarith [sq_nonneg (Real.sqrt (x.val 0) - Real.sqrt (x.val 2))]

/-- (Internal helper, not a book item.) -/
theorem aux_deprS_e_noCoffee :
    IsLeast ((fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 3) => ∑ k, aux_depr_p k * x.val k) ''
      {x | (1 : ℝ) ≤ aux_deprS_u x ∧ ∀ k ∈ ({0} : Set (Fin 3)), x.val k = 0}) (1 / 2) := by
  constructor
  · refine ⟨aux_depr_mk 0 (1/4) (1/4) le_rfl (by norm_num) (by norm_num), ⟨?_, ?_⟩, ?_⟩
    · have e : aux_deprS_u (aux_depr_mk 0 (1/4) (1/4) le_rfl (by norm_num) (by norm_num)) =
          Real.sqrt 0 + Real.sqrt (1/4) + Real.sqrt (1/4) := by
        simp [aux_deprS_u, aux_depr_mk]
      rw [e, aux_deprW_sqrt_quarter]; norm_num
    · intro k hk; rw [Set.mem_singleton_iff] at hk; subst hk; simp [aux_depr_mk]
    · beta_reduce; rw [aux_depr_cost_eq]; simp [aux_depr_mk]; norm_num
  · rintro _ ⟨x, ⟨hx, hz⟩, rfl⟩
    beta_reduce; rw [aux_depr_cost_eq]
    have h0 : x.val 0 = 0 := hz 0 (by simp)
    have h : 1 ≤ Real.sqrt (x.val 0) + Real.sqrt (x.val 1) + Real.sqrt (x.val 2) := hx
    rw [h0, Real.sqrt_zero] at h
    have a1 := Real.sqrt_nonneg (x.val 1); have a2 := Real.sqrt_nonneg (x.val 2)
    rw [h0, ← aux_depr_sq_of x 1, ← aux_depr_sq_of x 2]
    nlinarith [sq_nonneg (Real.sqrt (x.val 1) - Real.sqrt (x.val 2))]

/-- (Internal helper, not a book item.) -/
theorem aux_deprS_e_neither :
    IsLeast ((fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 3) => ∑ k, aux_depr_p k * x.val k) ''
      {x | (1 : ℝ) ≤ aux_deprS_u x ∧ ∀ k ∈ insert (1 : Fin 3) ({0} : Set (Fin 3)), x.val k = 0})
      1 := by
  constructor
  · refine ⟨aux_depr_mk 0 0 1 le_rfl le_rfl (by norm_num), ⟨?_, ?_⟩, ?_⟩
    · simp [aux_deprS_u, aux_depr_mk]
    · intro k hk
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
      rcases hk with rfl | rfl <;> simp [aux_depr_mk]
    · beta_reduce; rw [aux_depr_cost_eq]; simp [aux_depr_mk]
  · rintro _ ⟨x, ⟨hx, hz⟩, rfl⟩
    beta_reduce; rw [aux_depr_cost_eq]
    have h0 : x.val 0 = 0 := hz 0 (by simp)
    have h1 : x.val 1 = 0 := hz 1 (by simp)
    have h : 1 ≤ Real.sqrt (x.val 0) + Real.sqrt (x.val 1) + Real.sqrt (x.val 2) := hx
    rw [h0, h1, Real.sqrt_zero] at h
    have h2 : 1 ≤ x.val 2 := by nlinarith [aux_depr_sq_of x 2, Real.sqrt_nonneg (x.val 2)]
    rw [h0, h1]; linarith

/-- (Internal helper, not a book item.) -/
theorem aux_deprS_W₁ : IsDeprivationPaymentAtLevel aux_deprS_u aux_depr_p 1 ∅ 1 (1 / 6) :=
  ⟨1 / 3, 1 / 2, aux_deprS_e_full, aux_deprS_e_noTea, by norm_num⟩

/-- (Internal helper, not a book item.) -/
theorem aux_deprS_W₀ : IsDeprivationPaymentAtLevel aux_deprS_u aux_depr_p 1 {0} 1 (1 / 2) :=
  ⟨1 / 2, 1, aux_deprS_e_noCoffee, aux_deprS_e_neither, by norm_num⟩

/-- **MIT5-P2-T5-rev.** It is not the case that, for every utility function `u` and every two goods
`c` and `t` substitutes at every price vector with every price positive and every level, the
amount `IsDeprivationPaymentAtLevel` paid at a price vector `p` and a level `ū` to avoid being
deprived of `t` with `c` available is at least that amount with `c` unavailable.

**Added condition, stated openly:** in the premise that `c` and `t` are substitutes, the
antecedent `∀ k, 0 < q k`, which confines the price vectors of *all (p, u)* to those with every
price positive — a condition the printed sub-part does not carry; without it the statement is
false — entry `MIT5-P2-T5-rev`, its `hH` row, `BOOK-ISSUE`.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS5.md`, entry
`MIT5-P2-T5-rev`; the elections of this rendering are disclosed at that entry's rows. -/
theorem not_forall_deprivationPaymentAtLevel_ge_of_areSubstitutes :
    ¬ (∀ {L : ℕ} (u : ↥(Rubinstein.Lecture04.nonnegOrthant L) → ℝ) (c t : Fin L), c ≠ t →
      (∀ q : Fin L → ℝ, (∀ k, 0 < q k) → ∀ v : ℝ,
        AreSubstitutes (fun q' : Fin L → ℝ => {x | IsHicksianDemand u q' v x}) q c t) →
      ∀ (p : Fin L → ℝ) (ū W₁ W₀ : ℝ),
        IsDeprivationPaymentAtLevel u p ū ∅ t W₁ →
        IsDeprivationPaymentAtLevel u p ū {c} t W₀ → W₀ ≤ W₁) :=
  fun h => by
    have := h aux_deprS_u 0 1 (by decide) aux_deprS_hH aux_depr_p 1 (1 / 6) (1 / 2)
      aux_deprS_W₁ aux_deprS_W₀
    norm_num at this

/-- (Internal helper, not a book item.) -/
theorem aux_deprSW_sqrt_two_ninths : Real.sqrt (2 / 9 : ℝ) = Real.sqrt 2 / 3 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [show (2 / 9 : ℝ) = (Real.sqrt 2 / 3) ^ 2 by rw [div_pow, h2]; norm_num]
  exact Real.sqrt_sq (by positivity)

/-- (Internal helper, not a book item.) -/
theorem aux_deprSW_sqrt_half : Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [show (1 / 2 : ℝ) = (Real.sqrt 2 / 2) ^ 2 by rw [div_pow, h2]; norm_num]
  exact Real.sqrt_sq (by positivity)

/-- (Internal helper, not a book item.) -/
theorem aux_deprSW_u_sq_le (x : ↥(Rubinstein.Lecture04.nonnegOrthant 3)) :
    aux_deprS_u x ^ 2 ≤ 3 * (x.val 0 + x.val 1 + x.val 2) := by
  have h0 := aux_depr_sq_of x 0; have h1 := aux_depr_sq_of x 1; have h2 := aux_depr_sq_of x 2
  unfold aux_deprS_u
  nlinarith [sq_nonneg (Real.sqrt (x.val 0) - Real.sqrt (x.val 1)),
    sq_nonneg (Real.sqrt (x.val 1) - Real.sqrt (x.val 2)),
    sq_nonneg (Real.sqrt (x.val 0) - Real.sqrt (x.val 2))]

/-- (Internal helper, not a book item.) -/
theorem aux_deprSW_noTea_full :
    IsGreatest (aux_deprS_u '' {x | x ∈ Rubinstein.Lecture05.budgetSet aux_depr_p 1 ∧
      ∀ k ∈ insert (1 : Fin 3) (∅ : Set (Fin 3)), x.val k = 0}) (Real.sqrt 2) := by
  constructor
  · refine ⟨aux_depr_mk (1 / 2) 0 (1 / 2) (by norm_num) le_rfl (by norm_num), ⟨?_, ?_⟩, ?_⟩
    · change ∑ k, aux_depr_p k * _ ≤ _
      rw [aux_depr_cost_eq]; simp [aux_depr_mk]; norm_num
    · intro k hk
      simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hk
      subst hk; simp [aux_depr_mk]
    · change Real.sqrt (1 / 2) + Real.sqrt 0 + Real.sqrt (1 / 2) = Real.sqrt 2
      rw [aux_deprSW_sqrt_half, Real.sqrt_zero]; ring
  · rintro _ ⟨x, ⟨hb, hz⟩, rfl⟩
    have hb' : ∑ k, aux_depr_p k * x.val k ≤ 1 := hb
    rw [aux_depr_cost_eq] at hb'
    have h1 : x.val 1 = 0 := hz 1 (by simp)
    have e0 := aux_depr_sq_of x 0; have e2 := aux_depr_sq_of x 2
    have hsq : aux_deprS_u x ^ 2 ≤ 2 := by
      unfold aux_deprS_u
      rw [h1, Real.sqrt_zero, add_zero]
      nlinarith [sq_nonneg (Real.sqrt (x.val 0) - Real.sqrt (x.val 2))]
    exact Real.le_sqrt_of_sq_le hsq

/-- (Internal helper, not a book item.) -/
theorem aux_deprSW_noTea_noCoffee :
    IsGreatest (aux_deprS_u '' {x | x ∈ Rubinstein.Lecture05.budgetSet aux_depr_p 1 ∧
      ∀ k ∈ insert (1 : Fin 3) ({0} : Set (Fin 3)), x.val k = 0}) 1 := by
  constructor
  · refine ⟨aux_depr_mk 0 0 1 le_rfl le_rfl (by norm_num), ⟨?_, ?_⟩, ?_⟩
    · change ∑ k, aux_depr_p k * _ ≤ _
      rw [aux_depr_cost_eq]; simp [aux_depr_mk]
    · intro k hk
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
      rcases hk with rfl | rfl <;> simp [aux_depr_mk]
    · simp [aux_deprS_u, aux_depr_mk]
  · rintro _ ⟨x, ⟨hb, hz⟩, rfl⟩
    have hb' : ∑ k, aux_depr_p k * x.val k ≤ 1 := hb
    rw [aux_depr_cost_eq] at hb'
    have h0 : x.val 0 = 0 := hz 0 (by simp)
    have h1 : x.val 1 = 0 := hz 1 (by simp)
    unfold aux_deprS_u
    rw [h0, h1, Real.sqrt_zero, zero_add, zero_add]
    exact Real.sqrt_le_one.mpr (by linarith [x.2 0, x.2 1])

/-- (Internal helper, not a book item.) -/
theorem aux_deprSW_A₁ :
    IsDeprivationPaymentAtWealth aux_deprS_u aux_depr_p 1 ∅ 1 (1 / 3) := by
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor
  · refine ⟨Real.sqrt 2, Real.sqrt 2, ⟨?_, ?_⟩, aux_deprSW_noTea_full, le_rfl⟩
    · refine ⟨aux_depr_mk (2 / 9) (2 / 9) (2 / 9) (by norm_num) (by norm_num) (by norm_num),
        ⟨?_, ?_⟩, ?_⟩
      · change ∑ k, aux_depr_p k * _ ≤ _
        rw [aux_depr_cost_eq]; simp [aux_depr_mk]; norm_num
      · intro k hk; simp at hk
      · change Real.sqrt (2 / 9) + Real.sqrt (2 / 9) + Real.sqrt (2 / 9) = Real.sqrt 2
        rw [aux_deprSW_sqrt_two_ninths]; ring
    · rintro _ ⟨x, ⟨hb, -⟩, rfl⟩
      have hb' : ∑ k, aux_depr_p k * x.val k ≤ 1 - 1 / 3 := hb
      rw [aux_depr_cost_eq] at hb'
      have := aux_deprSW_u_sq_le x
      have h2 : aux_deprS_u x ^ 2 ≤ 2 := by linarith
      exact Real.le_sqrt_of_sq_le h2
  · rintro a ⟨v₁, v₀, hv₁, hv₀, hle⟩
    have hv0 : v₀ = Real.sqrt 2 := hv₀.unique aux_deprSW_noTea_full
    obtain ⟨x, ⟨hb, -⟩, hx⟩ := hv₁.1
    have hb' : ∑ k, aux_depr_p k * x.val k ≤ 1 - a := hb
    rw [aux_depr_cost_eq] at hb'
    have hsq := aux_deprSW_u_sq_le x
    have hss : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2 : Real.sqrt 2 ≤ aux_deprS_u x := by rw [hx, ← hv0]; exact hle
    nlinarith [mul_self_le_mul_self hs h2]

/-- (Internal helper, not a book item.) -/
theorem aux_deprSW_A₀ :
    IsDeprivationPaymentAtWealth aux_deprS_u aux_depr_p 1 {0} 1 (1 / 2) := by
  constructor
  · refine ⟨1, 1, ⟨?_, ?_⟩, aux_deprSW_noTea_noCoffee, le_rfl⟩
    · refine ⟨aux_depr_mk 0 (1 / 4) (1 / 4) le_rfl (by norm_num) (by norm_num), ⟨?_, ?_⟩, ?_⟩
      · change ∑ k, aux_depr_p k * _ ≤ _
        rw [aux_depr_cost_eq]; simp [aux_depr_mk]; norm_num
      · intro k hk
        simp only [Set.mem_singleton_iff] at hk
        subst hk; simp [aux_depr_mk]
      · change Real.sqrt 0 + Real.sqrt (1 / 4) + Real.sqrt (1 / 4) = 1
        rw [aux_deprW_sqrt_quarter, Real.sqrt_zero]; norm_num
    · rintro _ ⟨x, ⟨hb, hz⟩, rfl⟩
      have hb' : ∑ k, aux_depr_p k * x.val k ≤ 1 - 1 / 2 := hb
      rw [aux_depr_cost_eq] at hb'
      have h0 : x.val 0 = 0 := hz 0 (by simp)
      have e1 := aux_depr_sq_of x 1; have e2 := aux_depr_sq_of x 2
      have n1 := Real.sqrt_nonneg (x.val 1); have n2 := Real.sqrt_nonneg (x.val 2)
      unfold aux_deprS_u
      rw [h0, Real.sqrt_zero, zero_add]
      nlinarith [sq_nonneg (Real.sqrt (x.val 1) - Real.sqrt (x.val 2))]
  · rintro a ⟨v₁, v₀, hv₁, hv₀, hle⟩
    have hv0 : v₀ = 1 := hv₀.unique aux_deprSW_noTea_noCoffee
    obtain ⟨x, ⟨hb, hz⟩, hx⟩ := hv₁.1
    have hb' : ∑ k, aux_depr_p k * x.val k ≤ 1 - a := hb
    rw [aux_depr_cost_eq] at hb'
    have h0 : x.val 0 = 0 := hz 0 (by simp)
    have e1 := aux_depr_sq_of x 1; have e2 := aux_depr_sq_of x 2
    have h1 : 1 ≤ aux_deprS_u x := by rw [hx, ← hv0]; exact hle
    unfold aux_deprS_u at h1
    rw [h0, Real.sqrt_zero, zero_add] at h1
    nlinarith [sq_nonneg (Real.sqrt (x.val 1) - Real.sqrt (x.val 2))]

/-- **MIT5-P2-T5-w-rev.** It is not the case that, for every utility function `u` and every two
goods `c` and `t` substitutes at every price vector with every price positive and every level, the
amount `IsDeprivationPaymentAtWealth` paid at a price vector `p` and a wealth `w` to avoid being
deprived of `t` with `c` available is at least that amount with `c` unavailable.

**Added condition, stated openly:** in the premise that `c` and `t` are substitutes, the
antecedent `∀ k, 0 < q k`, which confines the price vectors of *all (p, u)* to those with every
price positive — a condition the printed sub-part does not carry; without it the statement is
false — entry `MIT5-P2-T5-w-rev`, its `hH` row, `BOOK-ISSUE`.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS5.md`, entry
`MIT5-P2-T5-w-rev`; the elections of this rendering are disclosed at that entry's rows. -/
theorem not_forall_deprivationPaymentAtWealth_ge_of_areSubstitutes :
    ¬ (∀ {L : ℕ} (u : ↥(Rubinstein.Lecture04.nonnegOrthant L) → ℝ) (c t : Fin L), c ≠ t →
      (∀ q : Fin L → ℝ, (∀ k, 0 < q k) → ∀ v : ℝ,
        AreSubstitutes (fun q' : Fin L → ℝ => {x | IsHicksianDemand u q' v x}) q c t) →
      ∀ (p : Fin L → ℝ) (w A₁ A₀ : ℝ),
        IsDeprivationPaymentAtWealth u p w ∅ t A₁ →
        IsDeprivationPaymentAtWealth u p w {c} t A₀ → A₀ ≤ A₁) :=
  fun h => by
    have := h aux_deprS_u 0 1 (by decide) aux_deprS_hH aux_depr_p 1 (1 / 3) (1 / 2)
      aux_deprSW_A₁ aux_deprSW_A₀
    norm_num at this

end Exams.MIT14121.PS5
