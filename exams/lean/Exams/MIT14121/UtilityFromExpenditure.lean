/-
`exams/pdf/mit-14121/MIT14121-PS4.pdf` — MIT 14.121 Problem Set 4, Question 1: a consumer's
utility function and the expenditure function it is known to have. Externally authored problem
set; not a Rubinstein book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS4.md`, entries
`MIT4-P1-T1` and `MIT4-P1-T2`; the shape of `MIT4-P1-T1`'s registered statement is elected at
that entry's `— (conclusion) —` row.
-/

import Rubinstein.Lecture04.Convexity

namespace Exams.MIT14121.PS4

/-- **The utility is the quantity on each axis**: `u x = x₁` at every bundle `x` with `x₂ = 0`,
and `u x = x₂` at every bundle `x` with `x₁ = 0`. Good `ℓ` is coordinate `ℓ - 1`.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the source's.

Printed text: `ledger/exam-reference/MIT14121-PS4.md`, entry `MIT4-P1-T1`, the
`— (answer form F) —` row. -/
def IsIdentityOnAxes (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ) : Prop :=
  (∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 2), x.val 1 = 0 → u x = x.val 0) ∧
    ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 2), x.val 0 = 0 → u x = x.val 1

/-- (Internal helper, unregistered; not a book item.) If `n / (n + 1) * v ≤ t` for every real
`n > 0`, then `v ≤ t`. -/
theorem aux_le_of_forall_div_add_one_mul_le {v t : ℝ}
    (h : ∀ n : ℝ, 0 < n → n / (n + 1) * v ≤ t) : v ≤ t := by
  by_contra hvt
  push Not at hvt
  have hpos : 0 < v - t := by linarith
  have hn0 : 0 < (|t| + 1) / (v - t) := div_pos (by positivity) hpos
  have key := h _ hn0
  have hden : 0 < (|t| + 1) / (v - t) + 1 := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hden] at key
  have hmul : (|t| + 1) / (v - t) * (v - t) = |t| + 1 := div_mul_cancel₀ _ hpos.ne'
  nlinarith [le_abs_self t]

/-- (Internal helper, unregistered; not a book item.) Given `hexp`, `0 ≤ u x` at every
bundle `x`. -/
theorem aux_utility_nonneg_of_expenditure (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hexp : ∀ p₁ p₂ : ℝ, 0 < p₁ → 0 < p₂ → ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
      IsLeast
        ((fun y : ↥(Rubinstein.Lecture04.nonnegOrthant 2) => p₁ * y.val 0 + p₂ * y.val 1) ''
          {y | u x ≤ u y})
        (p₁ * p₂ / (p₁ + p₂) * u x))
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) : 0 ≤ u x := by
  obtain ⟨y, -, hy⟩ := (hexp 1 1 one_pos one_pos x).1
  have hy' : 1 * y.val 0 + 1 * y.val 1 = 1 * 1 / (1 + 1) * u x := hy
  have h0 : 0 ≤ y.val 0 := y.property 0
  have h1 : 0 ≤ y.val 1 := y.property 1
  norm_num at hy'
  linarith

/-- (Internal helper, unregistered; not a book item.) Given `hexp`, `u x ≤ x.val 0` at every
bundle `x` with `x.val 1 = 0`. -/
theorem aux_utility_le_coord0_of_coord1_eq_zero
    (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hexp : ∀ p₁ p₂ : ℝ, 0 < p₁ → 0 < p₂ → ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
      IsLeast
        ((fun y : ↥(Rubinstein.Lecture04.nonnegOrthant 2) => p₁ * y.val 0 + p₂ * y.val 1) ''
          {y | u x ≤ u y})
        (p₁ * p₂ / (p₁ + p₂) * u x))
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) (hx : x.val 1 = 0) : u x ≤ x.val 0 := by
  refine aux_le_of_forall_div_add_one_mul_le fun n hn => ?_
  have h : 1 * n / (1 + n) * u x ≤ 1 * x.val 0 + n * x.val 1 :=
    (hexp 1 n one_pos hn x).2 ⟨x, le_refl (u x), rfl⟩
  rw [one_mul, add_comm 1 n, hx, mul_zero, add_zero, one_mul] at h
  exact h

/-- (Internal helper, unregistered; not a book item.) Given `hexp`, `u x ≤ x.val 1` at every
bundle `x` with `x.val 0 = 0`. -/
theorem aux_utility_le_coord1_of_coord0_eq_zero
    (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hexp : ∀ p₁ p₂ : ℝ, 0 < p₁ → 0 < p₂ → ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
      IsLeast
        ((fun y : ↥(Rubinstein.Lecture04.nonnegOrthant 2) => p₁ * y.val 0 + p₂ * y.val 1) ''
          {y | u x ≤ u y})
        (p₁ * p₂ / (p₁ + p₂) * u x))
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) (hx : x.val 0 = 0) : u x ≤ x.val 1 := by
  refine aux_le_of_forall_div_add_one_mul_le fun n hn => ?_
  have h : n * 1 / (n + 1) * u x ≤ n * x.val 0 + 1 * x.val 1 :=
    (hexp n 1 hn one_pos x).2 ⟨x, le_refl (u x), rfl⟩
  rw [mul_one, hx, mul_zero, zero_add, one_mul] at h
  exact h

/-- (Internal helper, unregistered; not a book item.) If `u` is continuous and monotone and
`u c < r`, then for some `δ > 0` every bundle `y` with `y.val 0 ≤ c.val 0 + δ` and
`y.val 1 ≤ c.val 1 + δ` has `u y < r`. -/
theorem aux_utility_lt_on_box (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hcont : Continuous u) (hmono : Monotone u)
    (c : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) {r : ℝ} (hcr : u c < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
      y.val 0 ≤ c.val 0 + δ → y.val 1 ≤ c.val 1 + δ → u y < r := by
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff.mp (hcont.continuousAt.eventually_lt_const hcr)
  have hδ : 0 < ε / 2 := half_pos hε
  let c' : ↥(Rubinstein.Lecture04.nonnegOrthant 2) :=
    ⟨fun k => c.val k + ε / 2, fun k => add_nonneg (c.property k) hδ.le⟩
  have hdist : dist c' c < ε := by
    rw [Subtype.dist_eq, dist_pi_lt_iff hε]
    intro k
    rw [Real.dist_eq]
    change |c.val k + ε / 2 - c.val k| < ε
    rw [add_sub_cancel_left, abs_of_pos hδ]
    linarith
  have hlt : u c' < r := hball hdist
  refine ⟨ε / 2, hδ, fun y hy0 hy1 => ?_⟩
  have hle : y ≤ c' := Fin.forall_fin_two.mpr ⟨hy0, hy1⟩
  exact lt_of_le_of_lt (hmono hle) hlt

/-- (Internal helper, unregistered; not a book item.) Given `hcont`, `hinc` and `hexp`,
`x.val 0 ≤ u x` at every bundle `x`. -/
theorem aux_coord0_le_utility (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hcont : Continuous u) (hinc : StrictMono u)
    (hexp : ∀ p₁ p₂ : ℝ, 0 < p₁ → 0 < p₂ → ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
      IsLeast
        ((fun y : ↥(Rubinstein.Lecture04.nonnegOrthant 2) => p₁ * y.val 0 + p₂ * y.val 1) ''
          {y | u x ≤ u y})
        (p₁ * p₂ / (p₁ + p₂) * u x))
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) : x.val 0 ≤ u x := by
  by_contra hlt
  push Not at hlt
  have hv0 : 0 ≤ u x := aux_utility_nonneg_of_expenditure u hexp x
  let a : ↥(Rubinstein.Lecture04.nonnegOrthant 2) :=
    ⟨![u x, 0], Fin.forall_fin_two.mpr ⟨hv0, le_refl 0⟩⟩
  have ha0 : a.val 0 = u x := rfl
  have ha1 : a.val 1 = 0 := rfl
  have hle : a ≤ x := Fin.forall_fin_two.mpr ⟨hlt.le, x.property 1⟩
  have hne : a ≠ x := fun h => by
    have h' : a.val 0 = x.val 0 := by rw [h]
    rw [ha0] at h'
    linarith
  have hua : u a < u x := hinc (lt_of_le_of_ne hle hne)
  obtain ⟨δ, hδ, hK⟩ := aux_utility_lt_on_box u hcont hinc.monotone a hua
  have hn : 0 < u x / δ + 1 := by positivity
  obtain ⟨y, hy, hyeq⟩ := (hexp 1 (u x / δ + 1) one_pos hn x).1
  have hy' : u x ≤ u y := hy
  have hyeq' : 1 * y.val 0 + (u x / δ + 1) * y.val 1 =
      1 * (u x / δ + 1) / (1 + (u x / δ + 1)) * u x := hyeq
  have hfrac : 1 * (u x / δ + 1) / (1 + (u x / δ + 1)) * u x ≤ u x := by
    apply mul_le_of_le_one_left hv0
    rw [div_le_one (by positivity)]
    linarith
  have hnδ : (u x / δ + 1) * δ = u x + δ := by
    rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul]
  have hy0 : 0 ≤ y.val 0 := y.property 0
  have hy1 : 0 ≤ y.val 1 := y.property 1
  by_cases h0 : y.val 0 ≤ a.val 0 + δ
  · by_cases h1 : y.val 1 ≤ a.val 1 + δ
    · exact absurd (hK y h0 h1) (not_lt.mpr hy')
    · push Not at h1
      rw [ha1, zero_add] at h1
      have hgt : (u x / δ + 1) * δ < (u x / δ + 1) * y.val 1 := mul_lt_mul_of_pos_left h1 hn
      linarith
  · push Not at h0
    rw [ha0] at h0
    have hnn : 0 ≤ (u x / δ + 1) * y.val 1 := mul_nonneg hn.le hy1
    linarith

/-- (Internal helper, unregistered; not a book item.) Given `hcont`, `hinc` and `hexp`,
`x.val 1 ≤ u x` at every bundle `x`. -/
theorem aux_coord1_le_utility (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hcont : Continuous u) (hinc : StrictMono u)
    (hexp : ∀ p₁ p₂ : ℝ, 0 < p₁ → 0 < p₂ → ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
      IsLeast
        ((fun y : ↥(Rubinstein.Lecture04.nonnegOrthant 2) => p₁ * y.val 0 + p₂ * y.val 1) ''
          {y | u x ≤ u y})
        (p₁ * p₂ / (p₁ + p₂) * u x))
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) : x.val 1 ≤ u x := by
  by_contra hlt
  push Not at hlt
  have hv0 : 0 ≤ u x := aux_utility_nonneg_of_expenditure u hexp x
  let a : ↥(Rubinstein.Lecture04.nonnegOrthant 2) :=
    ⟨![0, u x], Fin.forall_fin_two.mpr ⟨le_refl 0, hv0⟩⟩
  have ha0 : a.val 0 = 0 := rfl
  have ha1 : a.val 1 = u x := rfl
  have hle : a ≤ x := Fin.forall_fin_two.mpr ⟨x.property 0, hlt.le⟩
  have hne : a ≠ x := fun h => by
    have h' : a.val 1 = x.val 1 := by rw [h]
    rw [ha1] at h'
    linarith
  have hua : u a < u x := hinc (lt_of_le_of_ne hle hne)
  obtain ⟨δ, hδ, hK⟩ := aux_utility_lt_on_box u hcont hinc.monotone a hua
  have hn : 0 < u x / δ + 1 := by positivity
  obtain ⟨y, hy, hyeq⟩ := (hexp (u x / δ + 1) 1 hn one_pos x).1
  have hy' : u x ≤ u y := hy
  have hyeq' : (u x / δ + 1) * y.val 0 + 1 * y.val 1 =
      (u x / δ + 1) * 1 / ((u x / δ + 1) + 1) * u x := hyeq
  have hfrac : (u x / δ + 1) * 1 / ((u x / δ + 1) + 1) * u x ≤ u x := by
    apply mul_le_of_le_one_left hv0
    rw [div_le_one (by positivity)]
    linarith
  have hnδ : (u x / δ + 1) * δ = u x + δ := by
    rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul]
  have hy0 : 0 ≤ y.val 0 := y.property 0
  have hy1 : 0 ≤ y.val 1 := y.property 1
  by_cases h1 : y.val 1 ≤ a.val 1 + δ
  · by_cases h0 : y.val 0 ≤ a.val 0 + δ
    · exact absurd (hK y h0 h1) (not_lt.mpr hy')
    · push Not at h0
      rw [ha0, zero_add] at h0
      have hgt : (u x / δ + 1) * δ < (u x / δ + 1) * y.val 0 := mul_lt_mul_of_pos_left h0 hn
      linarith
  · push Not at h1
    rw [ha1] at h1
    have hnn : 0 ≤ (u x / δ + 1) * y.val 0 := mul_nonneg hn.le hy0
    linarith

/-- **`exams/pdf/mit-14121/MIT14121-PS4.pdf` — MIT 14.121 Problem Set 4, Question 1(a).** For a
continuous, strictly increasing (`StrictMono`) and quasi-concave utility function `u` on `ℝ²₊`
whose least cost of reaching each of its levels `u x` at strictly positive prices `p₁`, `p₂` is
`p₁ * p₂ / (p₁ + p₂) * u x`, `u` is the quantity on each axis (`IsIdentityOnAxes`).

Printed text, hypothesis correspondence, and the elections disclosed at the rows for `u`, `hinc`
and `hexp` and at the `— (conclusion) —` row: `ledger/exam-reference/MIT14121-PS4.md`, entry
`MIT4-P1-T1`. -/
theorem isIdentityOnAxes_of_expenditure_eq
    (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hcont : Continuous u) (hinc : StrictMono u)
    (hqc : Rubinstein.Lecture04.IsQuasiconcaveOnOrthant u)
    (hexp : ∀ p₁ p₂ : ℝ, 0 < p₁ → 0 < p₂ → ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
      IsLeast
        ((fun y : ↥(Rubinstein.Lecture04.nonnegOrthant 2) => p₁ * y.val 0 + p₂ * y.val 1) ''
          {y | u x ≤ u y})
        (p₁ * p₂ / (p₁ + p₂) * u x)) :
    IsIdentityOnAxes u := by
  exact ⟨fun x hx => le_antisymm (aux_utility_le_coord0_of_coord1_eq_zero u hexp x hx)
      (aux_coord0_le_utility u hcont hinc hexp x),
    fun x hx => le_antisymm (aux_utility_le_coord1_of_coord0_eq_zero u hexp x hx)
      (aux_coord1_le_utility u hcont hinc hexp x)⟩

/-- **The interval from `0` to `u₀`**, `Set.Icc 0 u₀` — the answer form of entry `MIT4-P1-T2`.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the source's.

Printed text: `ledger/exam-reference/MIT14121-PS4.md`, entry `MIT4-P1-T2`, the
`— (answer form F) —` row. -/
def firstGoodRange (u₀ : ℝ) : Set ℝ :=
  Set.Icc 0 u₀

/-- **`exams/pdf/mit-14121/MIT14121-PS4.pdf` — MIT 14.121 Problem Set 4, Question 1(b).** For a
continuous, strictly increasing (`StrictMono`) and quasi-concave utility function `u` on `ℝ²₊`
whose least cost of reaching each of its levels `u x` at strictly positive prices `p₁`, `p₂` is
`p₁ * p₂ / (p₁ + p₂) * u x`, and for reals `u₀` and `x₁`: some `x₂ ≥ 0` is the second coordinate
of a bundle whose first coordinate is `x₁` and whose utility is `u₀` exactly when
`x₁ ∈ firstGoodRange u₀`.

Printed text, hypothesis correspondence, and the elections disclosed at the rows for `u₀` and
`x₁`: `ledger/exam-reference/MIT14121-PS4.md`, entry `MIT4-P1-T2`. The binders `u`, `hcont`,
`hinc`, `hqc` and `hexp` are those of `isIdentityOnAxes_of_expenditure_eq`, reused unchanged. -/
theorem exists_utility_eq_iff_mem_firstGoodRange_of_expenditure_eq
    (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hcont : Continuous u) (hinc : StrictMono u)
    (hqc : Rubinstein.Lecture04.IsQuasiconcaveOnOrthant u)
    (hexp : ∀ p₁ p₂ : ℝ, 0 < p₁ → 0 < p₂ → ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
      IsLeast
        ((fun y : ↥(Rubinstein.Lecture04.nonnegOrthant 2) => p₁ * y.val 0 + p₂ * y.val 1) ''
          {y | u x ≤ u y})
        (p₁ * p₂ / (p₁ + p₂) * u x))
    (u₀ x₁ : ℝ) :
    (∃ x₂ : ℝ, 0 ≤ x₂ ∧ ∃ x : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
        x.val 0 = x₁ ∧ x.val 1 = x₂ ∧ u x = u₀) ↔
      x₁ ∈ firstGoodRange u₀ := by
  constructor
  · rintro ⟨-, -, x, rfl, -, rfl⟩
    exact ⟨x.property 0, aux_coord0_le_utility u hcont hinc hexp x⟩
  · rintro ⟨h0, h1⟩
    let γ : ℝ → ↥(Rubinstein.Lecture04.nonnegOrthant 2) := fun t =>
      ⟨![x₁, max t 0], Fin.forall_fin_two.mpr ⟨h0, le_max_right t 0⟩⟩
    have hv : Continuous fun t : ℝ => (![x₁, max t 0] : Fin 2 → ℝ) :=
      continuous_pi (Fin.forall_fin_two.mpr ⟨continuous_const, continuous_id.max continuous_const⟩)
    have hγ : Continuous γ := hv.subtype_mk _
    have hlo : u (γ 0) ≤ u₀ :=
      (aux_utility_le_coord0_of_coord1_eq_zero u hexp (γ 0) (max_self 0)).trans h1
    have hhi : u₀ ≤ u (γ u₀) :=
      (le_max_left u₀ 0).trans (aux_coord1_le_utility u hcont hinc hexp (γ u₀))
    obtain ⟨t, -, ht⟩ :=
      intermediate_value_Icc (h0.trans h1) (hcont.comp hγ).continuousOn ⟨hlo, hhi⟩
    exact ⟨max t 0, le_max_right t 0, γ t, rfl, rfl, ht⟩

end Exams.MIT14121.PS4
