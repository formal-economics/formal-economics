/-
`exams/pdf/mit-14121/MIT14121-PS4.pdf` — MIT 14.121 Problem Set 4, Question 1(d). Externally
authored problem set; not a Rubinstein book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS4.md`, entry
`MIT4-P1-T6`.
-/

import Exams.MIT14121.IndifferenceCurve

namespace Exams.MIT14121.PS4

/-- **The square of `√x₁ + √x₂`**, `(Real.sqrt (x.val 0) + Real.sqrt (x.val 1)) ^ 2` at a bundle
`x` — the answer form of entry `MIT4-P1-T6`.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the source's.

Printed text: `ledger/exam-reference/MIT14121-PS4.md`, entry `MIT4-P1-T6`, the
`— (answer form F) —` row. -/
noncomputable def sqrtSumSquared (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) : ℝ :=
  (Real.sqrt (x.val 0) + Real.sqrt (x.val 1)) ^ 2

/-- (Internal helper, unregistered; not a book item.) `Continuous sqrtSumSquared`. -/
theorem aux_continuous_sqrtSumSquared : Continuous sqrtSumSquared :=
  ((Real.continuous_sqrt.comp ((continuous_apply 0).comp continuous_subtype_val)).add
    (Real.continuous_sqrt.comp ((continuous_apply 1).comp continuous_subtype_val))).pow 2

/-- (Internal helper, unregistered; not a book item.) `StrictMono sqrtSumSquared`. -/
theorem aux_strictMono_sqrtSumSquared : StrictMono sqrtSumSquared := by
  intro a b hab
  obtain ⟨hle, hlt⟩ := Pi.lt_def.mp hab
  have h0 : Real.sqrt (a.val 0) ≤ Real.sqrt (b.val 0) := Real.sqrt_le_sqrt (hle 0)
  have h1 : Real.sqrt (a.val 1) ≤ Real.sqrt (b.val 1) := Real.sqrt_le_sqrt (hle 1)
  have hs : Real.sqrt (a.val 0) + Real.sqrt (a.val 1) <
      Real.sqrt (b.val 0) + Real.sqrt (b.val 1) := by
    rcases Fin.exists_fin_two.mp hlt with h | h
    · linarith [Real.sqrt_lt_sqrt (a.property 0) h]
    · linarith [Real.sqrt_lt_sqrt (a.property 1) h]
  exact pow_lt_pow_left₀ hs (by positivity) two_ne_zero

/-- (Internal helper, unregistered; not a book item.)
`Rubinstein.Lecture04.IsQuasiconcaveOnOrthant sqrtSumSquared`. -/
theorem aux_isQuasiconcaveOnOrthant_sqrtSumSquared :
    Rubinstein.Lecture04.IsQuasiconcaveOnOrthant sqrtSumSquared := by
  intro y a b α hα0 hα1 ha hb
  have hβ : 0 ≤ 1 - α := by linarith
  have hconc : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
      α * Real.sqrt p + (1 - α) * Real.sqrt q ≤ Real.sqrt (α * p + (1 - α) * q) := by
    intro p q hp hq
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq,
      mul_nonneg (mul_nonneg hα0.le hβ) (sq_nonneg (Real.sqrt p - Real.sqrt q))]
  have hya : Real.sqrt (y.val 0) + Real.sqrt (y.val 1) ≤
      Real.sqrt (a.val 0) + Real.sqrt (a.val 1) :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp ha
  have hyb : Real.sqrt (y.val 0) + Real.sqrt (y.val 1) ≤
      Real.sqrt (b.val 0) + Real.sqrt (b.val 1) :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp hb
  have hmix : α * (Real.sqrt (a.val 0) + Real.sqrt (a.val 1)) +
      (1 - α) * (Real.sqrt (b.val 0) + Real.sqrt (b.val 1)) ≤
      Real.sqrt (α * a.val 0 + (1 - α) * b.val 0) +
        Real.sqrt (α * a.val 1 + (1 - α) * b.val 1) := by
    linarith [hconc _ _ (a.property 0) (b.property 0), hconc _ _ (a.property 1) (b.property 1)]
  have hy : Real.sqrt (y.val 0) + Real.sqrt (y.val 1) ≤
      Real.sqrt (α * a.val 0 + (1 - α) * b.val 0) +
        Real.sqrt (α * a.val 1 + (1 - α) * b.val 1) := by
    nlinarith [mul_le_mul_of_nonneg_left hya hα0.le, mul_le_mul_of_nonneg_left hyb hβ]
  exact pow_le_pow_left₀ (by positivity) hy 2

/-- (Internal helper, unregistered; not a book item.) For all reals `p₁` and `p₂` with `0 < p₁`
and `0 < p₂` and every bundle `x`, `p₁ * p₂ / (p₁ + p₂) * sqrtSumSquared x` is the least element
of the set of the values `p₁ * y.val 0 + p₂ * y.val 1` at the bundles `y` with
`sqrtSumSquared x ≤ sqrtSumSquared y`. -/
theorem aux_isLeast_cost_sqrtSumSquared :
    ∀ p₁ p₂ : ℝ, 0 < p₁ → 0 < p₂ → ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
      IsLeast
        ((fun y : ↥(Rubinstein.Lecture04.nonnegOrthant 2) => p₁ * y.val 0 + p₂ * y.val 1) ''
          {y | sqrtSumSquared x ≤ sqrtSumSquared y})
        (p₁ * p₂ / (p₁ + p₂) * sqrtSumSquared x) := by
  intro p₁ p₂ hp₁ hp₂ x
  obtain ⟨t, ht0, htx⟩ : ∃ t : ℝ, 0 ≤ t ∧ sqrtSumSquared x = t ^ 2 :=
    ⟨Real.sqrt (x.val 0) + Real.sqrt (x.val 1), by positivity, rfl⟩
  rw [htx]
  refine ⟨⟨⟨![(t * p₂ / (p₁ + p₂)) ^ 2, (t * p₁ / (p₁ + p₂)) ^ 2],
    Fin.forall_fin_two.mpr ⟨sq_nonneg _, sq_nonneg _⟩⟩, ?_, ?_⟩, ?_⟩
  · change t ^ 2 ≤ (Real.sqrt ((t * p₂ / (p₁ + p₂)) ^ 2) +
      Real.sqrt ((t * p₁ / (p₁ + p₂)) ^ 2)) ^ 2
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
    have hsum : t * p₂ / (p₁ + p₂) + t * p₁ / (p₁ + p₂) = t := by
      field_simp
      ring
    rw [hsum]
  · change p₁ * (t * p₂ / (p₁ + p₂)) ^ 2 + p₂ * (t * p₁ / (p₁ + p₂)) ^ 2 =
      p₁ * p₂ / (p₁ + p₂) * t ^ 2
    field_simp
    ring
  · rintro _ ⟨y, hy, rfl⟩
    have hy' : t ^ 2 ≤ sqrtSumSquared y := hy
    have hc : 0 ≤ p₁ * p₂ / (p₁ + p₂) := by positivity
    have hcs : ∀ A B : ℝ, p₁ * p₂ / (p₁ + p₂) * (A + B) ^ 2 ≤ p₁ * A ^ 2 + p₂ * B ^ 2 := by
      intro A B
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (p₁ * A - p₂ * B)]
    have key := hcs (Real.sqrt (y.val 0)) (Real.sqrt (y.val 1))
    rw [Real.sq_sqrt (y.property 0), Real.sq_sqrt (y.property 1)] at key
    calc p₁ * p₂ / (p₁ + p₂) * t ^ 2 ≤ p₁ * p₂ / (p₁ + p₂) * sqrtSumSquared y :=
          mul_le_mul_of_nonneg_left hy' hc
      _ ≤ p₁ * y.val 0 + p₂ * y.val 1 := key

/-- **`exams/pdf/mit-14121/MIT14121-PS4.pdf` — MIT 14.121 Problem Set 4, Question 1(d).** A
utility function `u` on `ℝ²₊` is continuous, strictly increasing (`StrictMono`) and
quasi-concave, with least cost of reaching each of its levels `u x` at strictly positive prices
`p₁`, `p₂` equal to `p₁ * p₂ / (p₁ + p₂) * u x`, exactly when `u = sqrtSumSquared`.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS4.md`, entry
`MIT4-P1-T6`. The four conjuncts on the left are the types of the binders `hcont`, `hinc`,
`hqc` and `hexp` of `isIdentityOnAxes_of_expenditure_eq`, reused unchanged. -/
theorem continuous_strictMono_quasiconcave_expenditure_eq_iff_eq_sqrtSumSquared
    (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ) :
    (Continuous u ∧ StrictMono u ∧ Rubinstein.Lecture04.IsQuasiconcaveOnOrthant u ∧
      ∀ p₁ p₂ : ℝ, 0 < p₁ → 0 < p₂ → ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
        IsLeast
          ((fun y : ↥(Rubinstein.Lecture04.nonnegOrthant 2) => p₁ * y.val 0 + p₂ * y.val 1) ''
            {y | u x ≤ u y})
          (p₁ * p₂ / (p₁ + p₂) * u x)) ↔
      u = sqrtSumSquared := by
  constructor
  · rintro ⟨hcont, hinc, hqc, hexp⟩
    funext z
    exact aux_utility_eq_sq_add u hcont hinc hqc hexp z (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) (Real.sq_sqrt (z.property 0)).symm (Real.sq_sqrt (z.property 1)).symm
  · rintro rfl
    exact ⟨aux_continuous_sqrtSumSquared, aux_strictMono_sqrtSumSquared,
      aux_isQuasiconcaveOnOrthant_sqrtSumSquared, aux_isLeast_cost_sqrtSumSquared⟩

end Exams.MIT14121.PS4
