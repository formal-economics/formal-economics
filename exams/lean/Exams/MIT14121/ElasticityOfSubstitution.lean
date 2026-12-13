/-
`exams/pdf/mit-14121/MIT14121-PS3.pdf` — MIT 14.121 Problem Set 3, Question 1: Mas-Colell,
Whinston and Green, *Microeconomic Theory*, Exercise 3.D.5 — the elasticity of substitution between
goods 1 and 2, and its value for the CES utility function. Externally authored problem set; not a
Rubinstein book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entries
`MIT3-P1-T4` and `MIT3-P1-T4-book`.
-/

import Exams.MIT14121.CESDemand
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace Exams.MIT14121.PS3

/-- **The elasticity of substitution between goods 1 and 2** of the demand correspondence `D` at
prices `p` and wealth `w`: `ξ` is that elasticity when, for some `δ > 0`, some functions
`x₁ x₂ : ℝ → ℝ` and some real `d`, at every price vector `(t, p₂)` with `|t - p₁| < δ` the demand
`D (t, p₂) w` is the single bundle `(x₁ t, x₂ t)`, both of whose coordinates are positive, the ratio
`t ↦ x₁ t / x₂ t` has the derivative `d` at `p₁`, and
`ξ = -(d * p₂) * ((p₁ / p₂) / (x₁ p₁ / x₂ p₁))`. Good `ℓ` is coordinate `ℓ - 1`. Printed text, and
the elections of this rendering: `ledger/exam-reference/MIT14121-PS3.md`, entry `MIT3-P1-T4`, the
`— (definiens) —` row for `IsElasticityOfSubstitution`. -/
def IsElasticityOfSubstitution
    (D : (Fin 2 → ℝ) → ℝ → Set ↥(Rubinstein.Lecture04.nonnegOrthant 2))
    (p : Fin 2 → ℝ) (w ξ : ℝ) : Prop :=
  ∃ (δ : ℝ) (x₁ x₂ : ℝ → ℝ) (d : ℝ), 0 < δ ∧
    (∀ t : ℝ, |t - p 0| < δ →
      D ![t, p 1] w = {z | z.val 0 = x₁ t ∧ z.val 1 = x₂ t} ∧ 0 < x₁ t ∧ 0 < x₂ t) ∧
    HasDerivAt (fun t => x₁ t / x₂ t) d (p 0) ∧
    ξ = -(d * p 1) * ((p 0 / p 1) / (x₁ (p 0) / x₂ (p 0)))

/-- (Internal helper, not a book item.) -/
theorem aux_elast_demand_eq {ρ : ℝ} (hρ0 : ρ ≠ 0) (hρ1 : ρ < 1) {p : Fin 2 → ℝ}
    (hp : ∀ k, 0 < p k) {w : ℝ} (hw : 0 < w) {t : ℝ} (ht : 0 < t) :
    walrasianDemand (cesUtility ρ) ![t, p 1] w =
        {z | z.val 0 = w * t ^ (1 / (ρ - 1)) / (t ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1))) ∧
          z.val 1 = w * p 1 ^ (1 / (ρ - 1)) / (t ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1)))} ∧
      0 < w * t ^ (1 / (ρ - 1)) / (t ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1))) ∧
      0 < w * p 1 ^ (1 / (ρ - 1)) / (t ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1))) := by
  have hq : ∀ k, 0 < (![t, p 1] : Fin 2 → ℝ) k := Fin.forall_fin_two.mpr ⟨ht, hp 1⟩
  exact ⟨Set.ext fun z =>
    (mem_walrasianDemand_cesUtility_iff_mem_cesDemand ρ hρ0 _ hq w hw z).trans
      (aux_mem_cesDemand_of_lt_one hρ1 _ w z),
    aux_ces_formula_pos ρ hq hw 0, aux_ces_formula_pos ρ hq hw 1⟩

/-- (Internal helper, not a book item.) -/
theorem aux_elast_coord_eq_zero {ρ : ℝ} (hρ1 : 1 < ρ) {q : Fin 2 → ℝ} (hq : ∀ k, 0 < q k)
    {w : ℝ} (hw : 0 < w) {z : ↥(Rubinstein.Lecture04.nonnegOrthant 2)}
    (hz : z ∈ walrasianDemand (cesUtility ρ) q w) : z.val 0 = 0 ∨ z.val 1 = 0 := by
  have h := (mem_walrasianDemand_cesUtility_iff_mem_cesDemand ρ (zero_lt_one.trans hρ1).ne' q
    hq w hw z).mp hz
  rcases (aux_mem_cesDemand_of_one_lt hρ1 q w z).mp h with ⟨-, -, h1⟩ | ⟨-, h0, -⟩
  · exact Or.inr h1
  · exact Or.inl h0

/-- (Internal helper, not a book item.) -/
theorem aux_elast_ratio {ρ w t q : ℝ} (hw : 0 < w) (ht : 0 < t) (hq : 0 < q) :
    w * t ^ (1 / (ρ - 1)) / (t ^ (ρ / (ρ - 1)) + q ^ (ρ / (ρ - 1))) /
        (w * q ^ (1 / (ρ - 1)) / (t ^ (ρ / (ρ - 1)) + q ^ (ρ / (ρ - 1)))) =
      t ^ (1 / (ρ - 1)) / q ^ (1 / (ρ - 1)) := by
  have hS : 0 < t ^ (ρ / (ρ - 1)) + q ^ (ρ / (ρ - 1)) :=
    add_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hq _)
  rw [div_div_div_cancel_right₀ hS.ne', mul_div_mul_left _ _ hw.ne']

/-- (Internal helper, not a book item.) -/
theorem aux_elast_hasDerivAt {a P Q : ℝ} (hP : 0 < P) :
    HasDerivAt (fun t => t ^ a / Q ^ a) (a * P ^ (a - 1) / Q ^ a) P :=
  (Real.hasDerivAt_rpow_const (Or.inl hP.ne')).div_const (Q ^ a)

/-- (Internal helper, not a book item.) -/
theorem aux_elast_value {ρ P Q : ℝ} (hρ1 : ρ ≠ 1) (hP : 0 < P) (hQ : 0 < Q) :
    -(1 / (ρ - 1) * P ^ (1 / (ρ - 1) - 1) / Q ^ (1 / (ρ - 1)) * Q) *
        (P / Q / (P ^ (1 / (ρ - 1)) / Q ^ (1 / (ρ - 1)))) = 1 / (1 - ρ) := by
  have hPa : 0 < P ^ (1 / (ρ - 1)) := Real.rpow_pos_of_pos hP _
  have hQa : 0 < Q ^ (1 / (ρ - 1)) := Real.rpow_pos_of_pos hQ _
  have h1 : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ1
  have h2 : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ1.symm
  rw [Real.rpow_sub_one hP.ne']
  field_simp
  ring

/-- (Internal helper, not a book item.) -/
theorem aux_elast_exists {ρ : ℝ} (hρ0 : ρ ≠ 0) (hρ1 : ρ < 1) {p : Fin 2 → ℝ}
    (hp : ∀ k, 0 < p k) {w : ℝ} (hw : 0 < w) :
    IsElasticityOfSubstitution (walrasianDemand (cesUtility ρ)) p w (1 / (1 - ρ)) := by
  refine ⟨p 0, fun t => w * t ^ (1 / (ρ - 1)) / (t ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1))),
    fun t => w * p 1 ^ (1 / (ρ - 1)) / (t ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1))),
    1 / (ρ - 1) * p 0 ^ (1 / (ρ - 1) - 1) / p 1 ^ (1 / (ρ - 1)), hp 0, fun t ht => ?_, ?_, ?_⟩
  · have h := abs_sub_lt_iff.mp ht
    exact aux_elast_demand_eq hρ0 hρ1 hp hw (by linarith)
  · refine (aux_elast_hasDerivAt (hp 0)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds (hp 0)) fun t ht => ?_)
    exact aux_elast_ratio hw ht (hp 1)
  · change 1 / (1 - ρ) = -(1 / (ρ - 1) * p 0 ^ (1 / (ρ - 1) - 1) / p 1 ^ (1 / (ρ - 1)) * p 1) *
      (p 0 / p 1 / (w * p 0 ^ (1 / (ρ - 1)) / (p 0 ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1))) /
        (w * p 1 ^ (1 / (ρ - 1)) / (p 0 ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1))))))
    rw [aux_elast_ratio hw (hp 0) (hp 1), aux_elast_value hρ1.ne (hp 0) (hp 1)]

/-- (Internal helper, not a book item.) -/
theorem aux_elast_unique {ρ : ℝ} (hρ0 : ρ ≠ 0) (hρ1 : ρ < 1) {p : Fin 2 → ℝ}
    (hp : ∀ k, 0 < p k) {w ξ : ℝ} (hw : 0 < w)
    (h : IsElasticityOfSubstitution (walrasianDemand (cesUtility ρ)) p w ξ) :
    ξ = 1 / (1 - ρ) := by
  obtain ⟨δ, x₁, x₂, d, hδ, hset, hderiv, hξ⟩ := h
  have hr : 0 < min δ (p 0) := lt_min hδ (hp 0)
  have hEU : ∀ t, |t - p 0| < min δ (p 0) →
      0 < t ∧ x₁ t = w * t ^ (1 / (ρ - 1)) / (t ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1))) ∧
        x₂ t = w * p 1 ^ (1 / (ρ - 1)) / (t ^ (ρ / (ρ - 1)) + p 1 ^ (ρ / (ρ - 1))) := by
    intro t ht
    have ht0 : 0 < t := by
      have h := abs_sub_lt_iff.mp (lt_of_lt_of_le ht (min_le_right δ (p 0)))
      linarith
    obtain ⟨hs1, hx1, hx2⟩ := hset t (lt_of_lt_of_le ht (min_le_left δ (p 0)))
    have hmem : auxCesBundle (x₁ t) (x₂ t) hx1.le hx2.le ∈
        walrasianDemand (cesUtility ρ) ![t, p 1] w := by
      rw [hs1]
      exact ⟨rfl, rfl⟩
    rw [(aux_elast_demand_eq hρ0 hρ1 hp hw ht0).1] at hmem
    exact ⟨ht0, hmem⟩
  have hev : (fun t => t ^ (1 / (ρ - 1)) / p 1 ^ (1 / (ρ - 1))) =ᶠ[nhds (p 0)]
      (fun t => x₁ t / x₂ t) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (p 0) hr) fun t ht => ?_
    rw [Metric.mem_ball, Real.dist_eq] at ht
    obtain ⟨ht0, e1, e2⟩ := hEU t ht
    change t ^ (1 / (ρ - 1)) / p 1 ^ (1 / (ρ - 1)) = x₁ t / x₂ t
    rw [e1, e2, aux_elast_ratio hw ht0 (hp 1)]
  have hd : d = 1 / (ρ - 1) * p 0 ^ (1 / (ρ - 1) - 1) / p 1 ^ (1 / (ρ - 1)) :=
    (hderiv.congr_of_eventuallyEq hev).unique (aux_elast_hasDerivAt (hp 0))
  obtain ⟨-, e1, e2⟩ := hEU (p 0) (by rw [sub_self, abs_zero]; exact hr)
  rw [hξ, e1, e2, hd, aux_elast_ratio hw (hp 0) (hp 1), aux_elast_value hρ1.ne (hp 0) (hp 1)]

/-- (Internal helper, not a book item.) -/
theorem aux_elast_not_exists {ρ : ℝ} (hρ1 : 1 < ρ) {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k) {w ξ : ℝ}
    (hw : 0 < w) (h : IsElasticityOfSubstitution (walrasianDemand (cesUtility ρ)) p w ξ) :
    False := by
  obtain ⟨δ, x₁, x₂, d, hδ, hset, -, -⟩ := h
  obtain ⟨hs, hx1, hx2⟩ := hset (p 0) (by rw [sub_self, abs_zero]; exact hδ)
  have hq : ∀ k, 0 < (![p 0, p 1] : Fin 2 → ℝ) k := Fin.forall_fin_two.mpr ⟨hp 0, hp 1⟩
  have hmem : auxCesBundle (x₁ (p 0)) (x₂ (p 0)) hx1.le hx2.le ∈
      walrasianDemand (cesUtility ρ) ![p 0, p 1] w := by
    rw [hs]
    exact ⟨rfl, rfl⟩
  rcases aux_elast_coord_eq_zero hρ1 hq hw hmem with h0 | h0
  · exact hx1.ne' h0
  · exact hx2.ne' h0

/-- **MWG Exercise 3.D.5(d), second sentence** — MIT 14.121 Problem Set 3, Question 1,
sub-target `T4`. For the CES utility function `cesUtility ρ` at a parameter `ρ` with `ρ ≠ 0` and
`ρ ≠ 1`, at prices `p` with every entry positive and at wealth `w > 0`: when the Walrasian demand
contains a bundle with both coordinates positive, `1 / (1 - ρ)` is the elasticity of substitution
between goods 1 and 2; and every such elasticity equals `1 / (1 - ρ)`.

`hρ0 : ρ ≠ 0` and `hρ1 : ρ ≠ 1` are conditions the printed sentence does not carry, added here and
stated openly: without either the statement is false — entry `MIT3-P1-T4`, the `hρ0` and `hρ1`
rows. The printed sentence stays registered untouched as
`isElasticityOfSubstitution_cesUtility_book` below (entry `MIT3-P1-T4-book`).

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P1-T4`; the class `ρ` ranges over is the election disclosed at that entry's `ρ` row, and the
reading of the printed identity the election disclosed at its `— (conclusion) —` row. -/
theorem isElasticityOfSubstitution_cesUtility (ρ : ℝ) (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1)
    (p : Fin 2 → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w) :
    ((∃ x ∈ walrasianDemand (cesUtility ρ) p w, 0 < x.val 0 ∧ 0 < x.val 1) →
      IsElasticityOfSubstitution (walrasianDemand (cesUtility ρ)) p w (1 / (1 - ρ))) ∧
    ∀ ξ : ℝ, IsElasticityOfSubstitution (walrasianDemand (cesUtility ρ)) p w ξ →
      ξ = 1 / (1 - ρ) := by
  rcases hρ1.lt_or_gt with h1 | h1
  · exact ⟨fun _ => aux_elast_exists hρ0 h1 hp hw, fun ξ h => aux_elast_unique hρ0 h1 hp hw h⟩
  · refine ⟨fun ⟨x, hx, hx0, hx1⟩ => ?_, fun ξ h => (aux_elast_not_exists h1 hp hw h).elim⟩
    rcases aux_elast_coord_eq_zero h1 hp hw hx with h0 | h0
    · exact absurd h0 hx0.ne'
    · exact absurd h0 hx1.ne'

/-- **MWG Exercise 3.D.5(d), second sentence, as printed** — MIT 14.121 Problem Set 3,
Question 1: the book-literal record. It is `isElasticityOfSubstitution_cesUtility` above with `hρ0`
and `hρ1` removed and nothing else changed, and it is false as registered: at `ρ = 1`,
`p = (2, 2)`, `w = 4` the bundle `(1, 1)` is in the Walrasian demand and no real is the elasticity
of substitution there.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P1-T4-book`; our corrected target is `isElasticityOfSubstitution_cesUtility` above. -/
theorem isElasticityOfSubstitution_cesUtility_book (ρ : ℝ)
    (p : Fin 2 → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w) :
    ((∃ x ∈ walrasianDemand (cesUtility ρ) p w, 0 < x.val 0 ∧ 0 < x.val 1) →
      IsElasticityOfSubstitution (walrasianDemand (cesUtility ρ)) p w (1 / (1 - ρ))) ∧
    ∀ ξ : ℝ, IsElasticityOfSubstitution (walrasianDemand (cesUtility ρ)) p w ξ →
      ξ = 1 / (1 - ρ) := by
  sorry

end Exams.MIT14121.PS3
