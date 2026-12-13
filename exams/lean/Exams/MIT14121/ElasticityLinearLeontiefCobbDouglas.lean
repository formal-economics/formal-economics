/-
`exams/pdf/mit-14121/MIT14121-PS3.pdf` — MIT 14.121 Problem Set 3, Question 1: Mas-Colell,
Whinston and Green, *Microeconomic Theory*, Exercise 3.D.5 — the elasticity of substitution between
goods 1 and 2 for linear utility, for Leontief utility and for Cobb–Douglas utility. Externally
authored problem set; not a Rubinstein book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entries
`MIT3-P1-T5-linear`, `MIT3-P1-T5-leontief` and `MIT3-P1-T5-cobbDouglas`.
-/

import Exams.MIT14121.ElasticityOfSubstitution
import Exams.MIT14121.LinearLeontief

namespace Exams.MIT14121.PS3

/-- **The Cobb–Douglas utility function** at the exponents `α₁ = α₂ = 1`: the value `x₁ * x₂`, with
good `ℓ` at coordinate `ℓ - 1`. Printed text, and the election of this rendering:
`ledger/exam-reference/MIT14121-PS3.md`, entry `MIT3-P1-T5-cobbDouglas`, the `— (definiens) —` row
for `cobbDouglasUtility`. -/
def cobbDouglasUtility (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) : ℝ :=
  x.val 0 * x.val 1

/-- **The elasticities of substitution between goods 1 and 2 for linear utility** at prices `p`
and wealth `w`: the empty set of reals.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the source's.

Printed text: `ledger/exam-reference/MIT14121-PS3.md`, entry `MIT3-P1-T5-linear`, the
`— (answer form F) —` row. -/
def linearElasticities : (Fin 2 → ℝ) → ℝ → Set ℝ :=
  fun _ _ => ∅

/-- **The elasticities of substitution between goods 1 and 2 for Leontief utility** at prices `p`
and wealth `w`: the set whose one element is `0`.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the source's.

Printed text: `ledger/exam-reference/MIT14121-PS3.md`, entry `MIT3-P1-T5-leontief`, the
`— (answer form F) —` row. -/
def leontiefElasticities : (Fin 2 → ℝ) → ℝ → Set ℝ :=
  fun _ _ => {0}

/-- **The elasticities of substitution between goods 1 and 2 for Cobb–Douglas utility** at prices
`p` and wealth `w`: the set whose one element is `1`.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the source's.

Printed text: `ledger/exam-reference/MIT14121-PS3.md`, entry `MIT3-P1-T5-cobbDouglas`, the
`— (answer form F) —` row. -/
def cobbDouglasElasticities : (Fin 2 → ℝ) → ℝ → Set ℝ :=
  fun _ _ => {1}

/-- (Internal helper, not a book item.) -/
theorem aux_elast5_iff {D : (Fin 2 → ℝ) → ℝ → Set ↥(Rubinstein.Lecture04.nonnegOrthant 2)}
    {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k) {w : ℝ} {X₁ X₂ : ℝ → ℝ} {d F : ℝ}
    (hD : ∀ t, 0 < t →
      D ![t, p 1] w = {z | z.val 0 = X₁ t ∧ z.val 1 = X₂ t} ∧ 0 < X₁ t ∧ 0 < X₂ t)
    (hH : HasDerivAt (fun t => X₁ t / X₂ t) d (p 0))
    (hF : -(d * p 1) * ((p 0 / p 1) / (X₁ (p 0) / X₂ (p 0))) = F) (ξ : ℝ) :
    IsElasticityOfSubstitution D p w ξ ↔ ξ = F := by
  constructor
  · rintro ⟨δ, x₁, x₂, d', hδ, hset, hderiv, hξ⟩
    have hr : 0 < min δ (p 0) := lt_min hδ (hp 0)
    have hpin : ∀ t, |t - p 0| < min δ (p 0) → x₁ t = X₁ t ∧ x₂ t = X₂ t := by
      intro t ht
      have ht0 : 0 < t := by
        have h := abs_sub_lt_iff.mp (lt_of_lt_of_le ht (min_le_right δ (p 0)))
        linarith
      obtain ⟨hs, hx1, hx2⟩ := hset t (lt_of_lt_of_le ht (min_le_left δ (p 0)))
      have hmem : auxCesBundle (x₁ t) (x₂ t) hx1.le hx2.le ∈ D ![t, p 1] w := by
        rw [hs]
        exact ⟨rfl, rfl⟩
      rw [(hD t ht0).1] at hmem
      exact hmem
    have hev : (fun t => X₁ t / X₂ t) =ᶠ[nhds (p 0)] (fun t => x₁ t / x₂ t) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds (p 0) hr) fun t ht => ?_
      rw [Metric.mem_ball, Real.dist_eq] at ht
      obtain ⟨e1, e2⟩ := hpin t ht
      change X₁ t / X₂ t = x₁ t / x₂ t
      rw [e1, e2]
    have hd : d' = d := (hderiv.congr_of_eventuallyEq hev).unique hH
    obtain ⟨e1, e2⟩ := hpin (p 0) (by rw [sub_self, abs_zero]; exact hr)
    rw [hξ, hd, e1, e2, hF]
  · intro hξ
    refine ⟨p 0, X₁, X₂, d, hp 0, fun t ht => hD t ?_, hH, hξ.trans hF.symm⟩
    have h := abs_sub_lt_iff.mp ht
    linarith

/-- (Internal helper, not a book item.) -/
theorem aux_elast5_linear_not {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k) {w ξ : ℝ} (hw : 0 < w)
    (h : IsElasticityOfSubstitution (walrasianDemand (cesUtility 1)) p w ξ) : False := by
  obtain ⟨δ, x₁, x₂, d, hδ, hset, -, -⟩ := h
  obtain ⟨hs, hx1, hx2⟩ := hset (p 0) (by rw [sub_self, abs_zero]; exact hδ)
  have hq : ∀ k, 0 < (![p 0, p 1] : Fin 2 → ℝ) k := Fin.forall_fin_two.mpr ⟨hp 0, hp 1⟩
  rcases le_total (p 0) (p 1) with hle | hle
  · have hc : 0 ≤ w / p 0 := (div_pos hw (hp 0)).le
    have hmem : auxCesBundle (w / p 0) 0 hc le_rfl ∈
        walrasianDemand (cesUtility 1) ![p 0, p 1] w := by
      refine (mem_walrasianDemand_cesUtility_iff_mem_cesDemand 1 one_ne_zero _ hq w hw _).mpr
        ((aux_mem_cesDemand_one _ w _).mpr
          ⟨?_, fun _ => rfl, fun h' => absurd h' (not_lt.mpr hle)⟩)
      change p 0 * (w / p 0) + p 1 * 0 = w
      rw [mul_div_cancel₀ _ (hp 0).ne', mul_zero, add_zero]
    rw [hs] at hmem
    exact hx2.ne' hmem.2.symm
  · have hc : 0 ≤ w / p 1 := (div_pos hw (hp 1)).le
    have hmem : auxCesBundle 0 (w / p 1) le_rfl hc ∈
        walrasianDemand (cesUtility 1) ![p 0, p 1] w := by
      refine (mem_walrasianDemand_cesUtility_iff_mem_cesDemand 1 one_ne_zero _ hq w hw _).mpr
        ((aux_mem_cesDemand_one _ w _).mpr
          ⟨?_, fun h' => absurd h' (not_lt.mpr hle), fun _ => rfl⟩)
      change p 0 * 0 + p 1 * (w / p 1) = w
      rw [mul_div_cancel₀ _ (hp 1).ne', mul_zero, zero_add]
    rw [hs] at hmem
    exact hx1.ne' hmem.1.symm

/-- (Internal helper, not a book item.) -/
theorem aux_elast5_leontief_demand {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k) {w : ℝ} (hw : 0 < w)
    {t : ℝ} (ht : 0 < t) :
    walrasianDemand leontiefUtility ![t, p 1] w =
        {z | z.val 0 = w / (t + p 1) ∧ z.val 1 = w / (t + p 1)} ∧
      0 < w / (t + p 1) ∧ 0 < w / (t + p 1) := by
  have hq : ∀ k, 0 < (![t, p 1] : Fin 2 → ℝ) k := Fin.forall_fin_two.mpr ⟨ht, hp 1⟩
  have hm : 0 < w / (t + p 1) := div_pos hw (add_pos ht (hp 1))
  exact ⟨Set.ext fun z => mem_walrasianDemand_leontiefUtility_iff_mem_leontiefDemand _ hq w hw z,
    hm, hm⟩

/-- (Internal helper, not a book item.) -/
theorem aux_elast5_leontief_hasDerivAt {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k) {w : ℝ}
    (hw : 0 < w) : HasDerivAt (fun t => w / (t + p 1) / (w / (t + p 1))) 0 (p 0) :=
  (hasDerivAt_const (p 0) (1 : ℝ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds (hp 0)) fun _ ht =>
      div_self (div_pos hw (add_pos ht (hp 1))).ne')

/-- (Internal helper, not a book item.) -/
theorem aux_elast5_cd_bound {t q a b w : ℝ} (ht : 0 < t) (hq : 0 < q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : t * a + q * b ≤ w) : a * b ≤ w / (2 * t) * (w / (2 * q)) := by
  have hs : 0 ≤ t * a + q * b := by positivity
  have h1 : 4 * (t * a) * (q * b) ≤ (t * a + q * b) ^ 2 := four_mul_le_sq_add _ _
  have h2 : (t * a + q * b) ^ 2 ≤ w * w := by nlinarith
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  nlinarith

/-- (Internal helper, not a book item.) -/
theorem aux_elast5_cd_eq {t q a b w : ℝ} (ht : 0 < t) (hq : 0 < q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : 0 < w) (hab : t * a + q * b ≤ w) (hmax : w / (2 * t) * (w / (2 * q)) ≤ a * b) :
    a = w / (2 * t) ∧ b = w / (2 * q) := by
  have hs : 0 ≤ t * a + q * b := by positivity
  have h1 : 4 * (t * a) * (q * b) ≤ (t * a + q * b) ^ 2 := four_mul_le_sq_add _ _
  have h2 : w * w ≤ 4 * (t * a) * (q * b) := by
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)] at hmax
    nlinarith
  have h3 : w ≤ t * a + q * b := by nlinarith
  have h4 : t * a + q * b = w := le_antisymm hab h3
  have h5 : (t * a - q * b) ^ 2 = 0 := by nlinarith [sq_nonneg (t * a - q * b)]
  have h6 : t * a = q * b := sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h5)
  constructor
  · rw [eq_div_iff (by positivity)]
    linarith
  · rw [eq_div_iff (by positivity)]
    linarith

/-- (Internal helper, not a book item.) -/
theorem aux_elast5_cd_demand {t q w : ℝ} (ht : 0 < t) (hq : 0 < q) (hw : 0 < w) :
    walrasianDemand cobbDouglasUtility ![t, q] w =
      {z | z.val 0 = w / (2 * t) ∧ z.val 1 = w / (2 * q)} := by
  have hz0 : 0 ≤ w / (2 * t) := by positivity
  have hz1 : 0 ≤ w / (2 * q) := by positivity
  have hbud : t * (w / (2 * t)) + q * (w / (2 * q)) = w := by
    field_simp
    ring
  ext z
  constructor
  · rintro ⟨hzB, hzmax⟩
    have hzB' : t * z.val 0 + q * z.val 1 ≤ w := (aux_ces_mem_budgetSet_iff ![t, q] w z).mp hzB
    have hc : w / (2 * t) * (w / (2 * q)) ≤ z.val 0 * z.val 1 :=
      hzmax (auxCesBundle _ _ hz0 hz1) ((aux_ces_mem_budgetSet_iff ![t, q] w _).mpr hbud.le)
    exact aux_elast5_cd_eq ht hq (z.property 0) (z.property 1) hw hzB' hc
  · rintro ⟨h0, h1⟩
    refine ⟨(aux_ces_mem_budgetSet_iff ![t, q] w z).mpr ?_, fun y hy => ?_⟩
    · change t * z.val 0 + q * z.val 1 ≤ w
      rw [h0, h1]
      exact hbud.le
    · change y.val 0 * y.val 1 ≤ z.val 0 * z.val 1
      rw [h0, h1]
      exact aux_elast5_cd_bound ht hq (y.property 0) (y.property 1)
        ((aux_ces_mem_budgetSet_iff ![t, q] w y).mp hy)

/-- (Internal helper, not a book item.) -/
theorem aux_elast5_cd_hasDerivAt {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (fun t => w / (2 * t) / (w / (2 * p 1))) (p 1 * -(p 0 ^ 2)⁻¹) (p 0) := by
  have hw' : w ≠ 0 := hw.ne'
  have hq : p 1 ≠ 0 := (hp 1).ne'
  refine ((hasDerivAt_inv (hp 0).ne').const_mul (p 1)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds (hp 0)) fun t ht => ?_)
  have ht' : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
  change w / (2 * t) / (w / (2 * p 1)) = p 1 * t⁻¹
  field_simp

/-- (Internal helper, not a book item.) -/
theorem aux_elast5_cd_value {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k) {w : ℝ} (hw : 0 < w) :
    -(p 1 * -(p 0 ^ 2)⁻¹ * p 1) * ((p 0 / p 1) / (w / (2 * p 0) / (w / (2 * p 1)))) = 1 := by
  have hw' : w ≠ 0 := hw.ne'
  have h0 : p 0 ≠ 0 := (hp 0).ne'
  have h1 : p 1 ≠ 0 := (hp 1).ne'
  field_simp

/-- **MWG Exercise 3.D.5(d), third sentence, for linear utility** — MIT 14.121 Problem Set 3,
Question 1, sub-target `T5`. For the CES utility function at `ρ = 1`, at prices `p` with every
entry positive and at wealth `w > 0`, a real `ξ` is the elasticity of substitution between goods 1
and 2 exactly when it is in the answer form `linearElasticities p w`.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P1-T5-linear`; the reading of the question is the election disclosed at that entry's
`— (conclusion) —` row, and the reading of *linear utility* the election disclosed at entry
`MIT3-P1-T2-linear`'s `— (conclusion) —` row. -/
theorem isElasticityOfSubstitution_cesUtility_one_iff_mem_linearElasticities
    (p : Fin 2 → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w) (ξ : ℝ) :
    IsElasticityOfSubstitution (walrasianDemand (cesUtility 1)) p w ξ ↔
      ξ ∈ linearElasticities p w := by
  exact ⟨fun h => (aux_elast5_linear_not hp hw h).elim, fun h => False.elim h⟩

/-- **MWG Exercise 3.D.5(d), third sentence, for Leontief utility** — MIT 14.121 Problem Set 3,
Question 1, sub-target `T5`. For the Leontief utility function, at prices `p` with every entry
positive and at wealth `w > 0`, a real `ξ` is the elasticity of substitution between goods 1 and 2
exactly when it is in the answer form `leontiefElasticities p w`.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P1-T5-leontief`; the reading of the question is the election disclosed at entry
`MIT3-P1-T5-linear`'s `— (conclusion) —` row. -/
theorem isElasticityOfSubstitution_leontiefUtility_iff_mem_leontiefElasticities
    (p : Fin 2 → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w) (ξ : ℝ) :
    IsElasticityOfSubstitution (walrasianDemand leontiefUtility) p w ξ ↔
      ξ ∈ leontiefElasticities p w := by
  exact (aux_elast5_iff (D := walrasianDemand leontiefUtility) (X₁ := fun t => w / (t + p 1))
    (X₂ := fun t => w / (t + p 1)) (d := 0) (F := 0) hp
    (fun t ht => aux_elast5_leontief_demand hp hw ht) (aux_elast5_leontief_hasDerivAt hp hw)
    (by rw [zero_mul, neg_zero, zero_mul]) ξ).trans Iff.rfl

/-- **MWG Exercise 3.D.5(d), third sentence, for Cobb–Douglas utility** — MIT 14.121 Problem Set
3, Question 1, sub-target `T5`. For the Cobb–Douglas utility function `cobbDouglasUtility`, at
prices `p` with every entry positive and at wealth `w > 0`, a real `ξ` is the elasticity of
substitution between goods 1 and 2 exactly when it is in the answer form
`cobbDouglasElasticities p w`.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P1-T5-cobbDouglas`; the reading of *Cobb–Douglas* is the election disclosed at that entry's
`— (definiens) —` row for `cobbDouglasUtility`, and the reading of the question the election
disclosed at entry `MIT3-P1-T5-linear`'s `— (conclusion) —` row. -/
theorem isElasticityOfSubstitution_cobbDouglasUtility_iff_mem_cobbDouglasElasticities
    (p : Fin 2 → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w) (ξ : ℝ) :
    IsElasticityOfSubstitution (walrasianDemand cobbDouglasUtility) p w ξ ↔
      ξ ∈ cobbDouglasElasticities p w := by
  exact (aux_elast5_iff (D := walrasianDemand cobbDouglasUtility) (X₁ := fun t => w / (2 * t))
    (X₂ := fun _ => w / (2 * p 1)) (d := p 1 * -(p 0 ^ 2)⁻¹) (F := 1) hp
    (fun t ht => ⟨aux_elast5_cd_demand ht (hp 1) hw, div_pos hw (mul_pos two_pos ht),
      div_pos hw (mul_pos two_pos (hp 1))⟩)
    (aux_elast5_cd_hasDerivAt hp hw) (aux_elast5_cd_value hp hw) ξ).trans Iff.rfl

end Exams.MIT14121.PS3
