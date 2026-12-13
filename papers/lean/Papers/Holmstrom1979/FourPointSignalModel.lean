/-
Holmström (1979), "Moral Hazard and Observability": *Remarks:* (2), printed p. 86. Full
reference: `papers/README.md`.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Papers.Holmstrom1979.Informativeness
import Papers.Holmstrom1979.SignalModel

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979.AuxFourPoint

-- (Internal helper, not a book item.)
noncomputable def auxNu : Measure (ℝ × ℝ) :=
  Measure.dirac (0, 1) + Measure.dirac (0, 0) + Measure.dirac (1, 1) + Measure.dirac (1, 0)

-- (Internal helper, not a book item.)
lemma aux_integrable_auxNu (g : ℝ × ℝ → ℝ) : Integrable g auxNu := by
  simp [auxNu, integrable_dirac]

-- (Internal helper, not a book item.)
lemma aux_integral_auxNu (g : ℝ × ℝ → ℝ) :
    ∫ p, g p ∂auxNu = g (0, 1) + g (0, 0) + g (1, 1) + g (1, 0) := by
  simp [auxNu, integral_add_measure, integrable_dirac]

-- (Internal helper, not a book item.)
lemma aux_ae_auxNu (P : ℝ × ℝ → Prop) :
    (∀ᵐ p ∂auxNu, P p) ↔ P (0, 1) ∧ P (0, 0) ∧ P (1, 1) ∧ P (1, 0) := by
  simp [auxNu, and_assoc]

-- (Internal helper, not a book item.)
def auxP (x a : ℝ) : ℝ := (1 - x) + (2 * x - 1) * a

-- (Internal helper, not a book item.)
noncomputable def auxQ (y a : ℝ) : ℝ := (2 - y) / 3 + (2 * y - 1) / 3 * a

-- (Internal helper, not a book item.)
noncomputable def auxF (x y a : ℝ) : ℝ := auxP x a * auxQ y a

-- (Internal helper, not a book item.)
noncomputable def auxFa (x y a : ℝ) : ℝ := (2 * x - 1) * auxQ y a + auxP x a * ((2 * y - 1) / 3)

-- (Internal helper, not a book item.)
noncomputable def auxFaa (x y _a : ℝ) : ℝ := 2 * ((2 * x - 1) * ((2 * y - 1) / 3))

-- (Internal helper, not a book item.)
noncomputable def auxU (w : ℝ) : ℝ := w - w ^ 2 / 8

-- (Internal helper, not a book item.)
noncomputable def auxV (a : ℝ) : ℝ := 7 / 8 * a ^ 2

-- (Internal helper, not a book item.)
noncomputable def auxModel : SignalModel ℝ where
  A := Icc (1 / 4) (3 / 4)
  ν := auxNu
  U := auxU
  V := auxV
  G := fun w => w
  f := auxF
  fa := auxFa
  faa := auxFaa
  c := -1
  d := 0
  Hbar := 7 / 32

-- (Internal helper, not a book item.)
lemma aux_model_ν : auxModel.ν = auxNu := rfl

-- (Internal helper, not a book item.)
lemma aux_model_U : auxModel.U = auxU := rfl

-- (Internal helper, not a book item.)
lemma aux_model_f : auxModel.f = auxF := rfl

-- (Internal helper, not a book item.)
lemma aux_f_zero_one (b : ℝ) : auxF 0 1 b = (1 - b) * (1 + b) / 3 := by
  simp only [auxF, auxP, auxQ]; ring

-- (Internal helper, not a book item.)
lemma aux_f_zero_zero (b : ℝ) : auxF 0 0 b = (1 - b) * (2 - b) / 3 := by
  simp only [auxF, auxP, auxQ]; ring

-- (Internal helper, not a book item.)
lemma aux_f_one_one (b : ℝ) : auxF 1 1 b = b * (1 + b) / 3 := by
  simp only [auxF, auxP, auxQ]; ring

-- (Internal helper, not a book item.)
lemma aux_f_one_zero (b : ℝ) : auxF 1 0 b = b * (2 - b) / 3 := by
  simp only [auxF, auxP, auxQ]; ring

-- (Internal helper, not a book item.)
lemma aux_f_zero_sum (b : ℝ) : auxF 0 1 b + auxF 0 0 b = 1 - b := by
  rw [aux_f_zero_one, aux_f_zero_zero]; ring

-- (Internal helper, not a book item.)
lemma aux_f_one_sum (b : ℝ) : auxF 1 1 b + auxF 1 0 b = b := by
  rw [aux_f_one_one, aux_f_one_zero]; ring

-- (Internal helper, not a book item.)
lemma aux_f_pos {b : ℝ} (hb : b ∈ auxModel.A) :
    0 < auxF 0 1 b ∧ 0 < auxF 0 0 b ∧ 0 < auxF 1 1 b ∧ 0 < auxF 1 0 b := by
  obtain ⟨h1, h2⟩ := hb
  rw [aux_f_zero_one, aux_f_zero_zero, aux_f_one_one, aux_f_one_zero]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

-- (Internal helper, not a book item.)
lemma aux_agentEU (σ : ℝ → ℝ → ℝ) (b : ℝ) :
    auxModel.agentEU σ b =
      (auxU (σ 0 1) - auxV b) * auxF 0 1 b + (auxU (σ 0 0) - auxV b) * auxF 0 0 b +
        (auxU (σ 1 1) - auxV b) * auxF 1 1 b + (auxU (σ 1 0) - auxV b) * auxF 1 0 b :=
  aux_integral_auxNu _

-- (Internal helper, not a book item.)
lemma aux_principalEU (σ : ℝ → ℝ → ℝ) (b : ℝ) :
    auxModel.principalEU σ b =
      (0 - σ 0 1) * auxF 0 1 b + (0 - σ 0 0) * auxF 0 0 b + (1 - σ 1 1) * auxF 1 1 b +
        (1 - σ 1 0) * auxF 1 0 b :=
  aux_integral_auxNu _

-- (Internal helper, not a book item.)
lemma aux_agentEU_payoffOnly {t : ℝ → ℝ} (ht0 : t 0 = 0) (ht1 : t 1 = 1) (b : ℝ) :
    auxModel.agentEU (payoffOnly t) b = 7 / 8 * b - 7 / 8 * b ^ 2 := by
  rw [aux_agentEU]
  simp only [payoffOnly, ht0, ht1, auxU, auxV]
  linear_combination (-(7 / 8 * b ^ 2)) * aux_f_zero_sum b +
    (7 / 8 - 7 / 8 * b ^ 2) * aux_f_one_sum b

-- (Internal helper, not a book item.)
lemma aux_principalEU_payoffOnly {t : ℝ → ℝ} (ht0 : t 0 = 0) (ht1 : t 1 = 1) (b : ℝ) :
    auxModel.principalEU (payoffOnly t) b = 0 := by
  rw [aux_principalEU]
  simp only [payoffOnly, ht0, ht1]
  ring

-- (Internal helper, not a book item.)
lemma aux_hasDerivAt_affine (α β b : ℝ) : HasDerivAt (fun b' => α + β * b') β b :=
  (((hasDerivAt_id' b).const_mul β).const_add α).congr_deriv (mul_one β)

-- (Internal helper, not a book item.)
lemma aux_hasDerivAt_auxF (x y b : ℝ) : HasDerivAt (fun a => auxF x y a) (auxFa x y b) b :=
  (aux_hasDerivAt_affine (1 - x) (2 * x - 1) b).mul
    (aux_hasDerivAt_affine ((2 - y) / 3) ((2 * y - 1) / 3) b)

-- (Internal helper, not a book item.)
lemma aux_hasDerivAt_auxFa (x y b : ℝ) : HasDerivAt (fun a => auxFa x y a) (auxFaa x y b) b := by
  have e : (fun a => auxFa x y a) = fun a => ((2 * x - 1) * ((2 - y) / 3) +
      (1 - x) * ((2 * y - 1) / 3)) + auxFaa x y b * a := by
    funext a; simp only [auxFa, auxFaa, auxP, auxQ]; ring
  rw [e]
  exact aux_hasDerivAt_affine _ _ b

-- (Internal helper, not a book item.)
lemma aux_hasDerivAt_auxU (w : ℝ) : HasDerivAt auxU (1 - w / 4) w :=
  ((hasDerivAt_id' w).sub ((hasDerivAt_pow 2 w).div_const 8)).congr_deriv (by ring)

-- (Internal helper, not a book item.)
lemma aux_deriv_auxU : deriv auxU = fun w => 1 - w / 4 :=
  deriv_eq aux_hasDerivAt_auxU

-- (Internal helper, not a book item.)
lemma aux_hasDerivAt_deriv_auxU (w : ℝ) : HasDerivAt (deriv auxU) (-(1 / 4)) w := by
  rw [aux_deriv_auxU]
  exact (((hasDerivAt_id' w).div_const 4).const_sub 1).congr_deriv (by ring)

-- (Internal helper, not a book item.)
lemma aux_hasDerivAt_auxV (b : ℝ) : HasDerivAt auxV (7 / 4 * b) b :=
  ((hasDerivAt_pow 2 b).const_mul (7 / 8)).congr_deriv (by ring)

-- (Internal helper, not a book item.)
lemma aux_accPt {b : ℝ} (hb : b ∈ auxModel.A) : AccPt b (𝓟 auxModel.A) :=
  (uniqueDiffOn_Icc (by norm_num) b hb).accPt

-- (Internal helper, not a book item.)
lemma aux_standing : auxModel.Standing where
  agent_riskAverse :=
    ⟨fun w => (aux_hasDerivAt_auxU w).differentiableAt,
      fun w => (aux_hasDerivAt_deriv_auxU w).differentiableAt,
      fun w => by rw [aux_model_U, (aux_hasDerivAt_deriv_auxU w).deriv]; norm_num⟩
  principal_concave :=
    ⟨fun w => (hasDerivAt_id' w).differentiableAt,
      by
        change Differentiable ℝ (deriv fun w : ℝ => w)
        rw [deriv_id'']
        exact differentiable_const 1,
      fun w => by
        change deriv (deriv fun w : ℝ => w) w ≤ 0
        rw [deriv_id'', deriv_const]⟩
  density := fun b _ => ⟨aux_integrable_auxNu _, by
    change ∫ p, auxF p.1 p.2 b ∂auxNu = 1
    rw [aux_integral_auxNu]
    linear_combination aux_f_zero_sum b + aux_f_one_sum b⟩
  support := fun b hb => by
    rw [aux_model_ν, aux_model_f, aux_ae_auxNu]
    exact aux_f_pos hb
  derivs_wellDefined := fun b hb => ⟨aux_accPt hb, fun x y =>
    ⟨(aux_hasDerivAt_auxF x y b).hasDerivWithinAt, (aux_hasDerivAt_auxFa x y b).hasDerivWithinAt⟩⟩

-- (Internal helper, not a book item.)
lemma aux_marginalDisutilityPos : auxModel.MarginalDisutilityPos := fun b hb =>
  ⟨(aux_hasDerivAt_auxV b).differentiableAt.differentiableWithinAt, by
    change 0 < derivWithin auxV auxModel.A b
    rw [((aux_hasDerivAt_auxV b).hasDerivWithinAt (s := auxModel.A)).derivWithin
      (uniqueDiffOn_Icc (by norm_num) b hb)]
    linarith [hb.1]⟩

-- (Internal helper, not a book item.)
lemma aux_payoffDist (t b : ℝ) :
    auxModel.payoffDist t b = (if 0 ≤ t then 1 else 0) +
      ((if 0 ≤ t then -1 else 0) + (if 1 ≤ t then 1 else 0)) * b := by
  rw [SignalModel.payoffDist, aux_model_ν, aux_model_f,
    ← integral_indicator (measurable_fst measurableSet_Iic), aux_integral_auxNu]
  simp only [Set.indicator, mem_preimage, mem_Iic]
  have h0 := aux_f_zero_sum b
  have h1 := aux_f_one_sum b
  split_ifs <;> linarith

-- (Internal helper, not a book item.)
lemma aux_hasDerivWithinAt_payoffDist (t b : ℝ) :
    HasDerivWithinAt (fun b' => auxModel.payoffDist t b')
      ((if 0 ≤ t then -1 else 0) + (if 1 ≤ t then 1 else 0)) auxModel.A b := by
  rw [show (fun b' => auxModel.payoffDist t b') = fun b' => (if 0 ≤ t then 1 else 0) +
      ((if 0 ≤ t then -1 else 0) + (if 1 ≤ t then 1 else 0)) * b' from
    funext (aux_payoffDist t)]
  exact (aux_hasDerivAt_affine _ _ b).hasDerivWithinAt

-- (Internal helper, not a book item.)
lemma aux_faNonpos : auxModel.FaNonpos := fun b _ t =>
  ⟨_, aux_hasDerivWithinAt_payoffDist t b, by split_ifs <;> linarith⟩

-- (Internal helper, not a book item.)
lemma aux_faNegSomewhere : auxModel.FaNegSomewhere := fun b _ =>
  ⟨0, _, aux_hasDerivWithinAt_payoffDist 0 b, by norm_num⟩

-- (Internal helper, not a book item.)
lemma aux_inFootnote21Class : auxModel.InFootnote21Class := by
  refine Or.inr fun a ha ⟨hbar, h⟩ => ?_
  obtain ⟨ha1, ha2⟩ := ha
  rw [aux_model_ν, aux_ae_auxNu] at h
  obtain ⟨-, -, e1, e2⟩ := h
  have e : auxFa 1 1 a / auxF 1 1 a = auxFa 1 0 a / auxF 1 0 a := e1.trans e2.symm
  rw [div_eq_div_iff (by rw [aux_f_one_one]; positivity)
    (by rw [aux_f_one_zero]; nlinarith)] at e
  simp only [auxFa, auxF, auxP, auxQ] at e
  nlinarith

-- (Internal helper, not a book item.)
lemma aux_isInformative : IsInformative auxModel.A auxModel.ν auxModel.f := by
  rintro ⟨g, h, hgh⟩
  rw [aux_model_ν, aux_model_f] at hgh
  obtain ⟨-, -, a1, a2⟩ := (aux_ae_auxNu _).mp (hgh (1 / 4) ⟨le_rfl, by norm_num⟩)
  obtain ⟨-, -, b1, b2⟩ := (aux_ae_auxNu _).mp (hgh (3 / 4) ⟨by norm_num, le_rfl⟩)
  have key : auxF 1 1 (1 / 4) * auxF 1 0 (3 / 4) = auxF 1 0 (1 / 4) * auxF 1 1 (3 / 4) := by
    rw [a1, a2, b1, b2]; ring
  rw [aux_f_one_one, aux_f_one_zero, aux_f_one_zero, aux_f_one_one] at key
  norm_num at key

-- (Internal helper, not a book item.)
lemma aux_isArgmax_payoffOnly {t : ℝ → ℝ} (ht0 : t 0 = 0) (ht1 : t 1 = 1) :
    Rubinstein.Lecture03.IsArgmax (auxModel.agentEU (payoffOnly t)) auxModel.A (1 / 2) := by
  refine ⟨⟨by norm_num, by norm_num⟩, fun b _ => ?_⟩
  rw [aux_agentEU_payoffOnly ht0 ht1, aux_agentEU_payoffOnly ht0 ht1]
  nlinarith [sq_nonneg (b - 1 / 2)]

-- (Internal helper, not a book item.)
lemma aux_eq_of_isArgmax_payoffOnly {t : ℝ → ℝ} (ht0 : t 0 = 0) (ht1 : t 1 = 1) (b : ℝ)
    (hb : Rubinstein.Lecture03.IsArgmax (auxModel.agentEU (payoffOnly t)) auxModel.A b) :
    b = 1 / 2 := by
  have h := hb.2 (1 / 2) (aux_isArgmax_payoffOnly ht0 ht1).1
  rw [aux_agentEU_payoffOnly ht0 ht1, aux_agentEU_payoffOnly ht0 ht1] at h
  nlinarith [sq_nonneg (b - 1 / 2)]

-- (Internal helper, not a book item.)
lemma aux_mem_interior : (1 / 2 : ℝ) ∈ interior auxModel.A := by
  change (1 / 2 : ℝ) ∈ interior (Icc (1 / 4) (3 / 4))
  rw [interior_Icc]
  constructor <;> norm_num

-- (Internal helper, not a book item.)
lemma aux_isFeasible_payoffOnly {t : ℝ → ℝ} (ht0 : t 0 = 0) (ht1 : t 1 = 1) :
    auxModel.IsFeasible (payoffOnly t) (1 / 2) := by
  refine ⟨⟨?_, fun b _ => aux_integrable_auxNu _⟩, aux_integrable_auxNu _, ?_,
    aux_isArgmax_payoffOnly ht0 ht1⟩
  · rw [aux_model_ν, aux_ae_auxNu]
    simp only [payoffOnly, ht0, ht1]
    norm_num [auxModel]
  · rw [aux_agentEU_payoffOnly ht0 ht1]
    norm_num [auxModel]

-- (Internal helper, not a book item.)
lemma aux_band_of_inClass {σ : ℝ → ℝ → ℝ} (hσ : auxModel.InClass σ) :
    σ 0 1 ≤ 0 ∧ σ 0 0 ≤ 0 ∧ σ 1 1 ≤ 1 ∧ σ 1 0 ≤ 1 := by
  have h := hσ.1
  rw [aux_model_ν, aux_ae_auxNu] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by simpa [auxModel] using h1.2, by simpa [auxModel] using h2.2,
    by simpa [auxModel] using h3.2, by simpa [auxModel] using h4.2⟩

-- (Internal helper, not a book item.)
lemma aux_principalEU_add_two_mul_agentEU_le {σ : ℝ → ℝ → ℝ}
    (hσ : σ 0 1 ≤ 0 ∧ σ 0 0 ≤ 0 ∧ σ 1 1 ≤ 1 ∧ σ 1 0 ≤ 1) {b : ℝ} (hb : b ∈ auxModel.A) :
    auxModel.principalEU σ b + 2 * auxModel.agentEU σ b ≤ 7 / 16 := by
  rw [aux_principalEU, aux_agentEU]
  obtain ⟨p1, p2, p3, p4⟩ := aux_f_pos hb
  have k0 : ∀ w : ℝ, w ≤ 0 → 0 - w + 2 * auxU w ≤ 0 := by
    intro w hw; simp only [auxU]; nlinarith
  have k1 : ∀ w : ℝ, w ≤ 1 → 1 - w + 2 * auxU w ≤ 7 / 4 := by
    intro w hw; simp only [auxU]; nlinarith
  have q1 := mul_le_mul_of_nonneg_right (k0 _ hσ.1) p1.le
  have q2 := mul_le_mul_of_nonneg_right (k0 _ hσ.2.1) p2.le
  have q3 := mul_le_mul_of_nonneg_right (k1 _ hσ.2.2.1) p3.le
  have q4 := mul_le_mul_of_nonneg_right (k1 _ hσ.2.2.2) p4.le
  have s0 := aux_f_zero_sum b
  have s1 := aux_f_one_sum b
  have hV : auxV b * (auxF 0 1 b + auxF 0 0 b + (auxF 1 1 b + auxF 1 0 b)) = 7 / 8 * b ^ 2 := by
    rw [s0, s1]; simp only [auxV]; ring
  nlinarith [sq_nonneg (b - 1 / 2)]

-- (Internal helper, not a book item.)
lemma aux_isSecondBest_payoffOnly {t : ℝ → ℝ} (ht0 : t 0 = 0) (ht1 : t 1 = 1) :
    auxModel.IsSecondBest t (1 / 2) := by
  refine ⟨aux_isFeasible_payoffOnly ht0 ht1, fun s' a' hfeas => ?_⟩
  obtain ⟨hcl, -, hpart, hmax⟩ := hfeas
  have hbd := aux_principalEU_add_two_mul_agentEU_le (aux_band_of_inClass hcl) hmax.1
  rw [aux_principalEU_payoffOnly ht0 ht1]
  have hH : auxModel.Hbar = 7 / 32 := rfl
  linarith

-- (Internal helper, not a book item.)
lemma aux_not_strictlyParetoDominates {t : ℝ → ℝ} (ht0 : t 0 = 0) (ht1 : t 1 = 1) :
    ¬ ∃ (σ : ℝ → ℝ → ℝ) (a' : ℝ), auxModel.StrictlyParetoDominates σ a' t (1 / 2) := by
  rintro ⟨σ, a', hcl, -, hmax, hprin, hagent⟩
  have hbd := aux_principalEU_add_two_mul_agentEU_le (aux_band_of_inClass hcl) hmax.1
  rw [aux_principalEU_payoffOnly ht0 ht1] at hprin
  rw [aux_agentEU_payoffOnly ht0 ht1] at hagent
  linarith

end Papers.Holmstrom1979.AuxFourPoint
