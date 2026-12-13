/-
Holmström (1979), §2 "Optimal sharing rules when the payoff alone is observed": the model of
§2 in Mirrlees' formulation, the program (1)–(3), the characterization (7), the adjoint
equation (8), the first-order constraint (6), and *Proposition 1.*

Bengt Holmström, "Moral Hazard and Observability," *The Bell Journal of Economics* 10(1),
Spring 1979, pp. 74–91: §2, printed pp. 75–78; *Proposition 1.*, printed p. 78; *Proof of
proposition 1*, Appendix, printed p. 90. Full reference: `papers/README.md`.

Faithfulness record: entry `H79-P1` in `ledger/paper-reference/Holmstrom1979.md`, paired with
the declaration-free record `H79-P1-book` in the same file.
-/
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ClusterPt
import Papers.Holmstrom1979.StochasticDominance
import Rubinstein.Lecture03.Satisficing

open MeasureTheory Set Filter Topology Asymptotics

namespace Papers.Holmstrom1979

/-- The data of the model: the action set `A`, the outcome set `X`, the utilities `U`, `G`, the
disutility `V`, the distribution function `F(x, a)`, the density `f(x, a)` with `fa`, `faa`, the
bounds `c`, `d`, and `H̄`. -/
structure Model where
  /-- The action set. -/
  A : Set ℝ
  /-- The outcome set: the domain of the integrals below and of the bound on a sharing rule. -/
  X : Set ℝ
  /-- The agent's utility of wealth. -/
  U : ℝ → ℝ
  /-- The agent's disutility of action. -/
  V : ℝ → ℝ
  /-- The principal's utility of wealth. -/
  G : ℝ → ℝ
  /-- The distribution function `F(x, a)`. -/
  F : ℝ → ℝ → ℝ
  /-- The density `f(x, a)`. -/
  f : ℝ → ℝ → ℝ
  /-- `f_a(x, a)`. -/
  fa : ℝ → ℝ → ℝ
  /-- `f_aa(x, a)`. -/
  faa : ℝ → ℝ → ℝ
  /-- The lower bound `c` on the agent's share. -/
  c : ℝ
  /-- The constant `d` of the upper bound `d + x` on the agent's share. -/
  d : ℝ
  /-- The agent's guaranteed expected utility `H̄`. -/
  Hbar : ℝ

namespace Model

variable (M : Model)

/-- The model's standing assumptions. -/
structure Standing : Prop where
  /-- `U` is twice differentiable with `U″ < 0` everywhere. -/
  agent_riskAverse : Differentiable ℝ M.U ∧ Differentiable ℝ (deriv M.U) ∧
    ∀ w, deriv (deriv M.U) w < 0
  /-- `G` is twice differentiable with `G″ ≤ 0` everywhere. -/
  principal_concave : Differentiable ℝ M.G ∧ Differentiable ℝ (deriv M.G) ∧
    ∀ w, deriv (deriv M.G) w ≤ 0
  /-- At every action, `f` is a nonnegative integrable function on `X` of integral `1`, and
  `F(y, ·) = ∫_{X ∩ (-∞, y]} f`. -/
  density : ∀ b ∈ M.A, (∀ x ∈ M.X, 0 ≤ M.f x b) ∧ IntegrableOn (fun x => M.f x b) M.X ∧
    ∫ x in M.X, M.f x b = 1 ∧ ∀ y, M.F y b = ∫ x in M.X ∩ Iic y, M.f x b
  /-- At every action, `f` is positive almost everywhere on `X`. -/
  support : ∀ b ∈ M.A, ∀ᵐ x ∂(volume.restrict M.X), 0 < M.f x b
  derivs_wellDefined : ∀ b ∈ M.A, AccPt b (𝓟 M.A) ∧ ∀ x,
    HasDerivWithinAt (fun b' => M.f x b') (M.fa x b) M.A b ∧
    HasDerivWithinAt (fun b' => M.fa x b') (M.faa x b) M.A b

/-- `s(x) ∈ [c, d + x]` at every outcome, with `U(s(x)) f(x, b)` integrable on `X` at every
action `b`. -/
def InClass (s : ℝ → ℝ) : Prop :=
  (∀ x ∈ M.X, s x ∈ Icc M.c (M.d + x)) ∧
  ∀ b ∈ M.A, IntegrableOn (fun x => M.U (s x) * M.f x b) M.X

/-- `∫ G(x − s(x)) f(x, b) dx` — the objective of (1) under the action `b`. -/
noncomputable def principalEU (s : ℝ → ℝ) (b : ℝ) : ℝ :=
  ∫ x in M.X, M.G (x - s x) * M.f x b

/-- `∫ (U(s(x)) − V(b)) f(x, b) dx` — the expectation in (2) and (3) under the action `b`. -/
noncomputable def agentEU (s : ℝ → ℝ) (b : ℝ) : ℝ :=
  ∫ x in M.X, (M.U (s x) - M.V b) * M.f x b

/-- `s` is in the class, the objective of (1) is integrable at `a`, and `(s, a)` meets (2) and
(3). -/
def IsFeasible (s : ℝ → ℝ) (a : ℝ) : Prop :=
  M.InClass s ∧ IntegrableOn (fun x => M.G (x - s x) * M.f x a) M.X ∧
  M.Hbar ≤ M.agentEU s a ∧ Rubinstein.Lecture03.IsArgmax (M.agentEU s) M.A a

/-- `(s, a)` is feasible and no feasible pair gives the principal a higher value of (1). -/
def IsSecondBest (s : ℝ → ℝ) (a : ℝ) : Prop :=
  M.IsFeasible s a ∧ ∀ s' a', M.IsFeasible s' a' → M.principalEU s' a' ≤ M.principalEU s a

/-- The left-hand side of (7) at the share `t` of the outcome `x`: `G′(x − t)/U′(t)`. -/
noncomputable def mrs (x t : ℝ) : ℝ := deriv M.G (x - t) / deriv M.U t

/-- The right-hand side of (7) at the outcome `x`: `λ + μ·f_a(x, a)/f(x, a)`. -/
noncomputable def rhs7 (a lam mu x : ℝ) : ℝ := lam + mu * (M.fa x a / M.f x a)

/-- (7) at `(s, a)` with the multipliers `λ`, `μ`: for almost every outcome, `s(x)` solves
`mrs x t = rhs7` whenever some share in `[c, d + x]` does; `s(x) = c` where `rhs7` is below
`mrs x t` at every share in `[c, d + x]`; `s(x) = d + x` where it is above at every share. -/
def Char7 (s : ℝ → ℝ) (a lam mu : ℝ) : Prop :=
  ∀ᵐ x ∂(volume.restrict M.X),
    ((∃ t ∈ Icc M.c (M.d + x), M.mrs x t = M.rhs7 a lam mu x) →
        M.mrs x (s x) = M.rhs7 a lam mu x) ∧
    ((∀ t ∈ Icc M.c (M.d + x), M.rhs7 a lam mu x < M.mrs x t) → s x = M.c) ∧
    ((∀ t ∈ Icc M.c (M.d + x), M.mrs x t < M.rhs7 a lam mu x) → s x = M.d + x)

/-- The expression in braces in (8): `∫ U(s(x)) f_aa(x, a) dx − V″(a)`. -/
noncomputable def braces8 (s : ℝ → ℝ) (a : ℝ) : ℝ :=
  (∫ x in M.X, M.U (s x) * M.faa x a) - derivWithin (derivWithin M.V M.A) M.A a

/-- (8) at `(s, a)` with the multiplier `μ`, its two integrals and `V″(a)` defined. -/
def Adjoint8 (s : ℝ → ℝ) (a mu : ℝ) : Prop :=
  IntegrableOn (fun x => M.G (x - s x) * M.fa x a) M.X ∧
  IntegrableOn (fun x => M.U (s x) * M.faa x a) M.X ∧
  DifferentiableWithinAt ℝ (derivWithin M.V M.A) M.A a ∧
  (∫ x in M.X, M.G (x - s x) * M.fa x a) + mu * M.braces8 s a = 0

/-- (6) at `(s, a)`, its integral defined. -/
def FOC6 (s : ℝ → ℝ) (a : ℝ) : Prop :=
  IntegrableOn (fun x => M.U (s x) * M.fa x a) M.X ∧
  ∫ x in M.X, M.U (s x) * M.fa x a = derivWithin M.V M.A a

/-- `V′ > 0` at every action. -/
def MarginalDisutilityPos : Prop :=
  ∀ b ∈ M.A, DifferentiableWithinAt ℝ M.V M.A b ∧ 0 < derivWithin M.V M.A b

def FaNonpos : Prop :=
  ∀ b ∈ M.A, ∀ y, ∃ D, HasDerivWithinAt (fun b' => M.F y b') D M.A b ∧ D ≤ 0

def FaNegSomewhere : Prop :=
  ∀ b ∈ M.A, ∃ y, ∃ D, HasDerivWithinAt (fun b' => M.F y b') D M.A b ∧ D < 0

/-- With `s` fixed, `principalEU s` has a positive derivative in the action at `a`. -/
def PrincipalWantsMoreEffort (s : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ D, HasDerivWithinAt (fun b => M.principalEU s b) D M.A a ∧ 0 < D

/-- At every outcome `x`, some share `t ∈ [c, d + x]` solves `mrs x t = λ`. -/
def FirstBestInBand (lam : ℝ) : Prop :=
  ∀ x ∈ M.X, ∃ t ∈ Icc M.c (M.d + x), M.mrs x t = lam

/-- `G′(x − t) > 0` at every outcome `x` and every share `t ∈ [c, d + x]`. -/
def PrincipalMarginalUtilityPos : Prop :=
  ∀ x ∈ M.X, ∀ t ∈ Icc M.c (M.d + x), 0 < deriv M.G (x - t)

/-- At every outcome `x`, `mrs x` is strictly increasing on `[c, d + x]`. -/
def MrsStrictMono : Prop :=
  ∀ x ∈ M.X, StrictMonoOn (M.mrs x) (Icc M.c (M.d + x))

/-- At `(s, a)`: `fa (·, a)` is integrable on `X`; the derivatives in the action, within `A`, of
`F(y, ·)`, of the total mass and of `principalEU s` are the integrals of `fa (·, a)` against the
same integrands; and `agentEU s` has the second-order expansion within `A` whose coefficients
are those integrals of `fa (·, a)` and `faa (·, a)`, net of `V′(a)` and `V″(a)`. -/
def DiffUnderIntegralAt (s : ℝ → ℝ) (a : ℝ) : Prop :=
  IntegrableOn (fun x => M.fa x a) M.X ∧
  (∀ y, HasDerivWithinAt (fun b => M.F y b) (∫ x in M.X ∩ Iic y, M.fa x a) M.A a) ∧
  HasDerivWithinAt (fun b => ∫ x in M.X, M.f x b) (∫ x in M.X, M.fa x a) M.A a ∧
  (fun b => M.agentEU s b - M.agentEU s a
      - ((∫ x in M.X, M.U (s x) * M.fa x a) - derivWithin M.V M.A a) * (b - a)
      - M.braces8 s a / 2 * (b - a) ^ 2) =o[𝓝[M.A] a] (fun b => (b - a) ^ 2) ∧
  HasDerivWithinAt (fun b => M.principalEU s b) (∫ x in M.X, M.G (x - s x) * M.fa x a) M.A a

/-! ### *Proposition 1.* — our corrected self-set target `H79-P1` -/

-- (Internal helper, not a book item.)
lemma aux_soc_nonpos {A : Set ℝ} {φ : ℝ → ℝ} {a L Q : ℝ} (hacc : AccPt a (𝓟 A))
    (hmax : ∀ b ∈ A, φ b ≤ φ a) (hL : L = 0)
    (hexp : (fun b => φ b - φ a - L * (b - a) - Q / 2 * (b - a) ^ 2) =o[𝓝[A] a]
      (fun b => (b - a) ^ 2)) : Q ≤ 0 := by
  subst hL
  by_contra hQ
  push Not at hQ
  have hb := hexp.bound (c := Q / 4) (by linarith)
  rw [eventually_nhdsWithin_iff] at hb
  obtain ⟨b, ⟨hba, hbA⟩, hbd⟩ := ((accPt_iff_frequently.mp hacc).and_eventually hb).exists
  have hbd := hbd hbA
  have hsq : 0 < (b - a) ^ 2 := by
    have : b - a ≠ 0 := sub_ne_zero.mpr hba
    positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hsq] at hbd
  have h1 := (abs_le.mp hbd).1
  have h2 := hmax b hbA
  nlinarith [mul_pos hQ hsq]

-- (Internal helper, not a book item.)
lemma aux_char_le {m : ℝ → ℝ} {c e sx σx r lam : ℝ}
    (hmono : StrictMonoOn m (Icc c e)) (hcont : c < e → ContinuousOn m (Icc c e))
    (hsx : sx ∈ Icc c e) (hσx : σx ∈ Icc c e) (hσ : m σx = lam) (hr : r ≤ lam)
    (h1 : (∃ t ∈ Icc c e, m t = r) → m sx = r)
    (h2 : (∀ t ∈ Icc c e, r < m t) → sx = c) : sx ≤ σx := by
  by_contra hlt
  push Not at hlt
  by_cases hex : ∃ t ∈ Icc c e, m t = r
  · have hle : m sx ≤ m σx := by rw [h1 hex, hσ]; exact hr
    exact absurd ((hmono.le_iff_le hsx hσx).mp hle) (not_le.mpr hlt)
  · push Not at hex
    by_cases hall : ∀ t ∈ Icc c e, r < m t
    · have := h2 hall
      linarith [hσx.1]
    · push Not at hall
      obtain ⟨t₁, ht₁, ht₁r⟩ := hall
      have ht₁r' : m t₁ < r := lt_of_le_of_ne ht₁r (hex t₁ ht₁)
      have ht₁σ : t₁ < σx := (hmono.lt_iff_lt ht₁ hσx).mp (by rw [hσ]; linarith)
      have hce : c < e := by linarith [hσx.1, hsx.2]
      have hsub : Icc t₁ σx ⊆ Icc c e := Icc_subset_Icc ht₁.1 hσx.2
      obtain ⟨t, ht, htr⟩ := intermediate_value_Icc ht₁σ.le ((hcont hce).mono hsub)
        ⟨ht₁r'.le, by rw [hσ]; exact hr⟩
      exact hex t (hsub ht) htr

-- (Internal helper, not a book item.)
lemma aux_char_ge {m : ℝ → ℝ} {c e sx σx r lam : ℝ}
    (hmono : StrictMonoOn m (Icc c e)) (hcont : c < e → ContinuousOn m (Icc c e))
    (hsx : sx ∈ Icc c e) (hσx : σx ∈ Icc c e) (hσ : m σx = lam) (hr : lam ≤ r)
    (h1 : (∃ t ∈ Icc c e, m t = r) → m sx = r)
    (h3 : (∀ t ∈ Icc c e, m t < r) → sx = e) : σx ≤ sx := by
  by_contra hlt
  push Not at hlt
  by_cases hex : ∃ t ∈ Icc c e, m t = r
  · have hle : m σx ≤ m sx := by rw [h1 hex, hσ]; exact hr
    exact absurd ((hmono.le_iff_le hσx hsx).mp hle) (not_le.mpr hlt)
  · push Not at hex
    by_cases hall : ∀ t ∈ Icc c e, m t < r
    · have := h3 hall
      linarith [hσx.2]
    · push Not at hall
      obtain ⟨t₂, ht₂, ht₂r⟩ := hall
      have ht₂r' : r < m t₂ := lt_of_le_of_ne ht₂r (fun h => hex t₂ ht₂ h.symm)
      have hσt₂ : σx < t₂ := (hmono.lt_iff_lt hσx ht₂).mp (by rw [hσ]; linarith)
      have hce : c < e := by linarith [hsx.1, hσx.2]
      have hsub : Icc σx t₂ ⊆ Icc c e := Icc_subset_Icc hσx.1 ht₂.2
      obtain ⟨t, ht, htr⟩ := intermediate_value_Icc hσt₂.le ((hcont hce).mono hsub)
        ⟨by rw [hσ]; exact hr, ht₂r'.le⟩
      exact hex t (hsub ht) htr

-- (Internal helper, not a book item.)
lemma aux_deriv_sign (hmrs : M.MrsStrictMono) (hG : M.PrincipalMarginalUtilityPos)
    {x : ℝ} (hx : x ∈ M.X) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc M.c (M.d + x))
    (ht₂ : t₂ ∈ Icc M.c (M.d + x)) (h12 : t₁ < t₂) :
    0 < deriv M.U t₂ ∨ deriv M.U t₁ < 0 := by
  by_contra h
  push Not at h
  have hm := hmrs x hx ht₁ ht₂ h12
  have hm1 : 0 ≤ M.mrs x t₁ := div_nonneg (hG x hx t₁ ht₁).le h.2
  have hm2 : M.mrs x t₂ ≤ 0 := div_nonpos_of_nonneg_of_nonpos (hG x hx t₂ ht₂).le h.1
  linarith

-- (Internal helper, not a book item.)
lemma aux_deriv_ne_zero (hM : M.Standing) (hmrs : M.MrsStrictMono)
    (hG : M.PrincipalMarginalUtilityPos) {x : ℝ} (hx : x ∈ M.X) (hce : M.c < M.d + x) :
    ∀ t ∈ Icc M.c (M.d + x), deriv M.U t ≠ 0 := by
  have hanti : StrictAnti (deriv M.U) := strictAnti_of_deriv_neg hM.agent_riskAverse.2.2
  rcases aux_deriv_sign M hmrs hG hx ⟨le_rfl, hce.le⟩ ⟨hce.le, le_rfl⟩ hce with h | h
  · intro t ht
    exact (lt_of_lt_of_le h (hanti.antitone ht.2)).ne'
  · intro t ht
    exact (lt_of_le_of_lt (hanti.antitone ht.1) h).ne

-- (Internal helper, not a book item.)
lemma aux_mrs_continuousOn (hM : M.Standing) (hmrs : M.MrsStrictMono)
    (hG : M.PrincipalMarginalUtilityPos) {x : ℝ} (hx : x ∈ M.X) (hce : M.c < M.d + x) :
    ContinuousOn (M.mrs x) (Icc M.c (M.d + x)) := by
  have hGc : Continuous (deriv M.G) := hM.principal_concave.2.1.continuous
  have hUc : Continuous (deriv M.U) := hM.agent_riskAverse.2.1.continuous
  exact ((hGc.comp (continuous_const.sub continuous_id)).continuousOn).div hUc.continuousOn
    (aux_deriv_ne_zero M hM hmrs hG hx hce)

-- (Internal helper, not a book item.)
lemma aux_G_strictMonoOn (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    {x : ℝ} (hx : x ∈ M.X) : StrictMonoOn M.G (Icc (-M.d) (x - M.c)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hM.principal_concave.1.continuous.continuousOn fun w hw => ?_
  rw [interior_Icc] at hw
  have h := hG x hx (x - w) ⟨by linarith [hw.2], by linarith [hw.1]⟩
  rwa [sub_sub_cancel] at h

-- (Internal helper, not a book item.)
lemma aux_sigma_strictMono (hM : M.Standing) (hmrs : M.MrsStrictMono)
    (hG : M.PrincipalMarginalUtilityPos) {lam : ℝ} {σ : ℝ → ℝ}
    (hσb : ∀ x ∈ M.X, σ x ∈ Icc M.c (M.d + x)) (hσm : ∀ x ∈ M.X, M.mrs x (σ x) = lam) :
    StrictMonoOn (fun x => x - σ x) M.X := by
  intro x hx x' hx' hxx'
  have hanti : StrictAnti (deriv M.U) := strictAnti_of_deriv_neg hM.agent_riskAverse.2.2
  have hb := hσb x hx
  have ht'b : σ x + (x' - x) ∈ Icc M.c (M.d + x') :=
    ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hσxb : σ x ∈ Icc M.c (M.d + x') := ⟨hb.1, by linarith [hb.2]⟩
  have hlt : σ x < σ x + (x' - x) := by linarith
  have hGpos : 0 < deriv M.G (x - σ x) := hG x hx (σ x) hb
  have hU : deriv M.U (σ x + (x' - x)) < deriv M.U (σ x) := hanti hlt
  have hgt : lam < M.mrs x' (σ x + (x' - x)) := by
    have e1 : M.mrs x' (σ x + (x' - x)) =
        deriv M.G (x - σ x) / deriv M.U (σ x + (x' - x)) := by
      unfold mrs
      congr 2
      ring
    rw [e1, ← hσm x hx]
    unfold mrs
    rcases aux_deriv_sign M hmrs hG hx' hσxb ht'b hlt with h | h
    · exact div_lt_div_of_pos_left hGpos h hU
    · have h1 : 1 / deriv M.U (σ x) < 1 / deriv M.U (σ x + (x' - x)) :=
        one_div_lt_one_div_of_neg_of_lt h hU
      calc deriv M.G (x - σ x) / deriv M.U (σ x)
          = deriv M.G (x - σ x) * (1 / deriv M.U (σ x)) := by ring
        _ < deriv M.G (x - σ x) * (1 / deriv M.U (σ x + (x' - x))) :=
          mul_lt_mul_of_pos_left h1 hGpos
        _ = deriv M.G (x - σ x) / deriv M.U (σ x + (x' - x)) := by ring
  have hkey := ((hmrs x' hx').lt_iff_lt (hσb x' hx') ht'b).mp (by rw [hσm x' hx']; exact hgt)
  change x - σ x < x' - σ x'
  linarith

-- (Internal helper, not a book item.)
lemma aux_phi_strictMono (hM : M.Standing) (hmrs : M.MrsStrictMono)
    (hG : M.PrincipalMarginalUtilityPos) {lam : ℝ} {σ : ℝ → ℝ}
    (hσb : ∀ x ∈ M.X, σ x ∈ Icc M.c (M.d + x)) (hσm : ∀ x ∈ M.X, M.mrs x (σ x) = lam) :
    StrictMonoOn (fun x => M.G (x - σ x)) M.X := by
  intro x hx x' hx' hxx'
  have h : x - σ x < x' - σ x' := aux_sigma_strictMono M hM hmrs hG hσb hσm hx hx' hxx'
  have hb := hσb x hx
  have hb' := hσb x' hx'
  exact aux_G_strictMonoOn M hM hG hx' ⟨by linarith [hb.2], by linarith [hb.1]⟩
    ⟨by linarith [hb'.2], by linarith [hb'.1]⟩ h

-- (Internal helper, not a book item.)
lemma aux_sandwich (hM : M.Standing) (hmrs : M.MrsStrictMono)
    (hG : M.PrincipalMarginalUtilityPos) {s : ℝ → ℝ} {a lam mu : ℝ} {σ : ℝ → ℝ}
    (hsX : ∀ x ∈ M.X, s x ∈ Icc M.c (M.d + x))
    (hσb : ∀ x ∈ M.X, σ x ∈ Icc M.c (M.d + x)) (hσm : ∀ x ∈ M.X, M.mrs x (σ x) = lam)
    (hmu : mu ≤ 0) {x : ℝ} (hx : x ∈ M.X) (hf : 0 < M.f x a)
    (hc : ((∃ t ∈ Icc M.c (M.d + x), M.mrs x t = M.rhs7 a lam mu x) →
        M.mrs x (s x) = M.rhs7 a lam mu x) ∧
      ((∀ t ∈ Icc M.c (M.d + x), M.rhs7 a lam mu x < M.mrs x t) → s x = M.c) ∧
      ((∀ t ∈ Icc M.c (M.d + x), M.mrs x t < M.rhs7 a lam mu x) → s x = M.d + x)) :
    (0 < M.fa x a → M.G (x - σ x) ≤ M.G (x - s x)) ∧
      (M.fa x a < 0 → M.G (x - s x) ≤ M.G (x - σ x)) := by
  have hcont := aux_mrs_continuousOn M hM hmrs hG hx
  have hGm := aux_G_strictMonoOn M hM hG hx
  have hsb := hsX x hx
  have hσ := hσb x hx
  have hs_mem : x - s x ∈ Icc (-M.d) (x - M.c) := ⟨by linarith [hsb.2], by linarith [hsb.1]⟩
  have hσ_mem : x - σ x ∈ Icc (-M.d) (x - M.c) := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  constructor
  · intro hpos
    have hr : M.rhs7 a lam mu x ≤ lam := by
      unfold rhs7
      have hq : 0 ≤ M.fa x a / M.f x a := (div_pos hpos hf).le
      nlinarith [mul_nonneg (neg_nonneg.mpr hmu) hq]
    have hle := aux_char_le (hmrs x hx) hcont hsb hσ (hσm x hx) hr hc.1 hc.2.1
    exact (hGm.le_iff_le hσ_mem hs_mem).mpr (by linarith)
  · intro hneg
    have hr : lam ≤ M.rhs7 a lam mu x := by
      unfold rhs7
      have hq : M.fa x a / M.f x a ≤ 0 := (div_neg_of_neg_of_pos hneg hf).le
      nlinarith [mul_nonneg (neg_nonneg.mpr hmu) (neg_nonneg.mpr hq)]
    have hle := aux_char_ge (hmrs x hx) hcont hsb hσ (hσm x hx) hr hc.1 hc.2.2
    exact (hGm.le_iff_le hs_mem hσ_mem).mpr (by linarith)

-- (Internal helper, not a book item.)
lemma aux_braces8_nonpos (hM : M.Standing) {s : ℝ → ℝ} {a : ℝ}
    (hargmax : Rubinstein.Lecture03.IsArgmax (M.agentEU s) M.A a) (h6 : M.FOC6 s a)
    (hreg : M.DiffUnderIntegralAt s a) : M.braces8 s a ≤ 0 :=
  aux_soc_nonpos (hM.derivs_wellDefined a hargmax.1).1 hargmax.2 (sub_eq_zero.mpr h6.2)
    hreg.2.2.2.1

-- (Internal helper, not a book item.)
lemma aux_mu_pos (hM : M.Standing) {s : ℝ → ℝ} {a lam mu : ℝ} (hfeas : M.IsFeasible s a)
    (h7 : M.Char7 s a lam mu) (h8 : M.Adjoint8 s a mu) (h6 : M.FOC6 s a) (hP2 : M.FaNonpos)
    (hP3 : M.FaNegSomewhere) (hmrs : M.MrsStrictMono) (hfb : M.FirstBestInBand lam)
    (hG : M.PrincipalMarginalUtilityPos) (hreg : M.DiffUnderIntegralAt s a) : 0 < mu := by
  obtain ⟨hclass, hGf, -, hargmax⟩ := hfeas
  have ha : a ∈ M.A := hargmax.1
  have huniq : UniqueDiffWithinAt ℝ M.A a :=
    uniqueDiffWithinAt_iff_accPt.mpr (hM.derivs_wellDefined a ha).1
  have hQ : M.braces8 s a ≤ 0 := aux_braces8_nonpos M hM hargmax h6 hreg
  have hg0 : ∫ x in M.X, M.fa x a = 0 :=
    huniq.eq_deriv _ hreg.2.2.1 ((hasDerivWithinAt_const a M.A (1 : ℝ)).congr_of_mem
      (fun b hb => (hM.density b hb).2.2.1) ha)
  have hΦ : ∀ y, ∫ x in M.X ∩ Iic y, M.fa x a ≤ 0 := by
    intro y
    obtain ⟨D, hD, hD0⟩ := hP2 a ha y
    rw [huniq.eq_deriv _ (hreg.2.1 y) hD]
    exact hD0
  have hΦ0 : ∃ y, ∫ x in M.X ∩ Iic y, M.fa x a < 0 := by
    obtain ⟨y, D, hD, hD0⟩ := hP3 a ha
    exact ⟨y, by rw [huniq.eq_deriv _ (hreg.2.1 y) hD]; exact hD0⟩
  have hψ : AEStronglyMeasurable (fun x => M.G (x - s x)) (volume.restrict M.X) := by
    have hfI : IntegrableOn (fun x => M.f x a) M.X := (hM.density a ha).2.1
    refine ((Integrable.aestronglyMeasurable hGf).div₀
      (Integrable.aestronglyMeasurable hfI)).congr ?_
    filter_upwards [hM.support a ha] with x hx
    simp only [Pi.div_apply]
    exact mul_div_cancel_right₀ _ hx.ne'
  by_contra hmu
  push Not at hmu
  choose! σ hσb hσm using hfb
  have hI : 0 < ∫ x in M.X, M.G (x - s x) * M.fa x a :=
    aux_fosd_pos hreg.1 hg0 hΦ hΦ0 h8.1 hψ (aux_phi_strictMono M hM hmrs hG hσb hσm)
      ((hM.support a ha).and h7)
      (fun x hx hPx => aux_sandwich M hM hmrs hG hclass.1 hσb hσm hmu hx hPx.1 hPx.2)
  nlinarith [h8.2.2.2, mul_nonneg (neg_nonneg.mpr hmu) (neg_nonneg.mpr hQ)]

/-- **Holmström (1979), *Proposition 1.* (printed p. 78) — our corrected self-set target
`H79-P1`**, paired with the declaration-free record of the printed sentence, `H79-P1-book`.

The conditions this statement adds to the printed setting, stated openly: `hfb`
(`FirstBestInBand`), `hG` (`PrincipalMarginalUtilityPos`), `hreg` (`DiffUnderIntegralAt`) and
`hnondeg` (`braces8 s a ≠ 0`), each classified at its row of `H79-P1`, where `hmrs`
(`MrsStrictMono`) is classified too. -/
theorem mu_pos_and_principalWantsMoreEffort (hM : M.Standing) (s : ℝ → ℝ) (a lam mu : ℝ)
    (hsb : M.IsSecondBest s a) (h7 : M.Char7 s a lam mu) (h8 : M.Adjoint8 s a mu)
    (h6 : M.FOC6 s a) (_hP1 : M.MarginalDisutilityPos) (hP2 : M.FaNonpos)
    (hP3 : M.FaNegSomewhere) (hmrs : M.MrsStrictMono) (hfb : M.FirstBestInBand lam)
    (hG : M.PrincipalMarginalUtilityPos) (hreg : M.DiffUnderIntegralAt s a)
    (hnondeg : M.braces8 s a ≠ 0) :
    0 < mu ∧ M.PrincipalWantsMoreEffort s a := by
  have hmu : 0 < mu := aux_mu_pos M hM hsb.1 h7 h8 h6 hP2 hP3 hmrs hfb hG hreg
  refine ⟨hmu, ?_⟩
  unfold PrincipalWantsMoreEffort
  refine ⟨_, hreg.2.2.2.2, ?_⟩
  have hQ' : M.braces8 s a < 0 :=
    lt_of_le_of_ne (aux_braces8_nonpos M hM hsb.1.2.2.2 h6 hreg) hnondeg
  nlinarith [h8.2.2.2, mul_pos hmu (neg_pos.mpr hQ')]

set_option linter.style.longLine false in
/-!
### The printed sentence of *Proposition 1.* — the record `H79-P1-book`

RECORD-SHAPE: NO DECLARATION — the paper defines no "second-best sharing rule" at this object type; nothing is registered under this ID.

The printed sentence is transcribed, with its page, in the ledger entry `H79-P1-book`
(`ledger/paper-reference/Holmstrom1979.md`). `mu_pos_and_principalWantsMoreEffort` above is the
corrected self-set target `H79-P1` paired with that record.

The record's audit-log provenance: the entry *2026-09-28 — AUDIT-FINDINGS of `H79-P1`* at commit
`14c88c5d` and the entry *2026-09-28 — AUDIT-VERDICT of `H79-P1`* at commit `053023aa`, both of
the tracked slice `ledger/audit-log/Holmstrom1979.md`.
-/

end Model

end Papers.Holmstrom1979
