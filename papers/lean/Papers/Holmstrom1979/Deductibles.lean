/-
Holmström (1979), §3 "Deductibles in insurance": the model of §3 — a mass point at `x = 0`
and a damage distribution over `x < 0` — the program (1)–(3), (7), (8) and (6) under it, and
*Proposition 2.*

Bengt Holmström, "Moral Hazard and Observability," *The Bell Journal of Economics* 10(1),
Spring 1979, pp. 74–91: §3, printed pp. 80–81; *Proposition 2.*, printed p. 81. Full
reference: `papers/README.md`.

Faithfulness records: entries `H79-P2(i)` and `H79-P2(ii)` in
`ledger/paper-reference/Holmstrom1979.md`, paired with the declaration-free record
`H79-P2-book` in the same file.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.WithDensity
import Papers.Holmstrom1979.SharingRule

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

/-- The data of §3's model: the data of `Model`, and the set `D` of mass points of the outcome
distribution. -/
structure InsuranceModel extends Model where
  /-- The mass points of the outcome distribution. -/
  D : Set ℝ

namespace InsuranceModel

variable (M : InsuranceModel)

/-- The reference measure: unit mass at each point of `D`, plus Lebesgue measure. -/
noncomputable def ref : Measure ℝ :=
  Measure.count.restrict M.D + volume

/-- The law of the outcome under the action `b`: the measure on `X` with density `f(·, b)`
with respect to `ref`. -/
noncomputable def law (b : ℝ) : Measure ℝ :=
  (M.ref.restrict M.X).withDensity fun x => ENNReal.ofReal (M.f x b)

/-- The standing assumptions of §3's model. -/
structure Standing : Prop where
  /-- `U` is twice differentiable with `U″ < 0` everywhere. -/
  agent_riskAverse : Differentiable ℝ M.U ∧ Differentiable ℝ (deriv M.U) ∧
    ∀ w, deriv (deriv M.U) w < 0
  /-- `G` is twice differentiable with `G″ ≤ 0` everywhere. -/
  principal_concave : Differentiable ℝ M.G ∧ Differentiable ℝ (deriv M.G) ∧
    ∀ w, deriv (deriv M.G) w ≤ 0
  /-- The outcome `0` is an outcome and a mass point, and every outcome is `≤ 0`. -/
  outcomes : 0 ∈ M.X ∧ 0 ∈ M.D ∧ M.X ⊆ Iic 0
  /-- At every action, `f` is a nonnegative function on `X`, integrable against `ref` with
  integral `1`, and `F(y, ·) = ∫_{X ∩ (-∞, y]} f d(ref)`. -/
  density : ∀ b ∈ M.A, (∀ x ∈ M.X, 0 ≤ M.f x b) ∧ IntegrableOn (fun x => M.f x b) M.X M.ref ∧
    ∫ x in M.X, M.f x b ∂M.ref = 1 ∧ ∀ y, M.F y b = ∫ x in M.X ∩ Iic y, M.f x b ∂M.ref
  /-- At every action, `f` is positive `ref`-almost everywhere on `X`. -/
  support : ∀ b ∈ M.A, ∀ᵐ x ∂(M.ref.restrict M.X), 0 < M.f x b
  derivs_wellDefined : ∀ b ∈ M.A, AccPt b (𝓟 M.A) ∧ ∀ x,
    HasDerivWithinAt (fun b' => M.f x b') (M.fa x b) M.A b ∧
    HasDerivWithinAt (fun b' => M.fa x b') (M.faa x b) M.A b

/-- `s(x) ∈ [c, d + x]` at every outcome, with `U(s(x)) f(x, b)` integrable on `X` against
`ref` at every action `b`. -/
def InClass (s : ℝ → ℝ) : Prop :=
  (∀ x ∈ M.X, s x ∈ Icc M.c (M.d + x)) ∧
  ∀ b ∈ M.A, IntegrableOn (fun x => M.U (s x) * M.f x b) M.X M.ref

/-- `∫ G(x − s(x)) f(x, b) d(ref)` on `X` — the objective of (1) under the action `b`. -/
noncomputable def principalEU (s : ℝ → ℝ) (b : ℝ) : ℝ :=
  ∫ x in M.X, M.G (x - s x) * M.f x b ∂M.ref

/-- `∫ (U(s(x)) − V(b)) f(x, b) d(ref)` on `X` — the expectation in (2) and (3) under the
action `b`. -/
noncomputable def agentEU (s : ℝ → ℝ) (b : ℝ) : ℝ :=
  ∫ x in M.X, (M.U (s x) - M.V b) * M.f x b ∂M.ref

/-- `s` is in the class, the objective of (1) is integrable at `a`, and `(s, a)` meets (2) and
(3). -/
def IsFeasible (s : ℝ → ℝ) (a : ℝ) : Prop :=
  M.InClass s ∧ IntegrableOn (fun x => M.G (x - s x) * M.f x a) M.X M.ref ∧
  M.Hbar ≤ M.agentEU s a ∧ Rubinstein.Lecture03.IsArgmax (M.agentEU s) M.A a

/-- `(s, a)` is feasible and no feasible pair gives the principal a higher value of (1). -/
def IsSecondBest (s : ℝ → ℝ) (a : ℝ) : Prop :=
  M.IsFeasible s a ∧ ∀ s' a', M.IsFeasible s' a' → M.principalEU s' a' ≤ M.principalEU s a

/-- (7) at `(s, a)` with the multipliers `λ`, `μ`, almost everywhere for `law a`: `s(x)` solves
`mrs x t = rhs7` whenever some share in `[c, d + x]` does; `s(x) = c` where `rhs7` is below
`mrs x t` at every share in `[c, d + x]`; `s(x) = d + x` where it is above at every share. -/
def Char7 (s : ℝ → ℝ) (a lam mu : ℝ) : Prop :=
  ∀ᵐ x ∂(M.law a),
    ((∃ t ∈ Icc M.c (M.d + x), M.mrs x t = M.rhs7 a lam mu x) →
        M.mrs x (s x) = M.rhs7 a lam mu x) ∧
    ((∀ t ∈ Icc M.c (M.d + x), M.rhs7 a lam mu x < M.mrs x t) → s x = M.c) ∧
    ((∀ t ∈ Icc M.c (M.d + x), M.mrs x t < M.rhs7 a lam mu x) → s x = M.d + x)

/-- The expression in braces in (8): `∫ U(s(x)) f_aa(x, a) d(ref) − V″(a)`. -/
noncomputable def braces8 (s : ℝ → ℝ) (a : ℝ) : ℝ :=
  (∫ x in M.X, M.U (s x) * M.faa x a ∂M.ref) - derivWithin (derivWithin M.V M.A) M.A a

/-- (8) at `(s, a)` with the multiplier `μ`, its two integrals and `V″(a)` defined. -/
def Adjoint8 (s : ℝ → ℝ) (a mu : ℝ) : Prop :=
  IntegrableOn (fun x => M.G (x - s x) * M.fa x a) M.X M.ref ∧
  IntegrableOn (fun x => M.U (s x) * M.faa x a) M.X M.ref ∧
  DifferentiableWithinAt ℝ (derivWithin M.V M.A) M.A a ∧
  (∫ x in M.X, M.G (x - s x) * M.fa x a ∂M.ref) + mu * M.braces8 s a = 0

/-- (6) at `(s, a)`, its integral defined. -/
def FOC6 (s : ℝ → ℝ) (a : ℝ) : Prop :=
  IntegrableOn (fun x => M.U (s x) * M.fa x a) M.X M.ref ∧
  ∫ x in M.X, M.U (s x) * M.fa x a ∂M.ref = derivWithin M.V M.A a

/-- (7), (8) and (6) at `(s, a)` with the multipliers `λ`, `μ`. -/
def FirstOrderConditions (s : ℝ → ℝ) (a lam mu : ℝ) : Prop :=
  M.Char7 s a lam mu ∧ M.Adjoint8 s a mu ∧ M.FOC6 s a

/-- At `(s, a)`: `fa (·, a)` is integrable on `X` against `ref`; the derivatives in the action,
within `A`, of `F(y, ·)`, of the total mass and of `principalEU s` are the integrals of
`fa (·, a)` against the same integrands; and `agentEU s` has the second-order expansion within
`A` whose coefficients are those integrals of `fa (·, a)` and `faa (·, a)`, net of `V′(a)` and
`V″(a)`. -/
def DiffUnderIntegralAt (s : ℝ → ℝ) (a : ℝ) : Prop :=
  IntegrableOn (fun x => M.fa x a) M.X M.ref ∧
  (∀ y, HasDerivWithinAt (fun b => M.F y b) (∫ x in M.X ∩ Iic y, M.fa x a ∂M.ref) M.A a) ∧
  HasDerivWithinAt (fun b => ∫ x in M.X, M.f x b ∂M.ref) (∫ x in M.X, M.fa x a ∂M.ref) M.A a ∧
  (fun b => M.agentEU s b - M.agentEU s a
      - ((∫ x in M.X, M.U (s x) * M.fa x a ∂M.ref) - derivWithin M.V M.A a) * (b - a)
      - M.braces8 s a / 2 * (b - a) ^ 2) =o[𝓝[M.A] a] (fun b => (b - a) ^ 2) ∧
  HasDerivWithinAt (fun b => M.principalEU s b)
    (∫ x in M.X, M.G (x - s x) * M.fa x a ∂M.ref) M.A a

-- (Internal helper, not a book item.)
lemma aux_ins_atom (hM : M.Standing) : (M.ref.restrict M.X) {0} = 1 := by
  rw [Measure.restrict_apply (measurableSet_singleton 0),
    Set.singleton_inter_of_mem hM.outcomes.1, ref, Measure.add_apply,
    Measure.restrict_apply (measurableSet_singleton 0),
    Set.singleton_inter_of_mem hM.outcomes.2.1, Measure.count_singleton, Real.volume_singleton,
    add_zero]

-- (Internal helper, not a book item.)
lemma aux_ins_Ioi_null (hM : M.Standing) : (M.ref.restrict M.X) (Ioi 0) = 0 := by
  rw [Measure.restrict_apply measurableSet_Ioi]
  have : Ioi (0 : ℝ) ∩ M.X = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
    intro hx hxX
    exact absurd (hM.outcomes.2.2 hxX) (not_le.mpr hx)
  rw [this, measure_empty]

-- (Internal helper, not a book item.)
lemma aux_ins_ae_nonpos (hM : M.Standing) : ∀ᵐ x ∂(M.ref.restrict M.X), x ≤ 0 := by
  rw [ae_iff]
  have : {x : ℝ | ¬ x ≤ 0} = Ioi 0 := by ext; simp
  rw [this]
  exact aux_ins_Ioi_null M hM

-- (Internal helper, not a book item.)
lemma aux_ins_split (hM : M.Standing) {φ : ℝ → ℝ} (hφ : IntegrableOn φ M.X M.ref) :
    ∫ x in M.X, φ x ∂M.ref = φ 0 + ∫ x in Iio 0, φ x ∂(M.ref.restrict M.X) := by
  rw [← integral_add_compl (measurableSet_Iio (a := (0 : ℝ))) hφ, compl_Iio]
  have hset : (Ici (0 : ℝ)) =ᵐ[M.ref.restrict M.X] ({0} : Set ℝ) := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun x hx => lt_of_le_of_ne hx.1 (fun h => hx.2 h.symm))
      (aux_ins_Ioi_null M hM), ?_⟩
    rw [Set.sdiff_eq_empty.mpr (by simp), measure_empty]
  rw [setIntegral_congr_set hset, integral_singleton, measureReal_def, aux_ins_atom M hM]
  simp [add_comm]

-- (Internal helper, not a book item.)
lemma aux_ins_ae_at {ν : Measure ℝ} {P : ℝ → Prop} {p : ℝ} (h : ∀ᵐ x ∂ν, P x)
    (hp : ν {p} ≠ 0) : P p := by
  by_contra hn
  exact hp (measure_mono_null (by simpa using hn) (ae_iff.mp h))

-- (Internal helper, not a book item.)
lemma aux_ins_f0_pos (hM : M.Standing) {b : ℝ} (hb : b ∈ M.A) : 0 < M.f 0 b :=
  aux_ins_ae_at (P := fun x => 0 < M.f x b) (p := 0) (hM.support b hb)
    (by rw [aux_ins_atom M hM]; exact one_ne_zero)

-- (Internal helper, not a book item.)
lemma aux_ins_law_atom (hM : M.Standing) {b : ℝ} (hb : b ∈ M.A) : M.law b {0} ≠ 0 := by
  rw [law, withDensity_apply _ (measurableSet_singleton 0), lintegral_singleton,
    aux_ins_atom M hM, mul_one]
  exact (ENNReal.ofReal_pos.mpr (aux_ins_f0_pos M hM hb)).ne'

-- (Internal helper, not a book item.)
lemma aux_ins_ae_of_law (hM : M.Standing) {a : ℝ} (ha : a ∈ M.A) {P : ℝ → Prop}
    (h : ∀ᵐ x ∂(M.law a), P x) : ∀ᵐ x ∂(M.ref.restrict M.X), P x := by
  have hmeas : AEMeasurable (fun x => ENNReal.ofReal (M.f x a)) (M.ref.restrict M.X) :=
    (hM.density a ha).2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [law, ae_withDensity_iff' hmeas] at h
  filter_upwards [h, hM.support a ha] with x hx hpos
  exact hx (ENNReal.ofReal_pos.mpr hpos).ne'

-- (Internal helper, not a book item.)
lemma aux_ins_law_of_ae {a : ℝ} {P : ℝ → Prop} (h : ∀ᵐ x ∂(M.ref.restrict M.X), P x) :
    ∀ᵐ x ∂(M.law a), P x :=
  (withDensity_absolutelyContinuous _ _).ae_le h

-- (Internal helper, not a book item.)
lemma aux_ins_aesm (hM : M.Standing) {a : ℝ} (ha : a ∈ M.A) {g : ℝ → ℝ}
    (hg : IntegrableOn (fun x => g x * M.f x a) M.X M.ref) :
    AEStronglyMeasurable g (M.ref.restrict M.X) := by
  refine ((Integrable.aestronglyMeasurable hg).div₀
    (Integrable.aestronglyMeasurable (hM.density a ha).2.1)).congr ?_
  filter_upwards [hM.support a ha] with x hx
  simp only [Pi.div_apply]
  exact mul_div_cancel_right₀ _ hx.ne'

-- (Internal helper, not a book item.)
lemma aux_ins_lift (hM : M.Standing) {a : ℝ} (ha : a ∈ M.A) {P q : ℝ → Prop}
    (hP : ∀ᵐ x ∂(M.law a), P x) (hq : NullMeasurableSet {x | q x} (M.ref.restrict M.X))
    (h : ∀ x ∈ M.X, x < 0 → 0 < M.f x a → P x → q x) :
    ∀ᵐ x ∂((M.ref.restrict M.X).restrict (Iio 0)), q x := by
  have hP' : ∀ᵐ x ∂(M.ref.restrict M.X), 0 < M.f x a ∧ P x :=
    (hM.support a ha).and (aux_ins_ae_of_law M hM ha hP)
  have hq' : NullMeasurableSet {x | x < 0 → q x} (M.ref.restrict M.X) :=
    MeasurableSet.imp (measurableSet_Iio (a := (0 : ℝ))).nullMeasurableSet hq
  have := aux_ae_restrict_of_forall_mem hq' hP' (fun x hx hPx hx0 => h x hx hx0 hPx.1 hPx.2)
  exact (ae_restrict_iff' measurableSet_Iio).2 this

-- (Internal helper, not a book item.)
lemma aux_ins_mass (hM : M.Standing) {b : ℝ} (hb : b ∈ M.A) :
    ∫ x in Iio 0, M.f x b ∂(M.ref.restrict M.X) = 1 - M.f 0 b := by
  have h := (hM.density b hb).2.2.1
  rw [aux_ins_split M hM (hM.density b hb).2.1] at h
  linarith

-- (Internal helper, not a book item.)
lemma aux_ins_integral_pos {μ : Measure ℝ} (hμ : μ ≠ 0) {g : ℝ → ℝ} (hg : ∀ᵐ x ∂μ, 0 < g x)
    (hgi : Integrable g μ) : 0 < ∫ x, g x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg_ae (hg.mono fun x hx => hx.le) hgi]
  have h0 : μ {x | ¬ 0 < g x} = 0 := ae_iff.mp hg
  have hu : μ univ ≤ μ (Function.support g) + μ {x | ¬ 0 < g x} :=
    (measure_mono fun x _ => by
      by_cases h : 0 < g x
      · exact Or.inl h.ne'
      · exact Or.inr h).trans (measure_union_le _ _)
  rw [h0, add_zero] at hu
  exact (Measure.measure_univ_pos.mpr hμ).trans_le hu

-- (Internal helper, not a book item.)
lemma aux_ins_char_bounds {m : ℝ → ℝ} {c e sx r : ℝ} (hcont : ContinuousOn m (Icc c e))
    (hsx : sx ∈ Icc c e) (h1 : (∃ t ∈ Icc c e, m t = r) → m sx = r)
    (h2 : (∀ t ∈ Icc c e, r < m t) → sx = c) (h3 : (∀ t ∈ Icc c e, m t < r) → sx = e) :
    (sx ≠ e → r ≤ m sx) ∧ (sx ≠ c → m sx ≤ r) := by
  by_cases hex : ∃ t ∈ Icc c e, m t = r
  · have := h1 hex
    exact ⟨fun _ => this.ge, fun _ => this.le⟩
  · push Not at hex
    rcases lt_or_gt_of_ne (hex sx hsx) with hlt | hgt
    · have hall : ∀ t ∈ Icc c e, m t < r := fun t ht =>
        isPreconnected_Icc.gt_of_ne hcont hex ⟨sx, hsx, hlt⟩ ht
      exact ⟨fun hne => absurd (h3 hall) hne, fun _ => hlt.le⟩
    · have hall : ∀ t ∈ Icc c e, r < m t := fun t ht =>
        isPreconnected_Icc.lt_of_ne hcont hex ⟨sx, hsx, hgt⟩ ht
      exact ⟨fun _ => hgt.le, fun hne => absurd (h2 hall) hne⟩

-- (Internal helper, not a book item.)
lemma aux_ins_threshold {m : ℝ → ℝ} {c d s0 lam : ℝ} (hcont : ContinuousOn m (Icc c d))
    (hmono : MonotoneOn m (Icc c d)) (hs0 : s0 ∈ Icc c d) (hlam : lam < m s0) (hcs : c < s0) :
    ∃ t₁, c ≤ t₁ ∧ t₁ < s0 ∧ ∀ t ∈ Icc c d, (t = c ∨ m t < lam) → t ≤ t₁ := by
  have hcI : c ∈ Icc c d := ⟨le_rfl, hcs.le.trans hs0.2⟩
  by_cases hc : m c < lam
  · obtain ⟨t₁, ⟨h1, h2⟩, ht₁⟩ := intermediate_value_Ioo hcs.le
      (hcont.mono (Icc_subset_Icc le_rfl hs0.2)) ⟨hc, hlam⟩
    have ht₁I : t₁ ∈ Icc c d := ⟨h1.le, h2.le.trans hs0.2⟩
    refine ⟨t₁, h1.le, h2, fun t ht hor => ?_⟩
    rcases hor with rfl | hlt
    · exact h1.le
    · by_contra hgt
      push Not at hgt
      have := hmono ht₁I ht hgt.le
      rw [ht₁] at this
      linarith
  · push Not at hc
    refine ⟨c, le_rfl, hcs, fun t ht hor => ?_⟩
    rcases hor with rfl | hlt
    · exact le_rfl
    · have := hmono hcI ht ht.1
      linarith

-- (Internal helper, not a book item.)
lemma aux_ins_div_lt {u : ℝ → ℝ} (hu : StrictAnti u) {t₁ t₂ g : ℝ} (h12 : t₁ < t₂)
    (hg : 0 < g) (hsign : 0 < u t₂ ∨ u t₁ < 0) : g / u t₁ < g / u t₂ := by
  have hlt : u t₂ < u t₁ := hu h12
  rcases hsign with h | h
  · exact div_lt_div_of_pos_left hg h hlt
  · have h1 : 1 / u t₁ < 1 / u t₂ := one_div_lt_one_div_of_neg_of_lt h hlt
    calc g / u t₁ = g * (1 / u t₁) := by ring
      _ < g * (1 / u t₂) := mul_lt_mul_of_pos_left h1 hg
      _ = g / u t₂ := by ring

-- (Internal helper, not a book item.)
lemma aux_ins_left_witness {φ ψ : ℝ → ℝ} {S : Set ℝ} {a D E : ℝ}
    (hφ : HasDerivWithinAt φ D S a) (hD : 0 < D) (hψ : HasDerivWithinAt ψ E S a) (hE : 0 < E)
    (hacc : AccPt a (𝓟 (S ∩ Iio a))) : ∃ b ∈ S, b < a ∧ φ b < φ a ∧ ψ b < ψ a := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope.mp hφ).eventually (lt_mem_nhds hD)
  have h2 := (hasDerivWithinAt_iff_tendsto_slope.mp hψ).eventually (lt_mem_nhds hE)
  have hs := h1.and h2
  rw [eventually_nhdsWithin_iff] at hs
  obtain ⟨b, ⟨hba, hbS, hblt⟩, hb⟩ :=
    ((accPt_iff_frequently.mp hacc).and_eventually hs).exists
  obtain ⟨hb1, hb2⟩ := hb ⟨hbS, hba⟩
  rw [slope_def_field] at hb1 hb2
  have hneg : b - a < 0 := sub_neg.mpr hblt
  refine ⟨b, hbS, hblt, ?_, ?_⟩
  · rcases div_pos_iff.mp hb1 with h | h
    · exact absurd h.2 (not_lt.mpr hneg.le)
    · linarith [h.1]
  · rcases div_pos_iff.mp hb2 with h | h
    · exact absurd h.2 (not_lt.mpr hneg.le)
    · linarith [h.1]

-- (Internal helper, not a book item.)
lemma aux_ins_mrs_continuousOn (hM : M.Standing) {w : ℝ} {S : Set ℝ}
    (hS : ∀ t ∈ S, deriv M.U t ≠ 0) : ContinuousOn (M.mrs w) S := by
  have hGc : Continuous (deriv M.G) := hM.principal_concave.2.1.continuous
  have hUc : Continuous (deriv M.U) := hM.agent_riskAverse.2.1.continuous
  exact ((hGc.comp (continuous_const.sub continuous_id)).continuousOn).div hUc.continuousOn hS

-- (Internal helper, not a book item.)
lemma aux_ins_U'_sign (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (h0X : (0 : ℝ) ∈ M.X) (hmono : MonotoneOn (M.mrs 0) (Icc M.c (M.d + 0))) (hcd : M.c < M.d) :
    (∀ t ∈ Icc M.c M.d, 0 < deriv M.U t) ∨ (∀ t ∈ Icc M.c M.d, deriv M.U t < 0) := by
  have hanti : StrictAnti (deriv M.U) := strictAnti_of_deriv_neg hM.agent_riskAverse.2.2
  have hcI : M.c ∈ Icc M.c (M.d + 0) := ⟨le_rfl, by linarith⟩
  have hdI : M.d ∈ Icc M.c (M.d + 0) := ⟨hcd.le, by linarith⟩
  by_cases hd : 0 < deriv M.U M.d
  · exact Or.inl fun t ht => lt_of_lt_of_le hd (hanti.antitone ht.2)
  by_cases hc : deriv M.U M.c < 0
  · exact Or.inr fun t ht => lt_of_le_of_lt (hanti.antitone ht.1) hc
  push Not at hd hc
  exfalso
  have hGc := hG 0 h0X M.c hcI
  have hGd := hG 0 h0X M.d hdI
  have hm1 : 0 ≤ M.mrs 0 M.c := div_nonneg hGc.le hc
  have hm2 : M.mrs 0 M.d ≤ 0 := div_nonpos_of_nonneg_of_nonpos hGd.le hd
  have hm := hmono hcI hdI hcd.le
  have e1 : deriv M.G (0 - M.c) / deriv M.U M.c = 0 := by
    have : M.mrs 0 M.c = 0 := by linarith
    exact this
  have e2 : deriv M.G (0 - M.d) / deriv M.U M.d = 0 := by
    have : M.mrs 0 M.d = 0 := by linarith
    exact this
  have u1 : deriv M.U M.c = 0 := (div_eq_zero_iff.mp e1).resolve_left hGc.ne'
  have u2 : deriv M.U M.d = 0 := (div_eq_zero_iff.mp e2).resolve_left hGd.ne'
  have := hanti hcd
  linarith

-- (Internal helper, not a book item.)
lemma aux_ins_G'_pos (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    (h0X : (0 : ℝ) ∈ M.X) (hcd : M.c ≤ M.d) {v : ℝ} (hv : v ≤ -M.c) : 0 < deriv M.G v := by
  have hanti : Antitone (deriv M.G) :=
    antitone_of_deriv_nonpos hM.principal_concave.2.1 hM.principal_concave.2.2
  have h := hG 0 h0X M.c ⟨le_rfl, by linarith⟩
  exact lt_of_lt_of_le h (hanti (by linarith))

-- (Internal helper, not a book item.)
lemma aux_ins_G_strictMonoOn (hM : M.Standing) (hGpos : ∀ v ≤ -M.c, 0 < deriv M.G v) :
    StrictMonoOn M.G (Iic (-M.c)) :=
  strictMonoOn_of_deriv_pos (convex_Iic _) hM.principal_concave.1.continuous.continuousOn
    fun w hw => hGpos w (by rw [interior_Iic] at hw; exact hw.le)

-- (Internal helper, not a book item.)
lemma aux_ins_mrs_lt (hM : M.Standing) {w t₁ t₂ : ℝ} (h12 : t₁ < t₂)
    (hU : 0 < deriv M.U t₂) (hG : 0 < deriv M.G (w - t₁)) : M.mrs w t₁ < M.mrs w t₂ := by
  have hanti : StrictAnti (deriv M.U) := strictAnti_of_deriv_neg hM.agent_riskAverse.2.2
  have hGa : Antitone (deriv M.G) :=
    antitone_of_deriv_nonpos hM.principal_concave.2.1 hM.principal_concave.2.2
  have hGle : deriv M.G (w - t₁) ≤ deriv M.G (w - t₂) := hGa (by linarith)
  calc M.mrs w t₁ = deriv M.G (w - t₁) / deriv M.U t₁ := rfl
    _ < deriv M.G (w - t₁) / deriv M.U t₂ := div_lt_div_of_pos_left hG hU (hanti h12)
    _ ≤ deriv M.G (w - t₂) / deriv M.U t₂ := div_le_div_of_nonneg_right hGle hU.le
    _ = M.mrs w t₂ := rfl

-- (Internal helper, not a book item.)
lemma aux_ins_mrs_le (hM : M.Standing) {w t : ℝ} (hw : w ≤ 0) (hU : 0 < deriv M.U t) :
    M.mrs 0 t ≤ M.mrs w t := by
  have hGa : Antitone (deriv M.G) :=
    antitone_of_deriv_nonpos hM.principal_concave.2.1 hM.principal_concave.2.2
  calc M.mrs 0 t = deriv M.G (0 - t) / deriv M.U t := rfl
    _ ≤ deriv M.G (w - t) / deriv M.U t := div_le_div_of_nonneg_right (hGa (by linarith)) hU.le
    _ = M.mrs w t := rfl

-- (Internal helper, not a book item.)
lemma aux_ins_pin (hM : M.Standing) {s : ℝ → ℝ} {r w : ℝ} (hw : w ≤ 0) (hcd : M.c ≤ M.d)
    (hUpos : ∀ t ≤ M.d, 0 < deriv M.U t) (hGpos : ∀ v ≤ -M.c, 0 < deriv M.G v)
    (h1 : (∃ t ∈ Icc M.c (M.d + w), M.mrs w t = r) → M.mrs w (s w) = r)
    (h2 : (∀ t ∈ Icc M.c (M.d + w), r < M.mrs w t) → s w = M.c)
    (h3 : (∀ t ∈ Icc M.c (M.d + w), M.mrs w t < r) → s w = M.d + w) :
    s w ∈ Icc M.c (M.d + w) := by
  by_cases hband : M.c ≤ M.d + w
  swap
  · push Not at hband
    exfalso
    have e2 := h2 (fun t ht => absurd (ht.1.trans ht.2) (not_le.mpr hband))
    have e3 := h3 (fun t ht => absurd (ht.1.trans ht.2) (not_le.mpr hband))
    linarith
  have hcont : ContinuousOn (M.mrs w) (Icc M.c (M.d + w)) :=
    aux_ins_mrs_continuousOn M hM fun t ht => (hUpos t (by linarith [ht.2])).ne'
  by_cases hex : ∃ t ∈ Icc M.c (M.d + w), M.mrs w t = r
  · obtain ⟨t, ht, htr⟩ := hex
    have hsw := h1 ⟨t, ht, htr⟩
    have hUt : 0 < deriv M.U t := hUpos t (by linarith [ht.2])
    have hGt : 0 < deriv M.G (w - t) := hGpos _ (by linarith [ht.1])
    have hms : 0 < deriv M.G (w - s w) / deriv M.U (s w) := by
      have : 0 < M.mrs w (s w) := by rw [hsw, ← htr]; exact div_pos hGt hUt
      exact this
    rcases div_pos_iff.mp hms with ⟨hG1, hU1⟩ | ⟨hG1, hU1⟩
    · rcases lt_trichotomy (s w) t with hlt | heq | hgt
      · have := aux_ins_mrs_lt M hM hlt hUt hG1
        rw [hsw, ← htr] at this
        exact absurd this (lt_irrefl _)
      · rw [heq]; exact ht
      · have := aux_ins_mrs_lt M hM hgt hU1 hGt
        rw [hsw, ← htr] at this
        exact absurd this (lt_irrefl _)
    · exfalso
      have hsd : M.d < s w := by
        by_contra hle
        push Not at hle
        exact absurd (hUpos _ hle) (not_lt.mpr hU1.le)
      have hsc : s w < w + M.c := by
        by_contra hle
        push Not at hle
        exact absurd (hGpos _ (by linarith)) (not_lt.mpr hG1.le)
      linarith
  · push Not at hex
    by_cases hall : ∀ t ∈ Icc M.c (M.d + w), r < M.mrs w t
    · rw [h2 hall]; exact ⟨le_rfl, hband⟩
    · push Not at hall
      obtain ⟨t₀, ht₀, ht₀r⟩ := hall
      have hlt : M.mrs w t₀ < r := lt_of_le_of_ne ht₀r (hex t₀ ht₀)
      have hall' : ∀ t ∈ Icc M.c (M.d + w), M.mrs w t < r := fun t ht =>
        isPreconnected_Icc.gt_of_ne hcont hex ⟨t₀, ht₀, hlt⟩ ht
      rw [h3 hall']; exact ⟨hband, le_rfl⟩

-- (Internal helper, not a book item.)
lemma aux_ins_c3_point (hM : M.Standing) {s : ℝ → ℝ} {r0 rx x : ℝ}
    (hI3x : MonotoneOn (M.mrs x) (Icc M.c (M.d + x)))
    (hsign : (∀ t ∈ Icc M.c M.d, 0 < deriv M.U t) ∨ (∀ t ∈ Icc M.c M.d, deriv M.U t < 0))
    (hGpos : ∀ v ≤ -M.c, 0 < deriv M.G v)
    (hs0 : s 0 ∈ Icc M.c (M.d + 0)) (hcap0 : s 0 < M.d)
    (hB0 : s 0 ≠ M.c → M.mrs 0 (s 0) ≤ r0)
    (hx0 : x < 0) (hsx : s x ∈ Icc M.c (M.d + x))
    (hBx : s x ≠ M.d + x → rx ≤ M.mrs x (s x)) (hr : r0 ≤ rx) :
    M.G (x - s x) < M.G (0 - s 0) := by
  have hGm := aux_ins_G_strictMonoOn M hM hGpos
  by_contra hle
  push Not at hle
  have hle' : 0 - s 0 ≤ x - s x :=
    (hGm.le_iff_le (mem_Iic.mpr (by linarith [hs0.1])) (mem_Iic.mpr (by linarith [hsx.1]))).mp hle
  have hτ : s 0 + x ∈ Icc M.c (M.d + x) := ⟨by linarith [hsx.1], by linarith⟩
  have hne : s x ≠ M.d + x := by intro h; linarith
  have h1 : rx ≤ M.mrs x (s x) := hBx hne
  have h2 : M.mrs x (s x) ≤ M.mrs x (s 0 + x) := hI3x hsx hτ (by linarith)
  have hanti : StrictAnti (deriv M.U) := strictAnti_of_deriv_neg hM.agent_riskAverse.2.2
  have h3 : M.mrs x (s 0 + x) < M.mrs 0 (s 0) := by
    have e : M.mrs x (s 0 + x) = deriv M.G (0 - s 0) / deriv M.U (s 0 + x) := by
      change deriv M.G (x - (s 0 + x)) / deriv M.U (s 0 + x) = _
      congr 2
      ring
    rw [e]
    have hlt : s 0 + x < s 0 := by linarith
    change deriv M.G (0 - s 0) / deriv M.U (s 0 + x) < deriv M.G (0 - s 0) / deriv M.U (s 0)
    refine aux_ins_div_lt hanti hlt (hGpos _ (by linarith [hs0.1])) ?_
    rcases hsign with h | h
    · exact Or.inl (h _ ⟨hs0.1, by linarith⟩)
    · exact Or.inr (h _ ⟨by linarith [hsx.1], by linarith⟩)
  have hne0 : s 0 ≠ M.c := by intro h; linarith [hsx.1]
  have h4 := hB0 hne0
  linarith

-- (Internal helper, not a book item.)
lemma aux_ins_d2_point {s : ℝ → ℝ} {rx lam x : ℝ} (hxX : x ∈ M.X) (h0X : (0 : ℝ) ∈ M.X)
    (hI3 : MonotoneOn (M.mrs 0) (Icc M.c (M.d + 0)))
    (hI4 : AntitoneOn (fun y => M.mrs y (s x)) {y | y ∈ M.X ∧ s x ∈ Icc M.c (M.d + y)})
    (hs0 : s 0 ∈ Icc M.c (M.d + 0)) (hlam0 : lam < M.mrs 0 (s 0))
    (hx0 : x < 0) (hsx : s x ∈ Icc M.c (M.d + x))
    (hBx : s x ≠ M.c → M.mrs x (s x) ≤ rx) (hrx : rx < lam) : s x ≤ s 0 := by
  by_cases hsc : s x = M.c
  · rw [hsc]; exact hs0.1
  have h1 := hBx hsc
  have hsx0 : s x ∈ Icc M.c (M.d + 0) := ⟨hsx.1, by linarith [hsx.2]⟩
  have h2 : M.mrs 0 (s x) ≤ M.mrs x (s x) := hI4 ⟨hxX, hsx⟩ ⟨h0X, hsx0⟩ hx0.le
  by_contra hlt
  push Not at hlt
  have h3 := hI3 hs0 hsx0 hlt.le
  linarith

-- (Internal helper, not a book item.)
lemma aux_ins_d6_point (hM : M.Standing) {s : ℝ → ℝ} {r lam w t₁ : ℝ} (hw : w ≤ 0)
    (hUpos : ∀ t ≤ M.d, 0 < deriv M.U t) (hsw : s w ∈ Icc M.c (M.d + w))
    (hBw : s w ≠ M.c → M.mrs w (s w) ≤ r) (hr : r < lam)
    (ht₁ : ∀ t ∈ Icc M.c M.d, (t = M.c ∨ M.mrs 0 t < lam) → t ≤ t₁) : s w ≤ t₁ := by
  have hswI : s w ∈ Icc M.c M.d := ⟨hsw.1, by linarith [hsw.2]⟩
  by_cases hsc : s w = M.c
  · exact ht₁ _ hswI (Or.inl hsc)
  have h1 := hBw hsc
  have h2 := aux_ins_mrs_le M hM hw (hUpos _ hswI.2)
  exact ht₁ _ hswI (Or.inr (by linarith))

-- (Internal helper, not a book item.)
lemma aux_ins_G_affine (hM : M.Standing) (hRN : ∀ w, deriv (deriv M.G) w = 0) (w : ℝ) :
    M.G w = M.G 0 + deriv M.G 0 * w := by
  have hc : ∀ v, deriv M.G v = deriv M.G 0 := fun v =>
    is_const_of_deriv_eq_zero hM.principal_concave.2.1 hRN v 0
  have hd : Differentiable ℝ (fun v => M.G v - deriv M.G 0 * v) :=
    hM.principal_concave.1.sub (differentiable_id.const_mul _)
  have hd' : ∀ v, deriv (fun v => M.G v - deriv M.G 0 * v) v = 0 := by
    intro v
    have h1 : HasDerivAt M.G (deriv M.G v) v := (hM.principal_concave.1 v).hasDerivAt
    have h2 : HasDerivAt (fun v : ℝ => deriv M.G 0 * v) (deriv M.G 0) v := by
      simpa using (hasDerivAt_id v).const_mul (deriv M.G 0)
    have h3 : HasDerivAt (fun v => M.G v - deriv M.G 0 * v) (deriv M.G v - deriv M.G 0) v :=
      h1.sub h2
    rw [h3.deriv, hc v, sub_self]
  have := is_const_of_deriv_eq_zero hd hd' w 0
  simp only [mul_zero, sub_zero] at this
  linarith

-- (Internal helper, not a book item.)
lemma aux_ins_tangent (hM : M.Standing) {t m : ℝ} (htm : t ≠ m) :
    M.U t < M.U m + deriv M.U m * (t - m) := by
  have hanti : StrictAnti (deriv M.U) := strictAnti_of_deriv_neg hM.agent_riskAverse.2.2
  have hUc : Continuous M.U := hM.agent_riskAverse.1.continuous
  have e : deriv M.U m * (t - m) = -(deriv M.U m * (m - t)) := by ring
  rcases lt_or_gt_of_ne htm with hlt | hgt
  · obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope M.U hlt hUc.continuousOn
      hM.agent_riskAverse.1.differentiableOn
    have h1 : deriv M.U m < deriv M.U ξ := hanti hξ.2
    rw [hξd, lt_div_iff₀ (by linarith)] at h1
    linarith
  · obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope M.U hgt hUc.continuousOn
      hM.agent_riskAverse.1.differentiableOn
    have h1 : deriv M.U ξ < deriv M.U m := hanti hξ.1
    rw [hξd, div_lt_iff₀ (by linarith)] at h1
    linarith

-- (Internal helper, not a book item.)
lemma aux_ins_agentEU_eq (hM : M.Standing) {r : ℝ → ℝ} {a b : ℝ} (hb : b ∈ M.A)
    (hr : IntegrableOn (fun x => M.U (r x) * M.f x b) M.X M.ref) (hp : 0 < 1 - M.f 0 a)
    (hprop : ∀ᵐ x ∂((M.ref.restrict M.X).restrict (Iio 0)),
      (1 - M.f 0 a) * M.f x b = (1 - M.f 0 b) * M.f x a) :
    M.agentEU r b = M.U (r 0) * M.f 0 b + (1 - M.f 0 b) / (1 - M.f 0 a) *
      ∫ x in Iio 0, M.U (r x) * M.f x a ∂(M.ref.restrict M.X) - M.V b := by
  have hfb : IntegrableOn (fun x => M.f x b) M.X M.ref := (hM.density b hb).2.1
  have e1 : M.agentEU r b = ∫ x in M.X, M.U (r x) * M.f x b ∂M.ref - M.V b := by
    have e : M.agentEU r b =
        ∫ x in M.X, (M.U (r x) * M.f x b - M.V b * M.f x b) ∂M.ref :=
      integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [e, integral_sub hr (hfb.const_mul (M.V b)), integral_const_mul,
      (hM.density b hb).2.2.1, mul_one]
  rw [e1, aux_ins_split M hM hr]
  have hne : (1 - M.f 0 a) ≠ 0 := hp.ne'
  have e2 : ∫ x in Iio 0, M.U (r x) * M.f x b ∂(M.ref.restrict M.X) =
      ∫ x in Iio 0, (1 - M.f 0 b) / (1 - M.f 0 a) * (M.U (r x) * M.f x a)
        ∂(M.ref.restrict M.X) := by
    refine integral_congr_ae ?_
    filter_upwards [hprop] with x hx
    have hfx : M.f x b = (1 - M.f 0 b) / (1 - M.f 0 a) * M.f x a := by
      rw [div_mul_eq_mul_div, eq_div_iff hne]
      linear_combination hx
    rw [hfx]
    ring
  rw [e2, integral_const_mul]

/-! ### *Proposition 2.* — our corrected self-set targets `H79-P2(i)` and `H79-P2(ii)` -/

/-- **Holmström (1979), *Proposition 2.* (printed p. 81), first sentence — our corrected
self-set target `H79-P2(i)`**, paired with the declaration-free record of the printed
sentence, `H79-P2-book`.

The conditions this statement adds to the printed setting, stated openly: `hfoc`
(`FirstOrderConditions`), `hG` (`PrincipalMarginalUtilityPos`), `hreg` (`DiffUnderIntegralAt`)
and `hcap0` (`s 0 < d`), each classified at its row of `H79-P2(i)`, where `hP1`, `hI3` and
`hI4` are classified too. The conclusion renders the paper's deductible (`P-195`) as some
`dd > 0` with `s x ≤ s 0 - dd` for `law a`-almost every `x < 0`, under the escalation panel's
AMB-1 reading (e); the election is disclosed at the `— (conclusion) —` row of `H79-P2(i)`. -/
theorem secondBest_hasDeductible (hM : M.Standing) (s : ℝ → ℝ) (a lam mu : ℝ)
    (hsb : M.IsSecondBest s a)
    (h11 : ∀ b ∈ M.A, 0 < M.fa 0 b ∧ ∀ x ∈ M.X, x < 0 → M.fa x b < 0)
    (hP1 : M.MarginalDisutilityPos)
    (hI3 : ∀ x ∈ M.X, MonotoneOn (M.mrs x) (Icc M.c (M.d + x)))
    (hI4 : ∀ t, AntitoneOn (fun x => M.mrs x t) {x | x ∈ M.X ∧ t ∈ Icc M.c (M.d + x)})
    (hfoc : M.FirstOrderConditions s a lam mu) (hG : M.PrincipalMarginalUtilityPos)
    (hreg : M.DiffUnderIntegralAt s a) (hcap0 : s 0 < M.d) :
    ∃ dd, 0 < dd ∧ ∀ᵐ x ∂(M.law a), x < 0 → s x ≤ s 0 - dd := by
  obtain ⟨⟨hclass, hGf, -, hargmax⟩, -⟩ := hsb
  obtain ⟨h7, h8, h6⟩ := hfoc
  have ha : a ∈ M.A := hargmax.1
  have h0X : (0 : ℝ) ∈ M.X := hM.outcomes.1
  have hf0 : 0 < M.f 0 a := aux_ins_f0_pos M hM ha
  have hfa0 : 0 < M.fa 0 a := (h11 a ha).1
  have hs0 : s 0 ∈ Icc M.c (M.d + 0) := hclass.1 0 h0X
  have hcd : M.c < M.d := lt_of_le_of_lt hs0.1 hcap0
  have hanti : StrictAnti (deriv M.U) := strictAnti_of_deriv_neg hM.agent_riskAverse.2.2
  have hGpos : ∀ v ≤ -M.c, 0 < deriv M.G v := fun v hv => aux_ins_G'_pos M hM hG h0X hcd.le hv
  have hsign := aux_ins_U'_sign M hM hG h0X (hI3 0 h0X) hcd
  have hUne : ∀ t ∈ Icc M.c M.d, deriv M.U t ≠ 0 := by
    intro t ht
    rcases hsign with h | h
    · exact (h t ht).ne'
    · exact (h t ht).ne
  have hcont : ∀ w ≤ (0 : ℝ), ContinuousOn (M.mrs w) (Icc M.c (M.d + w)) := fun w hw =>
    aux_ins_mrs_continuousOn M hM fun t ht => hUne t ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨h01, h02, h03⟩ := aux_ins_ae_at (p := 0) h7 (aux_ins_law_atom M hM ha)
  have hB0 := aux_ins_char_bounds (hcont 0 le_rfl) hs0 h01 h02 h03
  have hfaI : IntegrableOn (fun x => M.fa x a) M.X M.ref := hreg.1
  have hfam : AEStronglyMeasurable (fun x => M.fa x a) (M.ref.restrict M.X) :=
    hfaI.aestronglyMeasurable
  have hGm : AEStronglyMeasurable (fun x => M.G (x - s x)) (M.ref.restrict M.X) :=
    aux_ins_aesm M hM ha hGf
  have hUm : AEStronglyMeasurable (fun x => M.U (s x)) (M.ref.restrict M.X) :=
    aux_ins_aesm M hM ha (hclass.2 a ha)
  have huniq : UniqueDiffWithinAt ℝ M.A a :=
    uniqueDiffWithinAt_iff_accPt.mpr (hM.derivs_wellDefined a ha).1
  have hg0 : ∫ x in M.X, M.fa x a ∂M.ref = 0 :=
    huniq.eq_deriv _ hreg.2.2.1 ((hasDerivWithinAt_const a M.A (1 : ℝ)).congr_of_mem
      (fun b hb => (hM.density b hb).2.2.1) ha)
  have hC1 : M.fa 0 a + ∫ x in Iio 0, M.fa x a ∂(M.ref.restrict M.X) = 0 := by
    rw [← aux_ins_split M hM hfaI]; exact hg0
  have hfa0' : M.fa 0 a = -∫ x in Iio 0, M.fa x a ∂(M.ref.restrict M.X) := by linarith
  have hμD : (M.ref.restrict M.X).restrict (Iio 0) ≠ 0 := by
    intro h
    rw [h, integral_zero_measure] at hC1
    linarith
  have hQ : M.braces8 s a ≤ 0 :=
    Model.aux_soc_nonpos (hM.derivs_wellDefined a ha).1 hargmax.2 (sub_eq_zero.mpr h6.2)
      hreg.2.2.2.1
  have hmu : 0 < mu := by
    by_contra hmu
    push Not at hmu
    have hr0 : M.rhs7 a lam mu 0 ≤ lam := by
      have : 0 ≤ M.fa 0 a / M.f 0 a := (div_pos hfa0 hf0).le
      have : mu * (M.fa 0 a / M.f 0 a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hmu this
      change lam + mu * (M.fa 0 a / M.f 0 a) ≤ lam
      linarith
    have hae : ∀ᵐ x ∂((M.ref.restrict M.X).restrict (Iio 0)),
        0 < (M.G (x - s x) - M.G (0 - s 0)) * M.fa x a :=
      aux_ins_lift M hM ha h7
        (aestronglyMeasurable_const.nullMeasurableSet_lt
          ((hGm.sub aestronglyMeasurable_const).mul hfam))
        (fun x hx hx0 hfx hCx => by
          obtain ⟨hx1, hx2, hx3⟩ := hCx
          have hsx := hclass.1 x hx
          have hfax : M.fa x a < 0 := (h11 a ha).2 x hx hx0
          have hBx := aux_ins_char_bounds (hcont x hx0.le) hsx hx1 hx2 hx3
          have hrx : lam ≤ M.rhs7 a lam mu x := by
            have : M.fa x a / M.f x a ≤ 0 := (div_neg_of_neg_of_pos hfax hfx).le
            have : 0 ≤ mu * (M.fa x a / M.f x a) := mul_nonneg_of_nonpos_of_nonpos hmu this
            change lam ≤ lam + mu * (M.fa x a / M.f x a)
            linarith
          have hlt := aux_ins_c3_point M hM (hI3 x hx) hsign hGpos hs0 hcap0 hB0.2 hx0 hsx
            hBx.1 (hr0.trans hrx)
          exact mul_pos_of_neg_of_neg (by linarith) hfax)
    have hI1 : IntegrableOn (fun x => M.G (x - s x) * M.fa x a) M.X M.ref := h8.1
    have hint : ∫ x in M.X, M.G (x - s x) * M.fa x a ∂M.ref =
        ∫ x in Iio 0, (M.G (x - s x) - M.G (0 - s 0)) * M.fa x a ∂(M.ref.restrict M.X) := by
      rw [aux_ins_split M hM hI1]
      have e : ∫ x in Iio 0, (M.G (x - s x) - M.G (0 - s 0)) * M.fa x a ∂(M.ref.restrict M.X)
          = ∫ x in Iio 0, (M.G (x - s x) * M.fa x a - M.G (0 - s 0) * M.fa x a)
            ∂(M.ref.restrict M.X) :=
        integral_congr_ae (Eventually.of_forall fun x => by ring)
      rw [e, integral_sub hI1.integrable.restrict (hfaI.integrable.restrict.const_mul _),
        integral_const_mul, hfa0']
      ring
    have hint2 : Integrable (fun x => (M.G (x - s x) - M.G (0 - s 0)) * M.fa x a)
        ((M.ref.restrict M.X).restrict (Iio 0)) :=
      (hI1.integrable.restrict.sub (hfaI.integrable.restrict.const_mul (M.G (0 - s 0)))).congr
        (Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring)
    have hpos := aux_ins_integral_pos hμD hae hint2
    have h8eq := h8.2.2.2
    rw [hint] at h8eq
    nlinarith [mul_nonneg (neg_nonneg.mpr hmu) (neg_nonneg.mpr hQ)]
  have hr0 : lam < M.rhs7 a lam mu 0 := by
    have := mul_pos hmu (div_pos hfa0 hf0)
    change lam < lam + mu * (M.fa 0 a / M.f 0 a)
    linarith
  have hlam0 : lam < M.mrs 0 (s 0) :=
    lt_of_lt_of_le hr0 (hB0.1 (by intro h; linarith [hs0.2]))
  have hUI : IntegrableOn (fun x => M.U (s x) * M.fa x a) M.X M.ref := h6.1
  have hC4 : ∫ x in Iio 0, (M.U (s x) - M.U (s 0)) * M.fa x a ∂(M.ref.restrict M.X) =
      derivWithin M.V M.A a := by
    have h := h6.2
    rw [aux_ins_split M hM hUI, hfa0', mul_neg] at h
    have e : ∫ x in Iio 0, (M.U (s x) - M.U (s 0)) * M.fa x a ∂(M.ref.restrict M.X)
        = ∫ x in Iio 0, (M.U (s x) * M.fa x a - M.U (s 0) * M.fa x a)
          ∂(M.ref.restrict M.X) :=
      integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [e, integral_sub hUI.integrable.restrict (hfaI.integrable.restrict.const_mul _),
      integral_const_mul]
    linarith
  have hsplit : (∀ t ∈ Icc M.c M.d, 0 < deriv M.U t) ∧ M.c < s 0 := by
    by_contra hbad
    have hbad' : (∀ t ∈ Icc M.c M.d, deriv M.U t < 0) ∨ s 0 = M.c := by
      rcases hsign with h | h
      · right
        by_contra hne
        exact hbad ⟨h, lt_of_le_of_ne hs0.1 (Ne.symm hne)⟩
      · exact Or.inl h
    have hae : ∀ᵐ x ∂((M.ref.restrict M.X).restrict (Iio 0)),
        (M.U (s x) - M.U (s 0)) * M.fa x a ≤ 0 :=
      aux_ins_lift M hM ha h7
        (((hUm.sub aestronglyMeasurable_const).mul hfam).nullMeasurableSet_le
          aestronglyMeasurable_const)
        (fun x hx hx0 hfx hCx => by
          obtain ⟨hx1, hx2, hx3⟩ := hCx
          have hsx := hclass.1 x hx
          have hfax : M.fa x a < 0 := (h11 a ha).2 x hx hx0
          have hBx := aux_ins_char_bounds (hcont x hx0.le) hsx hx1 hx2 hx3
          have hrx : M.rhs7 a lam mu x < lam := by
            have := mul_neg_of_pos_of_neg hmu (div_neg_of_neg_of_pos hfax hfx)
            change lam + mu * (M.fa x a / M.f x a) < lam
            linarith
          have hle := aux_ins_d2_point M hx h0X (hI3 0 h0X) (hI4 (s x)) hs0 hlam0 hx0 hsx
            hBx.2 hrx
          have hU : M.U (s 0) ≤ M.U (s x) := by
            rcases hbad' with h | h
            · have hUa : StrictAntiOn M.U (Icc M.c M.d) :=
                strictAntiOn_of_deriv_neg (convex_Icc _ _)
                  hM.agent_riskAverse.1.continuous.continuousOn
                  (fun t ht => h t (interior_subset ht))
              exact hUa.antitoneOn ⟨hsx.1, by linarith [hsx.2]⟩ ⟨hs0.1, by linarith [hs0.2]⟩
                hle
            · have : s x = s 0 := le_antisymm hle (by rw [h]; exact hsx.1)
              rw [this]
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hfax.le)
    have := integral_nonpos_of_ae hae
    rw [hC4] at this
    linarith [(hP1 a ha).2]
  obtain ⟨hUpos', hcs0⟩ := hsplit
  have hUpos : ∀ t ≤ M.d, 0 < deriv M.U t := fun t ht =>
    lt_of_lt_of_le (hUpos' M.d ⟨hcd.le, le_rfl⟩) (hanti.antitone ht)
  have hs0I : s 0 ∈ Icc M.c M.d := ⟨hs0.1, by linarith [hs0.2]⟩
  have hI30 : MonotoneOn (M.mrs 0) (Icc M.c M.d) := by simpa using hI3 0 h0X
  have hcont0 : ContinuousOn (M.mrs 0) (Icc M.c M.d) := by simpa using hcont 0 le_rfl
  obtain ⟨t₁, -, ht₁s, ht₁⟩ := aux_ins_threshold hcont0 hI30 hs0I hlam0 hcs0
  refine ⟨s 0 - t₁, by linarith, ?_⟩
  have hle0 : ∀ᵐ x ∂(M.law a), x ≤ 0 := aux_ins_law_of_ae M (aux_ins_ae_nonpos M hM)
  have hfpos : ∀ᵐ x ∂(M.law a), 0 < M.f x a := aux_ins_law_of_ae M (hM.support a ha)
  have hfaneg : ∀ᵐ x ∂(M.law a), x < 0 → M.fa x a < 0 := by
    have : ∀ᵐ x ∂(M.ref.restrict M.X), x < 0 → M.fa x a < 0 :=
      aux_ae_restrict_of_forall_mem (P := fun _ => True)
        (MeasurableSet.imp (measurableSet_Iio (a := (0 : ℝ))).nullMeasurableSet
          (hfam.nullMeasurableSet_lt aestronglyMeasurable_const))
        (Eventually.of_forall fun _ => trivial) (fun x hx _ hx0 => (h11 a ha).2 x hx hx0)
    exact aux_ins_law_of_ae M this
  filter_upwards [hle0, hfpos, hfaneg, h7] with w hw hfw hfaw hCw hw0
  obtain ⟨hw1, hw2, hw3⟩ := hCw
  have hsw := aux_ins_pin M hM hw hcd.le hUpos hGpos hw1 hw2 hw3
  have hBw := aux_ins_char_bounds (hcont w hw) hsw hw1 hw2 hw3
  have hrw : M.rhs7 a lam mu w < lam := by
    have := mul_neg_of_pos_of_neg hmu (div_neg_of_neg_of_pos (hfaw hw0) hfw)
    change lam + mu * (M.fa w a / M.f w a) < lam
    linarith
  have := aux_ins_d6_point M hM hw hUpos hsw hBw.2 hrw ht₁
  linarith

/-- **Holmström (1979), *Proposition 2.* (printed p. 81), second sentence — our corrected
self-set target `H79-P2(ii)`**, paired with the declaration-free record of the printed
sentence, `H79-P2-book`.

The conditions this statement adds to the printed setting, stated openly: `hleft` (`a` is an
accumulation point of `A ∩ (-∞, a)`), `hU` (`U′(t) > 0` at every share the class allows), `hG`
(`PrincipalMarginalUtilityPos`) and `hcap` (`s 0 ≤ d + x` at every outcome `x < 0`), each
classified at its row of `H79-P2(ii)`, where `hP1` is classified too. `hRN` renders the
insurance company's risk-neutrality as `G″ = 0` at every wealth, and the conclusion renders a
deductible alone as some `dd > 0` with `s x = s 0 - dd` for `law a`-almost every `x < 0`, under
the escalation panel's AMB-2 reading (a); both elections (`P-195`) are disclosed at their rows of
`H79-P2(ii)`. -/
theorem secondBest_hasDeductibleAlone (hM : M.Standing) (s : ℝ → ℝ) (a : ℝ)
    (hsb : M.IsSecondBest s a)
    (h11 : ∀ b ∈ M.A, 0 < M.fa 0 b ∧ ∀ x ∈ M.X, x < 0 → M.fa x b < 0)
    (hD1 : ∃ p g : ℝ → ℝ, ∀ b ∈ M.A,
      M.f 0 b = 1 - p b ∧ ∀ x ∈ M.X, x < 0 → M.f x b = p b * g x)
    (hRN : ∀ w, deriv (deriv M.G) w = 0)
    (hP1 : M.MarginalDisutilityPos)
    (hleft : AccPt a (𝓟 (M.A ∩ Iio a)))
    (hU : ∀ x ∈ M.X, ∀ t ∈ Icc M.c (M.d + x), 0 < deriv M.U t)
    (hG : M.PrincipalMarginalUtilityPos)
    (hcap : ∀ x ∈ M.X, x < 0 → s 0 ≤ M.d + x) :
    ∃ dd, 0 < dd ∧ ∀ᵐ x ∂(M.law a), x < 0 → s x = s 0 - dd := by
  obtain ⟨⟨hclass, hGf, hHbar, hargmax⟩, hopt⟩ := hsb
  have ha : a ∈ M.A := hargmax.1
  have h0X : (0 : ℝ) ∈ M.X := hM.outcomes.1
  have hs0 : s 0 ∈ Icc M.c (M.d + 0) := hclass.1 0 h0X
  have hs0I : s 0 ∈ Icc M.c M.d := ⟨hs0.1, by linarith [hs0.2]⟩
  have hcd : M.c ≤ M.d := hs0I.1.trans hs0I.2
  have hfI : ∀ b ∈ M.A, IntegrableOn (fun x => M.f x b) M.X M.ref := fun b hb =>
    (hM.density b hb).2.1
  obtain ⟨β, hβ, hGβ⟩ : ∃ β, 0 < β ∧ ∀ w, M.G w = M.G 0 + β * w := by
    refine ⟨deriv M.G 0, ?_, aux_ins_G_affine M hM hRN⟩
    have h := hG 0 h0X (s 0) hs0
    rwa [is_const_of_deriv_eq_zero hM.principal_concave.2.1 hRN _ 0] at h
  have hGm : AEStronglyMeasurable (fun x => M.G (x - s x)) (M.ref.restrict M.X) :=
    aux_ins_aesm M hM ha hGf
  have hsm : AEStronglyMeasurable s (M.ref.restrict M.X) := by
    have h : AEStronglyMeasurable (fun x => x - (M.G (x - s x) - M.G 0) * β⁻¹)
        (M.ref.restrict M.X) :=
      (aestronglyMeasurable_id (μ := M.ref.restrict M.X)).sub
        ((hGm.sub aestronglyMeasurable_const).mul_const β⁻¹)
    refine h.congr (Eventually.of_forall fun x => ?_)
    have hβ0 : β ≠ 0 := hβ.ne'
    change x - (M.G (x - s x) - M.G 0) * β⁻¹ = s x
    rw [hGβ (x - s x)]
    field_simp
    ring
  have hsI : ∀ᵐ x ∂(M.ref.restrict M.X), s x ∈ Icc M.c M.d :=
    aux_ae_restrict_of_forall_mem (P := fun _ => True)
      (hsm.aemeasurable.nullMeasurableSet_preimage measurableSet_Icc)
      (Eventually.of_forall fun _ => trivial)
      (fun x hx _ => by
        have hx0 : x ≤ 0 := hM.outcomes.2.2 hx
        exact ⟨(hclass.1 x hx).1, by linarith [(hclass.1 x hx).2]⟩)
  have hUmono : StrictMonoOn M.U (Icc M.c M.d) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hM.agent_riskAverse.1.continuous.continuousOn
      (fun t ht => by
        rw [interior_Icc] at ht
        exact hU 0 h0X t ⟨ht.1.le, by linarith [ht.2]⟩)
  have hprop : ∀ b ∈ M.A, ∀ᵐ x ∂((M.ref.restrict M.X).restrict (Iio 0)),
      (1 - M.f 0 a) * M.f x b = (1 - M.f 0 b) * M.f x a := by
    intro b hb
    obtain ⟨p, g, hpg⟩ := hD1
    have hq : NullMeasurableSet
        {x | x < 0 → (1 - M.f 0 a) * M.f x b = (1 - M.f 0 b) * M.f x a}
        (M.ref.restrict M.X) :=
      MeasurableSet.imp (measurableSet_Iio (a := (0 : ℝ))).nullMeasurableSet
        ((aestronglyMeasurable_const.mul (hfI b hb).aestronglyMeasurable).nullMeasurableSet_eq_fun
          (aestronglyMeasurable_const.mul (hfI a ha).aestronglyMeasurable))
    have := aux_ae_restrict_of_forall_mem (P := fun _ => True) hq
      (Eventually.of_forall fun _ => trivial)
      (fun x hx _ hx0 => by
        rw [(hpg a ha).1, (hpg b hb).1, (hpg a ha).2 x hx hx0, (hpg b hb).2 x hx hx0]
        ring)
    exact (ae_restrict_iff' measurableSet_Iio).2 this
  have hmass : ∀ b ∈ M.A, ∫ x in Iio 0, M.f x b ∂(M.ref.restrict M.X) = 1 - M.f 0 b :=
    fun b hb => aux_ins_mass M hM hb
  have hfD : Integrable (fun x => M.f x a) ((M.ref.restrict M.X).restrict (Iio 0)) :=
    (hfI a ha).integrable.restrict
  have hfpos : ∀ᵐ x ∂((M.ref.restrict M.X).restrict (Iio 0)), 0 < M.f x a :=
    ae_restrict_of_ae (hM.support a ha)
  have hpnn : 0 ≤ 1 - M.f 0 a := by
    rw [← hmass a ha]
    exact integral_nonneg_of_ae (hfpos.mono fun x hx => hx.le)
  rcases hpnn.lt_or_eq with hp | hp
  swap
  · refine ⟨1, one_pos, ?_⟩
    have hD0 : (M.ref.restrict M.X).restrict (Iio 0) = 0 := by
      by_contra hne
      have := aux_ins_integral_pos hne hfpos hfD
      rw [hmass a ha, ← hp] at this
      exact lt_irrefl _ this
    rw [Measure.restrict_eq_zero] at hD0
    have : ∀ᵐ x ∂(M.ref.restrict M.X), ¬ x < 0 := by
      rw [ae_iff]
      have e : {x : ℝ | ¬¬ x < 0} = Iio 0 := by ext; simp
      rw [e]
      exact hD0
    filter_upwards [aux_ins_law_of_ae M (a := a) this] with x hx hx0
    exact absurd hx0 hx
  have hsbd : ∀ᵐ x ∂(M.ref.restrict M.X), ‖s x‖ ≤ max |M.c| |M.d| :=
    hsI.mono fun x hx => by rw [Real.norm_eq_abs]; exact abs_le_max_abs_abs hx.1 hx.2
  have hsfX : Integrable (fun x => s x * M.f x a) (M.ref.restrict M.X) :=
    (hfI a ha).integrable.bdd_mul hsm hsbd
  have hsfD : Integrable (fun x => s x * M.f x a) ((M.ref.restrict M.X).restrict (Iio 0)) :=
    hsfX.restrict
  have hUfD : Integrable (fun x => M.U (s x) * M.f x a)
      ((M.ref.restrict M.X).restrict (Iio 0)) :=
    (hclass.2 a ha).integrable.restrict
  obtain ⟨Is, hIs⟩ : ∃ v, ∫ x in Iio 0, s x * M.f x a ∂(M.ref.restrict M.X) = v := ⟨_, rfl⟩
  obtain ⟨IU, hIU⟩ : ∃ v, ∫ x in Iio 0, M.U (s x) * M.f x a ∂(M.ref.restrict M.X) = v :=
    ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m * (1 - M.f 0 a) = Is :=
    ⟨Is / (1 - M.f 0 a), div_mul_cancel₀ _ hp.ne'⟩
  have hsIf : ∀ᵐ x ∂((M.ref.restrict M.X).restrict (Iio 0)), s x ∈ Icc M.c M.d ∧ 0 < M.f x a :=
    (ae_restrict_of_ae hsI).and hfpos
  have hcm : M.c ≤ m := by
    have h1 : ∫ x in Iio 0, M.c * M.f x a ∂(M.ref.restrict M.X) ≤
        ∫ x in Iio 0, s x * M.f x a ∂(M.ref.restrict M.X) :=
      integral_mono_ae (hfD.const_mul _) hsfD
        (hsIf.mono fun x hx => mul_le_mul_of_nonneg_right hx.1.1 hx.2.le)
    rw [integral_const_mul, hmass a ha, hIs, ← hm] at h1
    exact le_of_mul_le_mul_right h1 hp
  have hmd : m ≤ M.d := by
    have h1 : ∫ x in Iio 0, s x * M.f x a ∂(M.ref.restrict M.X) ≤
        ∫ x in Iio 0, M.d * M.f x a ∂(M.ref.restrict M.X) :=
      integral_mono_ae hsfD (hfD.const_mul _)
        (hsIf.mono fun x hx => mul_le_mul_of_nonneg_right hx.1.2 hx.2.le)
    rw [integral_const_mul, hmass a ha, hIs, ← hm] at h1
    exact le_of_mul_le_mul_right h1 hp
  have hmI : m ∈ Icc M.c M.d := ⟨hcm, hmd⟩
  have hE7 : IU < M.U (s 0) * (1 - M.f 0 a) := by
    by_contra hge
    push Not at hge
    have hd0 : HasDerivWithinAt (fun b => M.f 0 b) (M.fa 0 a) M.A a :=
      ((hM.derivs_wellDefined a ha).2 0).1
    have hdV : HasDerivWithinAt M.V (derivWithin M.V M.A a) M.A a :=
      (hP1 a ha).1.hasDerivWithinAt
    obtain ⟨b, hb, -, hfb, hVb⟩ :=
      aux_ins_left_witness hd0 (h11 a ha).1 hdV (hP1 a ha).2 hleft
    have hfb' : M.f 0 b < M.f 0 a := hfb
    have hEb := aux_ins_agentEU_eq M hM hb (hclass.2 b hb) hp (hprop b hb)
    have hEa := aux_ins_agentEU_eq M hM ha (hclass.2 a ha) hp (hprop a ha)
    rw [hIU] at hEb hEa
    rw [div_self hp.ne', one_mul] at hEa
    have hk : (1 - M.f 0 b) / (1 - M.f 0 a) * (1 - M.f 0 a) = 1 - M.f 0 b :=
      div_mul_cancel₀ _ hp.ne'
    have key : (M.agentEU s b - M.agentEU s a) * (1 - M.f 0 a) =
        (M.f 0 a - M.f 0 b) * (IU - M.U (s 0) * (1 - M.f 0 a)) +
          (M.V a - M.V b) * (1 - M.f 0 a) := by
      rw [hEb, hEa]
      linear_combination IU * hk
    have hpos : 0 < (M.agentEU s b - M.agentEU s a) * (1 - M.f 0 a) := by
      rw [key]
      have := mul_nonneg (sub_pos.mpr hfb').le (sub_nonneg.mpr hge)
      have := mul_pos (sub_pos.mpr hVb) hp
      linarith
    have := (mul_pos_iff_of_pos_right hp).mp hpos
    linarith [hargmax.2 b hb]
  have hφ : ∀ x, 0 ≤ M.U m + deriv M.U m * (s x - m) - M.U (s x) := fun x => by
    by_cases h : s x = m
    · rw [h]; simp
    · have := aux_ins_tangent M hM h; linarith
  have hAB : Integrable (fun x => (M.U m - deriv M.U m * m) * M.f x a +
      deriv M.U m * (s x * M.f x a)) ((M.ref.restrict M.X).restrict (Iio 0)) :=
    (hfD.const_mul _).add (hsfD.const_mul _)
  have hφI : Integrable (fun x => (M.U m + deriv M.U m * (s x - m) - M.U (s x)) * M.f x a)
      ((M.ref.restrict M.X).restrict (Iio 0)) :=
    (hAB.sub hUfD).congr (Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring)
  have hφint : ∫ x in Iio 0, (M.U m + deriv M.U m * (s x - m) - M.U (s x)) * M.f x a
      ∂(M.ref.restrict M.X) = M.U m * (1 - M.f 0 a) - IU := by
    have e : ∫ x in Iio 0, (M.U m + deriv M.U m * (s x - m) - M.U (s x)) * M.f x a
        ∂(M.ref.restrict M.X) = ∫ x in Iio 0, (((M.U m - deriv M.U m * m) * M.f x a +
          deriv M.U m * (s x * M.f x a)) - M.U (s x) * M.f x a) ∂(M.ref.restrict M.X) :=
      integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [e, integral_sub hAB hUfD, integral_add (hfD.const_mul _) (hsfD.const_mul _),
      integral_const_mul, integral_const_mul, hmass a ha, hIs, hIU, ← hm]
    ring
  have hφnn : ∀ᵐ x ∂((M.ref.restrict M.X).restrict (Iio 0)),
      0 ≤ (M.U m + deriv M.U m * (s x - m) - M.U (s x)) * M.f x a :=
    hfpos.mono fun x hx => mul_nonneg (hφ x) hx.le
  by_cases hstrict : IU < M.U m * (1 - M.f 0 a)
  · exfalso
    have hUc : M.U M.c * (1 - M.f 0 a) ≤ IU := by
      have h1 : ∫ x in Iio 0, M.U M.c * M.f x a ∂(M.ref.restrict M.X) ≤
          ∫ x in Iio 0, M.U (s x) * M.f x a ∂(M.ref.restrict M.X) :=
        integral_mono_ae (hfD.const_mul _) hUfD (hsIf.mono fun x hx =>
          mul_le_mul_of_nonneg_right (hUmono.monotoneOn ⟨le_rfl, hcd⟩ hx.1 hx.1.1) hx.2.le)
      rw [integral_const_mul, hmass a ha, hIU] at h1
      exact h1
    obtain ⟨k, hk, hUk⟩ : ∃ k ∈ Icc M.c (s 0), M.U k = IU / (1 - M.f 0 a) :=
      intermediate_value_Icc hs0I.1 hM.agent_riskAverse.1.continuous.continuousOn
        ⟨(le_div_iff₀ hp).mpr hUc, (div_le_iff₀ hp).mpr hE7.le⟩
    have hUkp : M.U k * (1 - M.f 0 a) = IU := by rw [hUk]; exact div_mul_cancel₀ _ hp.ne'
    have hkI : k ∈ Icc M.c M.d := ⟨hk.1, hk.2.trans hs0I.2⟩
    have hkm : k < m := by
      by_contra hle
      push Not at hle
      have := mul_le_mul_of_nonneg_right (hUmono.monotoneOn hmI hkI hle) hp.le
      linarith
    obtain ⟨s', hs'n, hs'p⟩ : ∃ s' : ℝ → ℝ, (∀ x, x < 0 → s' x = k) ∧
        (∀ x, ¬ x < 0 → s' x = s x) :=
      ⟨fun x => if x < 0 then k else s x, fun x hx => if_pos hx, fun x hx => if_neg hx⟩
    have hs'0 : s' 0 = s 0 := hs'p 0 (lt_irrefl 0)
    have hs'band : ∀ x ∈ M.X, s' x ∈ Icc M.c (M.d + x) := by
      intro x hx
      by_cases hx0 : x < 0
      · rw [hs'n x hx0]
        exact ⟨hk.1, hk.2.trans (hcap x hx hx0)⟩
      · rw [hs'p x hx0]; exact hclass.1 x hx
    have hs'U : ∀ b ∈ M.A, IntegrableOn (fun x => M.U (s' x) * M.f x b) M.X M.ref := by
      intro b hb
      have h := ((((hfI b hb).integrable.const_mul (M.U k)).indicator
        (measurableSet_Iio (a := (0 : ℝ)))).add
        ((hclass.2 b hb).integrable.indicator (measurableSet_Iio (a := (0 : ℝ))).compl))
      refine h.congr (Eventually.of_forall fun x => ?_)
      by_cases hx0 : x < 0
      · simp [Set.indicator, hx0, hs'n x hx0]
      · simp [Set.indicator, hx0, hs'p x hx0]
    have hs'G : IntegrableOn (fun x => M.G (x - s' x) * M.f x a) M.X M.ref := by
      have h := hGf.integrable.add
        (((hsfX.sub ((hfI a ha).integrable.const_mul k)).const_mul β).indicator
          (measurableSet_Iio (a := (0 : ℝ))))
      refine h.congr (Eventually.of_forall fun x => ?_)
      by_cases hx0 : x < 0
      · simp only [Pi.add_apply, Set.indicator, mem_Iio, hx0, if_true, hs'n x hx0,
          Pi.sub_apply]
        rw [hGβ (x - s x), hGβ (x - k)]
        ring
      · simp [Set.indicator, hx0, hs'p x hx0]
    have hEq : ∀ b ∈ M.A, M.agentEU s' b = M.agentEU s b := by
      intro b hb
      rw [aux_ins_agentEU_eq M hM hb (hs'U b hb) hp (hprop b hb),
        aux_ins_agentEU_eq M hM hb (hclass.2 b hb) hp (hprop b hb), hs'0, hIU]
      have : ∫ x in Iio 0, M.U (s' x) * M.f x a ∂(M.ref.restrict M.X) = IU := by
        rw [setIntegral_congr_fun measurableSet_Iio (g := fun x => M.U k * M.f x a)
          (fun x hx => by simp only [hs'n x hx]), integral_const_mul, hmass a ha, hUkp]
      rw [this]
    have hfeas' : M.IsFeasible s' a :=
      ⟨⟨hs'band, hs'U⟩, hs'G, by rw [hEq a ha]; exact hHbar,
        ⟨ha, fun b hb => by rw [hEq b hb, hEq a ha]; exact hargmax.2 b hb⟩⟩
    have hP : M.principalEU s' a = M.principalEU s a + β * (Is - k * (1 - M.f 0 a)) := by
      have e : M.principalEU s' a = ∫ x in M.X, (M.G (x - s x) * M.f x a +
          (Iio 0).indicator (fun x => β * (s x * M.f x a - k * M.f x a)) x) ∂M.ref := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hx0 : x < 0
        · simp only [Set.indicator, mem_Iio, hx0, if_true, hs'n x hx0]
          rw [hGβ (x - s x), hGβ (x - k)]
          ring
        · simp [Set.indicator, hx0, hs'p x hx0]
      have hind : Integrable (fun x => (Iio 0).indicator
          (fun x => β * (s x * M.f x a - k * M.f x a)) x) (M.ref.restrict M.X) :=
        ((hsfX.sub ((hfI a ha).integrable.const_mul k)).const_mul β).indicator
          (measurableSet_Iio (a := (0 : ℝ)))
      rw [e, integral_add hGf.integrable hind,
        integral_indicator measurableSet_Iio, integral_const_mul,
        integral_sub hsfD (hfD.const_mul k), integral_const_mul, hmass a ha, hIs]
      rfl
    have hlt := hopt s' a hfeas'
    rw [hP] at hlt
    have : 0 < β * (Is - k * (1 - M.f 0 a)) := by
      rw [← hm]
      exact mul_pos hβ (by nlinarith)
    linarith
  · push Not at hstrict
    have hint0 : ∫ x in Iio 0, (M.U m + deriv M.U m * (s x - m) - M.U (s x)) * M.f x a
        ∂(M.ref.restrict M.X) = 0 :=
      le_antisymm (by rw [hφint]; linarith) (integral_nonneg_of_ae hφnn)
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hφnn hφI).mp hint0
    have hsm' : ∀ᵐ x ∂((M.ref.restrict M.X).restrict (Iio 0)), s x = m := by
      filter_upwards [hae0, hfpos] with x hx hfx
      by_contra hne
      have h1 := aux_ins_tangent M hM hne
      have h2 : 0 < (M.U m + deriv M.U m * (s x - m) - M.U (s x)) * M.f x a :=
        mul_pos (by linarith) hfx
      simp only [Pi.zero_apply] at hx
      linarith
    have hUm : M.U m * (1 - M.f 0 a) = IU := by linarith [hφint, hint0]
    have hmlt : m < s 0 := by
      by_contra hle
      push Not at hle
      have := mul_le_mul_of_nonneg_right (hUmono.monotoneOn hs0I hmI hle) hp.le
      linarith
    refine ⟨s 0 - m, by linarith, ?_⟩
    have : ∀ᵐ x ∂(M.ref.restrict M.X), x < 0 → s x = m :=
      (ae_restrict_iff' measurableSet_Iio).1 hsm'
    filter_upwards [aux_ins_law_of_ae M (a := a) this] with x hx hx0
    rw [hx hx0]
    ring

set_option linter.style.longLine false in
/-!
### The printed sentence of *Proposition 2.* — the record `H79-P2-book`

RECORD-SHAPE: NO DECLARATION — the paper defines no "deductible" at this object type; nothing is registered under this ID.

The printed sentence is transcribed, with its page, in the ledger entry `H79-P2-book`
(`ledger/paper-reference/Holmstrom1979.md`). `secondBest_hasDeductible` and
`secondBest_hasDeductibleAlone` above are the corrected self-set targets `H79-P2(i)` and
`H79-P2(ii)` paired with that record.

The record's audit-log provenance: the entry *2026-10-18 — AUDIT-FINDINGS of `H79-P2`* at commit
`732f5506` and the entry *2026-10-18 — AUDIT-VERDICT of `H79-P2`* at commit `2bc1e0ba`, both of
the tracked slice `ledger/audit-log/Holmstrom1979.md`.
-/

end InsuranceModel

end Papers.Holmstrom1979
