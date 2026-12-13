/-
Kamenica & Gentzkow (2011), "Bayesian Persuasion" — full reference in `papers/README.md`.
Section II ("When Does Sender Benefit from Persuasion?"), printed p. 2600: there is information
Sender would share, equation (2) (catalogue item `KG11-14`). Printed p. 2601: Proposition 2
(catalogue item `KG11-16`), whose proof the paper prints in Appendix B, printed pp. 2610–2611.
-/

import Papers.KamenicaGentzkow2011.Discreteness
import Papers.KamenicaGentzkow2011.Value
import Mathlib.MeasureTheory.Measure.Hausdorff

universe w

open MeasureTheory

namespace Papers.KamenicaGentzkow2011

variable {A Ω : Type*} [TopologicalSpace A] [CompactSpace A] [Fintype Ω]

namespace Environment.EquilibriumActionRule

variable {E : Environment A Ω}

/-- **There is information Sender would share** (catalogue item `KG11-14`, equation (2)): some
belief `μ` has `v̂(μ)` greater than `∑ ω, μ ω * E.v ahat.defaultAction ω`.

The printed sentence this renders is transcribed at one host: the entry `KG11-14` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `ExistsInformationSenderWouldShare`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
def ExistsInformationSenderWouldShare (ahat : E.EquilibriumActionRule) : Prop :=
  ∃ μ : stdSimplex ℝ Ω,
    ahat.senderUtilityAtBelief μ > ∑ ω, (μ : Ω → ℝ) ω * E.v ahat.defaultAction ω

-- (Internal helper, not a book item.)
theorem aux_value_le_of_forall_senderUtilityAtBelief_le (ahat : E.EquilibriumActionRule) (a : A)
    (h : ∀ μ : stdSimplex ℝ Ω, ahat.senderUtilityAtBelief μ ≤ ∑ ω, (μ : Ω → ℝ) ω * E.v a ω)
    (π : Signal Ω) : ahat.value π ≤ ∑ ω, E.prior ω * E.v a ω := by
  rw [aux_value_eq_sum_marginal]
  calc ∑ s, (∑ ω, π.prob ω s * E.prior ω) *
        ∑ ω, π.posterior E.prior s ω * E.v (ahat.toFun (π.posterior E.prior s)) ω
      ≤ ∑ s, (∑ ω, π.prob ω s * E.prior ω) * ∑ ω, π.posterior E.prior s ω * E.v a ω := by
        refine Finset.sum_le_sum fun s _ => ?_
        rcases (aux_marginal_nonneg (E := E) π s).eq_or_lt with hs | hs
        · rw [← hs, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (h ⟨_, aux_posterior_mem_stdSimplex π hs⟩) hs.le
    _ = ∑ s, ∑ ω, π.prob ω s * E.prior ω * E.v a ω := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [aux_prob_mul_prior π s ω, mul_assoc]
    _ = ∑ ω, E.prior ω * E.v a ω := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul, (π.prob_mem_stdSimplex ω).2, one_mul]

/-- **Proposition 2, first sentence** (catalogue item `KG11-16`): if there is no information
Sender would share, Sender does not benefit from persuasion.

The printed sentence this renders is transcribed at one host: the entry `KG11-16` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its
`not_benefitsFromPersuasion_of_not_existsInformationSenderWouldShare` `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
theorem not_benefitsFromPersuasion_of_not_existsInformationSenderWouldShare
    (ahat : E.EquilibriumActionRule) (h : ¬ ahat.ExistsInformationSenderWouldShare) :
    ¬ BenefitsFromPersuasion.{w} ahat := by
  rintro ⟨π, hπ⟩
  have h' : ∀ μ : stdSimplex ℝ Ω,
      ahat.senderUtilityAtBelief μ ≤ ∑ ω, (μ : Ω → ℝ) ω * E.v ahat.defaultAction ω := by
    intro μ
    exact not_lt.mp fun hlt => h ⟨μ, hlt⟩
  have hle := aux_value_le_of_forall_senderUtilityAtBelief_le ahat ahat.defaultAction h' π
  unfold gain at hπ
  linarith

-- (Internal helper, not a book item.)
theorem aux_eventually_lineMap_neg_mem_of_mem_intrinsicInterior {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {s : Set V} {x y : V}
    (hx : x ∈ intrinsicInterior ℝ s) (hy : y ∈ s) :
    ∀ᶠ t in nhds (0 : ℝ), AffineMap.lineMap x y (-t) ∈ s := by
  obtain ⟨z, hz, rfl⟩ := mem_intrinsicInterior.mp hx
  have hzs : (z : V) ∈ affineSpan ℝ s := z.2
  have hys : y ∈ affineSpan ℝ s := subset_affineSpan ℝ s hy
  let c : ℝ → affineSpan ℝ s := fun t =>
    ⟨AffineMap.lineMap (z : V) y (-t), AffineMap.lineMap_mem (-t) hzs hys⟩
  have hc : Continuous c := (AffineMap.lineMap_continuous.comp continuous_neg).subtype_mk _
  have hc0 : c 0 = z := Subtype.ext (by simp [c])
  have hmem : interior (Subtype.val ⁻¹' s) ∈ nhds (c 0) := by
    rw [hc0]; exact isOpen_interior.mem_nhds hz
  filter_upwards [hc.tendsto 0 hmem] with t ht
  have ht' : c t ∈ (Subtype.val ⁻¹' s : Set (affineSpan ℝ s)) := interior_subset ht
  exact ht'

-- (Internal helper, not a book item.)
theorem aux_sum_mul_u_bound :
    ∃ C, ∀ (a : A) (μ : stdSimplex ℝ Ω), |∑ ω, (μ : Ω → ℝ) ω * E.u a ω| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_pi fun ω => E.continuous_u ω).continuousOn
  refine ⟨C, fun a μ => ?_⟩
  have hub : ∀ ω, |E.u a ω| ≤ C := fun ω => by
    have h := (norm_le_pi_norm (fun ω => E.u a ω) ω).trans (hC _ (Set.mem_univ _))
    rwa [Real.norm_eq_abs] at h
  calc |∑ ω, (μ : Ω → ℝ) ω * E.u a ω|
      ≤ ∑ ω, |(μ : Ω → ℝ) ω * E.u a ω| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω, (μ : Ω → ℝ) ω * C := by
        refine Finset.sum_le_sum fun ω _ => ?_
        rw [abs_mul, abs_of_nonneg (stdSimplex.zero_le μ ω)]
        exact mul_le_mul_of_nonneg_left (hub ω) (stdSimplex.zero_le μ ω)
    _ = C := by rw [← Finset.sum_mul, stdSimplex.sum_eq_one, one_mul]

-- (Internal helper, not a book item.)
theorem aux_toFun_eq_of_forall_sum_lt (ahat : E.EquilibriumActionRule) {μ : Ω → ℝ}
    (hμ : μ ∈ stdSimplex ℝ Ω) {d : A}
    (hd : ∀ a ≠ d, ∑ ω, μ ω * E.u a ω < ∑ ω, μ ω * E.u d ω) : ahat.toFun μ = d := by
  have hopt := isMaxOn_univ_iff.mp (ahat.mem_equilibriumActions μ hμ).1
  by_contra hne
  exact absurd (hopt d) (not_le.mpr (hd _ hne))

-- (Internal helper, not a book item.)
theorem aux_benefitsFromPersuasion_of_two_point (ahat : E.EquilibriumActionRule)
    (μl μh : stdSimplex ℝ Ω) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hbp : ∀ ω, γ * (μl : Ω → ℝ) ω + (1 - γ) * (μh : Ω → ℝ) ω = E.prior ω)
    (hv : ∑ ω, E.prior ω * E.v ahat.defaultAction ω <
      γ * ahat.senderUtilityAtBelief μl + (1 - γ) * ahat.senderUtilityAtBelief μh) :
    BenefitsFromPersuasion.{w} ahat := by
  have hc0 : ∀ j, 0 ≤ (![γ, 1 - γ] : Fin 2 → ℝ) j := by
    rw [Fin.forall_fin_two]; exact ⟨hγ0, by simpa using sub_nonneg.mpr hγ1⟩
  have hc1 : ∑ j, (![γ, 1 - γ] : Fin 2 → ℝ) j = 1 := by
    rw [Fin.sum_univ_two]; simp
  have hbp' : ∀ ω, ∑ j, (![γ, 1 - γ] : Fin 2 → ℝ) j * ((![μl, μh] : Fin 2 → stdSimplex ℝ Ω) j :
      Ω → ℝ) ω = E.prior ω := by
    intro ω; rw [Fin.sum_univ_two]; simpa using hbp ω
  refine ⟨signalOfFamily _ _ hc0 hc1 hbp', ?_⟩
  unfold gain
  rw [aux_value_signalOfFamily, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

/-- **Proposition 2, second sentence** (catalogue item `KG11-16`): if there is information Sender
would share and Receiver's preference is discrete at the prior, Sender benefits from persuasion.

The printed sentence this renders is transcribed at one host: the entry `KG11-16` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its
`benefitsFromPersuasion_of_existsInformationSenderWouldShare_of_preferenceIsDiscreteAt`
`— (conclusion) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
theorem benefitsFromPersuasion_of_existsInformationSenderWouldShare_of_preferenceIsDiscreteAt
    (ahat : E.EquilibriumActionRule) (hshare : ahat.ExistsInformationSenderWouldShare)
    (hdisc : ahat.PreferenceIsDiscreteAt
      ⟨E.prior, intrinsicInterior_subset E.prior_mem_intrinsicInterior⟩) :
    BenefitsFromPersuasion.{w} ahat := by
  obtain ⟨μh, hμh⟩ := hshare
  obtain ⟨ε, hε, hgap⟩ := hdisc
  set d := ahat.defaultAction with hd
  change ∀ a ≠ d, ∑ ω, E.prior ω * E.u d ω > ∑ ω, E.prior ω * E.u a ω + ε at hgap
  obtain ⟨C, hC⟩ := aux_sum_mul_u_bound (E := E)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC d μh)
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      AffineMap.lineMap E.prior (μh : Ω → ℝ) (-t) ∈ stdSimplex ℝ Ω ∧
        t ∈ Set.Ioo 0 (ε / (2 * C + 1)) :=
    (Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (aux_eventually_lineMap_neg_mem_of_mem_intrinsicInterior E.prior_mem_intrinsicInterior
        μh.2)).and (Ioo_mem_nhdsGT (div_pos hε (by linarith)))
  obtain ⟨t, hmem, ht0, htε⟩ := hev.exists
  have hlin : ∀ ω, AffineMap.lineMap E.prior (μh : Ω → ℝ) (-t) ω =
      (1 + t) * E.prior ω - t * (μh : Ω → ℝ) ω := by
    intro ω
    rw [AffineMap.lineMap_apply_module]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  set μl : stdSimplex ℝ Ω := ⟨_, hmem⟩ with hμl
  have hμlω : ∀ ω, (μl : Ω → ℝ) ω = (1 + t) * E.prior ω - t * (μh : Ω → ℝ) ω := hlin
  have hsum : ∀ f : Ω → ℝ, ∑ ω, (μl : Ω → ℝ) ω * f ω =
      (1 + t) * ∑ ω, E.prior ω * f ω - t * ∑ ω, (μh : Ω → ℝ) ω * f ω := by
    intro f
    simp only [hμlω, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  have hεC : t * (2 * C) < ε := by
    have := (lt_div_iff₀ (by linarith : (0:ℝ) < 2 * C + 1)).mp htε
    nlinarith
  have hact : ahat.toFun (μl : Ω → ℝ) = d := by
    refine aux_toFun_eq_of_forall_sum_lt ahat μl.2 fun a ha => ?_
    change ∑ ω, (μl : Ω → ℝ) ω * E.u a ω < ∑ ω, (μl : Ω → ℝ) ω * E.u d ω
    rw [hsum, hsum]
    have h1 := hgap a ha
    have h2 := hC a μh
    have h3 := hC d μh
    rw [abs_le] at h2 h3
    nlinarith
  have hvl : ahat.senderUtilityAtBelief μl = ∑ ω, (μl : Ω → ℝ) ω * E.v d ω := by
    simp only [senderUtilityAtBelief, hact]
  refine aux_benefitsFromPersuasion_of_two_point ahat μl μh (γ := 1 / (1 + t))
    (by positivity) ((div_le_one (by linarith)).mpr (by linarith)) (fun ω => ?_) ?_
  · rw [hμlω]
    field_simp
    ring
  · rw [hvl, hsum]
    have hγ : 1 - 1 / (1 + t) = t / (1 + t) := by field_simp; ring
    rw [hγ]
    have hpos : 0 < t / (1 + t) := by positivity
    have key : 1 / (1 + t) * ((1 + t) * ∑ ω, E.prior ω * E.v d ω -
        t * ∑ ω, (μh : Ω → ℝ) ω * E.v d ω) + t / (1 + t) * ∑ ω, (μh : Ω → ℝ) ω * E.v d ω =
        ∑ ω, E.prior ω * E.v d ω := by
      field_simp; ring
    nlinarith [mul_lt_mul_of_pos_left hμh hpos]

-- (Internal helper, not a book item.)
theorem aux_hausdorffMeasure_univ_pi_eq_zero (ι : Type*) [Fintype ι] :
    μH[(Fintype.card ι : ℝ) + 1] (Set.univ : Set (ι → ℝ)) = 0 := by
  rw [← Metric.iUnion_closedBall_nat (0 : ι → ℝ)]
  refine measure_iUnion_null fun k => ?_
  rcases Measure.hausdorffMeasure_zero_or_top (lt_add_one (Fintype.card ι : ℝ))
    (Metric.closedBall (0 : ι → ℝ) k) with h | h
  · exact h
  · rw [hausdorffMeasure_pi_real] at h
    exact absurd h measure_closedBall_lt_top.ne

-- (Internal helper, not a book item.)
theorem aux_hausdorffMeasure_sum_eq_one_inter_eq_zero (β : Ω → ℝ) {ω₁ ω₂ : Ω} (hβ : β ω₁ ≠ β ω₂) :
    μH[(Fintype.card Ω : ℝ) - 1] {x : Ω → ℝ | ∑ ω, x ω = 1 ∧ ∑ ω, β ω * x ω = 0} = 0 := by
  classical
  have hne : ω₁ ≠ ω₂ := fun h => hβ (h ▸ rfl)
  set s : Finset Ω := {ω₁, ω₂} with hs
  set d : ℝ := β ω₁ - β ω₂ with hd
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hβ
  have hcard : (Fintype.card Ω : ℝ) - 1 = (Fintype.card {ω // ω ∉ s} : ℝ) + 1 := by
    have h1 : Fintype.card {ω // ω ∉ s} = Fintype.card Ω - 2 := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_pair hne]
    have h2 : 2 ≤ Fintype.card Ω := by
      have := Finset.card_le_univ s
      rwa [Finset.card_pair hne] at this
    rw [h1, Nat.cast_sub h2]
    push_cast
    ring
  let R : ({ω // ω ∉ s} → ℝ) →ₗ[ℝ] ℝ := Fintype.linearCombination ℝ (fun _ => (1 : ℝ))
  let Q : ({ω // ω ∉ s} → ℝ) →ₗ[ℝ] ℝ := Fintype.linearCombination ℝ (fun i => β i.1)
  let P : ({ω // ω ∉ s} → ℝ) →ₗ[ℝ] ℝ := d⁻¹ • (β ω₂ • R - Q)
  let φ : Ω → ({ω // ω ∉ s} → ℝ) →ₗ[ℝ] ℝ := fun ω =>
    if h : ω ∈ s then (if ω = ω₁ then P else -R - P) else LinearMap.proj ⟨ω, h⟩
  let L : ({ω // ω ∉ s} → ℝ) →ₗ[ℝ] (Ω → ℝ) := LinearMap.pi φ
  let c : Ω → ℝ := fun ω => if ω ∈ s then (if ω = ω₁ then -(β ω₂) / d else 1 + β ω₂ / d) else 0
  let g : ({ω // ω ∉ s} → ℝ) → (Ω → ℝ) := fun y => L y + c
  obtain ⟨K, hK⟩ : ∃ K, LipschitzWith K g := by
    refine ⟨‖LinearMap.toContinuousLinearMap L‖₊, LipschitzWith.of_dist_le_mul fun y y' => ?_⟩
    simp only [g, dist_add_right]
    exact (LinearMap.toContinuousLinearMap L).lipschitz.dist_le_mul y y'
  have hsub : {x : Ω → ℝ | ∑ ω, x ω = 1 ∧ ∑ ω, β ω * x ω = 0} ⊆ g '' Set.univ := by
    rintro x ⟨hx1, hx2⟩
    refine ⟨fun i => x i.1, Set.mem_univ _, ?_⟩
    have hsplit : ∀ f : Ω → ℝ, ∑ ω, f ω = f ω₁ + f ω₂ + ∑ i : {ω // ω ∉ s}, f i.1 := by
      intro f
      rw [← Finset.sum_add_sum_compl s f, Finset.sum_pair hne,
        Finset.sum_subtype sᶜ (fun _ => Finset.mem_compl) f]
    have hR : R (fun i => x i.1) = 1 - x ω₁ - x ω₂ := by
      have := hsplit x
      simp only [R, Fintype.linearCombination_apply, smul_eq_mul, mul_one]
      linarith
    have hQ : Q (fun i => x i.1) = -(β ω₁ * x ω₁) - β ω₂ * x ω₂ := by
      have := hsplit (fun ω => β ω * x ω)
      simp only [Q, Fintype.linearCombination_apply, smul_eq_mul]
      have e : ∑ i : {ω // ω ∉ s}, x i.1 * β i.1 = ∑ i : {ω // ω ∉ s}, β i.1 * x i.1 :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [e]
      linarith
    funext ω
    simp only [g, L, c, Pi.add_apply, LinearMap.pi_apply, φ]
    by_cases hω : ω ∈ s
    · rw [dif_pos hω, if_pos hω]
      by_cases h1 : ω = ω₁
      · subst h1
        rw [if_pos rfl, if_pos rfl]
        simp only [P, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, hR, hQ]
        field_simp
        ring
      · have h2 : ω = ω₂ := by
          rcases Finset.mem_insert.mp hω with h | h
          · exact absurd h h1
          · exact Finset.mem_singleton.mp h
        subst h2
        rw [if_neg h1, if_neg h1]
        simp only [P, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
          smul_eq_mul, hR, hQ]
        field_simp
        ring
    · rw [dif_neg hω, if_neg hω]
      simp
  refine measure_mono_null hsub ?_
  rw [hcard]
  refine nonpos_iff_eq_zero.mp ?_
  calc μH[(Fintype.card {ω // ω ∉ s} : ℝ) + 1] (g '' Set.univ)
      ≤ (K : ENNReal) ^ ((Fintype.card {ω // ω ∉ s} : ℝ) + 1) *
          μH[(Fintype.card {ω // ω ∉ s} : ℝ) + 1] Set.univ :=
        hK.hausdorffMeasure_image_le (by positivity) _
    _ = 0 := by rw [aux_hausdorffMeasure_univ_pi_eq_zero, mul_zero]

-- (Internal helper, not a book item.)
theorem aux_hausdorffMeasure_stdSimplex_inter_eq_zero (β : Ω → ℝ) (hβ : β ≠ 0) :
    μH[(Fintype.card Ω : ℝ) - 1] {x : Ω → ℝ | x ∈ stdSimplex ℝ Ω ∧ ∑ ω, β ω * x ω = 0} = 0 := by
  by_cases hconst : ∃ ω₁ ω₂, β ω₁ ≠ β ω₂
  · obtain ⟨ω₁, ω₂, h⟩ := hconst
    refine measure_mono_null ?_ (aux_hausdorffMeasure_sum_eq_one_inter_eq_zero β h)
    intro x hx
    exact ⟨hx.1.2, hx.2⟩
  · push Not at hconst
    obtain ⟨ω₀, hω₀⟩ := Function.ne_iff.mp hβ
    convert measure_empty (μ := μH[(Fintype.card Ω : ℝ) - 1])
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx' => hω₀ ?_
    obtain ⟨hx, hx0⟩ := hx'
    have : ∑ ω, β ω * x ω = β ω₀ * ∑ ω, x ω := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => by rw [hconst ω ω₀]
    rw [this, hx.2, mul_one] at hx0
    exact hx0

-- (Internal helper, not a book item.)
theorem aux_u_ne_of_optimalActions_eq_singleton {a a' : A} (ha : a ≠ a')
    {μ : Ω → ℝ} (hμ : E.optimalActions μ = {a}) : (fun ω => E.u a ω - E.u a' ω) ≠ 0 := by
  intro h
  have heq : ∀ ω, E.u a' ω = E.u a ω := fun ω => (sub_eq_zero.mp (congrFun h ω)).symm
  have hmax : a ∈ E.optimalActions μ := hμ ▸ rfl
  have hmax' : a' ∈ E.optimalActions μ := by
    refine isMaxOn_univ_iff.mpr fun b => ?_
    have := isMaxOn_univ_iff.mp hmax b
    simpa only [heq] using this
  rw [hμ] at hmax'
  exact ha (Set.mem_singleton_iff.mp hmax').symm

-- (Internal helper, not a book item.)
theorem aux_image_not_preferenceIsDiscreteAt_subset [Finite A] (ahat : E.EquilibriumActionRule) :
    Subtype.val '' {μ : stdSimplex ℝ Ω | ¬ ahat.PreferenceIsDiscreteAt μ} ⊆
      ⋃ p : {p : A × A // p.1 ≠ p.2},
        {x : Ω → ℝ | x ∈ stdSimplex ℝ Ω ∧ ∑ ω, (E.u p.1.1 ω - E.u p.1.2 ω) * x ω = 0} := by
  rintro _ ⟨μ, hμ, rfl⟩
  obtain ⟨a, ha, hsum⟩ := exists_ne_sum_eq_of_not_preferenceIsDiscreteAt ahat μ hμ
  refine Set.mem_iUnion.mpr ⟨⟨(ahat.toFun μ, a), ha.symm⟩, μ.2, ?_⟩
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  exact hsum

/-- **Proposition 2, third sentence, with every action Receiver's unique optimal action at some
belief** (catalogue item `KG11-16`): when `A` is finite, the set of beliefs at which Receiver's
preference is not discrete has `μH[Fintype.card Ω - 1]`-measure zero.

The printed sentence this renders is transcribed at one host: the entry `KG11-16` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its
`hausdorffMeasure_not_preferenceIsDiscreteAt_eq_zero` `— (conclusion) —` row (CLAUDE.md §2.10,
the durable-prose contract, rule 1). The printed proof step `hsingle` renders is transcribed at
the `hsingle` row of the entry `KG11-16`.

* ‡₁, at the `— (conclusion) —` row of the entry `KG11-16` for this theorem — *generically* is
  rendered at measure zero, for the Hausdorff measure of dimension `Fintype.card Ω - 1` on
  `Ω → ℝ`, of the set of beliefs of `Δ(Ω)` at which Receiver's preference is not discrete; not
  taken: measure zero for the Lebesgue measure `volume` on `Ω → ℝ`, and all but finitely many
  beliefs of `Δ(Ω)`. -/
theorem hausdorffMeasure_not_preferenceIsDiscreteAt_eq_zero [Finite A]
    (ahat : E.EquilibriumActionRule)
    (hsingle : ∀ a : A, ∃ μ ∈ stdSimplex ℝ Ω, E.optimalActions μ = {a}) :
    μH[(Fintype.card Ω : ℝ) - 1]
      (Subtype.val '' {μ : stdSimplex ℝ Ω | ¬ ahat.PreferenceIsDiscreteAt μ}) = 0 := by
  refine measure_mono_null (aux_image_not_preferenceIsDiscreteAt_subset ahat)
    (measure_iUnion_null fun p => ?_)
  obtain ⟨μ, -, hμ⟩ := hsingle p.1.1
  exact aux_hausdorffMeasure_stdSimplex_inter_eq_zero _
    (aux_u_ne_of_optimalActions_eq_singleton p.2 hμ)

end Environment.EquilibriumActionRule

end Papers.KamenicaGentzkow2011
