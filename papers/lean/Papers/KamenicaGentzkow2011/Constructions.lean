/-
Kamenica & Gentzkow (2011), "Bayesian Persuasion" — full reference in `papers/README.md`.
Internal helpers of the proof of Proposition 1 (catalogue item `KG11-09`, the theorem
`Environment.EquilibriumActionRule.tfae_exists_signal_value` in `Value.lean`).
-/

import Papers.KamenicaGentzkow2011.Posteriors

universe w

namespace Papers.KamenicaGentzkow2011

variable {A Ω : Type*} [TopologicalSpace A] [CompactSpace A] [Fintype Ω]

-- (Internal helper, not a book item.)
open Filter Topology in
theorem aux_exists_finset_sum_smul_eq_of_hasSum {N ι : Type*} [NormedAddCommGroup N]
    [NormedSpace ℝ N] [FiniteDimensional ℝ N] {wt : ι → ℝ} {y : ι → N} {q : N}
    (hwt : ∀ i, 0 < wt i) (hq : HasSum (fun i => wt i • y i) q) :
    ∃ (G : Finset ι) (c : ι → ℝ), (∀ i ∈ G, 0 < c i) ∧ ∑ i ∈ G, c i • y i = q := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ y
  haveI : Finite κ := hli.finite
  haveI : Fintype κ := Fintype.ofFinite κ
  let Φ := Fintype.linearCombination ℝ (y ∘ a)
  have hΦ : ∀ g, Φ g = ∑ k, g k • y (a k) := fun g => Fintype.linearCombination_apply ℝ _ g
  have hΦinj : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro g hg
    rw [hΦ] at hg
    funext k
    exact Fintype.linearIndependent_iff.mp hli g hg k
  obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_leftInverse_of_injective Φ hΦinj
  have hΦΨ : ∀ x ∈ Submodule.span ℝ (Set.range y), Φ (Ψ x) = x := by
    intro x hx
    rw [← hspan, ← Fintype.range_linearCombination] at hx
    obtain ⟨g, rfl⟩ := hx
    have h := LinearMap.congr_fun hΨ g
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
    rw [h]
  have hsum_mem : ∀ G : Finset ι, ∑ i ∈ G, wt i • y i ∈ Submodule.span ℝ (Set.range y) :=
    fun G => Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hqS : q ∈ Submodule.span ℝ (Set.range y) :=
    (Submodule.closed_of_finiteDimensional _).mem_of_tendsto hq (Eventually.of_forall hsum_mem)
  let r : Finset ι → κ → ℝ := fun G => Ψ (q - ∑ i ∈ G, wt i • y i)
  have hr : Tendsto r atTop (𝓝 0) := by
    have h1 : Tendsto (fun G : Finset ι => q - ∑ i ∈ G, wt i • y i) atTop (𝓝 (q - q)) :=
      tendsto_const_nhds.sub hq
    rw [sub_self] at h1
    have h2 := ((LinearMap.continuous_of_finiteDimensional Ψ).tendsto 0).comp h1
    rwa [map_zero] at h2
  have hev : ∀ᶠ G in atTop, Finset.univ.image a ⊆ G ∧ ∀ k, -wt (a k) < r G k := by
    refine (eventually_ge_atTop _).and ?_
    rw [eventually_all]
    intro k
    exact (((continuous_apply k).tendsto 0).comp hr).eventually_const_lt
      (neg_neg_of_pos (hwt (a k)))
  obtain ⟨G, hGa, hGr⟩ := hev.exists
  refine ⟨G, fun i => wt i + ∑ k, if a k = i then r G k else 0, fun i _ => ?_, ?_⟩
  · dsimp only
    by_cases hi : ∃ k, a k = i
    · obtain ⟨k, rfl⟩ := hi
      rw [Finset.sum_eq_single k (fun k' _ hk' => if_neg (ha.ne hk'))
        (fun h => absurd (Finset.mem_univ k) h), if_pos rfl]
      linarith [hGr k]
    · push Not at hi
      simp only [hi, if_false, Finset.sum_const_zero, add_zero]
      exact hwt i
  · have hcomb : ∑ i ∈ G, (∑ k, if a k = i then r G k else 0) • y i = Φ (r G) := by
      rw [hΦ]
      simp only [Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_ite_eq, if_pos (hGa (Finset.mem_image_of_mem a (Finset.mem_univ k)))]
    simp only [add_smul, Finset.sum_add_distrib]
    rw [hcomb, hΦΨ _ (Submodule.sub_mem _ hqS (hsum_mem G))]
    abel

-- (Internal helper, not a book item.)
theorem aux_exists_fin_sum_smul_eq_of_hasSum {N ι : Type*} [NormedAddCommGroup N]
    [NormedSpace ℝ N] [FiniteDimensional ℝ N] {wt : ι → ℝ} {y : ι → N} {q : N}
    (hwt : ∀ i, 0 < wt i) (hq : HasSum (fun i => wt i • y i) q) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (x : Fin n → ι), (∀ j, 0 < c j) ∧ ∑ j, c j • y (x j) = q := by
  obtain ⟨G, c, hc, hsum⟩ := aux_exists_finset_sum_smul_eq_of_hasSum hwt hq
  refine ⟨G.card, fun j => c (G.equivFin.symm j), fun j => G.equivFin.symm j,
    fun j => hc _ (G.equivFin.symm j).2, ?_⟩
  rw [← hsum, ← Finset.sum_coe_sort G]
  exact Equiv.sum_comp G.equivFin.symm (fun x => c x • y x)

-- (Internal helper, not a book item.)
noncomputable def pmfOfFamily {α : Type*} [Fintype α] (P : α → ℝ) (h0 : ∀ a, 0 ≤ P a)
    (h1 : ∑ a, P a = 1) (g : α → stdSimplex ℝ Ω) : DistributionOfPosteriors Ω :=
  ⟨fun μ => ∑ a, if g a = μ then ENNReal.ofReal (P a) else 0, by
    have h := hasSum_sum (s := Finset.univ) fun a _ =>
      hasSum_ite_eq' (g a) (ENNReal.ofReal (P a))
    rwa [← ENNReal.ofReal_sum_of_nonneg fun a _ => h0 a, h1, ENNReal.ofReal_one] at h⟩

-- (Internal helper, not a book item.)
theorem aux_tsum_pmfOfFamily {α : Type*} [Fintype α] (P : α → ℝ) (h0 : ∀ a, 0 ≤ P a)
    (h1 : ∑ a, P a = 1) (g : α → stdSimplex ℝ Ω) {M : Type*} [AddCommGroup M] [Module ℝ M]
    [TopologicalSpace M] [ContinuousAdd M] [T2Space M] (F : stdSimplex ℝ Ω → M) :
    ∑' μ : (pmfOfFamily P h0 h1 g).support, ((pmfOfFamily P h0 h1 g) μ).toReal • F μ =
      ∑ a, P a • F (g a) := by
  have hτ : ∀ μ, ((pmfOfFamily P h0 h1 g) μ).toReal = ∑ a, if g a = μ then P a else 0 := by
    intro μ
    change (∑ a, if g a = μ then ENNReal.ofReal (P a) else 0).toReal = _
    rw [ENNReal.toReal_sum fun a _ => by split_ifs <;> simp]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · exact ENNReal.toReal_ofReal (h0 a)
    · rfl
  have hfun : (fun μ => ((pmfOfFamily P h0 h1 g) μ).toReal • F μ) =
      fun μ => ∑ a, if g a = μ then P a • F (g a) else 0 := by
    funext μ
    rw [hτ, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h
    · rw [h]
    · rw [zero_smul]
  have hs : HasSum (fun μ => ((pmfOfFamily P h0 h1 g) μ).toReal • F μ) (∑ a, P a • F (g a)) := by
    rw [hfun]
    exact hasSum_sum fun a _ => hasSum_ite_eq' (g a) (P a • F (g a))
  have hsupp : Function.support (fun μ => ((pmfOfFamily P h0 h1 g) μ).toReal • F μ) ⊆
      (pmfOfFamily P h0 h1 g).support := by
    intro μ hμ
    rw [PMF.mem_support_iff]
    intro hz
    apply hμ
    simp only [hz, ENNReal.toReal_zero, zero_smul]
  exact ((hasSum_subtype_iff_of_support_subset hsupp).mpr hs).tsum_eq

open Classical in
-- (Internal helper, not a book item.)
noncomputable def mergedSignal (π : Signal.{_, w} Ω) {s₁ s₂ : π.S} (h : s₁ ≠ s₂) :
    Signal.{_, w} Ω where
  S := {s : π.S // s ≠ s₂}
  prob ω t := π.prob ω t + if (t : π.S) = s₁ then π.prob ω s₂ else 0
  prob_mem_stdSimplex ω := by
    refine ⟨fun t => add_nonneg ((π.prob_mem_stdSimplex ω).1 t) ?_, ?_⟩
    · split_ifs
      · exact (π.prob_mem_stdSimplex ω).1 s₂
      · exact le_rfl
    · rw [Finset.sum_add_distrib, Fintype.sum_eq_single (⟨s₁, h⟩ : {s : π.S // s ≠ s₂})
        (fun t ht => if_neg fun h' => ht (Subtype.ext h')), if_pos rfl]
      have e := (π.prob_mem_stdSimplex ω).2
      rw [Fintype.sum_eq_add_sum_subtype_ne _ s₂] at e
      linarith

open Classical in
omit [Fintype Ω] in
-- (Internal helper, not a book item.)
theorem aux_mergedSignal_prob (π : Signal.{_, w} Ω) {s₁ s₂ : π.S} (h : s₁ ≠ s₂) (ω : Ω)
    (t : {s : π.S // s ≠ s₂}) :
    (mergedSignal π h).prob ω t = π.prob ω t + if (t : π.S) = s₁ then π.prob ω s₂ else 0 :=
  rfl

omit [Fintype Ω] in
-- (Internal helper, not a book item.)
theorem aux_card_mergedSignal (π : Signal.{_, w} Ω) {s₁ s₂ : π.S} (h : s₁ ≠ s₂) :
    Fintype.card (mergedSignal π h).S < Fintype.card π.S := by
  classical
  exact Fintype.card_subtype_lt (p := fun s => s ≠ s₂) (x := s₂) (fun h' => h' rfl)

namespace Environment.EquilibriumActionRule

variable {E : Environment A Ω}

-- (Internal helper, not a book item.)
theorem aux_prior_mem_stdSimplex : E.prior ∈ stdSimplex ℝ Ω :=
  intrinsicInterior_subset E.prior_mem_intrinsicInterior

-- (Internal helper, not a book item.)
theorem aux_prior_nonneg (ω : Ω) : 0 ≤ E.prior ω :=
  aux_prior_mem_stdSimplex.1 ω

-- (Internal helper, not a book item.)
theorem aux_marginal_nonneg (π : Signal Ω) (s : π.S) : 0 ≤ ∑ ω, π.prob ω s * E.prior ω :=
  Finset.sum_nonneg fun ω _ => mul_nonneg ((π.prob_mem_stdSimplex ω).1 s) (aux_prior_nonneg ω)

-- (Internal helper, not a book item.)
theorem aux_sum_marginal (π : Signal Ω) : ∑ s, ∑ ω, π.prob ω s * E.prior ω = 1 := by
  rw [Finset.sum_comm]
  have h : ∀ ω, ∑ s, π.prob ω s * E.prior ω = E.prior ω := fun ω => by
    rw [← Finset.sum_mul, (π.prob_mem_stdSimplex ω).2, one_mul]
  rw [Finset.sum_congr rfl fun ω _ => h ω]
  exact aux_prior_mem_stdSimplex.2

-- (Internal helper, not a book item.)
theorem aux_prob_mul_prior (π : Signal Ω) (s : π.S) (ω : Ω) :
    π.prob ω s * E.prior ω = (∑ ω', π.prob ω' s * E.prior ω') * π.posterior E.prior s ω := by
  rcases (aux_marginal_nonneg (E := E) π s).eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun ω _ =>
      mul_nonneg ((π.prob_mem_stdSimplex ω).1 s) (aux_prior_nonneg (E := E) ω)).mp h.symm ω
      (Finset.mem_univ ω)
  · simp only [Signal.posterior]
    rw [mul_div_cancel₀ _ h.ne']

-- (Internal helper, not a book item.)
theorem aux_posterior_mem_stdSimplex (π : Signal Ω) {s : π.S}
    (h : 0 < ∑ ω, π.prob ω s * E.prior ω) : π.posterior E.prior s ∈ stdSimplex ℝ Ω := by
  refine ⟨fun ω => div_nonneg (mul_nonneg ((π.prob_mem_stdSimplex ω).1 s)
    (aux_prior_nonneg ω)) h.le, ?_⟩
  simp only [Signal.posterior, div_eq_mul_inv]
  rw [← Finset.sum_mul, mul_inv_cancel₀ h.ne']

-- (Internal helper, not a book item.)
theorem aux_sum_v_eq_of_mem_equilibriumActions {μ : Ω → ℝ} {a b : A}
    (ha : a ∈ E.equilibriumActions μ) (hb : b ∈ E.equilibriumActions μ) :
    ∑ ω, μ ω * E.v a ω = ∑ ω, μ ω * E.v b ω :=
  le_antisymm (isMaxOn_iff.mp hb.2 a ha.1) (isMaxOn_iff.mp ha.2 b hb.1)

-- (Internal helper, not a book item.)
theorem aux_mem_equilibriumActions_of_mix {μ₁ μ₂ ν : Ω → ℝ} {c t₁ t₂ : ℝ} (hc : 0 < c)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hν : ∀ ω, c * ν ω = t₁ * μ₁ ω + t₂ * μ₂ ω) {b : A}
    (hb₁ : b ∈ E.equilibriumActions μ₁) (hb₂ : b ∈ E.equilibriumActions μ₂) :
    b ∈ E.equilibriumActions ν := by
  have lin : ∀ (g : A → Ω → ℝ) (a : A), c * ∑ ω, ν ω * g a ω =
      t₁ * ∑ ω, μ₁ ω * g a ω + t₂ * ∑ ω, μ₂ ω * g a ω := by
    intro g a
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← mul_assoc, hν ω]
    ring
  have hu₁ : ∀ x, ∑ ω, μ₁ ω * E.u x ω ≤ ∑ ω, μ₁ ω * E.u b ω := isMaxOn_univ_iff.mp hb₁.1
  have hu₂ : ∀ x, ∑ ω, μ₂ ω * E.u x ω ≤ ∑ ω, μ₂ ω * E.u b ω := isMaxOn_univ_iff.mp hb₂.1
  have hbopt : b ∈ E.optimalActions ν := by
    refine isMaxOn_univ_iff.mpr fun x => le_of_mul_le_mul_left ?_ hc
    rw [lin E.u x, lin E.u b]
    nlinarith [hu₁ x, hu₂ x]
  refine ⟨hbopt, isMaxOn_iff.mpr fun x hx => le_of_mul_le_mul_left ?_ hc⟩
  have hxν : c * ∑ ω, ν ω * E.u b ω ≤ c * ∑ ω, ν ω * E.u x ω :=
    mul_le_mul_of_nonneg_left (isMaxOn_univ_iff.mp hx b) hc.le
  rw [lin E.u b, lin E.u x] at hxν
  have e₁ : ∑ ω, μ₁ ω * E.u x ω = ∑ ω, μ₁ ω * E.u b ω := by
    refine le_antisymm (hu₁ x) (le_of_not_gt fun hlt => ?_)
    nlinarith [mul_pos ht₁ (sub_pos.mpr hlt), mul_nonneg ht₂.le (sub_nonneg.mpr (hu₂ x))]
  have e₂ : ∑ ω, μ₂ ω * E.u x ω = ∑ ω, μ₂ ω * E.u b ω := by
    refine le_antisymm (hu₂ x) (le_of_not_gt fun hlt => ?_)
    nlinarith [mul_pos ht₂ (sub_pos.mpr hlt), mul_nonneg ht₁.le (sub_nonneg.mpr (hu₁ x))]
  have hx₁ : x ∈ E.optimalActions μ₁ := isMaxOn_univ_iff.mpr fun d => e₁ ▸ hu₁ d
  have hx₂ : x ∈ E.optimalActions μ₂ := isMaxOn_univ_iff.mpr fun d => e₂ ▸ hu₂ d
  rw [lin E.v x, lin E.v b]
  nlinarith [isMaxOn_iff.mp hb₁.2 x hx₁, isMaxOn_iff.mp hb₂.2 x hx₂]

-- (Internal helper, not a book item.)
noncomputable def signalOfFamily {n : ℕ} (c : Fin n → ℝ) (μ : Fin n → stdSimplex ℝ Ω)
    (hc0 : ∀ j, 0 ≤ c j) (hc1 : ∑ j, c j = 1)
    (hbp : ∀ ω, ∑ j, c j * (μ j : Ω → ℝ) ω = E.prior ω) : Signal.{_, w} Ω where
  S := ULift.{w} (Fin n)
  prob ω j := if E.prior ω = 0 then c j.down else c j.down * (μ j.down : Ω → ℝ) ω / E.prior ω
  prob_mem_stdSimplex ω := by
    refine ⟨fun j => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact hc0 _
      · exact div_nonneg (mul_nonneg (hc0 _) (stdSimplex.zero_le _ ω)) (aux_prior_nonneg ω)
    · refine (Fintype.sum_equiv Equiv.ulift _ (fun j : Fin n => if E.prior ω = 0 then c j
        else c j * (μ j : Ω → ℝ) ω / E.prior ω) fun _ => rfl).trans ?_
      split_ifs with h
      · exact hc1
      · simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul, hbp ω, mul_inv_cancel₀ h]

end Environment.EquilibriumActionRule

end Papers.KamenicaGentzkow2011
