/-
Holmström (1979), "Moral Hazard and Observability": *Proposition 1.*, printed p. 78; *Proof of
proposition 1*, Appendix, printed p. 90. Full reference: `papers/README.md`.
-/
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter

namespace Papers.Holmstrom1979

-- (Internal helper, not a book item.)
lemma aux_ae_restrict_of_forall_mem {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {X : Set α} {P q : α → Prop} (hq : NullMeasurableSet {x | q x} (μ.restrict X))
    (hP : ∀ᵐ x ∂(μ.restrict X), P x) (h : ∀ x ∈ X, P x → q x) :
    ∀ᵐ x ∂(μ.restrict X), q x :=
  (ae_restrict_iff₀ hq).2 ((ae_imp_of_ae_restrict hP).mono fun x hx hxX => h x hxX (hx hxX))

-- (Internal helper, not a book item.)
lemma aux_layer_integral (u v : ℝ) :
    Integrable (fun t : ℝ => (if t ≤ u then v else 0) - (if t ≤ 0 then v else 0)) ∧
    ∫ t, ((if t ≤ u then v else 0) - (if t ≤ 0 then v else 0)) = u * v ∧
    ∫ t, ‖(if t ≤ u then v else 0) - (if t ≤ 0 then v else 0)‖ = |u| * |v| := by
  rcases le_or_gt 0 u with hu | hu
  · have key : (fun t : ℝ => (if t ≤ u then v else 0) - (if t ≤ 0 then v else 0)) =
        (Ioc 0 u).indicator (fun _ => v) := by
      funext t
      by_cases h1 : t ≤ 0
      · have h2 : t ≤ u := h1.trans hu
        simp [h1, h2, Set.indicator, Set.mem_Ioc, not_lt.mpr h1]
      · by_cases h2 : t ≤ u
        · simp [h1, h2, Set.indicator, Set.mem_Ioc, lt_of_not_ge h1]
        · simp [h1, h2, Set.indicator, Set.mem_Ioc]
    have keyn : (fun t : ℝ => ‖(if t ≤ u then v else 0) - (if t ≤ 0 then v else 0)‖) =
        (Ioc 0 u).indicator (fun _ => |v|) := by
      funext t
      rw [show (if t ≤ u then v else 0) - (if t ≤ 0 then v else 0)
          = (Ioc 0 u).indicator (fun _ => v) t from congrFun key t,
        norm_indicator_eq_indicator_norm]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [key]
      exact (integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    · rw [key, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le hu]
      simp
    · rw [keyn, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le hu,
        abs_of_nonneg hu]
      simp
  · have key : (fun t : ℝ => (if t ≤ u then v else 0) - (if t ≤ 0 then v else 0)) =
        (Ioc u 0).indicator (fun _ => -v) := by
      funext t
      by_cases h1 : t ≤ u
      · have h2 : t ≤ 0 := h1.trans hu.le
        simp [h1, h2, Set.indicator, Set.mem_Ioc, not_lt.mpr h1]
      · by_cases h2 : t ≤ 0
        · simp [h1, h2, Set.indicator, Set.mem_Ioc, lt_of_not_ge h1]
        · simp [h1, h2, Set.indicator, Set.mem_Ioc]
    have keyn : (fun t : ℝ => ‖(if t ≤ u then v else 0) - (if t ≤ 0 then v else 0)‖) =
        (Ioc u 0).indicator (fun _ => |v|) := by
      funext t
      rw [show (if t ≤ u then v else 0) - (if t ≤ 0 then v else 0)
          = (Ioc u 0).indicator (fun _ => -v) t from congrFun key t,
        norm_indicator_eq_indicator_norm]
      simp [Set.indicator]
    refine ⟨?_, ?_, ?_⟩
    · rw [key]
      exact (integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    · rw [key, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le hu.le]
      simp
    · rw [keyn, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le hu.le,
        abs_of_neg hu]
      simp

-- (Internal helper, not a book item.)
lemma aux_cut {X : Set ℝ} {φ : ℝ → ℝ} (hφ : MonotoneOn φ X) (t : ℝ) :
    ∃ S : Set ℝ, ∃ z : ℝ, (S = ∅ ∨ S = univ ∨ S = Ioi z) ∧
      (∀ x ∈ X, x ≠ z → (x ∈ S ↔ t ≤ φ x)) ∧
      ∀ x₁ ∈ X, ∀ x₂ ∈ X, φ x₁ < t → t ≤ φ x₂ → S = Ioi z ∧ z ∈ Icc x₁ x₂ := by
  by_cases hne : {x ∈ X | t ≤ φ x}.Nonempty
  · by_cases hbdd : BddBelow {x ∈ X | t ≤ φ x}
    · refine ⟨Ioi (sInf {x ∈ X | t ≤ φ x}), sInf {x ∈ X | t ≤ φ x},
        Or.inr (Or.inr rfl), ?_, ?_⟩
      · intro x hx hxz
        constructor
        · intro hlt
          obtain ⟨y, ⟨hyX, hyt⟩, hyx⟩ := exists_lt_of_csInf_lt hne hlt
          exact hyt.trans (hφ hyX hx hyx.le)
        · intro htx
          exact lt_of_le_of_ne (csInf_le hbdd ⟨hx, htx⟩) (Ne.symm hxz)
      · intro x₁ hx₁ x₂ hx₂ h1 h2
        refine ⟨rfl, ?_, csInf_le hbdd ⟨hx₂, h2⟩⟩
        refine le_csInf hne ?_
        rintro y ⟨hyX, hyt⟩
        by_contra hyx
        push Not at hyx
        exact absurd (hyt.trans (hφ hyX hx₁ hyx.le)) (not_le.mpr h1)
    · refine ⟨univ, 0, Or.inr (Or.inl rfl), ?_, ?_⟩
      · intro x hx _
        simp only [mem_univ, true_iff]
        rw [not_bddBelow_iff] at hbdd
        obtain ⟨y, ⟨hyX, hyt⟩, hyx⟩ := hbdd x
        exact hyt.trans (hφ hyX hx hyx.le)
      · intro x₁ hx₁ x₂ hx₂ h1 h2
        exfalso
        rw [not_bddBelow_iff] at hbdd
        obtain ⟨y, ⟨hyX, hyt⟩, hyx⟩ := hbdd x₁
        exact absurd (hyt.trans (hφ hyX hx₁ hyx.le)) (not_le.mpr h1)
  · refine ⟨∅, 0, Or.inl rfl, ?_, ?_⟩
    · intro x hx _
      simp only [mem_empty_iff_false, false_iff]
      intro htx
      exact hne ⟨x, hx, htx⟩
    · intro x₁ hx₁ x₂ hx₂ h1 h2
      exact absurd ⟨x₂, hx₂, h2⟩ hne

-- (Internal helper, not a book item.)
lemma aux_setIntegral_inter_Iic (X : Set ℝ) (g : ℝ → ℝ) (y : ℝ) :
    ∫ x in X ∩ Iic y, g x = ∫ x in Iic y, g x ∂(volume.restrict X) := by
  rw [Measure.restrict_restrict measurableSet_Iic, inter_comm]

-- (Internal helper, not a book item.)
lemma aux_continuous_cumul {X : Set ℝ} {g : ℝ → ℝ} (hg : IntegrableOn g X) :
    Continuous (fun y => ∫ x in X ∩ Iic y, g x) := by
  simp only [aux_setIntegral_inter_Iic]
  rw [continuous_iff_continuousAt]
  intro y
  have hI : IntegrableOn g (Iic (y + 1)) (volume.restrict X) := Integrable.integrableOn hg
  exact (hI.continuousOn_Iic_primitive_Iic).continuousAt (Iic_mem_nhds (by linarith))

-- (Internal helper, not a book item.)
lemma aux_neg_interval {X : Set ℝ} {g : ℝ → ℝ} (hg : IntegrableOn g X)
    (hg0 : ∫ x in X, g x = 0) {y₀ : ℝ} (hy₀ : ∫ x in X ∩ Iic y₀, g x < 0) :
    ∃ x₁ ∈ X, ∃ x₂ ∈ X, x₁ < x₂ ∧ ∀ y ∈ Icc x₁ x₂, ∫ x in X ∩ Iic y, g x < 0 := by
  have hcont := aux_continuous_cumul hg
  have hLne : (X ∩ Iic y₀).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h] at hy₀
    simp at hy₀
  have hRne : (X ∩ Ioi y₀).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have hXe : X ∩ Iic y₀ = X := by
      refine inter_eq_left.mpr fun x hx => ?_
      by_contra hlt
      have hmem : x ∈ X ∩ Ioi y₀ := ⟨hx, mem_Ioi.mpr (lt_of_not_ge (show ¬ x ≤ y₀ from hlt))⟩
      rw [h] at hmem
      exact hmem
    rw [hXe, hg0] at hy₀
    exact lt_irrefl _ hy₀
  have hLbdd : BddAbove (X ∩ Iic y₀) := ⟨y₀, fun x hx => hx.2⟩
  have hRbdd : BddBelow (X ∩ Ioi y₀) := ⟨y₀, fun x hx => le_of_lt hx.2⟩
  have hℓ : sSup (X ∩ Iic y₀) ≤ y₀ := csSup_le hLne fun x hx => hx.2
  have hρ : y₀ ≤ sInf (X ∩ Ioi y₀) := le_csInf hRne fun x hx => le_of_lt hx.2
  have hconst : ∀ y ∈ Icc (sSup (X ∩ Iic y₀)) (sInf (X ∩ Ioi y₀)),
      ∫ x in X ∩ Iic y, g x = ∫ x in X ∩ Iic y₀, g x := by
    intro y hy
    apply setIntegral_congr_set
    rw [ae_eq_set]
    constructor
    · apply measure_mono_null _ (measure_singleton (sInf (X ∩ Ioi y₀)))
      rintro x ⟨⟨hxX, hxy⟩, hxn⟩
      have hxy₀ : y₀ < x := by
        by_contra h
        exact hxn ⟨hxX, le_of_not_gt h⟩
      have hρx : sInf (X ∩ Ioi y₀) ≤ x := csInf_le hRbdd ⟨hxX, hxy₀⟩
      exact mem_singleton_iff.mpr (le_antisymm ((show x ≤ y from hxy).trans hy.2) hρx)
    · apply measure_mono_null _ measure_empty
      rintro x ⟨⟨hxX, hxy₀⟩, hxn⟩
      exact hxn ⟨hxX, (le_csSup hLbdd ⟨hxX, hxy₀⟩).trans hy.1⟩
  have hΦℓ : ∫ x in X ∩ Iic (sSup (X ∩ Iic y₀)), g x < 0 := by
    rw [hconst _ ⟨le_rfl, hℓ.trans hρ⟩]; exact hy₀
  have hΦρ : ∫ x in X ∩ Iic (sInf (X ∩ Ioi y₀)), g x < 0 := by
    rw [hconst _ ⟨hℓ.trans hρ, le_rfl⟩]; exact hy₀
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.eventually_nhds_iff.mp
    ((hcont.tendsto (sSup (X ∩ Iic y₀))).eventually (gt_mem_nhds hΦℓ))
  obtain ⟨ε₂, hε₂, h2⟩ := Metric.eventually_nhds_iff.mp
    ((hcont.tendsto (sInf (X ∩ Ioi y₀))).eventually (gt_mem_nhds hΦρ))
  obtain ⟨x₁, hx₁, hx₁l⟩ := exists_lt_of_lt_csSup hLne
    (show sSup (X ∩ Iic y₀) - ε₁ < sSup (X ∩ Iic y₀) by linarith)
  obtain ⟨x₂, hx₂, hx₂r⟩ := exists_lt_of_csInf_lt hRne
    (show sInf (X ∩ Ioi y₀) < sInf (X ∩ Ioi y₀) + ε₂ by linarith)
  have hx₁ℓ : x₁ ≤ sSup (X ∩ Iic y₀) := le_csSup hLbdd hx₁
  have hx₂ρ : sInf (X ∩ Ioi y₀) ≤ x₂ := csInf_le hRbdd hx₂
  refine ⟨x₁, hx₁.1, x₂, hx₂.1, lt_of_le_of_lt hx₁.2 hx₂.2, ?_⟩
  intro y hy
  by_cases hyl : y < sSup (X ∩ Iic y₀)
  · apply h1
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1]
  · by_cases hyr : sInf (X ∩ Ioi y₀) < y
    · apply h2
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.2]
    · rw [hconst y ⟨le_of_not_gt hyl, le_of_not_gt hyr⟩]
      exact hy₀

-- (Internal helper, not a book item.)
lemma aux_integral_Ioi {X : Set ℝ} {g : ℝ → ℝ} (hg : IntegrableOn g X)
    (hg0 : ∫ x in X, g x = 0) (z : ℝ) :
    ∫ x in Ioi z, g x ∂(volume.restrict X) = -∫ x in X ∩ Iic z, g x := by
  rw [aux_setIntegral_inter_Iic, ← compl_Iic, setIntegral_compl measurableSet_Iic hg, hg0]
  ring

-- (Internal helper, not a book item.)
lemma aux_fosd_pos {X : Set ℝ} {g ψ φ : ℝ → ℝ} {P : ℝ → Prop}
    (hg : IntegrableOn g X) (hg0 : ∫ x in X, g x = 0)
    (hΦ : ∀ y, ∫ x in X ∩ Iic y, g x ≤ 0) (hΦ0 : ∃ y, ∫ x in X ∩ Iic y, g x < 0)
    (hψg : IntegrableOn (fun x => ψ x * g x) X)
    (hψ : AEStronglyMeasurable ψ (volume.restrict X))
    (hφ : StrictMonoOn φ X) (hP : ∀ᵐ x ∂(volume.restrict X), P x)
    (hsand : ∀ x ∈ X, P x → (0 < g x → φ x ≤ ψ x) ∧ (g x < 0 → ψ x ≤ φ x)) :
    0 < ∫ x in X, ψ x * g x := by
  obtain ⟨ψ', hψ'm, hψae⟩ : ∃ ψ' : ℝ → ℝ, Measurable ψ' ∧ ψ =ᵐ[volume.restrict X] ψ' :=
    ⟨hψ.mk ψ, hψ.stronglyMeasurable_mk.measurable, hψ.ae_eq_mk⟩
  have hgm : AEStronglyMeasurable g (volume.restrict X) := Integrable.aestronglyMeasurable hg
  obtain ⟨g', hg'm, hgae⟩ : ∃ g' : ℝ → ℝ, Measurable g' ∧ g =ᵐ[volume.restrict X] g' :=
    ⟨hgm.mk g, hgm.stronglyMeasurable_mk.measurable, hgm.ae_eq_mk⟩
  have hg'I : Integrable g' (volume.restrict X) := Integrable.congr hg hgae
  have hg'0 : ∫ x, g' x ∂(volume.restrict X) = 0 := by
    rw [← integral_congr_ae hgae]; exact hg0
  have hψgae : (fun x => ψ x * g x) =ᵐ[volume.restrict X] fun x => ψ' x * g' x := by
    filter_upwards [hψae, hgae] with x h1 h2
    rw [h1, h2]
  have hψg' : Integrable (fun x => ψ' x * g' x) (volume.restrict X) :=
    Integrable.congr hψg hψgae
  let K : ℝ → ℝ → ℝ := fun t x => (if t ≤ ψ' x then g' x else 0) - (if t ≤ 0 then g' x else 0)
  have hKm : Measurable (Function.uncurry K) := by
    refine Measurable.sub ?_ ?_
    · exact Measurable.ite (measurableSet_le measurable_fst (hψ'm.comp measurable_snd))
        (hg'm.comp measurable_snd) measurable_const
    · exact Measurable.ite (measurableSet_le measurable_fst measurable_const)
        (hg'm.comp measurable_snd) measurable_const
  have hKI : Integrable (Function.uncurry K) (volume.prod (volume.restrict X)) := by
    rw [integrable_prod_iff' hKm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x => (aux_layer_integral (ψ' x) (g' x)).1, ?_⟩
    have hfun : (fun x => ∫ t, ‖Function.uncurry K (t, x)‖) = fun x => ‖ψ' x * g' x‖ := by
      funext x
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (aux_layer_integral (ψ' x) (g' x)).2.2
    rw [hfun]
    exact hψg'.norm
  have hlhs : ∫ x in X, ψ x * g x = ∫ t, ∫ x, K t x ∂(volume.restrict X) := by
    rw [integral_integral_swap hKI, integral_congr_ae hψgae]
    congr 1
    funext x
    exact ((aux_layer_integral (ψ' x) (g' x)).2.1).symm
  rw [hlhs]
  have hJI : Integrable (fun t => ∫ x, K t x ∂(volume.restrict X)) :=
    hKI.integral_prod_left
  have hi1 : ∀ t, Integrable (fun x => if t ≤ ψ' x then g' x else 0) (volume.restrict X) := by
    intro t
    refine (hg'I.indicator (measurableSet_le measurable_const hψ'm :
      MeasurableSet {x | t ≤ ψ' x})).congr (Eventually.of_forall fun x => ?_)
    simp [Set.indicator_apply]
  have hJeq : ∀ t, ∫ x, K t x ∂(volume.restrict X) =
      ∫ x, (if t ≤ ψ' x then g' x else 0) ∂(volume.restrict X) := by
    intro t
    have hi2 : Integrable (fun x => if t ≤ 0 then g' x else 0) (volume.restrict X) := by
      by_cases ht : t ≤ 0
      · simpa [ht] using hg'I
      · simp [ht]
    change ∫ x, ((if t ≤ ψ' x then g' x else 0) - (if t ≤ 0 then g' x else 0))
      ∂(volume.restrict X) = _
    rw [integral_sub (hi1 t) hi2]
    by_cases ht : t ≤ 0
    · simp [ht, hg'0]
    · simp [ht]
  have hlow : ∀ t, ∃ S : Set ℝ, ∃ z : ℝ, (S = ∅ ∨ S = univ ∨ S = Ioi z) ∧
      (∀ x₁ ∈ X, ∀ x₂ ∈ X, φ x₁ < t → t ≤ φ x₂ → S = Ioi z ∧ z ∈ Icc x₁ x₂) ∧
      ∫ x in S, g x ∂(volume.restrict X) ≤ ∫ x, K t x ∂(volume.restrict X) := by
    intro t
    obtain ⟨S, z, hS, hiff, hstr⟩ := aux_cut hφ.monotoneOn t
    refine ⟨S, z, hS, hstr, ?_⟩
    have hSm : MeasurableSet S := by
      rcases hS with h | h | h <;> rw [h]
      · exact MeasurableSet.empty
      · exact MeasurableSet.univ
      · exact measurableSet_Ioi
    rw [hJeq t]
    have hint1 : ∫ x in S, g x ∂(volume.restrict X) =
        ∫ x, S.indicator g' x ∂(volume.restrict X) := by
      rw [integral_indicator hSm]
      exact integral_congr_ae (ae_restrict_of_ae hgae)
    rw [hint1]
    have hPall : ∀ᵐ x ∂(volume.restrict X), P x ∧ ψ x = ψ' x ∧ g x = g' x ∧ x ≠ z := by
      filter_upwards [hP, hψae, hgae, Measure.ae_ne (volume.restrict X) z] with x h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    have hae : ∀ᵐ x ∂(volume.restrict X),
        S.indicator g' x ≤ (if t ≤ ψ' x then g' x else 0) := by
      refine aux_ae_restrict_of_forall_mem ?_ hPall ?_
      · exact (measurableSet_le (hg'm.indicator hSm) (Measurable.ite
          (measurableSet_le measurable_const hψ'm) hg'm measurable_const)).nullMeasurableSet
      · rintro x hx ⟨hPx, hψx, hgx, hxz⟩
        have hsx := hsand x hx hPx
        have hiffx := hiff x hx hxz
        rcases lt_trichotomy (g x) 0 with hneg | hzero | hpos
        · have hψφ := hsx.2 hneg
          by_cases hts : t ≤ ψ' x
          · have htψ : t ≤ ψ x := by rw [hψx]; exact hts
            have hxS : x ∈ S := hiffx.mpr (htψ.trans hψφ)
            rw [Set.indicator_of_mem hxS, if_pos hts]
          · rw [if_neg hts]
            by_cases hxS : x ∈ S
            · rw [Set.indicator_of_mem hxS]; linarith
            · rw [Set.indicator_of_notMem hxS]
        · have h0 : g' x = 0 := by rw [← hgx]; exact hzero
          by_cases hxS : x ∈ S
          · rw [Set.indicator_of_mem hxS, h0]; split_ifs <;> exact le_rfl
          · rw [Set.indicator_of_notMem hxS]; split_ifs <;> linarith
        · have hφψ := hsx.1 hpos
          by_cases hxS : x ∈ S
          · have hts : t ≤ ψ' x := by rw [← hψx]; exact (hiffx.mp hxS).trans hφψ
            rw [Set.indicator_of_mem hxS, if_pos hts]
          · rw [Set.indicator_of_notMem hxS]
            split_ifs <;> linarith
    exact integral_mono_ae (hg'I.indicator hSm) (hi1 t) hae
  obtain ⟨y₀, hy₀⟩ := hΦ0
  obtain ⟨x₁, hx₁, x₂, hx₂, h12, hneg⟩ := aux_neg_interval hg hg0 hy₀
  have hφ12 : φ x₁ < φ x₂ := hφ hx₁ hx₂ h12
  have hJnn : ∀ t, 0 ≤ ∫ x, K t x ∂(volume.restrict X) := by
    intro t
    obtain ⟨S, z, hS, -, hle⟩ := hlow t
    refine le_trans ?_ hle
    rcases hS with h | h | h <;> rw [h]
    · simp
    · rw [Measure.restrict_univ]; exact hg0.symm.le
    · rw [aux_integral_Ioi hg hg0 z]; linarith [hΦ z]
  have hJpos : ∀ t ∈ Ioo (φ x₁) (φ x₂), 0 < ∫ x, K t x ∂(volume.restrict X) := by
    intro t ht
    obtain ⟨S, z, -, hstr, hle⟩ := hlow t
    obtain ⟨hSz, hz⟩ := hstr x₁ hx₁ x₂ hx₂ ht.1 ht.2.le
    refine lt_of_lt_of_le ?_ hle
    rw [hSz, aux_integral_Ioi hg hg0 z]
    linarith [hneg z hz]
  rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hJnn) hJI]
  calc (0 : ENNReal) < volume (Ioo (φ x₁) (φ x₂)) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
    _ ≤ volume (Function.support fun t => ∫ x, K t x ∂(volume.restrict X)) :=
        measure_mono fun t ht => (hJpos t ht).ne'

end Papers.Holmstrom1979
