/-
Holmström (1979), §2 "Optimal sharing rules when the payoff alone is observed": the first-best
solution, and *Corollary 2.*

Bengt Holmström, "Moral Hazard and Observability," *The Bell Journal of Economics* 10(1),
Spring 1979, pp. 74–91: §2, printed p. 76; *Corollary 2.*, printed p. 78; *Proof of corollary 2*,
Appendix, printed p. 90. Full reference: `papers/README.md`.

Faithfulness record: entry `H79-C2` in `ledger/paper-reference/Holmstrom1979.md`, paired with
the declaration-free record `H79-C2-book` in the same file.
-/
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Papers.Holmstrom1979.SharingRule

open MeasureTheory Set

namespace Papers.Holmstrom1979

namespace Model

variable (M : Model)

def IsFirstBestFeasible (K : (ℝ → ℝ) → Prop) (s : ℝ → ℝ) (a : ℝ) : Prop :=
  K s ∧ a ∈ M.A ∧ IntegrableOn (fun x => M.G (x - s x) * M.f x a) M.X ∧
    IntegrableOn (fun x => M.U (s x) * M.f x a) M.X ∧ M.Hbar ≤ M.agentEU s a

/-- `(s, a)` solves (1)–(2) ignoring (3) over the class `K`: it is first-best feasible over `K`,
and no first-best feasible pair over `K` gives the principal a higher value of (1). -/
def IsFirstBest (K : (ℝ → ℝ) → Prop) (s : ℝ → ℝ) (a : ℝ) : Prop :=
  M.IsFirstBestFeasible K s a ∧
    ∀ s' a', M.IsFirstBestFeasible K s' a' → M.principalEU s' a' ≤ M.principalEU s a

/-- At `a`: `fa (·, a)` is integrable on `X`, and the derivatives in the action, within `A`, of
`F(y, ·)` at every `y` and of the total mass are the integrals of `fa (·, a)` over `X ∩ Iic y` and
over `X`. -/
def DensityDiffUnderIntegralAt (a : ℝ) : Prop :=
  IntegrableOn (fun x => M.fa x a) M.X ∧
  (∀ y, HasDerivWithinAt (fun b => M.F y b) (∫ x in M.X ∩ Iic y, M.fa x a) M.A a) ∧
  HasDerivWithinAt (fun b => ∫ x in M.X, M.f x b) (∫ x in M.X, M.fa x a) M.A a

-- (Internal helper, not a book item.)
lemma aux_fbFeasible_of_feasible {K : (ℝ → ℝ) → Prop} {s : ℝ → ℝ} {a : ℝ}
    (h : M.IsFeasible s a) (hK : K s) : M.IsFirstBestFeasible K s a :=
  ⟨hK, h.2.2.2.1, h.2.1, h.1.2 a h.2.2.2.1, h.2.2.1⟩

-- (Internal helper, not a book item.)
lemma aux_fa_facts (hM : M.Standing) {a : ℝ} (ha : a ∈ M.A) (hP2 : M.FaNonpos)
    (hP3 : M.FaNegSomewhere) (hreg : M.DensityDiffUnderIntegralAt a) :
    ∫ x in M.X, M.fa x a = 0 ∧ (∀ y, ∫ x in M.X ∩ Iic y, M.fa x a ≤ 0) ∧
      ∃ y, ∫ x in M.X ∩ Iic y, M.fa x a < 0 := by
  have huniq : UniqueDiffWithinAt ℝ M.A a :=
    uniqueDiffWithinAt_iff_accPt.mpr (hM.derivs_wellDefined a ha).1
  refine ⟨huniq.eq_deriv _ hreg.2.2 ((hasDerivWithinAt_const a M.A (1 : ℝ)).congr_of_mem
      (fun b hb => (hM.density b hb).2.2.1) ha), fun y => ?_, ?_⟩
  · obtain ⟨D, hD, hD0⟩ := hP2 a ha y
    rw [huniq.eq_deriv _ (hreg.2.1 y) hD]
    exact hD0
  · obtain ⟨y, D, hD, hD0⟩ := hP3 a ha
    exact ⟨y, by rw [huniq.eq_deriv _ (hreg.2.1 y) hD]; exact hD0⟩

-- (Internal helper, not a book item.)
lemma aux_ratio_not_aeconst (hM : M.Standing) {a : ℝ} (ha : a ∈ M.A)
    (hg0 : ∫ x in M.X, M.fa x a = 0) (hΦ0 : ∃ y, ∫ x in M.X ∩ Iic y, M.fa x a < 0) (k : ℝ) :
    ¬ ∀ᵐ x ∂(volume.restrict M.X), M.fa x a / M.f x a = k := by
  intro hk
  have heq : ∀ᵐ x ∂(volume.restrict M.X), M.fa x a = k * M.f x a := by
    filter_upwards [hk, hM.support a ha] with x h1 h2
    rwa [div_eq_iff h2.ne'] at h1
  have hk0 : k = 0 := by
    have h1 : ∫ x in M.X, M.fa x a = ∫ x in M.X, k * M.f x a := integral_congr_ae heq
    rw [integral_const_mul, (hM.density a ha).2.2.1, hg0] at h1
    linarith
  have hzero : ∀ᵐ x ∂(volume.restrict M.X), M.fa x a = 0 := by
    filter_upwards [heq] with x hx
    rw [hx, hk0, zero_mul]
  obtain ⟨y, hy⟩ := hΦ0
  have : ∫ x in M.X ∩ Iic y, M.fa x a = 0 := by
    rw [aux_setIntegral_inter_Iic]
    exact integral_eq_zero_of_ae (ae_restrict_of_ae hzero)
  linarith

-- (Internal helper, not a book item.)
lemma aux_share_lt (hUa : StrictAnti (deriv M.U)) (hGa : Antitone (deriv M.G)) {κ x x' t t' : ℝ}
    (hκ : 0 ≤ κ) (h : deriv M.U t = κ * deriv M.G (x - t))
    (h' : deriv M.U t' = κ * deriv M.G (x' - t')) (hxx : x < x') : x - t < x' - t' := by
  by_contra hle
  push Not at hle
  have h1 := hUa (show t < t' by linarith)
  have h2 := hGa hle
  nlinarith [mul_le_mul_of_nonneg_left h2 hκ]

-- (Internal helper, not a book item.)
lemma aux_concave_le {φ : ℝ → ℝ} (hd : Differentiable ℝ φ) (ha : Antitone (deriv φ)) (z τ : ℝ) :
    τ * deriv φ (z + τ) ≤ φ (z + τ) - φ z := by
  rcases lt_trichotomy τ 0 with hτ | hτ | hτ
  · obtain ⟨ξ, hξ, hξe⟩ := exists_deriv_eq_slope φ (show z + τ < z by linarith)
      hd.continuous.continuousOn hd.differentiableOn
    have h1 : deriv φ ξ ≤ deriv φ (z + τ) := ha hξ.1.le
    rw [eq_div_iff (by linarith)] at hξe
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (neg_nonneg.mpr hτ.le)]
  · simp [hτ]
  · obtain ⟨ξ, hξ, hξe⟩ := exists_deriv_eq_slope φ (show z < z + τ by linarith)
      hd.continuous.continuousOn hd.differentiableOn
    have h1 : deriv φ (z + τ) ≤ deriv φ ξ := ha hξ.2.le
    rw [eq_div_iff (by linarith)] at hξe
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) hτ.le]

-- (Internal helper, not a book item.)
lemma aux_ae_eq_of_eqOn {X N : Set ℝ} {s m : ℝ → ℝ} (hN : volume.restrict X N = 0)
    (hms : ∀ x ∈ X, x ∉ N → m x = s x) (Φ : ℝ → ℝ → ℝ)
    (hs : AEStronglyMeasurable (fun x => Φ x (s x)) (volume.restrict X))
    (hm : AEStronglyMeasurable (fun x => Φ x (m x)) (volume.restrict X)) :
    (fun x => Φ x (s x)) =ᵐ[volume.restrict X] fun x => Φ x (m x) :=
  aux_ae_restrict_of_forall_mem (AEStronglyMeasurable.nullMeasurableSet_eq_fun hs hm)
    (measure_eq_zero_iff_ae_notMem.mp hN) fun x hx hxN => by
      change Φ x (s x) = Φ x (m x)
      rw [hms x hx hxN]

-- (Internal helper, not a book item.)
lemma aux_G_share_aesm (hM : M.Standing) {s : ℝ → ℝ} {a : ℝ} (ha : a ∈ M.A)
    (hGf : IntegrableOn (fun x => M.G (x - s x) * M.f x a) M.X) :
    AEStronglyMeasurable (fun x => M.G (x - s x)) (volume.restrict M.X) := by
  refine ((Integrable.aestronglyMeasurable hGf).div₀
    (Integrable.aestronglyMeasurable (hM.density a ha).2.1)).congr ?_
  filter_upwards [hM.support a ha] with x hx
  simp only [Pi.div_apply]
  exact mul_div_cancel_right₀ _ hx.ne'

-- (Internal helper, not a book item.)
lemma aux_exists_measurable_rep (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos)
    {s : ℝ → ℝ} {a : ℝ} (ha : a ∈ M.A) (hband : ∀ x ∈ M.X, s x ∈ Icc M.c (M.d + x))
    (hGf : IntegrableOn (fun x => M.G (x - s x) * M.f x a) M.X) :
    ∃ m : ℝ → ℝ, ∃ N : Set ℝ, Measurable m ∧ MeasurableSet N ∧ volume.restrict M.X N = 0 ∧
      ∀ x ∈ M.X, x ∉ N → m x = s x := by
  have hψ := aux_G_share_aesm M hM ha hGf
  have hψ'm : Measurable (hψ.mk _) := hψ.stronglyMeasurable_mk.measurable
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hψ.ae_eq_mk)
  let W : ℕ → Set ℝ := fun n => {w | ∃ x ∈ M.X, x ≤ n ∧ -M.d ≤ w ∧ w ≤ x - M.c}
  let g : ℕ → ℝ → ℝ := fun n y => sSup (insert (-M.d) {w ∈ W n | M.G w ≤ y})
  have hbdd : ∀ n, BddAbove (insert (-M.d) (W n)) := by
    intro n
    refine ⟨max (-M.d) (n - M.c), ?_⟩
    rintro w (rfl | ⟨x, -, hxn, -, hw⟩)
    · exact le_max_left _ _
    · exact le_max_of_le_right (by linarith)
  have hgmono : ∀ n, Monotone (g n) := by
    intro n y y' hy
    exact csSup_le_csSup ((hbdd n).mono (insert_subset_insert fun w hw => hw.1))
      (insert_nonempty _ _) (insert_subset_insert fun w hw => ⟨hw.1, hw.2.trans hy⟩)
  have hginv : ∀ n : ℕ, ∀ x ∈ M.X, x ≤ n → ∀ w ∈ Icc (-M.d) (x - M.c), g n (M.G w) = w := by
    intro n x hx hxn w hw
    refine IsGreatest.csSup_eq ⟨mem_insert_of_mem _ ⟨⟨x, hx, hxn, hw.1, hw.2⟩, le_rfl⟩, ?_⟩
    rintro w' (rfl | ⟨⟨x', hx', -, hw'1, hw'2⟩, hGw'⟩)
    · exact hw.1
    · by_contra hlt
      push Not at hlt
      have := aux_G_strictMonoOn M hM hG hx' ⟨hw.1, hlt.le.trans hw'2⟩ ⟨hw'1, hw'2⟩ hlt
      linarith
  classical
  have hex : ∀ x : ℝ, ∃ n : ℕ, x ≤ n := fun x => exists_nat_ge x
  have hmeas := Measurable.find (f := fun n x => x - g n (hψ.mk _ x))
    (p := fun n x => x ≤ (n : ℝ)) (fun n => measurable_id.sub ((hgmono n).measurable.comp hψ'm))
    (fun n => measurableSet_Iic) hex
  refine ⟨_, N, hmeas, hNm, hN0, ?_⟩
  intro x hx hxN
  have hψx : hψ.mk _ x = M.G (x - s x) := by
    by_contra hne
    exact hxN (hNsub (Ne.symm hne))
  have hb := hband x hx
  rw [hψx, hginv _ x hx (Nat.find_spec (hex x)) (x - s x)
    ⟨by linarith [hb.2], by linarith [hb.1]⟩]
  ring

-- (Internal helper, not a book item.)
lemma aux_ae_abs_le {μ : Measure ℝ} {Q : ℝ → Prop} {k : ℝ → ℝ} {C n : ℝ}
    (hQ : ∀ᵐ x ∂μ, Q x) (hk : ∀ x, Q x → x ∈ Icc (-n) n → |k x| ≤ C)
    (hk0 : ∀ x, x ∉ Icc (-n) n → k x = 0) : ∀ᵐ x ∂μ, ‖k x‖ ≤ |C| := by
  filter_upwards [hQ] with x hx
  rw [Real.norm_eq_abs]
  by_cases hb : x ∈ Icc (-n) n
  · exact (hk x hx hb).trans (le_abs_self C)
  · rw [hk0 x hb, abs_zero]
    exact abs_nonneg C

-- (Internal helper, not a book item.)
lemma aux_no_improvement (hM : M.Standing) {s m h : ℝ → ℝ} {a : ℝ} {N : Set ℝ} {n H : ℝ}
    (hfb : M.IsFirstBest (fun _ => True) s a) (hm : Measurable m)
    (hN : volume.restrict M.X N = 0) (hms : ∀ x ∈ M.X, x ∉ N → m x = s x)
    (hmband : ∀ᵐ x ∂(volume.restrict M.X), m x ∈ Icc M.c (M.d + x))
    (hhm : Measurable h) (hH : ∀ x, |h x| ≤ H) (hsupp : ∀ x, x ∉ Icc (-n) n → h x = 0) :
    ¬ (0 < ∫ x in M.X, deriv M.U (m x) * h x * M.f x a ∧
        ∫ x in M.X, deriv M.G (x - m x) * h x * M.f x a < 0) := by
  rintro ⟨hT, hW⟩
  obtain ⟨⟨-, ha, hGs, hUs, hHbar⟩, hmax⟩ := hfb
  set μ := volume.restrict M.X with hμ
  have hfI : Integrable (fun x => M.f x a) μ := (hM.density a ha).2.1
  have hfm : AEStronglyMeasurable (fun x => M.f x a) μ := hfI.aestronglyMeasurable
  have hfnn : ∀ᵐ x ∂μ, 0 ≤ M.f x a := (hM.support a ha).mono fun x hx => hx.le
  have hUd := hM.agent_riskAverse.1
  have hGd := hM.principal_concave.1
  have hUc : Continuous M.U := hUd.continuous
  have hGc : Continuous M.G := hGd.continuous
  have hU'c : Continuous (deriv M.U) := hM.agent_riskAverse.2.1.continuous
  have hG'c : Continuous (deriv M.G) := hM.principal_concave.2.1.continuous
  have hUa : Antitone (deriv M.U) := (strictAnti_of_deriv_neg hM.agent_riskAverse.2.2).antitone
  have hGa : Antitone (deriv M.G) :=
    antitone_of_deriv_nonpos hM.principal_concave.2.1 hM.principal_concave.2.2
  have hGtr := aux_ae_eq_of_eqOn hN hms (fun x t => M.G (x - t) * M.f x a)
    hGs.aestronglyMeasurable (by fun_prop)
  have hUtr := aux_ae_eq_of_eqOn hN hms (fun x t => M.U t * M.f x a)
    hUs.aestronglyMeasurable (by fun_prop)
  have hGm : Integrable (fun x => M.G (x - m x) * M.f x a) μ := hGs.congr hGtr
  have hUm : Integrable (fun x => M.U (m x) * M.f x a) μ := hUs.congr hUtr
  have hP0 : M.principalEU m a = M.principalEU s a := (integral_congr_ae hGtr).symm
  have hA0 : M.agentEU m a = M.agentEU s a := by
    refine (integral_congr_ae ?_).symm
    filter_upwards [hUtr] with x hx
    rw [sub_mul, sub_mul, hx]
  have hAm : Integrable (fun x => (M.U (m x) - M.V a) * M.f x a) μ :=
    (hUm.sub (hfI.const_mul (M.V a))).congr (Filter.Eventually.of_forall fun x => by
      simp only [Pi.sub_apply]; ring)
  have hKU : IsCompact (Icc (M.c - H) (M.d + n + H)) := isCompact_Icc
  have hKG : IsCompact (Icc (-M.d - H) (n - M.c + H)) := isCompact_Icc
  obtain ⟨CU, hCU⟩ := hKU.exists_bound_of_continuousOn hU'c.continuousOn
  obtain ⟨CG, hCG⟩ := hKG.exists_bound_of_continuousOn hG'c.continuousOn
  obtain ⟨DU, hDU⟩ := hKU.exists_bound_of_continuousOn hUc.continuousOn
  obtain ⟨DG, hDG⟩ := hKG.exists_bound_of_continuousOn hGc.continuousOn
  have hrange : ∀ x, m x ∈ Icc M.c (M.d + x) → x ∈ Icc (-n) n → ∀ t, |t| ≤ 1 →
      m x + t * h x ∈ Icc (M.c - H) (M.d + n + H) ∧
        x - (m x + t * h x) ∈ Icc (-M.d - H) (n - M.c + H) := by
    intro x hb hx t ht
    have hth : |t * h x| ≤ H := by
      rw [abs_mul]
      nlinarith [abs_nonneg t, abs_nonneg (h x), hH x]
    have := abs_le.mp hth
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hb.1, hb.2, hx.1, hx.2, this.1, this.2]
  have h0 : ∀ x, m x ∈ Icc M.c (M.d + x) → x ∈ Icc (-n) n →
      m x ∈ Icc (M.c - H) (M.d + n + H) ∧ x - m x ∈ Icc (-M.d - H) (n - M.c + H) := by
    intro x hb hx
    have := hrange x hb hx 0 (by simp)
    simpa using this
  have hFU : ∀ t, |t| ≤ 1 → ∀ᵐ x ∂μ, ‖deriv M.U (m x + t * h x) * h x * M.f x a‖ ≤
      |CU * H| * ‖M.f x a‖ := by
    intro t ht
    filter_upwards [aux_ae_abs_le (k := fun x => deriv M.U (m x + t * h x) * h x) (C := CU * H)
      hmband (fun x hb hx => by
        rw [abs_mul]
        exact mul_le_mul (hCU _ (hrange x hb hx t ht).1) (hH x) (abs_nonneg _)
          ((norm_nonneg _).trans (hCU _ (hrange x hb hx t ht).1)))
      (fun x hx => by simp [hsupp x hx])] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hFG : ∀ t, |t| ≤ 1 → ∀ᵐ x ∂μ, ‖deriv M.G (x - (m x + t * h x)) * h x * M.f x a‖ ≤
      |CG * H| * ‖M.f x a‖ := by
    intro t ht
    filter_upwards [aux_ae_abs_le (k := fun x => deriv M.G (x - (m x + t * h x)) * h x)
      (C := CG * H) hmband (fun x hb hx => by
        rw [abs_mul]
        exact mul_le_mul (hCG _ (hrange x hb hx t ht).2) (hH x) (abs_nonneg _)
          ((norm_nonneg _).trans (hCG _ (hrange x hb hx t ht).2)))
      (fun x hx => by simp [hsupp x hx])] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hbU : Integrable (fun x => |CU * H| * ‖M.f x a‖) μ := hfI.norm.const_mul _
  have hbG : Integrable (fun x => |CG * H| * ‖M.f x a‖) μ := hfI.norm.const_mul _
  have hIFU : ∀ t, |t| ≤ 1 → Integrable (fun x => deriv M.U (m x + t * h x) * h x * M.f x a) μ :=
    fun t ht => hbU.mono' (by fun_prop) (hFU t ht)
  have hIFG : ∀ t, |t| ≤ 1 →
      Integrable (fun x => deriv M.G (x - (m x + t * h x)) * h x * M.f x a) μ :=
    fun t ht => hbG.mono' (by fun_prop) (hFG t ht)
  have hdU : ∀ t, |t| ≤ 1 →
      Integrable (fun x => (M.U (m x + t * h x) - M.U (m x)) * M.f x a) μ := by
    intro t ht
    refine hfI.bdd_mul (c := |DU + DU|) (by fun_prop)
      (aux_ae_abs_le (k := fun x => M.U (m x + t * h x) - M.U (m x)) hmband
        (fun x hb hx => (abs_sub _ _).trans (add_le_add (hDU _ (hrange x hb hx t ht).1)
          (hDU _ (h0 x hb hx).1))) (fun x hx => by simp [hsupp x hx])) |>.congr ?_
    exact Filter.Eventually.of_forall fun x => rfl
  have hdG : ∀ t, |t| ≤ 1 →
      Integrable (fun x => (M.G (x - (m x + t * h x)) - M.G (x - m x)) * M.f x a) μ := by
    intro t ht
    refine hfI.bdd_mul (c := |DG + DG|) (by fun_prop)
      (aux_ae_abs_le (k := fun x => M.G (x - (m x + t * h x)) - M.G (x - m x)) hmband
        (fun x hb hx => (abs_sub _ _).trans (add_le_add (hDG _ (hrange x hb hx t ht).2)
          (hDG _ (h0 x hb hx).2))) (fun x hx => by simp [hsupp x hx])) |>.congr ?_
    exact Filter.Eventually.of_forall fun x => rfl
  have hAt : ∀ t, |t| ≤ 1 → Integrable (fun x => (M.U (m x + t * h x) - M.V a) * M.f x a) μ :=
    fun t ht => (hAm.add (hdU t ht)).congr (Filter.Eventually.of_forall fun x => by
      simp only [Pi.add_apply]; ring)
  have hUt : ∀ t, |t| ≤ 1 → Integrable (fun x => M.U (m x + t * h x) * M.f x a) μ :=
    fun t ht => (hUm.add (hdU t ht)).congr (Filter.Eventually.of_forall fun x => by
      simp only [Pi.add_apply]; ring)
  have hGt : ∀ t, |t| ≤ 1 → Integrable (fun x => M.G (x - (m x + t * h x)) * M.f x a) μ :=
    fun t ht => (hGm.add (hdG t ht)).congr (Filter.Eventually.of_forall fun x => by
      simp only [Pi.add_apply]; ring)
  have hlowA : ∀ t, |t| ≤ 1 → t * ∫ x, deriv M.U (m x + t * h x) * h x * M.f x a ∂μ ≤
      M.agentEU (fun x => m x + t * h x) a - M.agentEU m a := by
    intro t ht
    rw [← integral_const_mul]
    simp only [agentEU]
    rw [← integral_sub (hAt t ht) hAm]
    refine integral_mono_ae ((hIFU t ht).const_mul t) ((hAt t ht).sub hAm) ?_
    filter_upwards [hfnn] with x hx
    have hc := mul_le_mul_of_nonneg_right (aux_concave_le hUd hUa (m x) (t * h x)) hx
    nlinarith [hc]
  have hlowP : ∀ t, |t| ≤ 1 → -t * ∫ x, deriv M.G (x - (m x + t * h x)) * h x * M.f x a ∂μ ≤
      M.principalEU (fun x => m x + t * h x) a - M.principalEU m a := by
    intro t ht
    rw [← integral_const_mul]
    simp only [principalEU]
    rw [← integral_sub (hGt t ht) hGm]
    refine integral_mono_ae ((hIFG t ht).const_mul (-t)) ((hGt t ht).sub hGm) ?_
    filter_upwards [hfnn] with x hx
    have hc := aux_concave_le hGd hGa (x - m x) (-(t * h x))
    rw [show x - m x + -(t * h x) = x - (m x + t * h x) by ring] at hc
    have hc' := mul_le_mul_of_nonneg_right hc hx
    nlinarith [hc']
  have hIoo : Ioo (-1 : ℝ) 1 ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hcU : ContinuousAt (fun t => ∫ x, deriv M.U (m x + t * h x) * h x * M.f x a ∂μ) 0 := by
    refine continuousAt_of_dominated (bound := fun x => |CU * H| * ‖M.f x a‖)
      (Filter.Eventually.of_forall fun t => by fun_prop) ?_ hbU
      (Filter.Eventually.of_forall fun x => by fun_prop)
    filter_upwards [hIoo] with t ht
    exact hFU t (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)
  have hcG : ContinuousAt
      (fun t => ∫ x, deriv M.G (x - (m x + t * h x)) * h x * M.f x a ∂μ) 0 := by
    refine continuousAt_of_dominated (bound := fun x => |CG * H| * ‖M.f x a‖)
      (Filter.Eventually.of_forall fun t => by fun_prop) ?_ hbG
      (Filter.Eventually.of_forall fun x => by fun_prop)
    filter_upwards [hIoo] with t ht
    exact hFG t (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)
  have hT0 : 0 < (fun t => ∫ x, deriv M.U (m x + t * h x) * h x * M.f x a ∂μ) 0 := by
    simpa using hT
  have hW0 : (fun t => ∫ x, deriv M.G (x - (m x + t * h x)) * h x * M.f x a ∂μ) 0 < 0 := by
    simpa using hW
  have hev := ((((hcU.eventually (lt_mem_nhds hT0)).and (hcG.eventually (gt_mem_nhds hW0))).and
      hIoo).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))
  obtain ⟨t, ⟨⟨hTt, hWt⟩, ht1⟩, ht0⟩ := hev.exists
  have ht : |t| ≤ 1 := abs_le.mpr ⟨ht1.1.le, ht1.2.le⟩
  have ht0' : 0 < t := ht0
  have hA := hlowA t ht
  have hPt := hlowP t ht
  have hfeas : M.IsFirstBestFeasible (fun _ => True) (fun x => m x + t * h x) a :=
    ⟨trivial, ha, hGt t ht, hUt t ht, by nlinarith [mul_pos ht0' hTt]⟩
  have := hmax _ _ hfeas
  nlinarith [mul_pos ht0' (neg_pos.mpr hWt)]

-- (Internal helper, not a book item.)
lemma aux_integral_dir {μ : Measure ℝ} {k φ : ℝ → ℝ} {B B₀ : Set ℝ} (hB : MeasurableSet B)
    (hB₀ : MeasurableSet B₀) (hkB : IntegrableOn (fun x => k x * φ x) B μ)
    (hkB₀ : IntegrableOn (fun x => k x * φ x) B₀ μ) (α q : ℝ) :
    ∫ x, k x * (α * B.indicator 1 x - q * B₀.indicator 1 x) * φ x ∂μ =
      α * ∫ x in B, k x * φ x ∂μ - q * ∫ x in B₀, k x * φ x ∂μ := by
  have heq : (fun x => k x * (α * B.indicator 1 x - q * B₀.indicator 1 x) * φ x) = fun x =>
      α * B.indicator (fun x => k x * φ x) x - q * B₀.indicator (fun x => k x * φ x) x := by
    funext x
    by_cases h1 : x ∈ B <;> by_cases h2 : x ∈ B₀ <;> simp [Set.indicator, h1, h2] <;> ring
  rw [heq, integral_sub ((hkB.integrable_indicator hB).const_mul α)
    ((hkB₀.integrable_indicator hB₀).const_mul q), integral_const_mul, integral_const_mul,
    integral_indicator hB, integral_indicator hB₀]

-- (Internal helper, not a book item.)
lemma aux_gordan_one {T W T₀ W₀ : ℝ} (hW₀ : 0 < W₀) (hT₀ : 0 ≤ T₀)
    (h : ∀ q : ℝ, ¬ (0 < T - q * T₀ ∧ W - q * W₀ < 0)) : T * W₀ ≤ T₀ * W := by
  by_contra hlt
  push Not at hlt
  set D := T * W₀ - T₀ * W with hD
  have hD0 : 0 < D := by linarith
  set ε := D / (T₀ + 1) with hε
  have hε0 : 0 < ε := div_pos hD0 (by linarith)
  have hεe : ε * (T₀ + 1) = D := div_mul_cancel₀ _ (by linarith)
  set q := (W + ε) / W₀ with hq
  have hqe : q * W₀ = W + ε := div_mul_cancel₀ _ hW₀.ne'
  apply h q
  constructor
  · have key : (T - q * T₀) * W₀ = ε := by linear_combination (-T₀) * hqe - hεe + hD
    by_contra hle
    push Not at hle
    have := mul_le_mul_of_nonneg_right hle hW₀.le
    linarith
  · linarith

-- (Internal helper, not a book item.)
lemma aux_gordan {T W T₀ W₀ : ℝ} (hW₀ : 0 < W₀) (hT₀ : 0 ≤ T₀)
    (h : ∀ α q : ℝ, |α| ≤ 1 → ¬ (0 < α * T - q * T₀ ∧ α * W - q * W₀ < 0)) :
    T * W₀ = T₀ * W := by
  have h1 := aux_gordan_one hW₀ hT₀ fun q => by simpa using h 1 q (by norm_num)
  have h2 := aux_gordan_one (T := -T) (W := -W) hW₀ hT₀ fun q => by
    simpa using h (-1) q (by norm_num)
  linarith

-- (Internal helper, not a book item.)
lemma aux_borch (hM : M.Standing) (hG : M.PrincipalMarginalUtilityPos) {s m : ℝ → ℝ} {a : ℝ}
    {N : Set ℝ} (hfb : M.IsFirstBest (fun _ => True) s a)
    (hband : ∀ x ∈ M.X, s x ∈ Icc M.c (M.d + x)) (hm : Measurable m)
    (hN : volume.restrict M.X N = 0) (hms : ∀ x ∈ M.X, x ∉ N → m x = s x) :
    ∃ κ, 0 ≤ κ ∧ ∀ᵐ x ∂(volume.restrict M.X), deriv M.U (m x) = κ * deriv M.G (x - m x) := by
  have ha : a ∈ M.A := hfb.1.2.1
  set μ := volume.restrict M.X with hμ
  have hfI : Integrable (fun x => M.f x a) μ := (hM.density a ha).2.1
  have hfm : AEStronglyMeasurable (fun x => M.f x a) μ := hfI.aestronglyMeasurable
  have hU'c : Continuous (deriv M.U) := hM.agent_riskAverse.2.1.continuous
  have hG'c : Continuous (deriv M.G) := hM.principal_concave.2.1.continuous
  have hNae : ∀ᵐ x ∂μ, x ∉ N := measure_eq_zero_iff_ae_notMem.mp hN
  have hmband : ∀ᵐ x ∂μ, m x ∈ Icc M.c (M.d + x) := by
    refine aux_ae_restrict_of_forall_mem ?_ hNae fun x hx hxN => ?_
    · exact ((measurableSet_le measurable_const hm).inter
        (measurableSet_le hm (measurable_const.add measurable_id))).nullMeasurableSet
    · rw [hms x hx hxN]
      exact hband x hx
  have hpos : ∀ᵐ x ∂μ, 0 < deriv M.G (x - m x) * M.f x a := by
    refine aux_ae_restrict_of_forall_mem ?_ (hNae.and (hM.support a ha)) fun x hx hP => ?_
    · exact nullMeasurableSet_lt aemeasurable_const (by fun_prop)
    · rw [hms x hx hP.1]
      exact mul_pos (hG x hx (s x) (hband x hx)) hP.2
  have hIU : ∀ n : ℝ, IntegrableOn (fun x => deriv M.U (m x) * M.f x a) (Icc (-n) n) μ := by
    intro n
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := M.c) (b := M.d + n)).exists_bound_of_continuousOn
      hU'c.continuousOn
    refine (hfI.integrableOn (s := Icc (-n) n)).bdd_mul (c := C) (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hmband] with x hx hb
    exact hC _ ⟨hb.1, by linarith [hb.2, hx.2]⟩
  have hIG : ∀ n : ℝ, IntegrableOn (fun x => deriv M.G (x - m x) * M.f x a) (Icc (-n) n) μ := by
    intro n
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -M.d) (b := n - M.c)).exists_bound_of_continuousOn
      hG'c.continuousOn
    refine (hfI.integrableOn (s := Icc (-n) n)).bdd_mul (c := C) (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hmband] with x hx hb
    exact hC _ ⟨by linarith [hb.2], by linarith [hb.1, hx.2]⟩
  have hcover : (⋃ n : ℕ, Icc (-(n : ℝ)) n) = univ := by
    refine iUnion_eq_univ_iff.mpr fun x => ⟨⌈|x|⌉₊, ?_, ?_⟩
    · linarith [neg_abs_le x, Nat.le_ceil |x|]
    · linarith [le_abs_self x, Nat.le_ceil |x|]
  obtain ⟨n₀, hn₀⟩ : ∃ n : ℕ, 0 < μ (Icc (-(n : ℝ)) n) := by
    by_contra hcon
    push Not at hcon
    have h0 : μ univ = 0 := by
      rw [← hcover]
      exact measure_iUnion_null fun n => le_antisymm (hcon n) zero_le
    have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp h0
    have h1 : ∫ x, M.f x a ∂μ = 1 := (hM.density a ha).2.2.1
    rw [hμ0, integral_zero_measure] at h1
    exact zero_ne_one h1
  set B₀ := Icc (-(n₀ : ℝ)) n₀ with hB₀
  set T₀ := ∫ x in B₀, deriv M.U (m x) * M.f x a ∂μ with hT₀def
  set W₀ := ∫ x in B₀, deriv M.G (x - m x) * M.f x a ∂μ with hW₀def
  have hW₀ : 0 < W₀ := by
    rw [hW₀def, setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_ae (hpos.mono fun x hx => hx.le)) (hIG n₀), inter_comm,
      measure_inter_conull]
    · exact hn₀
    · exact measure_mono_null (fun x hx => fun hx' => hx (ne_of_gt hx')) (ae_iff.mp hpos)
  have key : ∀ (n : ℕ) (B : Set ℝ), MeasurableSet B → B ⊆ Icc (-(n : ℝ)) n → ∀ α q : ℝ,
      |α| ≤ 1 → ¬ (0 < α * (∫ x in B, deriv M.U (m x) * M.f x a ∂μ) - q * T₀ ∧
        α * (∫ x in B, deriv M.G (x - m x) * M.f x a ∂μ) - q * W₀ < 0) := by
    intro n B hB hBsub α q hα
    set n' : ℝ := max (n : ℝ) n₀ with hn'
    have hBs : B ⊆ Icc (-n') n' := hBsub.trans
      (Icc_subset_Icc (neg_le_neg (le_max_left _ _)) (le_max_left _ _))
    have hB₀s : B₀ ⊆ Icc (-n') n' :=
      Icc_subset_Icc (neg_le_neg (le_max_right _ _)) (le_max_right _ _)
    have hdir := aux_no_improvement M hM (h := fun x => α * B.indicator 1 x - q * B₀.indicator 1 x)
      (n := n') (H := 1 + |q|) hfb hm hN hms hmband
      (((measurable_one.indicator hB).const_mul α).sub
        ((measurable_one.indicator measurableSet_Icc).const_mul q))
      (fun x => by
        have e1 : |α * B.indicator (1 : ℝ → ℝ) x| ≤ 1 := by
          rw [abs_mul]
          have : |B.indicator (1 : ℝ → ℝ) x| ≤ 1 := by
            by_cases h1 : x ∈ B <;> simp [Set.indicator, h1]
          nlinarith [abs_nonneg α, abs_nonneg (B.indicator (1 : ℝ → ℝ) x)]
        have e2 : |q * B₀.indicator (1 : ℝ → ℝ) x| ≤ |q| := by
          rw [abs_mul]
          have : |B₀.indicator (1 : ℝ → ℝ) x| ≤ 1 := by
            by_cases h1 : x ∈ B₀ <;> simp [Set.indicator, h1]
          nlinarith [abs_nonneg q, abs_nonneg (B₀.indicator (1 : ℝ → ℝ) x)]
        calc _ ≤ |α * B.indicator 1 x| + |q * B₀.indicator 1 x| := abs_sub _ _
          _ ≤ 1 + |q| := add_le_add e1 e2)
      (fun x hx => by
        have h1 : x ∉ B := fun h => hx (hBs h)
        have h2 : x ∉ B₀ := fun h => hx (hB₀s h)
        simp [Set.indicator, h1, h2])
    rwa [aux_integral_dir hB measurableSet_Icc ((hIU n').mono_set hBs) ((hIU n').mono_set hB₀s),
      aux_integral_dir hB measurableSet_Icc ((hIG n').mono_set hBs)
        ((hIG n').mono_set hB₀s)] at hdir
  have hT₀ : 0 ≤ T₀ := by
    have h := key n₀ B₀ measurableSet_Icc subset_rfl 0 1 (by norm_num)
    by_contra hlt
    push Not at hlt
    exact h ⟨by linarith, by linarith⟩
  refine ⟨T₀ / W₀, div_nonneg hT₀ hW₀.le, ?_⟩
  have hper : ∀ n : ℕ, ∀ᵐ x ∂(μ.restrict (Icc (-(n : ℝ)) n)),
      (deriv M.U (m x) - T₀ / W₀ * deriv M.G (x - m x)) * M.f x a = 0 := by
    intro n
    have hk : IntegrableOn (fun x => (deriv M.U (m x) - T₀ / W₀ * deriv M.G (x - m x)) * M.f x a)
        (Icc (-(n : ℝ)) n) μ :=
      (Integrable.sub (hIU n) (Integrable.const_mul (hIG n) (T₀ / W₀))).congr
        (Filter.Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring)
    refine Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero hk fun B' hB' _ => ?_
    rw [Measure.restrict_restrict hB']
    have hB : MeasurableSet (B' ∩ Icc (-(n : ℝ)) n) := hB'.inter measurableSet_Icc
    have hBsub : B' ∩ Icc (-(n : ℝ)) n ⊆ Icc (-(n : ℝ)) n := inter_subset_right
    generalize B' ∩ Icc (-(n : ℝ)) n = B at hB hBsub ⊢
    have hg := aux_gordan hW₀ hT₀ (key n B hB hBsub)
    have e : ∫ x in B, (deriv M.U (m x) - T₀ / W₀ * deriv M.G (x - m x)) * M.f x a ∂μ =
        (∫ x in B, deriv M.U (m x) * M.f x a ∂μ) -
          T₀ / W₀ * ∫ x in B, deriv M.G (x - m x) * M.f x a ∂μ := by
      rw [← integral_const_mul, ← integral_sub ((hIU n).mono_set hBsub)
        (Integrable.const_mul ((hIG n).mono_set hBsub) _)]
      congr 1
      funext x
      ring
    rw [e]
    field_simp
    linarith
  have hall : ∀ᵐ x ∂μ, (deriv M.U (m x) - T₀ / W₀ * deriv M.G (x - m x)) * M.f x a = 0 := by
    have h := (ae_restrict_iUnion_iff (fun n : ℕ => Icc (-(n : ℝ)) n) _).mpr hper
    rwa [hcover, Measure.restrict_univ] at h
  filter_upwards [hall, hM.support a ha] with x h1 h2
  have := (mul_eq_zero.mp h1).resolve_right h2.ne'
  linarith

-- (Internal helper, not a book item.)
lemma aux_not_isFirstBest_unrestricted (hM : M.Standing) {s : ℝ → ℝ} {a : ℝ}
    (hsb : M.IsSecondBest s a) (hP2 : M.FaNonpos) (hP3 : M.FaNegSomewhere) {lam mu : ℝ}
    (h7 : ∀ᵐ x ∂(volume.restrict M.X), M.mrs x (s x) = M.rhs7 a lam mu x)
    (h8 : M.Adjoint8 s a mu) (hG : M.PrincipalMarginalUtilityPos)
    (hreg : M.DensityDiffUnderIntegralAt a) : ¬ M.IsFirstBest (fun _ => True) s a := by
  intro hfb
  obtain ⟨⟨⟨hband, -⟩, hGf, -, hargmax⟩, -⟩ := hsb
  have ha : a ∈ M.A := hargmax.1
  obtain ⟨hg0, hΦ, hΦ0⟩ := aux_fa_facts M hM ha hP2 hP3 hreg
  obtain ⟨m, N, hm, hNm, hN, hms⟩ := aux_exists_measurable_rep M hM hG ha hband hGf
  obtain ⟨κ, hκ, hborch⟩ := aux_borch M hM hG hfb hband hm hN hms
  set μ := volume.restrict M.X with hμ
  have hfI : IntegrableOn (fun x => M.f x a) M.X := (hM.density a ha).2.1
  have hNae : ∀ᵐ x ∂μ, x ∉ N := measure_eq_zero_iff_ae_notMem.mp hN
  have hUa : StrictAnti (deriv M.U) := strictAnti_of_deriv_neg hM.agent_riskAverse.2.2
  have hGa : Antitone (deriv M.G) :=
    antitone_of_deriv_nonpos hM.principal_concave.2.1 hM.principal_concave.2.2
  have hrhs : ∀ᵐ x ∂μ, M.rhs7 a lam mu x = κ⁻¹ := by
    have hq : AEStronglyMeasurable (fun x => M.fa x a / M.f x a) μ :=
      hreg.1.aestronglyMeasurable.div₀ hfI.aestronglyMeasurable
    have hr : AEStronglyMeasurable (fun x => M.rhs7 a lam mu x) μ := by
      unfold rhs7
      fun_prop
    refine aux_ae_restrict_of_forall_mem
      (hr.nullMeasurableSet_eq_fun aestronglyMeasurable_const) ((hNae.and hborch).and h7)
      fun x hx hP => ?_
    obtain ⟨⟨hxN, hB⟩, h7x⟩ := hP
    rw [← h7x]
    rw [hms x hx hxN] at hB
    unfold mrs
    rw [hB]
    exact div_mul_cancel_right₀ (hG x hx (s x) (hband x hx)).ne' κ
  have hmu : mu = 0 := by
    by_contra hmu
    apply aux_ratio_not_aeconst M hM ha hg0 hΦ0 ((κ⁻¹ - lam) / mu)
    filter_upwards [hrhs] with x hx
    unfold rhs7 at hx
    rw [eq_div_iff hmu]
    linarith
  have hI0 : ∫ x in M.X, M.G (x - s x) * M.fa x a = 0 := by
    have h := h8.2.2.2
    rwa [hmu, zero_mul, add_zero] at h
  set E := Nᶜ ∩ {x | deriv M.U (m x) = κ * deriv M.G (x - m x)} with hEdef
  have hU'c : Continuous (deriv M.U) := hM.agent_riskAverse.2.1.continuous
  have hG'c : Continuous (deriv M.G) := hM.principal_concave.2.1.continuous
  have hEm : MeasurableSet E :=
    hNm.compl.inter (measurableSet_eq_fun (by fun_prop) (by fun_prop))
  have hEc : μ Eᶜ = 0 := by
    refine measure_mono_null (fun x hx => ?_) (measure_union_null hN (ae_iff.mp hborch))
    by_cases hxN : x ∈ N
    · exact Or.inl hxN
    · exact Or.inr fun hB => hx ⟨hxN, hB⟩
  have hrestr : volume.restrict (M.X ∩ E) = μ := by
    refine Measure.restrict_congr_set (ae_eq_set.mpr ⟨?_, ?_⟩)
    · exact measure_mono_null (fun x hx => (hx.2 hx.1.1).elim) measure_empty
    · refine measure_mono_null (show M.X \ (M.X ∩ E) ⊆ Eᶜ ∩ M.X from
        fun x hx => ⟨fun hxE => hx.2 ⟨hx.1, hxE⟩, hx.1⟩) ?_
      rw [← Measure.restrict_apply hEm.compl]
      exact hEc
  have hφ : StrictMonoOn (fun x => M.G (x - s x)) (M.X ∩ E) := by
    rintro x ⟨hxX, hxN, hxB⟩ x' ⟨hx'X, hx'N, hx'B⟩ hxx'
    have hlt : x - m x < x' - m x' := aux_share_lt M hUa hGa hκ hxB hx'B hxx'
    rw [hms x hxX hxN, hms x' hx'X hx'N] at hlt
    have hb := hband x hxX
    have hb' := hband x' hx'X
    exact aux_G_strictMonoOn M hM hG hx'X ⟨by linarith [hb.2], by linarith [hb.1]⟩
      ⟨by linarith [hb'.2], by linarith [hb'.1]⟩ hlt
  have hψ : AEStronglyMeasurable (fun x => M.G (x - s x)) (volume.restrict (M.X ∩ E)) := by
    rw [hrestr]
    exact aux_G_share_aesm M hM ha hGf
  have hpos := aux_fosd_pos (X := M.X ∩ E) (g := fun x => M.fa x a)
    (ψ := fun x => M.G (x - s x)) (φ := fun x => M.G (x - s x)) (P := fun _ => True)
    (by rw [IntegrableOn, hrestr]; exact hreg.1) (by rw [hrestr]; exact hg0)
    (fun y => by rw [aux_setIntegral_inter_Iic, hrestr, ← aux_setIntegral_inter_Iic]; exact hΦ y)
    (by
      obtain ⟨y, hy⟩ := hΦ0
      exact ⟨y, by rw [aux_setIntegral_inter_Iic, hrestr, ← aux_setIntegral_inter_Iic]; exact hy⟩)
    (by rw [IntegrableOn, hrestr]; exact h8.1) hψ hφ (Filter.Eventually.of_forall fun _ => trivial)
    (fun _ _ _ => ⟨fun _ => le_rfl, fun _ => le_rfl⟩)
  rw [hrestr] at hpos
  linarith

/-- **Holmström (1979), *Corollary 2.* (printed p. 78) — our corrected self-set target
`H79-C2`**, paired with the declaration-free record of the printed sentence, `H79-C2-book`.

The conditions this statement adds to the printed setting, stated openly: `h7` (at almost every
outcome of `X`, `mrs x (s x) = rhs7 a λ μ x`), `h8` (`Adjoint8`), `hG`
(`PrincipalMarginalUtilityPos`) and `hreg` (`DensityDiffUnderIntegralAt`), each classified at its
row of `H79-C2`. -/
theorem secondBest_principalEU_lt_firstBest (hM : M.Standing) (s : ℝ → ℝ) (a : ℝ)
    (hsb : M.IsSecondBest s a) (_hP1 : M.MarginalDisutilityPos) (hP2 : M.FaNonpos)
    (hP3 : M.FaNegSomewhere) (lam mu : ℝ)
    (h7 : ∀ᵐ x ∂(volume.restrict M.X), M.mrs x (s x) = M.rhs7 a lam mu x)
    (h8 : M.Adjoint8 s a mu) (hG : M.PrincipalMarginalUtilityPos)
    (hreg : M.DensityDiffUnderIntegralAt a) :
    ∀ s' a', M.IsFirstBest (fun σ => ∀ x ∈ M.X, σ x ∈ Icc M.c (M.d + x)) s' a' →
      M.IsFirstBest (fun _ => True) s' a' → M.principalEU s a < M.principalEU s' a' := by
  intro s' a' _hband hunr
  have hfeas : M.IsFirstBestFeasible (fun _ => True) s a :=
    aux_fbFeasible_of_feasible M hsb.1 trivial
  refine lt_of_le_of_ne (hunr.2 s a hfeas) fun heq => ?_
  have hfb : M.IsFirstBest (fun _ => True) s a := ⟨hfeas, fun s'' a'' h'' => by
    rw [heq]
    exact hunr.2 s'' a'' h''⟩
  exact aux_not_isFirstBest_unrestricted M hM hsb hP2 hP3 h7 h8 hG hreg hfb

set_option linter.style.longLine false in
/-!
### The printed sentence of *Corollary 2.* — the record `H79-C2-book`

RECORD-SHAPE: NO DECLARATION — the paper defines no "first-best solution" at this object type; nothing is registered under this ID.

The printed sentence is transcribed, with its page, in the ledger entry `H79-C2-book`
(`ledger/paper-reference/Holmstrom1979.md`).
`secondBest_principalEU_lt_firstBest` above is the corrected self-set target `H79-C2` paired
with that record.

The record's audit-log provenance: the entry *2026-10-18 — AUDIT-FINDINGS of `H79-C2`* at commit
`15c22fde` and the entry *2026-10-18 — AUDIT-VERDICT of `H79-C2`* at commit `15a5eb95`, both of
the tracked slice `ledger/audit-log/Holmstrom1979.md`.
-/

end Model

end Papers.Holmstrom1979
