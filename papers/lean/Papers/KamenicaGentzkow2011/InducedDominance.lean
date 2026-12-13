/-
Kamenica & Gentzkow (2011), "Bayesian Persuasion" — full reference in `papers/README.md`.
Section III ("Optimal Signals"), printed p. 2603: Assumption 1 (catalogue item `KG11-22`).
Appendix E ("Proof of Proposition 5"), printed p. 2613: an induced dominant action, a strictly
induced dominant action and a weakly but not strictly dominant action (catalogue item `KG11-30`);
and Lemma 4 (catalogue item `KG11-31`), whose proof the paper prints on printed p. 2614.
Appendix E, printed p. 2614: Lemma 5 (catalogue item `KG11-32`).
-/

import Papers.KamenicaGentzkow2011.SenderBenefit
import Papers.KamenicaGentzkow2011.ConcaveClosure
import Papers.KamenicaGentzkow2011.InducedBeliefs

universe w

namespace Papers.KamenicaGentzkow2011

variable {A Ω : Type*} [TopologicalSpace A] [CompactSpace A] [Fintype Ω]

namespace Environment.EquilibriumActionRule

variable {E : Environment A Ω}

/-- **Assumption 1** (catalogue item `KG11-22`): no action `a` has both
`ahat.senderUtilityAtBelief μ ≤ ∑ ω, μ ω * E.v a ω` at every belief `μ` and, at some belief `μ`
with `a ≠ ahat.toFun μ`, `ahat.senderUtilityAtBelief μ = ∑ ω, μ ω * E.v a ω`.

The printed sentence this renders is transcribed at one host: the entry `KG11-22` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `— (definiens) —` row (CLAUDE.md §2.10,
the durable-prose contract, rule 1). -/
def Assumption1 (ahat : E.EquilibriumActionRule) : Prop :=
  ¬ ∃ a : A,
    (∀ μ : stdSimplex ℝ Ω, ahat.senderUtilityAtBelief μ ≤ ∑ ω, (μ : Ω → ℝ) ω * E.v a ω) ∧
      ∃ μ : stdSimplex ℝ Ω, a ≠ ahat.toFun μ ∧
        ahat.senderUtilityAtBelief μ = ∑ ω, (μ : Ω → ℝ) ω * E.v a ω

/-- **An induced dominant action** (catalogue item `KG11-30`): at every belief `μ`,
`ahat.senderUtilityAtBelief μ ≤ ∑ ω, E.v a ω * μ ω`.

The printed sentence this renders is transcribed at one host: the entry `KG11-30` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `IsInducedDominant` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
def IsInducedDominant (ahat : E.EquilibriumActionRule) (a : A) : Prop :=
  ∀ μ : stdSimplex ℝ Ω, ahat.senderUtilityAtBelief μ ≤ ∑ ω, E.v a ω * (μ : Ω → ℝ) ω

/-- **A strictly induced dominant action** (catalogue item `KG11-30`): at every belief `μ` with
`a ≠ ahat.toFun μ`, `ahat.senderUtilityAtBelief μ < ∑ ω, E.v a ω * μ ω`.

The printed sentence this renders is transcribed at one host: the entry `KG11-30` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `IsStrictlyInducedDominant`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
def IsStrictlyInducedDominant (ahat : E.EquilibriumActionRule) (a : A) : Prop :=
  ∀ μ : stdSimplex ℝ Ω, a ≠ ahat.toFun μ →
    ahat.senderUtilityAtBelief μ < ∑ ω, E.v a ω * (μ : Ω → ℝ) ω

/-- **A weakly but not strictly dominant (wnsd) action** (catalogue item `KG11-30`): `a` is
induced dominant, and some belief `μ` with `a ≠ ahat.toFun μ` has
`ahat.senderUtilityAtBelief μ = ∑ ω, E.v a ω * μ ω`.

The printed sentence this renders is transcribed at one host: the entry `KG11-30` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `IsWeaklyButNotStrictlyDominant`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
def IsWeaklyButNotStrictlyDominant (ahat : E.EquilibriumActionRule) (a : A) : Prop :=
  ahat.IsInducedDominant a ∧
    ∃ μ : stdSimplex ℝ Ω, a ≠ ahat.toFun μ ∧
      ahat.senderUtilityAtBelief μ = ∑ ω, E.v a ω * (μ : Ω → ℝ) ω

-- (Internal helper, not a book item.)
theorem aux_sum_v_mul_eq_sum_mul_v (a : A) (ν : stdSimplex ℝ Ω) :
    ∑ ω, E.v a ω * (ν : Ω → ℝ) ω = ∑ ω, (ν : Ω → ℝ) ω * E.v a ω :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

-- (Internal helper, not a book item.)
theorem aux_isStrictlyInducedDominant_of_isInducedDominant (ahat : E.EquilibriumActionRule)
    (h1 : ahat.Assumption1) {a : A} (hdom : ahat.IsInducedDominant a) :
    ahat.IsStrictlyInducedDominant a := by
  intro μ' hne
  refine lt_of_le_of_ne (hdom μ') fun heq => h1 ⟨a, fun ν => ?_, μ', hne, ?_⟩
  · rw [← aux_sum_v_mul_eq_sum_mul_v]
    exact hdom ν
  · rw [← aux_sum_v_mul_eq_sum_mul_v]
    exact heq

-- (Internal helper, not a book item.)
theorem aux_isInducedDominant_of_preferenceIsDiscreteAt (ahat : E.EquilibriumActionRule)
    (μ : stdSimplex ℝ Ω) (hint : (μ : Ω → ℝ) ∈ intrinsicInterior ℝ (stdSimplex ℝ Ω))
    (π : Signal.{_, w} Ω) (hπ : ahat.IsOptimal π) (hμ : π.InducesBelief E.prior μ)
    (hdisc : ahat.PreferenceIsDiscreteAt μ) :
    ahat.IsInducedDominant (ahat.toFun μ) := by
  by_contra hnot
  let E' : Environment A Ω :=
    { E with prior := (μ : Ω → ℝ), prior_mem_intrinsicInterior := hint }
  let ahat' : E'.EquilibriumActionRule := ⟨ahat.toFun, ahat.mem_equilibriumActions⟩
  have hshare : ahat'.ExistsInformationSenderWouldShare := by
    unfold IsInducedDominant at hnot
    push Not at hnot
    obtain ⟨ν, hν⟩ := hnot
    refine ⟨ν, ?_⟩
    change ahat.senderUtilityAtBelief ν > ∑ ω, (ν : Ω → ℝ) ω * E.v (ahat.toFun μ) ω
    rw [← aux_sum_v_mul_eq_sum_mul_v]
    exact hν
  have hgt : ahat.concaveClosure μ > ahat.senderUtilityAtBelief μ :=
    (benefitsFromPersuasion_iff_concaveClosure_gt.{w} ahat').1
      (benefitsFromPersuasion_of_existsInformationSenderWouldShare_of_preferenceIsDiscreteAt.{w}
        ahat' hshare hdisc)
  exact hgt.ne' (concaveClosure_eq_senderUtilityAtBelief_of_inducesBelief ahat π hπ μ hμ)

/-- **Lemma 4** (catalogue item `KG11-31`): under Assumption 1, at a belief `μ` in the intrinsic
interior of `stdSimplex ℝ Ω` induced by the optimal signal `π`, Receiver's preference is not
discrete at `μ`, or the action `ahat.toFun μ` is strictly induced dominant.

The printed sentence this renders is transcribed at one host: the entry `KG11-31` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `— (conclusion) —` row (CLAUDE.md §2.10,
the durable-prose contract, rule 1).

* ‡₁, at the `hint` row of the entry `KG11-31` — *interior*, said of the belief `μ`, is rendered
  at `intrinsicInterior ℝ (stdSimplex ℝ Ω)`; not taken: the interior of `stdSimplex ℝ Ω` in
  `Ω → ℝ`, and the interior of `Δ(Ω)` in its own subspace topology.
* ‡₂, at the `— (conclusion) —` row of the entry `KG11-31` — *either … or* is rendered at the
  inclusive `∨`; not taken: the exclusive reading, Mathlib's `Xor`. -/
theorem not_preferenceIsDiscreteAt_or_isStrictlyInducedDominant (ahat : E.EquilibriumActionRule)
    (h1 : ahat.Assumption1) (μ : stdSimplex ℝ Ω)
    (hint : (μ : Ω → ℝ) ∈ intrinsicInterior ℝ (stdSimplex ℝ Ω))
    (π : Signal.{_, w} Ω) (hπ : ahat.IsOptimal π) (hμ : π.InducesBelief E.prior μ) :
    ¬ ahat.PreferenceIsDiscreteAt μ ∨ ahat.IsStrictlyInducedDominant (ahat.toFun μ) := by
  exact imp_iff_not_or.1 fun hdisc => aux_isStrictlyInducedDominant_of_isInducedDominant ahat h1
    (aux_isInducedDominant_of_preferenceIsDiscreteAt ahat μ hint π hπ hμ hdisc)

-- (Internal helper, not a book item.)
theorem aux_sum_mix_mul (x y g : Ω → ℝ) (ε : ℝ) :
    ∑ ω, (ε • x + (1 - ε) • y) ω * g ω = ε * ∑ ω, x ω * g ω + (1 - ε) * ∑ ω, y ω * g ω := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]

-- (Internal helper, not a book item.)
theorem aux_sum_prior_mul_eq_sum_marginal (π : Signal Ω) (f : Ω → ℝ) :
    ∑ ω, E.prior ω * f ω =
      ∑ s, (∑ ω, π.prob ω s * E.prior ω) * ∑ ω, π.posterior E.prior s ω * f ω := by
  have h : ∀ ω, E.prior ω * f ω = ∑ s, π.prob ω s * E.prior ω * f ω := fun ω => by
    rw [← Finset.sum_mul, ← Finset.sum_mul, (π.prob_mem_stdSimplex ω).2, one_mul]
  rw [Finset.sum_congr rfl fun ω _ => h ω, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [aux_prob_mul_prior π s ω, mul_assoc]

-- (Internal helper, not a book item.)
theorem aux_gain_pos_of_isOptimal (ahat : E.EquilibriumActionRule)
    (hbfp : BenefitsFromPersuasion.{w} ahat) (π : Signal.{_, w} Ω) (hπ : ahat.IsOptimal π) :
    0 < ahat.gain π := by
  obtain ⟨π₁, h₁⟩ := hbfp
  have hle : ahat.value π₁ ≤ ahat.value π :=
    (aux_isGreatest_range_value_of_isOptimal ahat π hπ).2 ⟨π₁, rfl⟩
  unfold gain at h₁ ⊢
  linarith

-- (Internal helper, not a book item.)
theorem aux_exists_realization_toFun_ne (ahat : E.EquilibriumActionRule)
    (hbfp : BenefitsFromPersuasion.{w} ahat) (π : Signal.{_, w} Ω) (hπ : ahat.IsOptimal π)
    (b₀ : A) :
    ∃ s, 0 < ∑ ω, π.prob ω s * E.prior ω ∧ ahat.toFun (π.posterior E.prior s) ≠ b₀ := by
  by_contra hcon
  push Not at hcon
  have hopt : b₀ ∈ E.optimalActions E.prior := by
    refine isMaxOn_univ_iff.mpr fun c => ?_
    rw [aux_sum_prior_mul_eq_sum_marginal π (E.u c),
      aux_sum_prior_mul_eq_sum_marginal π (E.u b₀)]
    refine Finset.sum_le_sum fun s _ => ?_
    rcases (aux_marginal_nonneg (E := E) π s).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ h.le
      have hmax := isMaxOn_univ_iff.mp
        (ahat.mem_equilibriumActions _ (aux_posterior_mem_stdSimplex π h)).1 c
      rwa [hcon s h] at hmax
  have hval : ahat.value π = ∑ ω, E.prior ω * E.v b₀ ω := by
    rw [aux_value_eq_sum_marginal, aux_sum_prior_mul_eq_sum_marginal π (E.v b₀)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rcases (aux_marginal_nonneg (E := E) π s).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · rw [hcon s h]
  have hdef : ∑ ω, E.prior ω * E.v b₀ ω ≤ ∑ ω, E.prior ω * E.v ahat.defaultAction ω :=
    isMaxOn_iff.mp (ahat.mem_equilibriumActions E.prior aux_prior_mem_stdSimplex).2 b₀ hopt
  have hgain := aux_gain_pos_of_isOptimal ahat hbfp π hπ
  unfold gain at hgain
  linarith

-- (Internal helper, not a book item.)
theorem aux_toFun_mix_eq_of_preferenceIsDiscreteAt (ahat : E.EquilibriumActionRule)
    {μ : stdSimplex ℝ Ω} (hdisc : ahat.PreferenceIsDiscreteAt μ) (μ' : stdSimplex ℝ Ω) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ahat.toFun (ε • (μ' : Ω → ℝ) + (1 - ε) • (μ : Ω → ℝ)) = ahat.toFun μ := by
  obtain ⟨ε₀, hε₀, hd⟩ := hdisc
  have hu' : ∀ c, ∑ ω, (μ' : Ω → ℝ) ω * E.u c ω ≤
      ∑ ω, (μ' : Ω → ℝ) ω * E.u (ahat.toFun μ') ω :=
    isMaxOn_univ_iff.mp (ahat.mem_equilibriumActions _ μ'.2).1
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ ω, (μ' : Ω → ℝ) ω * E.u (ahat.toFun μ') ω -
      ∑ ω, (μ' : Ω → ℝ) ω * E.u (ahat.toFun μ) ω := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ sub_nonneg.2 (hu' _)
  have hpos : 0 < D + 2 * ε₀ := by linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = ε₀ / (D + 2 * ε₀) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ div_pos hε₀ hpos
  have hε1 : ε < 1 := hε ▸ (div_lt_one hpos).2 (by linarith)
  have hεD : ε * (ε₀ + D) < ε₀ := by
    rw [hε, div_mul_eq_mul_div, div_lt_iff₀ hpos]
    nlinarith
  refine ⟨ε, hε0, hε1, ?_⟩
  have hmem : ε • (μ' : Ω → ℝ) + (1 - ε) • (μ : Ω → ℝ) ∈ stdSimplex ℝ Ω :=
    convex_stdSimplex ℝ Ω μ'.2 μ.2 hε0.le (sub_nonneg.2 hε1.le) (by ring)
  obtain ⟨b, hb⟩ : ∃ b : A, b = ahat.toFun (ε • (μ' : Ω → ℝ) + (1 - ε) • (μ : Ω → ℝ)) :=
    ⟨_, rfl⟩
  rw [← hb]
  by_contra hne
  have hbopt := isMaxOn_univ_iff.mp (ahat.mem_equilibriumActions _ hmem).1 (ahat.toFun μ)
  rw [← hb, aux_sum_mix_mul, aux_sum_mix_mul] at hbopt
  have h2 := mul_le_mul_of_nonneg_left (hu' b) hε0.le
  have h3 := mul_lt_mul_of_pos_left (hd b hne) (sub_pos.2 hε1)
  have key : ε * D = ε * ∑ ω, (μ' : Ω → ℝ) ω * E.u (ahat.toFun μ') ω -
      ε * ∑ ω, (μ' : Ω → ℝ) ω * E.u (ahat.toFun μ) ω := by
    rw [hD]
    ring
  nlinarith

-- (Internal helper, not a book item.)
theorem aux_not_preferenceIsDiscreteAt_of_senderUtilityAtBelief_lt
    (ahat : E.EquilibriumActionRule) (hbfp : BenefitsFromPersuasion.{w} ahat)
    (μ : stdSimplex ℝ Ω) (π : Signal.{_, w} Ω) (hπ : ahat.IsOptimal π)
    (hμ : π.InducesBelief E.prior μ)
    (ha : ∀ μ' : stdSimplex ℝ Ω, ahat.toFun μ ≠ ahat.toFun μ' →
      ∑ ω, (μ' : Ω → ℝ) ω * E.v (ahat.toFun μ) ω > ahat.senderUtilityAtBelief μ') :
    ¬ ahat.PreferenceIsDiscreteAt μ := by
  intro hdisc
  obtain ⟨sr, hsr, hpr⟩ := aux_exists_realization_of_inducesBelief hμ
  obtain ⟨sl, hsl, hne⟩ := aux_exists_realization_toFun_ne ahat hbfp π hπ (ahat.toFun μ)
  obtain ⟨μ', hμ'⟩ : ∃ μ' : stdSimplex ℝ Ω, (μ' : Ω → ℝ) = π.posterior E.prior sl :=
    ⟨⟨_, aux_posterior_mem_stdSimplex π hsl⟩, rfl⟩
  rw [← hμ'] at hne
  obtain ⟨ε, hε0, hε1, hmix⟩ := aux_toFun_mix_eq_of_preferenceIsDiscreteAt ahat hdisc μ'
  obtain ⟨μm, hm⟩ : ∃ μm : stdSimplex ℝ Ω,
      (μm : Ω → ℝ) = ε • (μ' : Ω → ℝ) + (1 - ε) • (μ : Ω → ℝ) :=
    ⟨⟨_, convex_stdSimplex ℝ Ω μ'.2 μ.2 hε0.le (sub_nonneg.2 hε1.le) (by ring)⟩, rfl⟩
  have hba : ahat.senderUtilityAtBelief μ' <
      ∑ ω, (μ' : Ω → ℝ) ω * E.v (ahat.toFun μ) ω :=
    ha μ' hne.symm
  have hvm : ahat.senderUtilityAtBelief μm =
      ε * ∑ ω, (μ' : Ω → ℝ) ω * E.v (ahat.toFun μ) ω +
        (1 - ε) * ahat.senderUtilityAtBelief μ := by
    unfold senderUtilityAtBelief
    rw [hm, hmix, aux_sum_mix_mul]
  have hlt : ε * ahat.senderUtilityAtBelief μ' + (1 - ε) * ahat.senderUtilityAtBelief μ <
      ahat.senderUtilityAtBelief μm := by
    rw [hvm]
    linarith [mul_lt_mul_of_pos_left hba hε0]
  obtain ⟨π', hgt⟩ := aux_exists_value_gt_of_lt_senderUtilityAtBelief_mix ahat π hsl hsr
    hμ'.symm hpr ⟨hε0.le, hε1.le⟩ hm hlt
  exact hπ ⟨π', ne_of_apply_ne ahat.value (ne_of_gt hgt), hgt⟩

/-- **Lemma 5** (catalogue item `KG11-32`): if Sender benefits from persuasion, then at a belief
`μ` in the intrinsic interior of `stdSimplex ℝ Ω` induced by the optimal signal `π`, at which the
action `ahat.toFun μ` is strictly induced dominant, Receiver's preference is not discrete at `μ`.

The printed sentence this renders is transcribed at one host: the entry `KG11-32` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `— (conclusion) —` row (CLAUDE.md §2.10,
the durable-prose contract, rule 1).

* ‡₁, at the `hint` row of the entry `KG11-32` — *interior*, said of the belief `μ`, is rendered
  at `intrinsicInterior ℝ (stdSimplex ℝ Ω)`; not taken: the interior of `stdSimplex ℝ Ω` in
  `Ω → ℝ`, and the interior of `Δ(Ω)` in its own subspace topology. -/
theorem not_preferenceIsDiscreteAt_of_isStrictlyInducedDominant (ahat : E.EquilibriumActionRule)
    (hbfp : BenefitsFromPersuasion.{w} ahat) (μ : stdSimplex ℝ Ω)
    (hint : (μ : Ω → ℝ) ∈ intrinsicInterior ℝ (stdSimplex ℝ Ω))
    (π : Signal.{_, w} Ω) (hπ : ahat.IsOptimal π) (hμ : π.InducesBelief E.prior μ)
    (hsd : ahat.IsStrictlyInducedDominant (ahat.toFun μ)) :
    ¬ ahat.PreferenceIsDiscreteAt μ := by
  refine aux_not_preferenceIsDiscreteAt_of_senderUtilityAtBelief_lt ahat hbfp μ π hπ hμ
    fun μ' hne => ?_
  have hsd' := hsd μ' hne
  rwa [aux_sum_v_mul_eq_sum_mul_v] at hsd'

end Environment.EquilibriumActionRule

end Papers.KamenicaGentzkow2011
