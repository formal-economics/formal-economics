/-
Kamenica & Gentzkow (2011), "Bayesian Persuasion" — full reference in `papers/README.md`.
Section I.A ("Setup"), printed p. 2594: the value of a signal, the gain from a signal, Sender
benefiting from persuasion, and an optimal signal (catalogue item `KG11-05`). Section I.B
("Simplifying the Problem"), printed p. 2595: Sender's expected utility `v̂` at a belief both
players hold (catalogue item `KG11-07`), a straightforward signal (catalogue item `KG11-08`), and
Proposition 1 (catalogue item `KG11-09`), whose proof the paper prints in Appendix A, printed
p. 2610.
-/

import Papers.KamenicaGentzkow2011.Posteriors
import Papers.KamenicaGentzkow2011.Constructions
import Mathlib.Data.List.TFAE

universe w

namespace Papers.KamenicaGentzkow2011

variable {A Ω : Type*} [TopologicalSpace A] [CompactSpace A] [Fintype Ω]

namespace Environment.EquilibriumActionRule

variable {E : Environment A Ω}

/-- **The value of a signal** (catalogue item `KG11-05`): Sender's expected utility from the
signal `π` when Receiver takes, at every realization `s`, her equilibrium action
`ahat.toFun (π.posterior E.prior s)` at the posterior.

The printed sentence this renders is transcribed at one host: the entry `KG11-05` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `value` `— (definiens) —` row (CLAUDE.md
§2.10, the durable-prose contract, rule 1). -/
noncomputable def value (ahat : E.EquilibriumActionRule) (π : Signal Ω) : ℝ :=
  E.senderExpectedUtility π (fun s => ahat.toFun (π.posterior E.prior s))

/-- **The gain from a signal** (catalogue item `KG11-05`): the value of `π` minus the
expectation, under the prior `E.prior`, of Sender's utility at the default action.

The printed sentence this renders is transcribed at one host: the entry `KG11-05` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `gain` `— (definiens) —` row (CLAUDE.md
§2.10, the durable-prose contract, rule 1). -/
noncomputable def gain (ahat : E.EquilibriumActionRule) (π : Signal Ω) : ℝ :=
  ahat.value π - ∑ ω, E.prior ω * E.v ahat.defaultAction ω

/-- **Sender benefits from persuasion** (catalogue item `KG11-05`): some signal has a strictly
positive gain.

The printed sentence this renders is transcribed at one host: the entry `KG11-05` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `BenefitsFromPersuasion`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
def BenefitsFromPersuasion (ahat : E.EquilibriumActionRule) : Prop :=
  ∃ π : Signal.{_, w} Ω, 0 < ahat.gain π

/-- **An optimal signal** (catalogue item `KG11-05`): no signal other than `π` has a higher
value than `π`.

The printed sentence this renders is transcribed at one host: the entry `KG11-05` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `IsOptimal` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
def IsOptimal (ahat : E.EquilibriumActionRule) (π : Signal Ω) : Prop :=
  ¬ ∃ π' : Signal Ω, π' ≠ π ∧ ahat.value π < ahat.value π'

/-- **Sender's expected utility at a belief both players hold** (catalogue item `KG11-07`): the
paper's `v̂(μ)`, the expectation under the belief `μ` of Sender's utility at Receiver's
equilibrium action `ahat.toFun μ` at `μ`.

The printed sentence this renders is transcribed at one host: the entry `KG11-07` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `senderUtilityAtBelief`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

* ‡₁, at the `μ` row — the belief `μ` ranges over `Δ(Ω)`; not taken: `int(Δ(Ω))`, and every
  `μ : Ω → ℝ`.
* `Δ(Ω)` is election ‡₄ of the entry `KG11-01`, disclosed at that entry's
  `prior_mem_intrinsicInterior` row. -/
def senderUtilityAtBelief (ahat : E.EquilibriumActionRule) (μ : stdSimplex ℝ Ω) : ℝ :=
  ∑ ω, (μ : Ω → ℝ) ω * E.v (ahat.toFun μ) ω

/-- **A straightforward signal** (catalogue item `KG11-08`): the signal `π`, whose realization
space is carried into `A` by the embedding `ι`, is straightforward when, at every realization `s`
of positive probability, Receiver's equilibrium action `ahat.toFun (π.posterior E.prior s)` at the
posterior is the action `ι s`.

The printed sentences this renders are transcribed at one host: the entry `KG11-08` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `IsStraightforward` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

* ‡₁, at that row — Receiver's equilibrium action at a realization is the action the rule
  `ahat` takes at its posterior; not taken: the action that the Receiver strategy of some
  equilibrium takes there, and the action that the Receiver strategy of every equilibrium takes
  there.
* ‡₂, at that row — the condition is imposed at every realization of positive probability; not
  taken: at every realization.
* ‡₃, at the `ι` row — the realization space is carried into `A` by an embedding `ι` that the
  caller supplies; not taken: the realization space a subset of `A` with each realization the
  action it is, and some embedding of the realization space into `A` under which the condition
  holds. -/
def IsStraightforward (ahat : E.EquilibriumActionRule) (π : Signal Ω) (ι : π.S ↪ A) : Prop :=
  ∀ s, 0 < ∑ ω, π.prob ω s * E.prior ω → ahat.toFun (π.posterior E.prior s) = ι s

-- (Internal helper, not a book item.)
theorem aux_value_eq_sum (ahat : E.EquilibriumActionRule) (π : Signal Ω) :
    ahat.value π = ∑ s, ∑ ω, π.prob ω s * E.prior ω *
      E.v (ahat.toFun (π.posterior E.prior s)) ω := by
  simp only [value, senderExpectedUtility, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun ω _ => ?_
  ring

-- (Internal helper, not a book item.)
theorem aux_value_eq_sum_marginal (ahat : E.EquilibriumActionRule) (π : Signal Ω) :
    ahat.value π = ∑ s, (∑ ω, π.prob ω s * E.prior ω) *
      ∑ ω, π.posterior E.prior s ω * E.v (ahat.toFun (π.posterior E.prior s)) ω := by
  rw [aux_value_eq_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [aux_prob_mul_prior π s ω, mul_assoc]

open Classical in
-- (Internal helper, not a book item.)
theorem aux_value_mergedSignal (ahat : E.EquilibriumActionRule) (π : Signal.{_, w} Ω)
    {s₁ s₂ : π.S} (h : s₁ ≠ s₂)
    (hkey : ∑ ω, (π.prob ω s₁ + π.prob ω s₂) * E.prior ω * E.v (ahat.toFun
        ((mergedSignal π h).posterior E.prior (⟨s₁, h⟩ : {s : π.S // s ≠ s₂}))) ω =
      ∑ ω, π.prob ω s₁ * E.prior ω * E.v (ahat.toFun (π.posterior E.prior s₁)) ω +
        ∑ ω, π.prob ω s₂ * E.prior ω * E.v (ahat.toFun (π.posterior E.prior s₂)) ω) :
    ahat.value (mergedSignal π h) = ahat.value π := by
  let T : π.S → ℝ := fun s =>
    ∑ ω, π.prob ω s * E.prior ω * E.v (ahat.toFun (π.posterior E.prior s)) ω
  have hterm : ∀ t : {s : π.S // s ≠ s₂}, ∑ ω, (mergedSignal π h).prob ω t * E.prior ω *
      E.v (ahat.toFun ((mergedSignal π h).posterior E.prior t)) ω =
      T t + if (t : π.S) = s₁ then T s₂ else 0 := by
    intro t
    by_cases ht : (t : π.S) = s₁
    · obtain ⟨t, ht'⟩ := t
      simp only at ht
      subst ht
      rw [if_pos rfl]
      simp only [aux_mergedSignal_prob]
      exact hkey
    · rw [if_neg ht, add_zero]
      have hprob : ∀ ω, (mergedSignal π h).prob ω t = π.prob ω t := fun ω => by
        rw [aux_mergedSignal_prob, if_neg ht, add_zero]
      have hpost : (mergedSignal π h).posterior E.prior t = π.posterior E.prior t := by
        funext ω
        simp only [Signal.posterior, hprob]
      simp only [hprob, hpost, T]
  have hL : ∑ t : (mergedSignal π h).S, ∑ ω, (mergedSignal π h).prob ω t * E.prior ω *
      E.v (ahat.toFun ((mergedSignal π h).posterior E.prior t)) ω =
      ∑ t : {s : π.S // s ≠ s₂}, (T t + if (t : π.S) = s₁ then T s₂ else 0) :=
    Fintype.sum_equiv (Equiv.refl _) _ _ hterm
  rw [aux_value_eq_sum, aux_value_eq_sum, Fintype.sum_eq_add_sum_subtype_ne _ s₂, hL,
    Finset.sum_add_distrib, Fintype.sum_eq_single (⟨s₁, h⟩ : {s : π.S // s ≠ s₂})
      (fun t ht => if_neg fun h' => ht (Subtype.ext h')), if_pos rfl, add_comm]

-- (Internal helper, not a book item.)
theorem aux_value_mergedSignal_of_marginal_eq_zero (ahat : E.EquilibriumActionRule)
    (π : Signal.{_, w} Ω) {s₁ s₂ : π.S} (h : s₁ ≠ s₂)
    (h₂ : ∑ ω, π.prob ω s₂ * E.prior ω = 0) :
    ahat.value (mergedSignal π h) = ahat.value π := by
  classical
  have hz : ∀ ω, π.prob ω s₂ * E.prior ω = 0 := fun ω =>
    (Finset.sum_eq_zero_iff_of_nonneg fun ω _ =>
      mul_nonneg ((π.prob_mem_stdSimplex ω).1 s₂) (aux_prior_nonneg ω)).mp h₂ ω
      (Finset.mem_univ ω)
  have hprob' : ∀ ω, (mergedSignal π h).prob ω (⟨s₁, h⟩ : {s : π.S // s ≠ s₂}) =
      π.prob ω s₁ + π.prob ω s₂ := fun ω => by
    rw [aux_mergedSignal_prob, if_pos rfl]
  have hpost : (mergedSignal π h).posterior E.prior (⟨s₁, h⟩ : {s : π.S // s ≠ s₂}) =
      π.posterior E.prior s₁ := by
    funext ω
    simp only [Signal.posterior, hprob', add_mul, hz, add_zero]
  refine aux_value_mergedSignal ahat π h ?_
  rw [hpost]
  simp only [add_mul, hz, add_zero, zero_mul, Finset.sum_const_zero]

-- (Internal helper, not a book item.)
theorem aux_value_mergedSignal_of_action_eq (ahat : E.EquilibriumActionRule)
    (π : Signal.{_, w} Ω) {s₁ s₂ : π.S} (h : s₁ ≠ s₂)
    (h₁ : 0 < ∑ ω, π.prob ω s₁ * E.prior ω) (h₂ : 0 < ∑ ω, π.prob ω s₂ * E.prior ω)
    (hf : ahat.toFun (π.posterior E.prior s₁) = ahat.toFun (π.posterior E.prior s₂)) :
    ahat.value (mergedSignal π h) = ahat.value π := by
  classical
  refine aux_value_mergedSignal ahat π h ?_
  have hprob' : ∀ ω, (mergedSignal π h).prob ω (⟨s₁, h⟩ : {s : π.S // s ≠ s₂}) =
      π.prob ω s₁ + π.prob ω s₂ := fun ω => by
    rw [aux_mergedSignal_prob, if_pos rfl]
  obtain ⟨μ', hμ'⟩ : ∃ μ', μ' = (mergedSignal π h).posterior E.prior
      (⟨s₁, h⟩ : {s : π.S // s ≠ s₂}) := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P', P' = ∑ ω, (π.prob ω s₁ + π.prob ω s₂) * E.prior ω := ⟨_, rfl⟩
  have hP'pos : 0 < P' := by
    rw [hP']
    simp only [add_mul, Finset.sum_add_distrib]
    linarith
  have hA3 : ∀ ω, (π.prob ω s₁ + π.prob ω s₂) * E.prior ω = P' * μ' ω := fun ω => by
    rw [hP', hμ', ← hprob' ω]
    simp only [← hprob']
    exact aux_prob_mul_prior _ _ ω
  have hμ'mem : μ' ∈ stdSimplex ℝ Ω := by
    rw [hμ']
    refine aux_posterior_mem_stdSimplex _ ?_
    simp only [hprob']
    rw [← hP']
    exact hP'pos
  have hb₁ : ahat.toFun (π.posterior E.prior s₁) ∈
      E.equilibriumActions (π.posterior E.prior s₁) :=
    ahat.mem_equilibriumActions _ (aux_posterior_mem_stdSimplex π h₁)
  have hb₂ : ahat.toFun (π.posterior E.prior s₁) ∈
      E.equilibriumActions (π.posterior E.prior s₂) := by
    rw [hf]
    exact ahat.mem_equilibriumActions _ (aux_posterior_mem_stdSimplex π h₂)
  have hbμ' : ahat.toFun (π.posterior E.prior s₁) ∈ E.equilibriumActions μ' := by
    refine aux_mem_equilibriumActions_of_mix hP'pos h₁ h₂ (fun ω => ?_) hb₁ hb₂
    rw [← hA3 ω, add_mul, aux_prob_mul_prior π s₁ ω, aux_prob_mul_prior π s₂ ω]
  have heq := aux_sum_v_eq_of_mem_equilibriumActions
    (ahat.mem_equilibriumActions _ hμ'mem) hbμ'
  rw [← hμ']
  calc ∑ ω, (π.prob ω s₁ + π.prob ω s₂) * E.prior ω * E.v (ahat.toFun μ') ω
      = P' * ∑ ω, μ' ω * E.v (ahat.toFun μ') ω := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [hA3 ω, mul_assoc]
    _ = P' * ∑ ω, μ' ω * E.v (ahat.toFun (π.posterior E.prior s₁)) ω := by rw [heq]
    _ = ∑ ω, (π.prob ω s₁ + π.prob ω s₂) * E.prior ω *
          E.v (ahat.toFun (π.posterior E.prior s₁)) ω := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [hA3 ω, mul_assoc]
    _ = _ := by
        rw [← hf]
        simp only [add_mul, Finset.sum_add_distrib]

-- (Internal helper, not a book item.)
theorem aux_exists_straightforward (ahat : E.EquilibriumActionRule) (n : ℕ) :
    ∀ π : Signal.{_, w} Ω, Fintype.card π.S = n → ∃ (π' : Signal.{_, w} Ω) (ι : π'.S ↪ A),
      ahat.IsStraightforward π' ι ∧ ahat.value π' = ahat.value π := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro π hn
  by_cases hm : ∃ s₁ s₂ : π.S, s₁ ≠ s₂ ∧ (∑ ω, π.prob ω s₂ * E.prior ω = 0 ∨
      (0 < ∑ ω, π.prob ω s₁ * E.prior ω ∧ 0 < ∑ ω, π.prob ω s₂ * E.prior ω ∧
        ahat.toFun (π.posterior E.prior s₁) = ahat.toFun (π.posterior E.prior s₂)))
  · obtain ⟨s₁, s₂, h, hcase⟩ := hm
    obtain ⟨π', ι, hsf, hval⟩ :=
      ih _ ((aux_card_mergedSignal π h).trans_eq hn) (mergedSignal π h) rfl
    refine ⟨π', ι, hsf, hval.trans ?_⟩
    rcases hcase with h0 | ⟨h₁, h₂, hf⟩
    · exact aux_value_mergedSignal_of_marginal_eq_zero ahat π h h0
    · exact aux_value_mergedSignal_of_action_eq ahat π h h₁ h₂ hf
  · have hpos : ∀ s, 0 < ∑ ω, π.prob ω s * E.prior ω := by
      intro s
      refine (aux_marginal_nonneg π s).lt_of_ne fun h0 => ?_
      have hsum := aux_sum_marginal (E := E) π
      rw [Fintype.sum_eq_single s fun s' hs' => absurd ⟨s', s, hs', Or.inl h0.symm⟩ hm,
        ← h0] at hsum
      exact zero_ne_one hsum
    have hinj : Function.Injective fun s => ahat.toFun (π.posterior E.prior s) := by
      intro s₁ s₂ hf
      by_contra hne
      exact hm ⟨s₁, s₂, hne, Or.inr ⟨hpos s₁, hpos s₂, hf⟩⟩
    exact ⟨π, ⟨_, hinj⟩, fun s _ => rfl, rfl⟩

-- (Internal helper, not a book item.)
theorem aux_exists_family_of_signal (ahat : E.EquilibriumActionRule) (π : Signal Ω) :
    ∃ g : π.S → stdSimplex ℝ Ω,
      (∀ s, 0 < ∑ ω, π.prob ω s * E.prior ω → (g s : Ω → ℝ) = π.posterior E.prior s) ∧
      (∀ ω, ∑ s, (∑ ω', π.prob ω' s * E.prior ω') * (g s : Ω → ℝ) ω = E.prior ω) ∧
      ahat.value π = ∑ s, (∑ ω, π.prob ω s * E.prior ω) * ahat.senderUtilityAtBelief (g s) := by
  let g : π.S → stdSimplex ℝ Ω := fun s =>
    if hs : 0 < ∑ ω, π.prob ω s * E.prior ω then
      ⟨π.posterior E.prior s, aux_posterior_mem_stdSimplex π hs⟩
    else ⟨E.prior, aux_prior_mem_stdSimplex⟩
  have hzero : ∀ s, ¬ 0 < ∑ ω, π.prob ω s * E.prior ω → ∑ ω, π.prob ω s * E.prior ω = 0 :=
    fun s hs => le_antisymm (not_lt.mp hs) (aux_marginal_nonneg π s)
  have hg : ∀ s ω, (∑ ω', π.prob ω' s * E.prior ω') * (g s : Ω → ℝ) ω =
      π.prob ω s * E.prior ω := by
    intro s ω
    by_cases hs : 0 < ∑ ω, π.prob ω s * E.prior ω
    · simp only [g, dif_pos hs]
      exact (aux_prob_mul_prior π s ω).symm
    · rw [aux_prob_mul_prior π s ω, hzero s hs, zero_mul, zero_mul]
  refine ⟨g, fun s hs => ?_, fun ω => ?_, ?_⟩
  · simp only [g, dif_pos hs]
    rfl
  · simp only [hg]
    rw [← Finset.sum_mul, (π.prob_mem_stdSimplex ω).2, one_mul]
  · rw [aux_value_eq_sum_marginal]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : 0 < ∑ ω, π.prob ω s * E.prior ω
    · simp only [g, dif_pos hs]
      rfl
    · rw [hzero s hs, zero_mul, zero_mul]

-- (Internal helper, not a book item.)
theorem aux_exists_bayesPlausible (ahat : E.EquilibriumActionRule) (π : Signal Ω) :
    ∃ τ : DistributionOfPosteriors Ω, IsBayesPlausible E.prior τ ∧
      ∑' μ : τ.support, (τ μ).toReal * ahat.senderUtilityAtBelief μ = ahat.value π := by
  obtain ⟨g, -, hbp, hval⟩ := aux_exists_family_of_signal ahat π
  refine ⟨pmfOfFamily (fun s => ∑ ω, π.prob ω s * E.prior ω) (aux_marginal_nonneg π)
    (aux_sum_marginal π) g, ?_, ?_⟩
  · refine (aux_tsum_pmfOfFamily (fun s => ∑ ω, π.prob ω s * E.prior ω)
      (aux_marginal_nonneg π) (aux_sum_marginal π) g (fun μ => (μ : Ω → ℝ))).trans ?_
    funext ω
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact hbp ω
  · have h := aux_tsum_pmfOfFamily (fun s => ∑ ω, π.prob ω s * E.prior ω)
      (aux_marginal_nonneg π) (aux_sum_marginal π) g ahat.senderUtilityAtBelief
    simp only [smul_eq_mul] at h
    rw [h, hval]

-- (Internal helper, not a book item.)
theorem aux_senderUtilityAtBelief_bound (ahat : E.EquilibriumActionRule) :
    ∃ C, ∀ μ : stdSimplex ℝ Ω, |ahat.senderUtilityAtBelief μ| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_pi fun ω => E.continuous_v ω).continuousOn
  refine ⟨C, fun μ => ?_⟩
  have hvb : ∀ ω, |E.v (ahat.toFun μ) ω| ≤ C := fun ω => by
    have h := (norm_le_pi_norm (fun ω => E.v (ahat.toFun μ) ω) ω).trans
      (hC _ (Set.mem_univ _))
    rwa [Real.norm_eq_abs] at h
  calc |ahat.senderUtilityAtBelief μ|
      ≤ ∑ ω, |(μ : Ω → ℝ) ω * E.v (ahat.toFun μ) ω| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω, (μ : Ω → ℝ) ω * C := by
        refine Finset.sum_le_sum fun ω _ => ?_
        rw [abs_mul, abs_of_nonneg (stdSimplex.zero_le μ ω)]
        exact mul_le_mul_of_nonneg_left (hvb ω) (stdSimplex.zero_le μ ω)
    _ = C := by rw [← Finset.sum_mul, stdSimplex.sum_eq_one, one_mul]

-- (Internal helper, not a book item.)
theorem aux_value_signalOfFamily (ahat : E.EquilibriumActionRule) {n : ℕ} (c : Fin n → ℝ)
    (μ : Fin n → stdSimplex ℝ Ω) (hc0 : ∀ j, 0 ≤ c j) (hc1 : ∑ j, c j = 1)
    (hbp : ∀ ω, ∑ j, c j * (μ j : Ω → ℝ) ω = E.prior ω) :
    ahat.value (signalOfFamily c μ hc0 hc1 hbp : Signal.{_, w} Ω) =
      ∑ j, c j * ahat.senderUtilityAtBelief (μ j) := by
  set π : Signal.{_, w} Ω := signalOfFamily c μ hc0 hc1 hbp with hπ
  have hpp : ∀ ω (j : ULift.{w} (Fin n)), π.prob ω j * E.prior ω =
      c j.down * (μ j.down : Ω → ℝ) ω := by
    intro ω j
    change (if E.prior ω = 0 then c j.down
      else c j.down * (μ j.down : Ω → ℝ) ω / E.prior ω) * E.prior ω = _
    split_ifs with h
    · rw [h, mul_zero]
      have h' := hbp ω
      rw [h] at h'
      exact ((Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (hc0 i) (stdSimplex.zero_le _ ω)).mp h' j.down (Finset.mem_univ _)).symm
    · rw [div_mul_cancel₀ _ h]
  have hP : ∀ j : ULift.{w} (Fin n), ∑ ω, π.prob ω j * E.prior ω = c j.down := by
    intro j
    simp only [hpp]
    rw [← Finset.mul_sum, stdSimplex.sum_eq_one, mul_one]
  rw [aux_value_eq_sum]
  refine Fintype.sum_equiv Equiv.ulift _ _ fun j => ?_
  change _ = c j.down * ahat.senderUtilityAtBelief (μ j.down)
  simp only [hpp]
  by_cases hcj : c j.down = 0
  · simp only [hcj, zero_mul, Finset.sum_const_zero]
  · have hpost : π.posterior E.prior j = μ j.down := by
      funext ω
      simp only [Signal.posterior, hpp]
      rw [← Finset.mul_sum, stdSimplex.sum_eq_one, mul_one]
      exact mul_div_cancel_left₀ _ hcj
    rw [hpost, senderUtilityAtBelief, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_assoc]

-- (Internal helper, not a book item.)
theorem aux_exists_signal_of_bayesPlausible (ahat : E.EquilibriumActionRule)
    (τ : DistributionOfPosteriors Ω) (hbp : IsBayesPlausible E.prior τ) (vStar : ℝ)
    (hv : ∑' μ : τ.support, (τ μ).toReal * ahat.senderUtilityAtBelief μ = vStar) :
    ∃ π : Signal.{_, w} Ω, ahat.value π = vStar := by
  have hwt_pos : ∀ μ : τ.support, 0 < (τ μ).toReal := fun μ =>
    ENNReal.toReal_pos ((τ.mem_support_iff μ).1 μ.2) (τ.apply_ne_top μ)
  have hwt : HasSum (fun μ : τ.support => (τ μ).toReal) 1 := by
    have hs : HasSum (fun μ => (τ μ).toReal) 1 := by
      have h := (ENNReal.summable_toReal τ.tsum_coe_ne_top).hasSum
      rwa [← ENNReal.tsum_toReal_eq τ.apply_ne_top, τ.tsum_coe, ENNReal.toReal_one] at h
    refine (hasSum_subtype_iff_of_support_subset fun μ hμ => ?_).mpr hs
    exact (τ.mem_support_iff μ).2 fun h0 => hμ (by simp [h0])
  have hvec : HasSum (fun μ : τ.support => (τ μ).toReal • ((μ : stdSimplex ℝ Ω) : Ω → ℝ))
      E.prior := by
    have hs : Summable (fun μ : τ.support =>
        (τ μ).toReal • ((μ : stdSimplex ℝ Ω) : Ω → ℝ)) := by
      refine Pi.summable.mpr fun ω => ?_
      refine Summable.of_nonneg_of_le (fun μ => ?_) (fun μ => ?_) hwt.summable
      · exact mul_nonneg ENNReal.toReal_nonneg ((μ : stdSimplex ℝ Ω).2.1 ω)
      · exact mul_le_of_le_one_right ENNReal.toReal_nonneg
          (mem_Icc_of_mem_stdSimplex (μ : stdSimplex ℝ Ω).2 ω).2
    have h := hs.hasSum
    rwa [hbp] at h
  obtain ⟨C, hC⟩ := aux_senderUtilityAtBelief_bound ahat
  have hval : HasSum (fun μ : τ.support => (τ μ).toReal * ahat.senderUtilityAtBelief μ)
      vStar := by
    have hs : Summable (fun μ : τ.support => (τ μ).toReal * ahat.senderUtilityAtBelief μ) :=
      Summable.of_norm_bounded (hwt.summable.mul_left C) fun μ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, mul_comm C]
        exact mul_le_mul_of_nonneg_left (hC μ) ENNReal.toReal_nonneg
    have h := hs.hasSum
    rwa [hv] at h
  have hq : HasSum (fun μ : τ.support => (τ μ).toReal •
      (((μ : stdSimplex ℝ Ω) : Ω → ℝ), ahat.senderUtilityAtBelief μ, (1 : ℝ)))
      (E.prior, vStar, (1 : ℝ)) := by
    have h := hvec.prodMk (hval.prodMk hwt)
    refine h.congr_fun fun μ => ?_
    simp only [Prod.smul_mk, smul_eq_mul, mul_one]
  obtain ⟨n, c, x, hc, hsum⟩ := aux_exists_fin_sum_smul_eq_of_hasSum hwt_pos hq
  have h1 : ∑ j, c j = 1 := by
    have h := congrArg (fun p => p.2.2) hsum
    simpa [Prod.snd_sum] using h
  have h2 : ∀ ω, ∑ j, c j * ((x j : stdSimplex ℝ Ω) : Ω → ℝ) ω = E.prior ω := by
    intro ω
    have h := congrArg (fun p => p.1 ω) hsum
    simpa [Prod.fst_sum, Finset.sum_apply] using h
  have h3 : ∑ j, c j * ahat.senderUtilityAtBelief (x j) = vStar := by
    have h := congrArg (fun p => p.2.1) hsum
    simpa [Prod.snd_sum, Prod.fst_sum] using h
  refine ⟨signalOfFamily c (fun j => x j) (fun j => (hc j).le) h1 h2, ?_⟩
  rw [aux_value_signalOfFamily, h3]

/-- **Proposition 1** (catalogue item `KG11-09`): for every real `vStar`, the following are
equivalent — some signal has value `vStar`; some straightforward signal has value `vStar`; some
Bayes-plausible distribution of posteriors `τ` has `∑' μ : τ.support, (τ μ).toReal * v̂(μ)`
equal to `vStar`.

The printed proposition this renders is transcribed at one host: the entry `KG11-09` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `— (conclusion) —` row (CLAUDE.md §2.10,
the durable-prose contract, rule 1). -/
theorem tfae_exists_signal_value (ahat : E.EquilibriumActionRule) (vStar : ℝ) :
    List.TFAE
      [∃ π : Signal.{_, w} Ω, ahat.value π = vStar,
        ∃ (π : Signal.{_, w} Ω) (ι : π.S ↪ A), ahat.IsStraightforward π ι ∧ ahat.value π = vStar,
        ∃ τ : DistributionOfPosteriors Ω, IsBayesPlausible E.prior τ ∧
          ∑' μ : τ.support, (τ μ).toReal * ahat.senderUtilityAtBelief μ = vStar] := by
  tfae_have 1 → 2 := fun ⟨π, hπ⟩ => by
    obtain ⟨π', ι, hsf, hval⟩ := aux_exists_straightforward ahat _ π rfl
    exact ⟨π', ι, hsf, hval.trans hπ⟩
  tfae_have 2 → 1 := fun ⟨π, _, _, hπ⟩ => ⟨π, hπ⟩
  tfae_have 1 → 3 := fun ⟨π, hπ⟩ => by
    obtain ⟨τ, hbp, hv⟩ := aux_exists_bayesPlausible ahat π
    exact ⟨τ, hbp, hv.trans hπ⟩
  tfae_have 3 → 1 := fun ⟨τ, hbp, hv⟩ => aux_exists_signal_of_bayesPlausible ahat τ hbp vStar hv
  tfae_finish

end Environment.EquilibriumActionRule

end Papers.KamenicaGentzkow2011
