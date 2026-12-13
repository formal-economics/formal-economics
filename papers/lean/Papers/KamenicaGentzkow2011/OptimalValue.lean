/-
Kamenica & Gentzkow (2011), "Bayesian Persuasion" — full reference in `papers/README.md`.
Section I.B ("Simplifying the Problem"), printed p. 2596: Corollary 1 (catalogue item
`KG11-10`).
-/

import Papers.KamenicaGentzkow2011.Value

universe w

namespace Papers.KamenicaGentzkow2011

variable {A Ω : Type*} [TopologicalSpace A] [CompactSpace A] [Fintype Ω]

namespace Environment.EquilibriumActionRule

variable {E : Environment A Ω}

-- (Internal helper, not a book item.)
theorem aux_gain_eq_value_sub (ahat : E.EquilibriumActionRule) (π : Signal Ω) :
    ahat.gain π = ahat.value π -
      ahat.senderUtilityAtBelief
        ⟨E.prior, intrinsicInterior_subset E.prior_mem_intrinsicInterior⟩ :=
  rfl

/-- **Corollary 1, first sentence** (catalogue item `KG11-10`): Sender benefits from persuasion
if and only if some Bayes-plausible distribution of posteriors `τ` has
`∑' μ : τ.support, (τ μ).toReal * v̂(μ)` greater than `v̂` at the prior `E.prior`.

The printed sentence this renders is transcribed at one host: the entry `KG11-10` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its
`benefitsFromPersuasion_iff_exists_isBayesPlausible` `— (conclusion) —` row (CLAUDE.md §2.10,
the durable-prose contract, rule 1). -/
theorem benefitsFromPersuasion_iff_exists_isBayesPlausible (ahat : E.EquilibriumActionRule) :
    BenefitsFromPersuasion.{w} ahat ↔
      ∃ τ : DistributionOfPosteriors Ω, IsBayesPlausible E.prior τ ∧
        ∑' μ : τ.support, (τ μ).toReal * ahat.senderUtilityAtBelief μ >
          ahat.senderUtilityAtBelief
            ⟨E.prior, intrinsicInterior_subset E.prior_mem_intrinsicInterior⟩ := by
  constructor
  · rintro ⟨π, hπ⟩
    rw [aux_gain_eq_value_sub, sub_pos] at hπ
    have h13 := (tfae_exists_signal_value.{w} ahat (ahat.value π)).out 0 2
    obtain ⟨τ, hbp, hv⟩ := h13.mp ⟨π, rfl⟩
    exact ⟨τ, hbp, hπ.trans_eq hv.symm⟩
  · rintro ⟨τ, hbp, hgt⟩
    have h31 := (tfae_exists_signal_value.{w} ahat
      (∑' μ : τ.support, (τ μ).toReal * ahat.senderUtilityAtBelief μ)).out 2 0
    obtain ⟨π, hπ⟩ := h31.mp ⟨τ, hbp, rfl⟩
    refine ⟨π, ?_⟩
    rw [aux_gain_eq_value_sub, sub_pos]
    exact hgt.trans_eq hπ.symm

-- (Internal helper, not a book item.)
theorem aux_image_bayesPlausible_eq_range_value (ahat : E.EquilibriumActionRule) :
    (fun τ : DistributionOfPosteriors Ω =>
        ∑' μ : τ.support, (τ μ).toReal * ahat.senderUtilityAtBelief μ) ''
      {τ | IsBayesPlausible E.prior τ} =
      Set.range (fun π : Signal.{_, w} Ω => ahat.value π) :=
  Set.ext fun x => (tfae_exists_signal_value.{w} ahat x).out 2 0

-- (Internal helper, not a book item.)
theorem aux_isGreatest_range_value_of_isOptimal (ahat : E.EquilibriumActionRule)
    (π : Signal.{_, w} Ω) (hπ : ahat.IsOptimal π) :
    IsGreatest (Set.range (fun π' : Signal.{_, w} Ω => ahat.value π')) (ahat.value π) := by
  refine ⟨⟨π, rfl⟩, ?_⟩
  rintro _ ⟨π', rfl⟩
  exact le_of_not_gt fun hlt => hπ ⟨π', ne_of_apply_ne ahat.value hlt.ne', hlt⟩

/-- **Corollary 1, second sentence** (catalogue item `KG11-10`): the value of an optimal signal
`π` is the greatest value of `∑' μ : τ.support, (τ μ).toReal * v̂(μ)` over the Bayes-plausible
distributions of posteriors `τ`.

The printed sentence this renders, and the paper's note on it, are transcribed at one host: the
entry `KG11-10` of `ledger/paper-reference/KamenicaGentzkow2011.md`, its
`isGreatest_value_of_isOptimal` `— (conclusion) —` row (CLAUDE.md §2.10, the durable-prose
contract, rule 1). -/
theorem isGreatest_value_of_isOptimal (ahat : E.EquilibriumActionRule) (π : Signal.{_, w} Ω)
    (hπ : ahat.IsOptimal π) :
    IsGreatest
      ((fun τ : DistributionOfPosteriors Ω =>
          ∑' μ : τ.support, (τ μ).toReal * ahat.senderUtilityAtBelief μ) ''
        {τ | IsBayesPlausible E.prior τ})
      (ahat.value π) := by
  rw [aux_image_bayesPlausible_eq_range_value]
  exact aux_isGreatest_range_value_of_isOptimal ahat π hπ

end Environment.EquilibriumActionRule

end Papers.KamenicaGentzkow2011
