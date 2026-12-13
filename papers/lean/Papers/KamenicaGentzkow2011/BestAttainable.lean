/-
Kamenica & Gentzkow (2011), "Bayesian Persuasion" — full reference in `papers/README.md`.
Section III ("Optimal Signals"), printed p. 2603: a best-attainable action (catalogue item
`KG11-23`), and Proposition 5 (catalogue item `KG11-24`), whose proof the paper prints in
Appendix E, printed pp. 2613–2614.
-/

import Papers.KamenicaGentzkow2011.InducedDominance
import Papers.KamenicaGentzkow2011.OptimalSignals

universe w

namespace Papers.KamenicaGentzkow2011

variable {A Ω : Type*} [TopologicalSpace A] [CompactSpace A] [Fintype Ω]

namespace Environment.EquilibriumActionRule

variable {E : Environment A Ω}

/-- **A best-attainable action** (catalogue item `KG11-23`): at every belief `μ` with
`a ≠ ahat.toFun μ`, `∑ ω, μ ω * E.v a ω > ahat.senderUtilityAtBelief μ`.

The printed sentence this renders is transcribed at one host: the entry `KG11-23` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `— (definiens) —` row (CLAUDE.md §2.10,
the durable-prose contract, rule 1). -/
def IsBestAttainable (ahat : E.EquilibriumActionRule) (a : A) : Prop :=
  ∀ μ : stdSimplex ℝ Ω, a ≠ ahat.toFun μ →
    ∑ ω, (μ : Ω → ℝ) ω * E.v a ω > ahat.senderUtilityAtBelief μ

/-- **Proposition 5** (catalogue item `KG11-24`): under Assumption 1, if Sender benefits from
persuasion, the signal `π` is optimal and induces the belief `μ` at the prior `E.prior`, and `μ`
lies in the intrinsic interior of `stdSimplex ℝ Ω` or leads to a best-attainable action,
Receiver's preference is not discrete at `μ`.

The printed proposition this renders is transcribed at one host: the entry `KG11-24` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `— (conclusion) —` row (CLAUDE.md §2.10,
the durable-prose contract, rule 1).

* ‡₁, at the `hcase` row of the entry `KG11-24` — *interior*, said of the belief `μ`, is rendered
  at `intrinsicInterior ℝ (stdSimplex ℝ Ω)`; not taken: the interior of `stdSimplex ℝ Ω` in
  `Ω → ℝ`, and the interior of `Δ(Ω)` in its own subspace topology.
* ‡₂, at the `hcase` row of the entry `KG11-24` — *either … or* is rendered at the inclusive
  `∨`; not taken: the exclusive reading, Mathlib's `Xor`. -/
theorem not_preferenceIsDiscreteAt_of_interior_or_isBestAttainable
    (ahat : E.EquilibriumActionRule) (h1 : ahat.Assumption1)
    (hbfp : BenefitsFromPersuasion.{w} ahat) (μ : stdSimplex ℝ Ω)
    (π : Signal.{_, w} Ω) (hπ : ahat.IsOptimal π) (hμ : π.InducesBelief E.prior μ)
    (hcase : (μ : Ω → ℝ) ∈ intrinsicInterior ℝ (stdSimplex ℝ Ω) ∨
      ∃ a, ahat.LeadsTo μ a ∧ ahat.IsBestAttainable a) :
    ¬ ahat.PreferenceIsDiscreteAt μ := by
  rcases hcase with hint | ⟨a, rfl, ha⟩
  · rcases not_preferenceIsDiscreteAt_or_isStrictlyInducedDominant ahat h1 μ hint π hπ hμ with
      h | hsd
    · exact h
    · exact not_preferenceIsDiscreteAt_of_isStrictlyInducedDominant ahat hbfp μ hint π hπ hμ hsd
  · exact aux_not_preferenceIsDiscreteAt_of_senderUtilityAtBelief_lt ahat hbfp μ π hπ hμ ha

end Environment.EquilibriumActionRule

end Papers.KamenicaGentzkow2011
