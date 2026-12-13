/-
Kamenica & Gentzkow (2011), "Bayesian Persuasion" — full reference in `papers/README.md`.
Section I.A ("Setup"), printed p. 2594: a distribution of posteriors, a signal inducing a
distribution of posteriors, a belief induced by a signal, and Bayes plausibility (catalogue item
`KG11-06`).
-/

import Papers.KamenicaGentzkow2011.Equilibrium
import Mathlib.Probability.ProbabilityMassFunction.Basic

namespace Papers.KamenicaGentzkow2011

/-- **A distribution of posteriors** (catalogue item `KG11-06`): the paper's `τ ∈ Δ(Δ(Ω))`, a
probability mass function on the beliefs `stdSimplex ℝ Ω`.

The printed sentences this renders are transcribed at one host: the entry `KG11-06` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `DistributionOfPosteriors`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

* ‡₁, at that row — `Δ(Δ(Ω))` is `PMF (stdSimplex ℝ Ω)`; not taken: the finitely supported
  distributions on `stdSimplex ℝ Ω`, the probability measures on it for its Borel σ-algebra,
  and the probability measures on it for a σ-algebra the caller supplies.
* `Δ(Ω)` is election ‡₄ of the entry `KG11-01`, disclosed at that entry's
  `prior_mem_intrinsicInterior` row. -/
abbrev DistributionOfPosteriors (Ω : Type*) [Fintype Ω] : Type _ :=
  PMF (stdSimplex ℝ Ω)

variable {Ω : Type*} [Fintype Ω]

open Classical in
/-- **A signal inducing a distribution of posteriors** (catalogue item `KG11-06`): `π` induces
`τ` when the support of `τ` is the set of the posteriors `π.posterior μ₀ s` of the realizations
`s` of positive probability, and `τ` gives every belief `μ` the total probability of the
realizations whose posterior is `μ`.

The printed definition this renders is transcribed at one host: the entry `KG11-06` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `Signal.Induces` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

* ‡₂, at that row — `Supp(τ)` is `PMF.support τ`, the beliefs to which `τ` gives nonzero
  mass; not taken: the beliefs every neighbourhood of which, in the topology of
  `stdSimplex ℝ Ω` as a subspace of `Ω → ℝ`, has positive mass under `τ`.
* ‡₃, at that row — the realizations `s` of the set `{μ_s}_{s∈S}` are those of positive
  probability; not taken: every realization, and every realization of a signal none of whose
  realizations has probability `0`. -/
def Signal.Induces (π : Signal Ω) (μ₀ : Ω → ℝ) (τ : DistributionOfPosteriors Ω) : Prop :=
  Subtype.val '' τ.support = π.posterior μ₀ '' {s | 0 < ∑ ω, π.prob ω s * μ₀ ω} ∧
    ∀ μ : stdSimplex ℝ Ω, (τ μ).toReal =
      ∑ s ∈ Finset.univ.filter (fun s => π.posterior μ₀ s = (μ : Ω → ℝ)),
        ∑ ω', π.prob ω' s * μ₀ ω'

/-- **A belief induced by a signal** (catalogue item `KG11-06`): `μ` is induced by `π` when `π`
induces some distribution of posteriors `τ` giving `μ` positive mass.

The printed sentence this renders is transcribed at one host: the entry `KG11-06` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `Signal.InducesBelief` `— (definiens) —`
row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

* ‡₄, at that row — `τ` is quantified existentially; not taken: every `τ` that `π` induces. -/
def Signal.InducesBelief (π : Signal Ω) (μ₀ : Ω → ℝ) (μ : stdSimplex ℝ Ω) : Prop :=
  ∃ τ : DistributionOfPosteriors Ω, π.Induces μ₀ τ ∧ 0 < τ μ

-- (Internal helper, not a book item.)
theorem aux_exists_realization_of_inducesBelief {π : Signal Ω} {μ₀ : Ω → ℝ}
    {μ : stdSimplex ℝ Ω} (h : π.InducesBelief μ₀ μ) :
    ∃ s : π.S, 0 < ∑ ω, π.prob ω s * μ₀ ω ∧ π.posterior μ₀ s = (μ : Ω → ℝ) := by
  obtain ⟨τ, ⟨h1, -⟩, hpos⟩ := h
  have himg : (μ : Ω → ℝ) ∈ Subtype.val '' τ.support :=
    Set.mem_image_of_mem Subtype.val ((PMF.mem_support_iff τ μ).2 hpos.ne')
  rw [h1] at himg
  obtain ⟨s, hs, heq⟩ := himg
  exact ⟨s, hs, heq⟩

/-- **Bayes plausibility** (catalogue item `KG11-06`): the sum over the support of `τ` of every
posterior weighted by its mass is the prior `μ₀`.

The printed sentence and display this renders are transcribed at one host: the entry `KG11-06`
of `ledger/paper-reference/KamenicaGentzkow2011.md`, its `IsBayesPlausible` `— (definiens) —`
row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

* `Supp(τ)` is election ‡₂, disclosed at the `Signal.Induces` `— (definiens) —` row. -/
def IsBayesPlausible (μ₀ : Ω → ℝ) (τ : DistributionOfPosteriors Ω) : Prop :=
  ∑' μ : τ.support, (τ μ).toReal • ((μ : stdSimplex ℝ Ω) : Ω → ℝ) = μ₀

end Papers.KamenicaGentzkow2011
