/-
Kamenica & Gentzkow (2011), "Bayesian Persuasion" — full reference in `papers/README.md`.
Section III ("Optimal Signals"), printed p. 2602, with its footnote 14: no disclosure is optimal,
full disclosure is optimal, and a degenerate belief (catalogue item `KG11-19`).
-/

import Papers.KamenicaGentzkow2011.Value

universe w

namespace Papers.KamenicaGentzkow2011

variable {A Ω : Type*} [TopologicalSpace A] [CompactSpace A] [Fintype Ω]

/-- **A degenerate belief** (catalogue item `KG11-19`): some state `ω` has `μ ω = 1`.

The printed sentence this renders is transcribed at one host: the entry `KG11-19` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `IsDegenerate` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

* ‡₃, at the `μ` row — the belief `μ` ranges over `Δ(Ω)`; not taken: `int(Δ(Ω))`, and every
  `μ : Ω → ℝ`.
* `Δ(Ω)` is election ‡₄ of the entry `KG11-01`, disclosed at that entry's
  `prior_mem_intrinsicInterior` row. -/
def IsDegenerate (μ : stdSimplex ℝ Ω) : Prop :=
  ∃ ω, (μ : Ω → ℝ) ω = 1

namespace Environment.EquilibriumActionRule

variable {E : Environment A Ω}

/-- **No disclosure is optimal** (catalogue item `KG11-19`): some optimal signal `π` has
`π.posterior E.prior s = E.prior` at every realization `s` of positive probability.

The printed sentence this renders is transcribed at one host: the entry `KG11-19` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `NoDisclosureIsOptimal`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

* ‡₁, at that row — *the optimal signal* is rendered as some optimal signal; not taken: every
  optimal signal, a property of a given optimal signal, and a definition presupposing exactly one
  optimal signal. -/
def NoDisclosureIsOptimal (ahat : E.EquilibriumActionRule) : Prop :=
  ∃ π : Signal.{_, w} Ω, ahat.IsOptimal π ∧
    ∀ s : π.S, 0 < ∑ ω, π.prob ω s * E.prior ω → π.posterior E.prior s = E.prior

/-- **Full disclosure is optimal** (catalogue item `KG11-19`): some optimal signal `π` has its
posterior degenerate (`IsDegenerate`) at every realization `s` of positive probability.

The printed sentence this renders is transcribed at one host: the entry `KG11-19` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `FullDisclosureIsOptimal`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

* ‡₂, at that row — *the optimal signal* is rendered as some optimal signal; not taken: every
  optimal signal, a property of a given optimal signal, and a definition presupposing exactly one
  optimal signal. -/
def FullDisclosureIsOptimal (ahat : E.EquilibriumActionRule) : Prop :=
  ∃ π : Signal.{_, w} Ω, ahat.IsOptimal π ∧
    ∀ (s : π.S) (hs : 0 < ∑ ω, π.prob ω s * E.prior ω),
      IsDegenerate ⟨π.posterior E.prior s, aux_posterior_mem_stdSimplex π hs⟩

end Environment.EquilibriumActionRule

end Papers.KamenicaGentzkow2011
