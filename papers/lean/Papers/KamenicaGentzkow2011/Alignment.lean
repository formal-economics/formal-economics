/-
Kamenica & Gentzkow (2011), "Bayesian Persuasion" — full reference in `papers/README.md`.
Section IV ("Preference Alignment"), printed p. 2604: preferences more aligned than others
(catalogue item `KG11-25`).
-/

import Papers.KamenicaGentzkow2011.Equilibrium

namespace Papers.KamenicaGentzkow2011

variable {A Ω : Type*} [TopologicalSpace A] [CompactSpace A] [Fintype Ω]

namespace Environment.EquilibriumActionRule

variable {E E' : Environment A Ω}

/-- **Preferences more aligned than others** (catalogue item `KG11-25`): the preferences
`(E'.u, E'.v)`, with Receiver's equilibrium action given by the rule `ahat'`, are more aligned
than `(E.u, E.v)`, with Receiver's equilibrium action given by the rule `ahat`, when at every
action `a` and every belief `μ`,
`∑ ω, μ ω * E.v (ahat.toFun μ) ω ≥ ∑ ω, μ ω * E.v a ω` implies
`∑ ω, μ ω * E'.v (ahat'.toFun μ) ω ≥ ∑ ω, μ ω * E'.v a ω`.

The printed sentence this renders is transcribed at one host: the entry `KG11-25` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `MoreAligned` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

* ‡₁, at that row — the belief `μ` ranges over `Δ(Ω)`; not taken: `int(Δ(Ω))`, and every
  `μ : Ω → ℝ`.
* ‡₂, at that row — the action `a` ranges over `A`; not taken: Receiver's optimal actions at `μ`
  under `u`, and Receiver's optimal actions at `μ` under `u'`.
* ‡₃, at the `ahat'` row — Receiver's ties under `u'` are broken in favour of Sender's expected
  utility under `v'`; not taken: in favour of Sender's expected utility under `v`, and any action
  optimal for Receiver under `u'`.
* ‡₄, at the `E'` row — the preferences `(u', v')` are the utilities of an environment of printed
  p. 2593; not taken: utilities carrying only a rule `ahat'` of Receiver's equilibrium actions.
* `Δ(Ω)` is election ‡₄ of the entry `KG11-01`, disclosed at that entry's
  `prior_mem_intrinsicInterior` row. -/
def MoreAligned (ahat' : E'.EquilibriumActionRule) (ahat : E.EquilibriumActionRule) : Prop :=
  ∀ (a : A) (μ : stdSimplex ℝ Ω),
    ∑ ω, (μ : Ω → ℝ) ω * E.v (ahat.toFun μ) ω ≥ ∑ ω, (μ : Ω → ℝ) ω * E.v a ω →
      ∑ ω, (μ : Ω → ℝ) ω * E'.v (ahat'.toFun μ) ω ≥ ∑ ω, (μ : Ω → ℝ) ω * E'.v a ω

end Environment.EquilibriumActionRule

end Papers.KamenicaGentzkow2011
