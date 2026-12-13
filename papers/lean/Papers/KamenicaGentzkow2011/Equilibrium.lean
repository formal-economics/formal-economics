/-
Kamenica & Gentzkow (2011), "Bayesian Persuasion" — full reference in `papers/README.md`.
Section I.A ("Setup"), printed p. 2594, with its footnote 2: Receiver's optimal actions, the two
standing assumptions, Receiver's equilibrium actions and equilibrium action rule, the default
action, the posterior, Sender's expected utility, and the equilibrium (catalogue item `KG11-03`).
-/

import Papers.KamenicaGentzkow2011.Environment
import Papers.KamenicaGentzkow2011.Signal
import Mathlib.Order.Filter.Extr

namespace Papers.KamenicaGentzkow2011

variable {A Ω : Type*} [TopologicalSpace A] [CompactSpace A] [Fintype Ω]

namespace Environment

/-- **Receiver's optimal actions at a belief** (catalogue item `KG11-03`): the paper's `a*(μ)`,
the actions `a` maximizing `∑ ω, μ ω * E.u a ω` over `A`.

The printed display this renders, and the paper's sum form of its expectation, are transcribed
at the entry `KG11-03` of `ledger/paper-reference/KamenicaGentzkow2011.md`: the display in its
`IsEquilibrium` `— (definiens) —` row, the sum form in its `optimalActions` `— (definiens) —`
row (CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
def optimalActions (E : Environment A Ω) (μ : Ω → ℝ) : Set A :=
  {a | IsMaxOn (fun b => ∑ ω, μ ω * E.u b ω) Set.univ a}

/-- **The two standing assumptions** (catalogue item `KG11-03`): `A` has at least two actions
(field `exists_pair_ne`), and every action is optimal for Receiver at some belief (field
`exists_mem_optimalActions`).

The printed sentence this renders is transcribed at one host: the entry `KG11-03` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `StandingAssumptions` `— (definiens) —`
row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

* ‡₁ — the belief `μ` ranges over `Δ(Ω)`; not taken: `int(Δ(Ω))`, and every `μ : Ω → ℝ`.
* ‡₂ — `Δ(Ω)` is `stdSimplex ℝ Ω`; not taken: the probability measures for a σ-algebra on `Ω`
  the caller supplies. -/
structure StandingAssumptions (E : Environment A Ω) : Prop where
  /-- There are at least two actions in `A`. -/
  exists_pair_ne : ∃ a b : A, a ≠ b
  /-- Every action is in `a*(μ)` for some belief `μ` (elections ‡₁ and ‡₂). -/
  exists_mem_optimalActions : ∀ a : A, ∃ μ ∈ stdSimplex ℝ Ω, a ∈ E.optimalActions μ

/-- **Receiver's equilibrium actions at a belief** (catalogue item `KG11-03`): the actions of
`E.optimalActions μ` maximizing Sender's expected utility `∑ ω, μ ω * E.v a ω` over
`E.optimalActions μ`.

The printed sentences this renders are transcribed at one host: the entry `KG11-03` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `equilibriumActions` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

* ‡₃ — Sender's expected utility is maximized over `a*(μ)`; not taken: over `A`, the maximizers
  then intersected with `a*(μ)`.
* ‡₄ — Sender's expected utility is taken at the belief `μ`; not taken: at the prior. -/
def equilibriumActions (E : Environment A Ω) (μ : Ω → ℝ) : Set A :=
  {a | a ∈ E.optimalActions μ ∧
    IsMaxOn (fun b => ∑ ω, μ ω * E.v b ω) (E.optimalActions μ) a}

/-- **Receiver's equilibrium action rule** (catalogue item `KG11-03`): the paper's `â`, which
assigns to every belief `μ` one of Receiver's equilibrium actions at `μ`.

The printed sentence this renders is transcribed at the entry `KG11-03` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `EquilibriumActionRule`
`— (definiens) —` row, and footnote 2 at its `equilibriumActions` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

* ‡₅, at the `mem_equilibriumActions` row — the belief `μ` ranges over `Δ(Ω)`; not taken:
  `int(Δ(Ω))`, and every `μ : Ω → ℝ`.
* ‡₆, at the `EquilibriumActionRule` `— (definiens) —` row — `â(μ)` is chosen by a rule the
  caller supplies; not taken: one rule fixed by choice.
* `Δ(Ω)` is election ‡₂, disclosed at the `exists_mem_optimalActions` row. -/
structure EquilibriumActionRule (E : Environment A Ω) where
  /-- The action `â(μ)` at the belief `μ`. -/
  toFun : (Ω → ℝ) → A
  /-- At every belief `μ`, `â(μ)` is one of Receiver's equilibrium actions (elections ‡₅
  and ‡₂). -/
  mem_equilibriumActions : ∀ μ ∈ stdSimplex ℝ Ω, toFun μ ∈ E.equilibriumActions μ

/-- **The default action** (catalogue item `KG11-03`): `â(μ₀)`, the action the rule `ahat`
assigns to the prior `E.prior`.

The printed sentence this renders is transcribed at one host: the entry `KG11-03` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `defaultAction` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
def EquilibriumActionRule.defaultAction {E : Environment A Ω} (ahat : E.EquilibriumActionRule) :
    A :=
  ahat.toFun E.prior

end Environment

/-- The printed formula this renders is transcribed at one host: the entry `KG11-03` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `Signal.posterior` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

* ‡₇ — at a realization whose denominator `∑ ω', π.prob ω' s * μ₀ ω'` is `0`, the value is that
  of Lean's division, the function with value `0` at every state; not taken: the prior. -/
noncomputable def Signal.posterior (π : Signal Ω) (μ₀ : Ω → ℝ) (s : π.S) : Ω → ℝ :=
  fun ω => π.prob ω s * μ₀ ω / ∑ ω', π.prob ω' s * μ₀ ω'

namespace Environment

/-- **Sender's expected utility from a signal** (catalogue item `KG11-03`): the expectation of
Sender's utility `E.v (α s) ω` when the state `ω` is drawn from the prior `E.prior` and the
realization `s` from `π.prob ω`, Receiver taking the action `α s` at the realization `s`.

The printed sentence this renders is transcribed at one host: the entry `KG11-03` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `senderExpectedUtility`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
def senderExpectedUtility (E : Environment A Ω) (π : Signal Ω) (α : π.S → A) : ℝ :=
  ∑ ω, E.prior ω * ∑ s, π.prob ω s * E.v (α s) ω

/-- **Equilibrium** (catalogue item `KG11-03`): the paper's Sender-preferred subgame perfect
equilibrium, a pair of Receiver's strategy `σ` and Sender's signal `π`. After every signal and
every realization of positive probability, `σ` takes one of Receiver's equilibrium actions at
the posterior (field `receiver`); `π` maximizes Sender's expected utility given `σ` (field
`sender`).

The printed sentences this renders are transcribed at the entry `KG11-03` of
`ledger/paper-reference/KamenicaGentzkow2011.md`: the game and the solution concept in its
`IsEquilibrium` `— (definiens) —` row, the tie-breaking assumption in its `equilibriumActions`
`— (definiens) —` row, and Sender's choice in its `senderExpectedUtility` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

* ‡₈, at the `IsEquilibrium` `— (definiens) —` row — the solution concept is the gloss printed
  after its name; not taken: a subgame perfect equilibrium of the game, in the standard sense,
  that Sender weakly prefers to every subgame perfect equilibrium, and Receiver taking `â(μ_s)`
  at every realization `s` of positive probability, `μ_s` being its posterior, for one value `â`
  of `EquilibriumActionRule`.
* ‡₉, at the `receiver` row — at a realization of probability `0` Receiver's action is left
  unconstrained; not taken: one of her equilibrium actions at some belief, and one of her
  equilibrium actions at the prior. -/
structure IsEquilibrium (E : Environment A Ω) (σ : (π : Signal Ω) → π.S → A) (π : Signal Ω) :
    Prop where
  /-- After every signal `π'` and every realization `s` of positive probability, Receiver takes
  one of her equilibrium actions at the posterior (election ‡₉). -/
  receiver : ∀ (π' : Signal Ω) (s : π'.S), 0 < ∑ ω, π'.prob ω s * E.prior ω →
    σ π' s ∈ E.equilibriumActions (π'.posterior E.prior s)
  /-- Given Receiver's strategy `σ`, the signal `π` maximizes Sender's expected utility. -/
  sender : ∀ π' : Signal Ω, E.senderExpectedUtility π' (σ π') ≤ E.senderExpectedUtility π (σ π)

end Environment

end Papers.KamenicaGentzkow2011
