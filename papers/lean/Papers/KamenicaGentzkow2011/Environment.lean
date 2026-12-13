/-
Kamenica & Gentzkow (2011), "Bayesian Persuasion" — full reference in `papers/README.md`.
Section I.A ("Setup"), printed p. 2593: the environment and its standing assumptions
(catalogue item `KG11-01`).
-/

import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.StdSimplex

namespace Papers.KamenicaGentzkow2011

/-- **The environment of the persuasion model** (catalogue item `KG11-01`): Receiver's
utility `u`, Sender's utility `v` and their common prior `prior` (the paper's `μ₀`), over the
action space `A` and the state space `Ω`.

The printed passage this renders is transcribed at one host: the entry `KG11-01` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `— (definiens) —` row (CLAUDE.md §2.10,
the durable-prose contract, rule 1).

**Five rendering elections, each disclosed in full at a row of that entry**, every reading
not taken being named there with a separating instance:
* ‡₁, at the `[CompactSpace A]` row — *compact* is compactness for the topology the caller
  supplies at `[TopologicalSpace A]`, with no separation axiom; not taken: a compact
  Hausdorff space, a compact metric space, a compact subset of some `Fin k → ℝ`.
* ‡₂, at the `u` row — the codomain of a utility function is `ℝ`; not taken: `EReal`.
* ‡₃, at the `continuous_u` row — *continuous* is continuity in the action at every state;
  not taken: joint continuity for a topology on `Ω` the caller supplies, and continuity in
  the state at every action.
* ‡₄, at the `prior_mem_intrinsicInterior` row — `Δ(Ω)` is `stdSimplex ℝ Ω`; not taken:
  the probability measures for a σ-algebra on `Ω` the caller supplies.
* ‡₅, at that same row — `int` is `intrinsicInterior ℝ`, the interior in the affine span;
  not taken: the interior in `Ω → ℝ`, and the interior in the subspace topology of `Δ(Ω)`. -/
structure Environment (A Ω : Type*) [TopologicalSpace A] [CompactSpace A] [Fintype Ω] where
  /-- Receiver's utility `u(a, ω)` of her action `a` and the state `ω`. -/
  u : A → Ω → ℝ
  /-- Sender's utility `v(a, ω)` of Receiver's action `a` and the state `ω`. -/
  v : A → Ω → ℝ
  /-- The prior `μ₀`, shared by Sender and Receiver. -/
  prior : Ω → ℝ
  /-- Receiver's utility is continuous in the action at every state (election ‡₃). -/
  continuous_u : ∀ ω, Continuous fun a => u a ω
  /-- Sender's utility is continuous in the action at every state (election ‡₃). -/
  continuous_v : ∀ ω, Continuous fun a => v a ω
  /-- The prior lies in `int(Δ(Ω))` (elections ‡₄ and ‡₅). -/
  prior_mem_intrinsicInterior : prior ∈ intrinsicInterior ℝ (stdSimplex ℝ Ω)

end Papers.KamenicaGentzkow2011
