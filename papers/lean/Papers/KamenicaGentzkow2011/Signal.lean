/-
Kamenica & Gentzkow (2011), "Bayesian Persuasion" — full reference in `papers/README.md`.
Section I.A ("Setup"), printed p. 2594: the signal (catalogue item `KG11-02`).
-/

import Mathlib.Analysis.Convex.StdSimplex

universe u v

namespace Papers.KamenicaGentzkow2011

/-- **A signal** (catalogue item `KG11-02`) over the states `Ω`: its realization space `S`
(field `S`, finite by the field `fintype`) and its family of distributions over `S` (field
`prob`, whose value `π.prob ω s` is the paper's `π(s|ω)`).

The printed sentence this renders is transcribed at one host: the entry `KG11-02` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `— (definiens) —` row (CLAUDE.md §2.10,
the durable-prose contract, rule 1).

**A rendering election, disclosed at a row of that entry**, the reading not taken
being named there with a separating instance:
* at the `prob_mem_stdSimplex` row — `Δ(S)` is `stdSimplex ℝ S`; not taken: the probability
  measures for a σ-algebra on `S` the caller supplies. -/
structure Signal (Ω : Type u) where
  /-- The realization space `S`. -/
  S : Type v
  /-- The realization space `S` is finite. -/
  [fintype : Fintype S]
  /-- The family of distributions: `prob ω` is `π(⋅|ω)`, and `prob ω s` is the paper's
  `π(s|ω)`. -/
  prob : Ω → S → ℝ
  /-- Each `π(⋅|ω)` lies in `Δ(S)` (the election at the `prob_mem_stdSimplex` row of the
  entry `KG11-02`). -/
  prob_mem_stdSimplex : ∀ ω, prob ω ∈ stdSimplex ℝ S

attribute [instance] Signal.fintype

end Papers.KamenicaGentzkow2011
