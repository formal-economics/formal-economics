/-
Kahneman & Tversky (1979), "Prospect Theory: An Analysis of Decision under Risk" — full
reference in `papers/README.md`. Section 2 ("Critique"), printed pp. 263–264: tenet (i) of
expected utility theory, *Expectation* (catalogue item `KT79-02`).
-/

import Papers.KahnemanTversky1979.Prospects

namespace Papers.KahnemanTversky1979

variable {X : Type*}

/-- **The expected utility** of the outcomes of a prospect under `u` (catalogue item
`KT79-02`).

The printed formula this renders — the right side of the display of tenet (i) — is
transcribed at one host: the entry `KT79-02` of `ledger/paper-reference/KahnemanTversky1979.md`,
its `Expectation` `— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
def Prospect.expectedUtility (u : X → ℝ) (P : Prospect X) : ℝ :=
  (P.pairs.map fun q => q.2 * u q.1).sum

/-- **Tenet (i) of expected utility theory, *Expectation*** (catalogue item `KT79-02`).

The printed tenet this renders — its display and the sentence glossing it — is transcribed at
one host: the entry `KT79-02` of `ledger/paper-reference/KahnemanTversky1979.md`, its
`Expectation` `— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
def Expectation (U : Prospect X → ℝ) (u : X → ℝ) : Prop :=
  ∀ P : Prospect X, U P = P.expectedUtility u

end Papers.KahnemanTversky1979
