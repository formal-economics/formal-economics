/-
Richter and Rubinstein (2019), "Convex preferences: A new definition" — full reference in
`papers/README.md`. Section 2, printed p. 1170: Definition 1, its first paragraph, Λ-convexity
(catalogue item `RR19-D1`).
-/

import Rubinstein.Lecture01.Preferences

namespace Papers.RichterRubinstein2019

open Rubinstein.Lecture01

variable {X : Type*}

/-- **Λ-convexity** (Richter and Rubinstein 2019, Definition 1, first paragraph, printed
p. 1170; catalogue item `RR19-D1`).

The printed definition this renders, and the printed sentence of p. 1169 that introduces the
primitive orderings, are transcribed at one host: the entry `RR19-D1` of
`ledger/paper-reference/RichterRubinstein2019.md` (CLAUDE.md §2.10, the durable-prose
contract, rule 1).

**The election this rendering makes is disclosed in full at that host**, its `w` row. The
election, written out: the paper's word *complete* is read over all pairs, `x = y` included,
for the preference relation `w` and for every primitive ordering in `Λ`, so that each of them
is a `WeakPreference` (`L01-D2`). The reading not taken is completeness over distinct pairs
only. -/
def IsLambdaConvex (w : WeakPreference X) (Λ : Set (WeakPreference X)) : Prop :=
  ∀ a b : X, (∀ r ∈ Λ, ∃ y : X, r.rel b y ∧ w.rel y a) → w.rel b a

end Papers.RichterRubinstein2019
