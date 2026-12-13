/-
Kahneman & Tversky (1979), "Prospect Theory: An Analysis of Decision under Risk" — full
reference in `papers/README.md`. Section 4 ("Discussion"), subsection *Extensions*, printed
p. 288: the weights of events, and subcertainty for them (catalogue item `KT79-21`).
-/

import Mathlib.Data.Real.Basic

namespace Papers.KahnemanTversky1979

/-- **Subcertainty for event weights** (catalogue item `KT79-21`).

The printed text this renders is transcribed at one host: the entry `KT79-21` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `EventSubcertainty` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The election this rendering makes is disclosed in full at that host**, filed under precedent
key `P-2101` of `ledger/book-reference/_precedents.md`. Written out in full: the modal
*should be* is rendered by no condition, the inequality asserted at every two events the printed
conditional reaches. The readings not taken are separated from this one by the instances written
at that row. -/
def EventSubcertainty {E : Type*} (complementary : E → E → Prop) (certain : E → Prop)
    (π : E → ℝ) : Prop :=
  ∀ A B : E, complementary A B → ¬ certain A → ¬ certain B → π A + π B < 1

end Papers.KahnemanTversky1979
