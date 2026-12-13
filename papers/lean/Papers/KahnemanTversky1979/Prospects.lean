/-
Kahneman & Tversky (1979), "Prospect Theory: An Analysis of Decision under Risk" — full
reference in `papers/README.md`. Section 2 ("Critique"), printed p. 263: prospects
(catalogue item `KT79-01`).
-/

import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Data.Real.Basic

namespace Papers.KahnemanTversky1979

/-- **A prospect** over the outcome type `X` (catalogue item `KT79-01`).

The printed definition this renders is transcribed at one host: the entry `KT79-01` of
`ledger/paper-reference/KahnemanTversky1979.md` (CLAUDE.md §2.10, the durable-prose
contract, rule 1).

**The election this rendering makes is disclosed in full at that host** — its
`— (definiens) — ‡₁` row, filed under precedent key `P-184` of
`ledger/book-reference/_precedents.md`, together with that entry's *Modeling* bullet. The
election, written out in full: a prospect is the finite multiset of its outcome–probability
pairs — the field `pairs`, holding each pair as many times as the prospect's list writes it —
so two prospects are the same object exactly when they hold the same pairs, each the same
number of times, whatever the order in which their lists write them. The readings not taken —
a prospect as the sequence of its pairs, and as the distribution it induces on outcomes — are
separated from this one by the instances written at that row. The rendering imports no
condition beyond the two `Prop` fields below: no distinctness of outcomes, no positivity of a
probability, no separate bound on the number of pairs, no ordering condition on the outcomes,
and no instance on `X`. -/
structure Prospect (X : Type*) where
  /-- The outcome–probability pairs, each held as many times as it is written. -/
  pairs : Multiset (X × ℝ)
  /-- Every probability is nonnegative. -/
  prob_nonneg : ∀ q ∈ pairs, 0 ≤ q.2
  /-- The probabilities sum to `1`. -/
  sum_prob : (pairs.map Prod.snd).sum = 1

variable {X : Type*}

/-- **The prospect `(x, p)`** (catalogue item `KT79-01`).

The printed notation this renders is transcribed at one host: the entry `KT79-01` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Prospect.withNull`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
def Prospect.withNull [Zero X] (x : X) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    Prospect X where
  pairs := {(x, p), (0, 1 - p)}
  prob_nonneg := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro q (rfl | rfl)
    · exact hp₀
    · exact sub_nonneg.mpr hp₁
  sum_prob := by simp

/-- **The prospect `(x)`** (catalogue item `KT79-01`).

The printed notation this renders is transcribed at one host: the entry `KT79-01` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Prospect.sure`
`— (definiens) — ‡₂` row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The election this rendering makes is disclosed in full at that host** — that row, filed
under precedent key `P-184` of `ledger/book-reference/_precedents.md`, together with that
entry's *Modeling* bullet. The election, written out in full: `(x)` is the one-pair
prospect whose single pair is `x` with probability `1`. -/
def Prospect.sure (x : X) : Prospect X where
  pairs := {(x, 1)}
  prob_nonneg := by
    simp only [Multiset.mem_singleton]
    rintro q rfl
    exact zero_le_one
  sum_prob := by simp

end Papers.KahnemanTversky1979
