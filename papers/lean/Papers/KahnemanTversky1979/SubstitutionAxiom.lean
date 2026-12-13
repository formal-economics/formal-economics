/-
Kahneman & Tversky (1979), "Prospect Theory: An Analysis of Decision under Risk" — full
reference in `papers/README.md`. Section 2 ("Critique"), printed pp. 266–267: the probability
mixture `(A, p)`, the substitution axiom of utility theory, its violation by the choice problems,
and the empirical generalization concerning the manner in which it is violated (catalogue item
`KT79-05`).
-/

import Papers.KahnemanTversky1979.ChoiceProblems
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset

namespace Papers.KahnemanTversky1979

variable {X : Type*}

open Classical in
/-- **The (probability) mixture `(A, p)`** of a prospect `A` with a probability `p` (catalogue
item `KT79-05`).

The printed notation this renders is named at one host: the entry `KT79-05` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Prospect.mixture` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

Written out in full:
`(A, p)` is the prospect whose pairs are each pair of `A` with a non-null outcome, its probability
multiplied by `p`, together with one pair carrying the null outcome `0` and the remaining
probability. -/
noncomputable def Prospect.mixture [Zero X] (A : Prospect X) (p : ℝ) (hp₀ : 0 ≤ p)
    (hp₁ : p ≤ 1) : Prospect X where
  pairs := (0, 1 - p * ((A.pairs.filter fun q => q.1 ≠ 0).map Prod.snd).sum) ::ₘ
    (A.pairs.filter fun q => q.1 ≠ 0).map fun q => (q.1, p * q.2)
  prob_nonneg := by
    have hS₀ : 0 ≤ ((A.pairs.filter fun q => q.1 ≠ 0).map Prod.snd).sum :=
      Multiset.sum_nonneg fun r hr => by
        obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hr
        exact A.prob_nonneg q (Multiset.mem_of_mem_filter hq)
    have hS₁ : ((A.pairs.filter fun q => q.1 ≠ 0).map Prod.snd).sum ≤ 1 := by
      have h := A.sum_prob
      rw [← Multiset.filter_add_not (fun q : X × ℝ => q.1 ≠ 0) A.pairs, Multiset.map_add,
        Multiset.sum_add] at h
      have hN : 0 ≤ ((A.pairs.filter fun q => ¬ q.1 ≠ 0).map Prod.snd).sum :=
        Multiset.sum_nonneg fun r hr => by
          obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hr
          exact A.prob_nonneg q (Multiset.mem_of_mem_filter hq)
      rw [← h]
      exact le_add_of_nonneg_right hN
    intro q hq
    rcases Multiset.mem_cons.mp hq with rfl | hq
    · exact sub_nonneg.mpr ((mul_le_mul hp₁ hS₁ hS₀ zero_le_one).trans (one_mul 1).le)
    · obtain ⟨q', hq', rfl⟩ := Multiset.mem_map.mp hq
      exact mul_nonneg hp₀ (A.prob_nonneg q' (Multiset.mem_of_mem_filter hq'))
  sum_prob := by
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_map, Function.comp_def]
    rw [Multiset.sum_map_mul_left]
    exact sub_add_cancel 1 _

/-- **Problem 4's prospects are the mixtures `(A, .25)` and `(B, .25)` of Problem 3's**
(catalogue item `KT79-05`).

The printed sentence this renders is transcribed at one host: the entry `KT79-05` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
theorem problem4_eq_mixture_problem3 :
    Problem4.C = Problem3.A.mixture 0.25 (by norm_num) (by norm_num) ∧
    Problem4.D = Problem3.B.mixture 0.25 (by norm_num) (by norm_num) := by
  constructor
  · simp only [Problem4.C, Problem3.A, Prospect.mixture, Prospect.withNull, Prospect.mk.injEq,
      Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton]
    norm_num
    exact Multiset.cons_swap _ _ _
  · simp only [Problem4.D, Problem3.B, Prospect.mixture, Prospect.withNull, Prospect.sure,
      Prospect.mk.injEq, Multiset.insert_eq_cons, Multiset.filter_singleton]
    norm_num
    exact Multiset.cons_swap _ _ _

/-- **The substitution axiom of utility theory** (catalogue item `KT79-05`), of a person's
preference between prospects, `prefers P Q` reading *`P` is preferred to `Q`*.

The printed axiom this renders is transcribed at one host: the entry `KT79-05` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `SubstitutionAxiom` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

Written out in full:
the printed `A` and `B` are every pair of prospects; the printed *any* is every probability `p`
with `0 < p < 1`; and the mixture is `Prospect.mixture`. -/
def SubstitutionAxiom [Zero X] (prefers : Prospect X → Prospect X → Prop) : Prop :=
  ∀ (A B : Prospect X) (p : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1),
    prefers B A → prefers (B.mixture p hp₀.le hp₁.le) (A.mixture p hp₀.le hp₁.le)

set_option linter.style.longLine false in
/-- **The modal choices of Problems 3 and 4 violate the substitution axiom, for an asymmetric
preference** (catalogue item `KT79-05`, entry `KT79-05(3.3)`) — **our corrected self-set target**,
paired with the book-literal record `KT79-05(3.3)-book`, which registers the printed sentence
untouched, `BOOK-ISSUE`.

The printed sentence this renders is transcribed at one host: the entry `KT79-05(3.3)-book` of
`ledger/paper-reference/KahnemanTversky1979.md`, its row **[B1]** (CLAUDE.md §2.10, the
durable-prose contract, rule 1).

**The added condition, stated openly:** `hasymm : ∀ P Q, prefers P Q → ¬ prefers Q P`, which the
printed sentence does not carry. Its row is the `hasymm` row of the entry `KT79-05(3.3)`,
`BOOK-ISSUE`, with the counterexample that makes it load-bearing, filed under precedent key `P-13`
of `ledger/book-reference/_precedents.md`.

READING: UNELECTED — p. 266 prints preferred bare; each reading is registered as its own target — KT79-05(3.3)-book, KT79-05(3.3) — and none is elected. -/
theorem not_substitutionAxiom_of_problem3_problem4 (prefers : Prospect ℝ → Prospect ℝ → Prop)
    (hasymm : ∀ P Q : Prospect ℝ, prefers P Q → ¬ prefers Q P) :
    prefers Problem3.B Problem3.A → prefers Problem4.C Problem4.D →
      ¬ SubstitutionAxiom prefers := by
  intro h3 h4 hax
  have h := hax Problem3.A Problem3.B 0.25 (by norm_num) (by norm_num) h3
  rw [← problem4_eq_mixture_problem3.1, ← problem4_eq_mixture_problem3.2] at h
  exact hasymm _ _ h4 h

set_option linter.style.longLine false in
/-!
### The printed sentence on Problems 3 and 4 and the axiom — the book-literal record `KT79-05(3.3)-book`

RECORD-SHAPE: NO DECLARATION — the paper defines no "mixture" at this object type; nothing is registered under this ID.

READING: UNELECTED — p. 266 prints preferred bare; each reading is registered as its own target — KT79-05(3.3)-book, KT79-05(3.3) — and none is elected.

The printed sentence is transcribed, with its page, in the ledger entry `KT79-05(3.3)-book`
(`ledger/paper-reference/KahnemanTversky1979.md`), which also carries the vocabulary test that
puts this record in the declaration-free shape of `ledger/book-reference/_format.md`'s
*undetermined-content* exception — trigger B. The theorem above is the corrected self-set target
paired with that record.
-/

set_option linter.style.longLine false in
/-- **The modal choices of Problems 7 and 8 violate the substitution axiom, for an asymmetric
preference** (catalogue item `KT79-05`, entry `KT79-05(3.4)`) — **our corrected self-set target**,
paired with the book-literal record `KT79-05(3.4)-book`, which registers the printed sentence
untouched, `BOOK-ISSUE`.

The printed sentence this renders is transcribed at one host: the entry `KT79-05(3.4)-book` of
`ledger/paper-reference/KahnemanTversky1979.md`, its row **[B1]** (CLAUDE.md §2.10, the
durable-prose contract, rule 1).

**The added condition, stated openly:** `hasymm : ∀ P Q, prefers P Q → ¬ prefers Q P`, which the
printed sentence does not carry. Its row is the `hasymm` row of the entry `KT79-05(3.4)`,
`BOOK-ISSUE`, with the counterexample that makes it load-bearing, filed under precedent key `P-13`
of `ledger/book-reference/_precedents.md`.

READING: UNELECTED — p. 266 prints preferred bare; each reading is registered as its own target — KT79-05(3.4)-book, KT79-05(3.4) — and none is elected. -/
theorem not_substitutionAxiom_of_problem7_problem8 (prefers : Prospect ℝ → Prospect ℝ → Prop)
    (hasymm : ∀ P Q : Prospect ℝ, prefers P Q → ¬ prefers Q P) :
    prefers Problem7.B Problem7.A → prefers Problem8.C Problem8.D →
      ¬ SubstitutionAxiom prefers := by
  intro h7 h8 hax
  have hC : Problem8.C = Problem7.A.mixture (1 / 450) (by norm_num) (by norm_num) := by
    simp only [Problem8.C, Problem7.A, Prospect.mixture, Prospect.withNull, Prospect.mk.injEq,
      Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton]
    norm_num
    exact Multiset.cons_swap _ _ _
  have hD : Problem8.D = Problem7.B.mixture (1 / 450) (by norm_num) (by norm_num) := by
    simp only [Problem8.D, Problem7.B, Prospect.mixture, Prospect.withNull, Prospect.mk.injEq,
      Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton]
    norm_num
    exact Multiset.cons_swap _ _ _
  have h := hax Problem7.A Problem7.B (1 / 450) (by norm_num) (by norm_num) h7
  rw [← hC, ← hD] at h
  exact hasymm _ _ h8 h

set_option linter.style.longLine false in
/-!
### The printed sentence on Problems 7 and 8 — the book-literal record `KT79-05(3.4)-book`

RECORD-SHAPE: NO DECLARATION — the paper defines no "mixture" at this object type; nothing is registered under this ID.

READING: UNELECTED — p. 266 prints preferred bare; each reading is registered as its own target — KT79-05(3.4)-book, KT79-05(3.4) — and none is elected.

The printed sentence is transcribed, with its page, in the ledger entry `KT79-05(3.4)-book`
(`ledger/paper-reference/KahnemanTversky1979.md`), which also carries the vocabulary test that
puts this record in the declaration-free shape of `ledger/book-reference/_format.md`'s
*undetermined-content* exception — trigger B. The theorem above is the corrected self-set target
paired with that record.
-/

/-- **The empirical generalization concerning the manner in which the substitution axiom is
violated** (catalogue item `KT79-05`), of a person's preference between prospects and his
equivalence between them, `prefers P Q` reading *`P` is preferred to `Q`* and `equivalent P Q`
reading *`P` is equivalent to `Q`*.

The printed generalization this renders is transcribed at one host: the entry `KT79-05` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `EmpiricalGeneralization`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The readings this rendering takes are disclosed in full at that host.** Written out in full:
the printed *equivalent* is a relation of its own, bound beside `prefers`; the outcomes `x` and
`y` range over every outcome; and each printed `(z, s)` is `Prospect.withNull z s`. The readings
not taken — *equivalent* as neither prospect preferred to the other, as each preferred to the
other, and `x`, `y` gains only — are separated from this one at that row. -/
def EmpiricalGeneralization [Zero X] (prefers equivalent : Prospect X → Prospect X → Prop) :
    Prop :=
  ∀ (x y : X) (p q r : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hr₀ : 0 < r) (hr₁ : r < 1),
    equivalent
        (Prospect.withNull y (p * q) (mul_pos hp₀ hq₀).le (mul_le_one₀ hp₁.le hq₀.le hq₁.le))
        (Prospect.withNull x p hp₀.le hp₁.le) →
      prefers
        (Prospect.withNull y (p * q * r) (mul_pos (mul_pos hp₀ hq₀) hr₀).le
          (mul_le_one₀ (mul_le_one₀ hp₁.le hq₀.le hq₁.le) hr₀.le hr₁.le))
        (Prospect.withNull x (p * r) (mul_pos hp₀ hr₀).le (mul_le_one₀ hp₁.le hr₀.le hr₁.le))

end Papers.KahnemanTversky1979
