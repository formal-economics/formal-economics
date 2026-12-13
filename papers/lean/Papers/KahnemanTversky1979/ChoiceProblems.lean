/-
Kahneman & Tversky (1979), "Prospect Theory: An Analysis of Decision under Risk" — full
reference in `papers/README.md`. Section 2 ("Critique"), printed pp. 265–268: the choice
problems 1–8 and 3′, 4′, 7′, 8′, and what the paper states of them under expected utility
theory (catalogue item `KT79-05`).
-/

import Papers.KahnemanTversky1979.ExpectedUtility
import Mathlib.Tactic.NormNum

namespace Papers.KahnemanTversky1979

/-! ### The printed choice problems

The printed problems this section renders are transcribed at one host: the entry `KT79-05` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `— (definiens) —` rows of these
declarations (CLAUDE.md §2.10, the durable-prose contract, rule 1). -/

/-- **Problem 1's prospect `A`** (catalogue item `KT79-05`).

**The election this rendering makes is disclosed in full at the entry `KT79-05` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Problem1.A` `— (definiens) —` row**, filed
under precedent key `P-51` of `ledger/book-reference/_precedents.md`. Written out in full: the
outcomes of the problems of money are typed `ℝ`, amounts of money. The readings not taken — `ℕ`,
an arbitrary outcome type, and tenet (ii)'s final states — are separated from this one at that
row. -/
def Problem1.A : Prospect ℝ where
  pairs := {(2500, 0.33), (2400, 0.66), (0, 0.01)}
  prob_nonneg := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro q (rfl | rfl | rfl) <;> norm_num
  sum_prob := by norm_num

/-- **Problem 1's prospect `B`** (catalogue item `KT79-05`). -/
def Problem1.B : Prospect ℝ := Prospect.sure 2400

/-- **Problem 2's prospect `C`** (catalogue item `KT79-05`). -/
def Problem2.C : Prospect ℝ := Prospect.withNull 2500 0.33 (by norm_num) (by norm_num)

/-- **Problem 2's prospect `D`** (catalogue item `KT79-05`). -/
def Problem2.D : Prospect ℝ := Prospect.withNull 2400 0.34 (by norm_num) (by norm_num)

/-- **Problem 3's prospect `A`** (catalogue item `KT79-05`). -/
def Problem3.A : Prospect ℝ := Prospect.withNull 4000 0.8 (by norm_num) (by norm_num)

/-- **Problem 3's prospect `B`** (catalogue item `KT79-05`). -/
def Problem3.B : Prospect ℝ := Prospect.sure 3000

/-- **Problem 4's prospect `C`** (catalogue item `KT79-05`). -/
def Problem4.C : Prospect ℝ := Prospect.withNull 4000 0.2 (by norm_num) (by norm_num)

/-- **Problem 4's prospect `D`** (catalogue item `KT79-05`). -/
def Problem4.D : Prospect ℝ := Prospect.withNull 3000 0.25 (by norm_num) (by norm_num)

/-- **Problem 5's prospect `A`**, at the three-week tour `tour₃` (catalogue item `KT79-05`). -/
def Problem5.A {T : Type*} [Zero T] (tour₃ : T) : Prospect T :=
  Prospect.withNull tour₃ 0.5 (by norm_num) (by norm_num)

/-- **Problem 5's prospect `B`**, at the one-week tour `tour₁` (catalogue item `KT79-05`). -/
def Problem5.B {T : Type*} (tour₁ : T) : Prospect T := Prospect.sure tour₁

/-- **Problem 6's prospect `C`**, at the three-week tour `tour₃` (catalogue item `KT79-05`). -/
def Problem6.C {T : Type*} [Zero T] (tour₃ : T) : Prospect T :=
  Prospect.withNull tour₃ 0.05 (by norm_num) (by norm_num)

/-- **Problem 6's prospect `D`**, at the one-week tour `tour₁` (catalogue item `KT79-05`). -/
def Problem6.D {T : Type*} [Zero T] (tour₁ : T) : Prospect T :=
  Prospect.withNull tour₁ 0.1 (by norm_num) (by norm_num)

/-- **Problem 7's prospect `A`** (catalogue item `KT79-05`). -/
def Problem7.A : Prospect ℝ := Prospect.withNull 6000 0.45 (by norm_num) (by norm_num)

/-- **Problem 7's prospect `B`** (catalogue item `KT79-05`). -/
def Problem7.B : Prospect ℝ := Prospect.withNull 3000 0.9 (by norm_num) (by norm_num)

/-- **Problem 8's prospect `C`** (catalogue item `KT79-05`). -/
def Problem8.C : Prospect ℝ := Prospect.withNull 6000 0.001 (by norm_num) (by norm_num)

/-- **Problem 8's prospect `D`** (catalogue item `KT79-05`). -/
def Problem8.D : Prospect ℝ := Prospect.withNull 3000 0.002 (by norm_num) (by norm_num)

/-- **Problem 3′'s prospect corresponding to Problem 3's `A`** (catalogue item `KT79-05`). -/
def Problem3'.A : Prospect ℝ := Prospect.withNull (-4000) 0.8 (by norm_num) (by norm_num)

/-- **Problem 3′'s prospect corresponding to Problem 3's `B`** (catalogue item `KT79-05`). -/
def Problem3'.B : Prospect ℝ := Prospect.sure (-3000)

/-- **Problem 4′'s prospect corresponding to Problem 4's `C`** (catalogue item `KT79-05`). -/
def Problem4'.C : Prospect ℝ := Prospect.withNull (-4000) 0.2 (by norm_num) (by norm_num)

/-- **Problem 4′'s prospect corresponding to Problem 4's `D`** (catalogue item `KT79-05`). -/
def Problem4'.D : Prospect ℝ := Prospect.withNull (-3000) 0.25 (by norm_num) (by norm_num)

/-- **Problem 7′'s prospect corresponding to Problem 7's `A`** (catalogue item `KT79-05`). -/
def Problem7'.A : Prospect ℝ := Prospect.withNull (-6000) 0.45 (by norm_num) (by norm_num)

/-- **Problem 7′'s prospect corresponding to Problem 7's `B`** (catalogue item `KT79-05`). -/
def Problem7'.B : Prospect ℝ := Prospect.withNull (-3000) 0.9 (by norm_num) (by norm_num)

/-- **Problem 8′'s prospect corresponding to Problem 8's `C`** (catalogue item `KT79-05`). -/
def Problem8'.C : Prospect ℝ := Prospect.withNull (-6000) 0.001 (by norm_num) (by norm_num)

/-- **Problem 8′'s prospect corresponding to Problem 8's `D`** (catalogue item `KT79-05`). -/
def Problem8'.D : Prospect ℝ := Prospect.withNull (-3000) 0.002 (by norm_num) (by norm_num)

variable {X : Type*}

open Classical in
/-- **The chance with which the prospect `P` yields the outcome `z`** (catalogue item
`KT79-05`).

The printed term this renders and the printed gloss it rests on are named at one host: the
entry `KT79-05` of `ledger/paper-reference/KahnemanTversky1979.md`, its `Prospect.chance`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The election this rendering makes is disclosed in full at that host** — that row, filed under
precedent key `P-110` of `ledger/book-reference/_precedents.md` (the key set by `ProblemSet7.md`
`PS7-P1(b)-T5a`), together with that entry's *Modeling* bullet. The election, written out in
full: the chance of an outcome is the sum of the probabilities of the pairs of `P` whose outcome
it is. -/
noncomputable def Prospect.chance (P : Prospect X) (z : X) : ℝ :=
  ((P.pairs.filter fun q => q.1 = z).map Prod.snd).sum

/-! ### What the paper states of the problems under expected utility theory -/

/-- **The modal pattern of Problems 1 and 2 is not that of expected utility theory** (catalogue
item `KT79-05`).

The printed text this renders is named at one host: the entry `KT79-05` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row, which
discloses in full the readings this statement takes (CLAUDE.md §2.10, the durable-prose contract,
rule 1).

**The readings this statement takes, written out in full:** the printed words *in the manner
originally described by Allais* are rendered by no predicate; and this theorem is one of the four
per-pair statements rendering the printed sentence the `— (conclusion) —` row of
`problem7_problem8_not_expectedUtility` names.

**Its scope, expected utility theory, is disclosed in full at the entry `KT79-05`, its `hpref`
row**, filed under precedent key `P-53` of `ledger/book-reference/_precedents.md`. Written out in
full: tenet (i), `hU`, with the link `hpref` — the person prefers `P` to `Q` exactly when
`U P > U Q`. The readings not taken — a weak link and a one-way link — are separated from this one
at that row. -/
theorem problem1_problem2_not_expectedUtility (prefers : Prospect ℝ → Prospect ℝ → Prop)
    (U : Prospect ℝ → ℝ) (u : ℝ → ℝ) (hU : Expectation U u)
    (hpref : ∀ P Q : Prospect ℝ, prefers P Q ↔ U P > U Q) :
    ¬ (prefers Problem1.B Problem1.A ∧ prefers Problem2.C Problem2.D) := by
  rintro ⟨h1, h2⟩
  rw [hpref, hU, hU] at h1 h2
  simp only [Problem1.A, Problem1.B, Problem2.C, Problem2.D, Prospect.withNull, Prospect.sure,
    Prospect.expectedUtility, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton] at h1 h2
  norm_num at h1 h2
  grind

/-- **What the two modal preferences of Problems 1 and 2 imply under expected utility theory,
with `u 0 = 0`** (catalogue item `KT79-05`).

The printed text this renders is named at one host: the entry `KT79-05` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row, which
discloses in full the readings this statement takes (CLAUDE.md §2.10, the durable-prose contract,
rule 1).

**The reading this statement takes, written out in full:** the printed *the reverse inequality*
is each printed inequality with its sides exchanged, strict. The reading not taken — the negation
of each printed inequality — is separated from this one at that row.

**Its scope, expected utility theory, is disclosed in full at the entry `KT79-05`, its `hpref`
row**, filed under precedent key `P-53` of `ledger/book-reference/_precedents.md`. Written out in
full: tenet (i), `hU`, with the link `hpref` — the person prefers `P` to `Q` exactly when
`U P > U Q`. The readings not taken — a weak link and a one-way link — are separated from this one
at that row. -/
theorem problem1_problem2_utility_inequalities (prefers : Prospect ℝ → Prospect ℝ → Prop)
    (U : Prospect ℝ → ℝ) (u : ℝ → ℝ) (hU : Expectation U u)
    (hpref : ∀ P Q : Prospect ℝ, prefers P Q ↔ U P > U Q) (hu0 : u 0 = 0) :
    (prefers Problem1.B Problem1.A →
      u 2400 > 0.33 * u 2500 + 0.66 * u 2400 ∧ 0.34 * u 2400 > 0.33 * u 2500) ∧
    (prefers Problem2.C Problem2.D →
      u 2400 < 0.33 * u 2500 + 0.66 * u 2400 ∧ 0.34 * u 2400 < 0.33 * u 2500) := by
  refine ⟨fun h1 => ?_, fun h2 => ?_⟩
  · rw [hpref, hU, hU] at h1
    simp only [Problem1.A, Problem1.B, Prospect.sure, Prospect.expectedUtility,
      Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton, hu0] at h1
    norm_num at h1 ⊢
    grind
  · rw [hpref, hU, hU] at h2
    simp only [Problem2.C, Problem2.D, Prospect.withNull, Prospect.expectedUtility,
      Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton, hu0] at h2
    norm_num at h2 ⊢
    grind

/-- **Problem 2 is obtained from Problem 1 by eliminating a `.66` chance of winning `2400`**
(catalogue item `KT79-05`).

The printed text this renders is named at one host: the entry `KT79-05` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row, which
discloses in full the readings this statement takes (CLAUDE.md §2.10, the durable-prose contract,
rule 1).

**The reading this statement takes, written out in full:** the printed operation is read on the
chances of the outcomes — the chance of `2400` falls by `.66`, the chance of the null outcome `0`
rises by `.66`, and every other outcome keeps its chance. The readings not taken — the operation
on the prospects as objects, and the chance of `2400` removed with the rest rescaled — are
separated from this one at that row. -/
theorem problem2_chance_eq_problem1_eliminating :
    (∀ z : ℝ, Problem2.C.chance z =
      Problem1.A.chance z - (if z = 2400 then 0.66 else 0) + (if z = 0 then 0.66 else 0)) ∧
    (∀ z : ℝ, Problem2.D.chance z =
      Problem1.B.chance z - (if z = 2400 then 0.66 else 0) + (if z = 0 then 0.66 else 0)) := by
  refine ⟨fun z => ?_, fun z => ?_⟩
  · simp only [Prospect.chance, Problem2.C, Problem1.A, Prospect.withNull,
      Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton]
    by_cases h1 : z = 2500
    · subst h1
      norm_num
    by_cases h2 : z = 2400
    · subst h2
      norm_num
    by_cases h3 : z = 0
    · subst h3
      norm_num
    simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, h2, h3]
  · simp only [Prospect.chance, Problem2.D, Problem1.B, Prospect.withNull, Prospect.sure,
      Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton]
    by_cases h2 : z = 2400
    · subst h2
      norm_num
    by_cases h3 : z = 0
    · subst h3
      norm_num
    simp [Ne.symm h2, Ne.symm h3, h2, h3]

/-- **The modal pattern of Problems 3 and 4 is not that of expected utility theory** (catalogue
item `KT79-05`).

The printed text this renders is named at one host: the entry `KT79-05` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row, which
discloses in full the readings this statement takes (CLAUDE.md §2.10, the durable-prose contract,
rule 1).

**The readings this statement takes, written out in full:** the printed *set u(0) = 0* is a
step of the printed demonstration, and the claim is registered for every `u`; and this theorem is
one of the per-pair statements rendering the printed sentences the `— (conclusion) —` rows of
`problem7_problem8_not_expectedUtility` and `problem3'_problem4'_not_expectedUtility` name.

**Its scope, expected utility theory, is disclosed in full at the entry `KT79-05`, its `hpref`
row**, filed under precedent key `P-53` of `ledger/book-reference/_precedents.md`. Written out in
full: tenet (i), `hU`, with the link `hpref` — the person prefers `P` to `Q` exactly when
`U P > U Q`. The readings not taken — a weak link and a one-way link — are separated from this one
at that row. -/
theorem problem3_problem4_not_expectedUtility (prefers : Prospect ℝ → Prospect ℝ → Prop)
    (U : Prospect ℝ → ℝ) (u : ℝ → ℝ) (hU : Expectation U u)
    (hpref : ∀ P Q : Prospect ℝ, prefers P Q ↔ U P > U Q) :
    ¬ (prefers Problem3.B Problem3.A ∧ prefers Problem4.C Problem4.D) := by
  rintro ⟨h1, h2⟩
  rw [hpref, hU, hU] at h1 h2
  simp only [Problem3.A, Problem3.B, Problem4.C, Problem4.D, Prospect.withNull, Prospect.sure,
    Prospect.expectedUtility, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton] at h1 h2
  norm_num at h1 h2
  grind

/-- **What the two modal choices of Problems 3 and 4 imply under expected utility theory, with
`u 0 = 0` and `0 < u 4000`** (catalogue item `KT79-05`, entry `KT79-05(2.1-2.2)`) — **our
corrected self-set target**, paired with the book-literal record `KT79-05(2.1-2.2)-book`, which
registers the printed sentence untouched, `BOOK-ISSUE`.

The printed text this renders is named at one host: the entry `KT79-05(2.1-2.2)` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `— (conclusion) —` row, which points at the
rows of `KT79-05(2.1-2.2)-book` that transcribe it (CLAUDE.md §2.10, the durable-prose contract,
rule 1).

**The added condition, stated openly:** `hu4000 : 0 < u 4000`, which the printed sentence does
not carry. Its row is the `hu4000` row of the entry `KT79-05(2.1-2.2)`, `BOOK-ISSUE`, with the
counterexample that makes it load-bearing.

**The reading this statement takes, written out in full:** the printed *the reverse inequality*
is the printed inequality with its sides exchanged, strict. The reading not taken — its negation —
is separated from this one at that entry's `— (conclusion) —` row.

**Its scope, expected utility theory, is disclosed in full at the entry `KT79-05(2.1-2.2)`, its
`hpref` row**, filed under precedent key `P-53` of `ledger/book-reference/_precedents.md`. Written
out in full: tenet (i), `hU`, with the link `hpref` — the person prefers `P` to `Q` exactly when
`U P > U Q`. The readings not taken — a weak link and a one-way link — are separated from this one
at that row. -/
theorem problem3_problem4_utility_ratio (prefers : Prospect ℝ → Prospect ℝ → Prop)
    (U : Prospect ℝ → ℝ) (u : ℝ → ℝ) (hU : Expectation U u)
    (hpref : ∀ P Q : Prospect ℝ, prefers P Q ↔ U P > U Q) (hu0 : u 0 = 0)
    (hu4000 : 0 < u 4000) :
    (prefers Problem3.B Problem3.A → u 3000 / u 4000 > 4 / 5) ∧
    (prefers Problem4.C Problem4.D → u 3000 / u 4000 < 4 / 5) := by
  refine ⟨fun h1 => ?_, fun h2 => ?_⟩
  · rw [hpref, hU, hU] at h1
    simp only [Problem3.A, Problem3.B, Prospect.withNull, Prospect.sure, Prospect.expectedUtility,
      Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton, hu0] at h1
    rw [gt_iff_lt, lt_div_iff₀ hu4000]
    norm_num at h1 ⊢
    grind
  · rw [hpref, hU, hU] at h2
    simp only [Problem4.C, Problem4.D, Prospect.withNull, Prospect.expectedUtility,
      Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton, hu0] at h2
    rw [div_lt_iff₀ hu4000]
    norm_num at h2 ⊢
    grind

set_option linter.style.longLine false in
/-!
### The printed sentence of Problems 3 and 4 — the book-literal record `KT79-05(2.1-2.2)-book`

RECORD-SHAPE: NO DECLARATION — the paper defines no "choice" at this object type; nothing is registered under this ID.

The printed sentence is transcribed, with its page, in the ledger entry `KT79-05(2.1-2.2)-book`
(`ledger/paper-reference/KahnemanTversky1979.md`), which also carries the vocabulary test that
puts this record in the declaration-free shape of `ledger/book-reference/_format.md`'s
*undetermined-content* exception — trigger B. The theorem above is the corrected self-set target
paired with that record.
-/

/-- **The modal pattern of Problems 5 and 6 is not that of expected utility theory** (catalogue
item `KT79-05`).

The printed text this renders is named at one host: the entry `KT79-05` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row, which
discloses in full the readings this statement takes (CLAUDE.md §2.10, the durable-prose contract,
rule 1).

**The reading this statement takes, written out in full:** this theorem is one of the four
per-pair statements rendering the printed sentence the `— (conclusion) —` row of
`problem7_problem8_not_expectedUtility` names; the outcomes of Problems 5 and 6 are those of an
arbitrary type `T` with a null outcome `0`, the two printed tours being `tour₃` and `tour₁`.

**Its scope, expected utility theory, is disclosed in full at the entry `KT79-05`, its `hpref`
row**, filed under precedent key `P-53` of `ledger/book-reference/_precedents.md`. Written out in
full: tenet (i), `hU`, with the link `hpref` — the person prefers `P` to `Q` exactly when
`U P > U Q`. The readings not taken — a weak link and a one-way link — are separated from this one
at that row. -/
theorem problem5_problem6_not_expectedUtility {T : Type*} [Zero T] (tour₃ tour₁ : T)
    (prefers : Prospect T → Prospect T → Prop) (U : Prospect T → ℝ) (u : T → ℝ)
    (hU : Expectation U u) (hpref : ∀ P Q : Prospect T, prefers P Q ↔ U P > U Q) :
    ¬ (prefers (Problem5.B tour₁) (Problem5.A tour₃) ∧
      prefers (Problem6.C tour₃) (Problem6.D tour₁)) := by
  rintro ⟨h1, h2⟩
  rw [hpref, hU, hU] at h1 h2
  simp only [Problem5.A, Problem5.B, Problem6.C, Problem6.D, Prospect.withNull, Prospect.sure,
    Prospect.expectedUtility, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton] at h1 h2
  norm_num at h1 h2
  grind

/-- **The modal pattern of Problems 7 and 8 is not that of expected utility theory** (catalogue
item `KT79-05`).

The printed text this renders is named at one host: the entry `KT79-05` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row, which
discloses in full the readings this statement takes (CLAUDE.md §2.10, the durable-prose contract,
rule 1).

**The readings this statement takes, written out in full:** the printed *The above problems* is
every problem printed above that sentence in its section, Problems 1 to 8, and the claim is made
of each pair's modal pattern, so that sentence is rendered by this theorem together with
`problem1_problem2_not_expectedUtility`, `problem3_problem4_not_expectedUtility` and
`problem5_problem6_not_expectedUtility`; and the printed recollection of the positive prospects of
Table I is rendered, pair by pair, by this theorem and `problem3_problem4_not_expectedUtility`.

**Its scope, expected utility theory, is disclosed in full at the entry `KT79-05`, its `hpref`
row**, filed under precedent key `P-53` of `ledger/book-reference/_precedents.md`. Written out in
full: tenet (i), `hU`, with the link `hpref` — the person prefers `P` to `Q` exactly when
`U P > U Q`. The readings not taken — a weak link and a one-way link — are separated from this one
at that row. -/
theorem problem7_problem8_not_expectedUtility (prefers : Prospect ℝ → Prospect ℝ → Prop)
    (U : Prospect ℝ → ℝ) (u : ℝ → ℝ) (hU : Expectation U u)
    (hpref : ∀ P Q : Prospect ℝ, prefers P Q ↔ U P > U Q) :
    ¬ (prefers Problem7.B Problem7.A ∧ prefers Problem8.C Problem8.D) := by
  rintro ⟨h1, h2⟩
  rw [hpref, hU, hU] at h1 h2
  simp only [Problem7.A, Problem7.B, Problem8.C, Problem8.D, Prospect.withNull,
    Prospect.expectedUtility, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton] at h1 h2
  norm_num at h1 h2
  grind

/-- **The prevalent pattern of Problems 3′ and 4′ is not that of expected utility theory**
(catalogue item `KT79-05`).

The printed text this renders is named at one host: the entry `KT79-05` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row, which
discloses in full the readings this statement takes (CLAUDE.md §2.10, the durable-prose contract,
rule 1).

**The readings this statement takes, written out in full:** the printed sentence on the negative
prospects of Table I is made of each pair's prevalent pattern, so it is rendered by this theorem
together with `problem7'_problem8'_not_expectedUtility`; its *the expectation principle* and
*in the same manner* are the scope and the per-pair claim of the positive pairs.

**Its scope, expected utility theory, is disclosed in full at the entry `KT79-05`, its `hpref`
row**, filed under precedent key `P-53` of `ledger/book-reference/_precedents.md`. Written out in
full: tenet (i), `hU`, with the link `hpref` — the person prefers `P` to `Q` exactly when
`U P > U Q`. The readings not taken — a weak link and a one-way link — are separated from this one
at that row. -/
theorem problem3'_problem4'_not_expectedUtility (prefers : Prospect ℝ → Prospect ℝ → Prop)
    (U : Prospect ℝ → ℝ) (u : ℝ → ℝ) (hU : Expectation U u)
    (hpref : ∀ P Q : Prospect ℝ, prefers P Q ↔ U P > U Q) :
    ¬ (prefers Problem3'.A Problem3'.B ∧ prefers Problem4'.D Problem4'.C) := by
  rintro ⟨h1, h2⟩
  rw [hpref, hU, hU] at h1 h2
  simp only [Problem3'.A, Problem3'.B, Problem4'.C, Problem4'.D, Prospect.withNull, Prospect.sure,
    Prospect.expectedUtility, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton] at h1 h2
  norm_num at h1 h2
  grind

/-- **The prevalent pattern of Problems 7′ and 8′ is not that of expected utility theory**
(catalogue item `KT79-05`).

The printed text this renders is named at one host: the entry `KT79-05` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row, which
discloses in full the readings this statement takes (CLAUDE.md §2.10, the durable-prose contract,
rule 1).

**The reading this statement takes, written out in full:** this theorem is one of the two
per-pair statements rendering the printed sentence the `— (conclusion) —` row of
`problem3'_problem4'_not_expectedUtility` names.

**Its scope, expected utility theory, is disclosed in full at the entry `KT79-05`, its `hpref`
row**, filed under precedent key `P-53` of `ledger/book-reference/_precedents.md`. Written out in
full: tenet (i), `hU`, with the link `hpref` — the person prefers `P` to `Q` exactly when
`U P > U Q`. The readings not taken — a weak link and a one-way link — are separated from this one
at that row. -/
theorem problem7'_problem8'_not_expectedUtility (prefers : Prospect ℝ → Prospect ℝ → Prop)
    (U : Prospect ℝ → ℝ) (u : ℝ → ℝ) (hU : Expectation U u)
    (hpref : ∀ P Q : Prospect ℝ, prefers P Q ↔ U P > U Q) :
    ¬ (prefers Problem7'.A Problem7'.B ∧ prefers Problem8'.D Problem8'.C) := by
  rintro ⟨h1, h2⟩
  rw [hpref, hU, hU] at h1 h2
  simp only [Problem7'.A, Problem7'.B, Problem8'.C, Problem8'.D, Prospect.withNull,
    Prospect.expectedUtility, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton] at h1 h2
  norm_num at h1 h2
  grind

end Papers.KahnemanTversky1979
