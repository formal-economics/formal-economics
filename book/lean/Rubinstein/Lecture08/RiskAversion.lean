/-
Lecture 8 — Risk Aversion: the expectation of a monetary lottery, risk-averse
preferences, and the concavity characterization.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 8, section *Risk Aversion*, printed pp. 115–116
(PDF pp. 125–126); the degenerate lottery `[x]` is recalled printed p. 113.

This file formalizes the section's vocabulary and its Claim:

* the **degenerate lottery** `[x]` yielding the prize `x` with certainty
  (recalled printed p. 113) — `Lottery.degenerate`;
* the **expectation** `E(p) = Σ_{z∈Z} p(z)·z` of a lottery (printed p. 115) —
  `Lottery.expectation`;
* **risk aversion** of a preference `≽` on `L(Z)` — `[E(p)] ≽ p` for every
  lottery `p` (printed p. 115) — `WeakPreference.RiskAverse`;
* the **Claim** (printed p. 116): a preference on `L(Z)` represented by the vNM
  utility function `u` is risk averse iff `u` is concave — registered as **two**
  statements under the two-entry discipline (CLAUDE.md §2.8):
  `WeakPreference.riskAverse_iff_concaveOn_book`, the printed sentence over a
  generic prize space, verbatim and untouched (ledger `L08-C2-book`), and
  `WeakPreference.riskAverse_iff_concaveOn`, our corrected self-set target,
  which adds `hZ : Convex ℝ Z` (ledger `L08-C2`).

It is a separate concept file from `MonetaryLotteries.lean` (the lottery-space
vocabulary and first-order stochastic dominance): risk attitude is the book's
next section and its own concept, and it alone needs the preference /
representation and convexity imports (CLAUDE.md §2.3, §3.1 — grow on demand).

Imports (narrow, CLAUDE.md §3.4): `Rubinstein.Lecture08.MonetaryLotteries`
supplies the lottery space `L(Z)` and the expected-utility functional `Eu`;
`Rubinstein.Lecture02.Utility` supplies `Represents` (Lecture 2's sense in
which a real-valued function represents a preference) and — transitively —
Lecture 1's `WeakPreference`; `Rubinstein.Lecture01.Indifference` supplies
`WeakPreference.Strict`; `Mathlib.Analysis.Convex.Function` supplies
`ConcaveOn` (and, transitively, `Convex`); `Mathlib.Analysis.Convex.Jensen`
supplies the finite Jensen inequality `ConcaveOn.le_map_sum` (a concave
function's value at a convex combination of finitely many points is at least
the convex combination of its values), the analytic core of the
risk-aversion / concavity equivalence.
-/

import Rubinstein.Lecture08.MonetaryLotteries
import Rubinstein.Lecture02.Utility
import Rubinstein.Lecture01.Indifference
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen

namespace Rubinstein.Lecture08

open Rubinstein.Lecture01 Rubinstein.Lecture02

variable {Z : Set ℝ}

/-!
## The degenerate lottery `[x]` (Lecture 8, printed p. 113)

> *"Recall that `[x]` denotes the lottery which yields the prize `x` with
> certainty."* (printed p. 113)

A lottery on `Z` carries its support inside `Z` (`Lottery.support_subset`), so
writing `[x]` in Lean requires a term `hx : x ∈ Z`: it is the domain fact placing
`[x]` in `L(Z)`. The `DecidableEq ℝ` needed by the `if` is supplied classically
inside the body (as in Lecture 7's `Lottery.degenerate`) — it is not a
hypothesis.
-/

/-- The **degenerate lottery** `[x]` (Lecture 8, printed p. 113): the lottery
yielding the prize `x` with certainty — probability `1` on `x` and `0`
elsewhere. `hx : x ∈ Z` is the domain fact placing `[x]` in `L(Z)`. -/
noncomputable def Lottery.degenerate (x : ℝ) (hx : x ∈ Z) : Lottery Z :=
  letI := Classical.decEq ℝ
  { prob := fun z => if z = x then 1 else 0
    nonneg := by intro z; split <;> norm_num
    support_subset := fun z hz => by
      rcases eq_or_ne z x with h | h
      · exact h ▸ hx
      · exact absurd (if_neg h) hz
    finite_support := Set.Finite.subset (Set.finite_singleton x) fun z hz => by
      rcases eq_or_ne z x with h | h
      · exact h
      · exact absurd (if_neg h) hz
    total_one := by
      rw [finsum_eq_single _ x fun z hz => if_neg hz]
      exact if_pos rfl }

/-!
## Expectation and risk aversion (Lecture 8, printed p. 115)

> *"Let `E(p)` be the expectation of the lottery `p`, that is,
> `E(p) = Σ_{z∈Z} p(z)z`. We say that `≽` is risk averse if for any lottery
> `p`, `[E(p)] ≽ p`. (This is a limited definition as it applies only in the
> case that the prizes are one dimensional.)"* (printed p. 115)

### Modeling decision — `[E(p)]` and the presupposed availability of the mean prize

The printed sentence quantifies over every lottery and writes `[E(p)]` at the
**computed** prize `E(p)`, whose availability `E(p) ∈ Z` it presupposes but never
states — `Z` is only *"a set of real numbers"* (printed p. 113), and the same page
adds *"While in Lecture 7 we assumed that the set `Z` is finite, we now apply the
expected utility approach to an infinite set."* Lean cannot write
`[E(p)]` without a term of `E(p) ∈ Z` (`Lottery.support_subset`), so a rendering
must place that membership somewhere, and the two placements are **not
equivalent**: **guard** it, as a binder inside the universal the printed sentence
quantifies over (`∀ p (hE : E(p) ∈ Z), [E(p)] ≽ p`), or **assert** it inside the
definiens (`∀ p, ∃ hE : E(p) ∈ Z, [E(p)] ≽ p`).

**`RiskAverse` guards it.** The printed sentence fixes neither placement — it is
an unrestricted universal with no antecedent, and `[E(p)]` is a partial term — so
no ledger row is FAITHFUL on that sentence alone, and the fork stays disclosed
here and in every entry row that carries the notion. The election is recorded in
`ledger/STATUS.md`: the owner-delegated panel verdict (7) of 2026-08-02, and
`OWNER RULING 2026-08-05b`.

**The warrant is the book's own operation on the notion.** Printed p. 122 is where
the book puts risk aversion to work, and its first step names a prize space that
is not convex: *"Verify that it is sufficient to prove the claim when we confine
ourselves to a `Δ − grid` prize space `Z = {x | x = nΔ for some integer n}`."*
The asserted rendering requires **every** lottery's mean to be a prize; on that
grid the lottery putting weight `½` on `0` and `½` on `Δ` has mean `Δ/2`, which is
not an integer multiple of `Δ`, so the asserted notion is satisfied there by no
preference whatever — a hypothesis standing on it would be empty exactly where the
book's own printed proof runs.

**What separates the two renderings is a fact about the renderings**, never a
claim about which one the printed sentence means. The separating instance, with
its compiling artifact, is recorded at finding **F1** of the
`2026-08-02 — AUDIT-VERDICT of L08-C2
(Rubinstein.Lecture01.WeakPreference.riskAverse_iff_concaveOn)` entry **whose
Verdict line reads PASS** (`ledger/audit-log/Lecture08.md`; two entries share
that heading, the other one's Verdict line reading *"DEFECT → fleet
coordinator"*). The guarded notion still discriminates: on `Z = ℝ` the
`Eu`-represented preference at `u = exp` fails it at `½[0] ⊕ ½[2]`, whose mean is
`1`, since `exp 1 < (exp 0 + exp 2)/2`.

(`MoreRiskAverse.lean`'s certainty equivalent keeps the **asserted** form,
`∃ hc : c ∈ Z, [c] ∼ p`, on its own printed warrant rather than by analogy with
this one: printed p. 116 says *"the certainty equivalence of a lottery `p`,
denoted by `CE(p)`, is a prize satisfying `[CE(p)] ∼ p`"* — there the membership
is the book's own word *"prize"*, not a presupposition.)
-/

/-- The **expectation** `E(p) = Σ_{z∈Z} p(z)·z` of a lottery (Lecture 8,
printed p. 115): the mean prize of `p` — a genuinely finite sum, by the finite
support of `p` (the summand vanishes off the support). -/
noncomputable def Lottery.expectation (p : Lottery Z) : ℝ :=
  ∑ᶠ z, p.prob z * z

/-- **Risk aversion** (Lecture 8, printed p. 115): `≽` is *risk averse* when
*"for any lottery `p`, `[E(p)] ≽ p`"* — whenever `p`'s expectation is itself an
available prize, the sure prize equal to it is weakly preferred to `p`. The
availability `E(p) ∈ Z`, which the printed sentence presupposes but does not
state, is **guarded** — a binder inside the universal the printed sentence
quantifies over — rather than asserted inside the definiens or hypothesized on
`Z`. The printed sentence fixes neither placement; the election and its warrant
are in the section comment above. -/
def _root_.Rubinstein.Lecture01.WeakPreference.RiskAverse
    (w : WeakPreference (Lottery Z)) : Prop :=
  ∀ (p : Lottery Z) (hE : p.expectation ∈ Z),
    w.rel (Lottery.degenerate p.expectation hE) p

/-!
## The Claim (Lecture 8, printed p. 116) — ledger `L08-C2` and `L08-C2-book`

> **Claim:** *"Let `≽` be a preference on `L(Z)` represented by the vNM
> utility function `u`. The preference relation `≽` is risk averse iff `u` is
> concave."* (printed p. 116)

### Two registered statements, under the two-entry discipline (CLAUDE.md §2.8)

Under the guarded rendering of printed p. 115 the printed sentence is **false
over a generic prize space** — and false on an **infinite** one, so the warrant
does not turn on how printed p. 113's *"While in Lecture 7 we assumed that the
set `Z` is finite, we now apply the expected utility approach to an infinite
set."* is read. Take the book's own printed `Δ`-grid at `Δ = 1`,
`Z = {x | x = n for some integer n}` (*"a `Δ − grid` prize space
`Z = {x | x = nΔ for some integer n}`"*, printed p. 122) — infinite, and not
convex — with `u = id`. There the guarded notion **holds** (with `u = id` the
expected utility of a lottery is its expectation, so the comparison
`u(E(p)) ≥ Eu(p)` is an equality wherever the guard fires) while
`ConcaveOn ℝ Z id` **fails**, `Z` not being convex; every hypothesis printed
p. 116 carries is met, so the biconditional is false there. Further refuting
instances — including one that refutes under the **unguarded** printed inequality
*"`u(αx + (1 − α)y) ≥ αu(x) + (1 − α)u(y)`"* (printed p. 116) rather than under
`ConcaveOn` — are recorded with their compiling artifacts and their provenance in
this lecture's tracked audit log (`ledger/audit-log/Lecture08.md`).

So the item takes the fixed two-entry disposition:

* **`L08-C2-book`** — `riskAverse_iff_concaveOn_book` at the foot of this file:
  the printed sentence registered over a generic `Z`, **verbatim and untouched**,
  with nothing added to rescue it;
* **`L08-C2`** — `riskAverse_iff_concaveOn`, **our corrected self-set target**,
  which adds `hZ : Convex ℝ Z`. That condition is **book-absent** and
  **load-bearing**, by the instance above. It is classified **BOOK-ISSUE**
  in the ledger and is stated openly here rather than folded into the printed
  claim.

### Modeling decisions

**The hypotheses are the Claim's own printed sentence: a preference `≽` on
`L(Z)` and the representation of `≽` by `Eu`.** The representation (Lecture 2's
`Represents`) is the *given datum* — not the vNM axioms plus an appeal to the
representation theorem, which the book explicitly declines to extend to an
infinite prize space (printed p. 113).

**The lecture's p. 113 framing sentence is confronted, not passed over.** It
reads, verbatim:

> *"We will assume that `≽` satisfies **monotonicity**: if `a > b` then
> `[a] ≻ [b]`. **From hereon**, the discussion focuses on preference relations
> over the space of lotteries for which there is an **increasing and
> continuous** function `u`, such that the preference relation over lotteries
> is represented by the function `Eu(p) = Σ_{z∈Z} p(z)u(z)`."* (printed p. 113)

Its *rhetorical* reach is lecture-global — it is the licence to speak of `u`
and `Eu` at all, standing in for the infinite-`Z` axiomatization the book
declines to give. But **a framing sentence is not a hypothesis supplier**
(precedent key `P-8`, `ledger/book-reference/_precedents.md`; `L08-C2` is its
setter): a statement's hypotheses are the conditions its **own** printed sentence
carries, and p. 116's sentence reads, in full: *"Let `≽` be a preference on `L(Z)`
represented by the vNM utility function `u`."* (printed p. 116). So
monotonicity of `≽`, "`u` increasing" and "`u` continuous" are **not**
hypothesized here. No artifact is owed for *not* importing — under `P-8` the
burden falls on an import — but the two facts below are recorded because they
show the omission is not a convenience: importing either condition would
*narrow the printed Claim*. Each carries a compiling witness, derived from
nothing in the Claim below, whose provenance is in this lecture's tracked audit
log (`ledger/audit-log/Lecture08.md`):

* with `Z = ℝ` and `u(x) = −x`, every hypothesis p. 116 prints holds and
  **both** sides of its biconditional fire, while "`u` increasing" fails — a
  content-firing instance the printed Claim covers and an
  "increasing"-narrowed statement would not (`importing_increasing_would_narrow`);
* with `Z = ℝ` and a step `u`, the printed biconditional again holds (both
  sides false) while "`u` continuous" fails
  (`importing_continuity_would_exclude`).

The contrast inside the lecture is the book's own: p. 118's Claim (L08-C3)
prints *"represented by **increasing and continuous** vNM utility functions"*
in its own statement sentence and its proof uses both, so there the two
conditions **are** carried.

**"`u` is concave" is Mathlib's `ConcaveOn ℝ Z u`** — the standard notion of
a concave real function on the prize domain `Z` (the book invokes concavity
by name without defining it, and recalls its standard properties, printed
pp. 115–116). Bundle check against the book: `ConcaveOn ℝ Z u` is the
conjunction of (i) `Convex ℝ Z` — the domain convexity the standard notion
carries — and (ii) the inequality `a•u(x) + b•u(y) ≤ u(a•x + b•y)` for
`x, y ∈ Z` and weights `0 ≤ a, b` with `a + b = 1`. Conjunct (i) is the printed
word rather than an addition to it, on the book's own recalled property 2:
*"The Jensen Inequality: For any finite sequence `(α_k)_{k=1,…,K}` of positive
numbers that sum up to 1, `u(Σ_{k=1}^K α_k x_k) ≥ Σ_{k=1}^K α_k u(x_k)`"*
(printed p. 115) — the inequality is asserted **at the convex combination**, so
the notion the book recalls carries its domain's convexity. That rendering was
adjudicated NO-DEFECT at finding **F2** of the `2026-08-02 — AUDIT-VERDICT of
L08-C2 (Rubinstein.Lecture01.WeakPreference.riskAverse_iff_concaveOn)` entry
whose Verdict line reads **PASS** (`ledger/audit-log/Lecture08.md`), on those
same book lines. On the corrected target the choice is not load-bearing: `hZ`
supplies conjunct (i) outright. As for (ii)'s weights, the book's proof
establishes the inequality for `α ∈ (0,1)`; the endpoint cases `α ∈ {0,1}` are
trivial equalities, so the two ranges coincide (Mathlib's own
`concaveOn_iff_forall_pos`). `u` is totalized to `ℝ → ℝ` but constrained
and read only on `Z` (`Eu` reads it on finite supports ⊆ `Z`, `ConcaveOn`
on `Z`), exactly as in `MonetaryLotteries.lean`.
-/

-- (Internal helper for `L08-C2`, not a book item.) The expected utility of the
-- degenerate lottery `[c]` is `u c`: all its mass sits on the single prize `c`.
lemma Lottery.expectedUtility_degenerate (c : ℝ) (hc : c ∈ Z) (u : ℝ → ℝ) :
    (Lottery.degenerate c hc).expectedUtility u = u c := by
  simp only [Lottery.expectedUtility]
  rw [finsum_eq_single (fun z => (Lottery.degenerate c hc).prob z * u z) c
      (fun z hz => by simp [Lottery.degenerate, hz])]
  simp [Lottery.degenerate]

-- (Internal helper for `L08-C2`, not a book item.) The expectation `E(p)` as a
-- `Finset` sum over any finite `T ⊇ supp p` (the `u = id` specialization of
-- `expectedUtility_eq_finsetSum`).
lemma Lottery.expectation_eq_finsetSum (p : Lottery Z) (T : Finset ℝ)
    (hT : Function.support p.prob ⊆ ↑T) : p.expectation = ∑ z ∈ T, p.prob z * z := by
  have h := Lottery.expectedUtility_eq_finsetSum p (fun z => z) T hT
  simpa only [Lottery.expectation, Lottery.expectedUtility] using h

-- (Internal helper for `L08-C2`, not a book item.) The two-point lottery
-- `a·[x] ⊕ b·[y]` — probability `a` on `x`, `b` on `y` (the book's `αx ⊕ (1−α)y`).
-- A proof-internal data scaffold (a `def`, since a lottery is data), witnessing
-- the "risk averse ⇒ concave" direction. Correct also when `x = y` (mass `a + b`
-- on `x`), so no case split on `x = y` is needed downstream.
noncomputable def twoPointLottery (x y a b : ℝ) (hx : x ∈ Z) (hy : y ∈ Z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : Lottery Z :=
  { prob := fun z => (if z = x then a else 0) + (if z = y then b else 0)
    nonneg := fun z => add_nonneg (by split_ifs; exacts [ha, le_refl 0])
      (by split_ifs; exacts [hb, le_refl 0])
    support_subset := by
      intro z hz
      rw [Function.mem_support] at hz
      by_contra hzZ
      refine hz ?_
      have hzx : z ≠ x := fun h => hzZ (by rw [h]; exact hx)
      have hzy : z ≠ y := fun h => hzZ (by rw [h]; exact hy)
      change (if z = x then a else 0) + (if z = y then b else 0) = 0
      rw [if_neg hzx, if_neg hzy, add_zero]
    finite_support := by
      apply Set.Finite.subset ((Set.finite_singleton y).insert x)
      intro z hz
      rw [Function.mem_support] at hz
      by_contra hc
      rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
      refine hz ?_
      rw [if_neg hc.1, if_neg hc.2, add_zero]
    total_one := by
      have hfx : (Function.support (fun z => if z = x then a else 0)).Finite := by
        apply Set.Finite.subset (Set.finite_singleton x)
        intro z hz
        simp only [Function.mem_support, Set.mem_singleton_iff] at hz ⊢
        by_contra hzx
        exact hz (if_neg hzx)
      have hfy : (Function.support (fun z => if z = y then b else 0)).Finite := by
        apply Set.Finite.subset (Set.finite_singleton y)
        intro z hz
        simp only [Function.mem_support, Set.mem_singleton_iff] at hz ⊢
        by_contra hzy
        exact hz (if_neg hzy)
      change (∑ᶠ z, ((if z = x then a else 0) + (if z = y then b else 0))) = 1
      rw [finsum_add_distrib hfx hfy,
          finsum_eq_single (fun z => if z = x then a else 0) x (fun z hz => if_neg hz),
          finsum_eq_single (fun z => if z = y then b else 0) y (fun z hz => if_neg hz)]
      simpa using hab }

-- (Internal helper for `L08-C2`, not a book item.) Expected utility of the
-- two-point lottery: `Eu = a·u(x) + b·u(y)`.
lemma twoPointLottery_expectedUtility (x y a b : ℝ) (hx : x ∈ Z) (hy : y ∈ Z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u : ℝ → ℝ) :
    (twoPointLottery x y a b hx hy ha hb hab).expectedUtility u = a * u x + b * u y := by
  have hprob : (twoPointLottery x y a b hx hy ha hb hab).prob
      = fun z => (if z = x then a else 0) + (if z = y then b else 0) := rfl
  have hfx : (Function.support (fun z => (if z = x then a else 0) * u z)).Finite := by
    apply Set.Finite.subset (Set.finite_singleton x)
    intro z hz
    simp only [Function.mem_support, Set.mem_singleton_iff] at hz ⊢
    by_contra hzx
    exact hz (mul_eq_zero_of_left (if_neg hzx) (u z))
  have hfy : (Function.support (fun z => (if z = y then b else 0) * u z)).Finite := by
    apply Set.Finite.subset (Set.finite_singleton y)
    intro z hz
    simp only [Function.mem_support, Set.mem_singleton_iff] at hz ⊢
    by_contra hzy
    exact hz (mul_eq_zero_of_left (if_neg hzy) (u z))
  simp only [Lottery.expectedUtility, hprob, add_mul]
  rw [finsum_add_distrib hfx hfy,
      finsum_eq_single (fun z => (if z = x then a else 0) * u z) x
        (fun z hz => mul_eq_zero_of_left (if_neg hz) (u z)),
      finsum_eq_single (fun z => (if z = y then b else 0) * u z) y
        (fun z hz => mul_eq_zero_of_left (if_neg hz) (u z))]
  simp

-- (Internal helper for `L08-C2`, not a book item.) Expectation of the two-point
-- lottery: `E = a·x + b·y` (the `u = id` specialization of the previous lemma).
lemma twoPointLottery_expectation (x y a b : ℝ) (hx : x ∈ Z) (hy : y ∈ Z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (twoPointLottery x y a b hx hy ha hb hab).expectation = a * x + b * y := by
  have h := twoPointLottery_expectedUtility x y a b hx hy ha hb hab (fun z => z)
  simpa only [Lottery.expectation, Lottery.expectedUtility] using h

-- (Internal helper for `L08-C2`, not a book item.) On a convex prize space every
-- lottery's expectation is itself a prize: `E(p) = Σᶠ z, p(z)·z` is a convex
-- combination of the prizes in `p`'s support (weights `p.nonneg` summing to `1`
-- by `p.total_one`, points in `Z` by `p.support_subset`).
lemma Lottery.expectation_mem_of_convex (hZ : Convex ℝ Z) (p : Lottery Z) :
    p.expectation ∈ Z := by
  have h := hZ.finsum_mem (w := p.prob) (z := fun z : ℝ => z)
    (fun i => p.nonneg i) p.total_one (fun i hi => p.support_subset hi)
  simpa only [Lottery.expectation, smul_eq_mul] using h

-- (Internal helper for `L08-C2`, not a book item.) The book's second paragraph
-- (printed p. 116): *"For all `α ∈ (0,1)` and for all `x, y ∈ Z`, we have by
-- risk aversion `[αx + (1−α)y] ≽ αx ⊕ (1−α)y` and thus
-- `u(αx + (1−α)y) ≥ αu(x) + (1−α)u(y)`."* Stated in `ConcaveOn`'s own binder
-- shape, so the assembly below is a pairing. `hZ` is what fires the guard on
-- `RiskAverse`: it places the two-point lottery's mean `a·x + b·y` in `Z`.
lemma aux_concaveIneq_of_riskAverse (w : WeakPreference (Lottery Z)) (u : ℝ → ℝ)
    (hrep : Represents w (Lottery.expectedUtility u)) (hRA : w.RiskAverse)
    (hZ : Convex ℝ Z) :
    ∀ ⦃x⦄, x ∈ Z → ∀ ⦃y⦄, y ∈ Z → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • u x + b • u y ≤ u (a • x + b • y) := by
  intro x hx y hy a b ha hb hab
  have hE : (twoPointLottery x y a b hx hy ha hb hab).expectation ∈ Z :=
    Lottery.expectation_mem_of_convex hZ _
  have hle := hRA (twoPointLottery x y a b hx hy ha hb hab) hE
  -- Transport the preference `[E] ≽ a·[x] ⊕ b·[y]` through the representation.
  have h := (hrep _ _).mp hle
  -- Rewrite `Eu` of the degenerate lottery FIRST: that moves the expectation out
  -- of `Lottery.degenerate`'s dependent argument slot, so it can then be rewritten.
  rw [Lottery.expectedUtility_degenerate, twoPointLottery_expectedUtility] at h
  rw [twoPointLottery_expectation] at h
  simpa only [smul_eq_mul] using h

-- (Internal helper for `L08-C2`, not a book item.) The book's first paragraph
-- (printed p. 116): the Jensen inequality at the level of a lottery —
-- `Eu(p) ≤ u(E(p))` for a concave `u`. `Eu(p)` and `E(p)` are the same convex
-- combination over `p`'s (finite) support, of the `u`-values and of the prizes
-- respectively, so this is Mathlib's finite Jensen `ConcaveOn.le_map_sum`.
lemma Lottery.expectedUtility_le_of_concaveOn (u : ℝ → ℝ) (hcon : ConcaveOn ℝ Z u)
    (p : Lottery Z) : p.expectedUtility u ≤ u p.expectation := by
  have hT : Function.support p.prob ⊆ ↑(p.finite_support.toFinset) :=
    (p.finite_support.coe_toFinset).ge
  have hJ := hcon.le_map_sum (t := p.finite_support.toFinset) (w := p.prob)
    (p := fun z : ℝ => z) (fun i _ => p.nonneg i)
    (Lottery.sum_prob_eq_one p _ hT)
    (fun i hi => p.support_subset (p.finite_support.mem_toFinset.mp hi))
  rw [Lottery.expectedUtility_eq_finsetSum p u _ hT,
      Lottery.expectation_eq_finsetSum p _ hT]
  simpa only [smul_eq_mul] using hJ

/-- **Our corrected self-set target for the Claim** (Lecture 8, printed p. 116):
*"Let `≽` be a preference on `L(Z)` represented by the vNM utility function `u`.
The preference relation `≽` is risk averse iff `u` is concave."* — a genuine
two-way biconditional, on a prize space closed under convex combination.

**`hZ : Convex ℝ Z` is ours, not the book's, and it is disclosed rather than
folded in.** It is load-bearing: without it the biconditional is false, and
false on an infinite prize space — the refuting instances are in the section
comment above.
The printed sentence itself stays registered untouched as
`riskAverse_iff_concaveOn_book` (ledger `L08-C2-book`); this statement is ledger
`L08-C2`, and the row for `hZ` is **BOOK-ISSUE**.

The Claim's own printed sentence supplies the other two hypotheses — a preference
on `L(Z)`, and its representation by `Eu`. -/
theorem _root_.Rubinstein.Lecture01.WeakPreference.riskAverse_iff_concaveOn
    (w : WeakPreference (Lottery Z)) (u : ℝ → ℝ)
    (hrep : Represents w (Lottery.expectedUtility u)) (hZ : Convex ℝ Z) :
    w.RiskAverse ↔ ConcaveOn ℝ Z u := by
  constructor
  · -- (⇒) The book's second paragraph: instantiate risk aversion at the two-point
    -- lottery `a·[x] ⊕ b·[y]`, whose mean `a·x + b·y` is a prize by `hZ`. That is
    -- `ConcaveOn`'s inequality conjunct; `hZ` is its domain conjunct.
    intro hRA
    exact ⟨hZ, aux_concaveIneq_of_riskAverse w u hrep hRA hZ⟩
  · -- (⇐) The book's first paragraph: Jensen at the level of a lottery. The guard
    -- binder already supplies `E(p) ∈ Z`, and Jensen gives `Eu(p) ≤ u(E(p))`, which
    -- is `Eu([E(p)])`; the representation turns that back into `[E(p)] ≽ p`.
    intro hcon p _
    refine (hrep _ _).mpr ?_
    rw [ge_iff_le, Lottery.expectedUtility_degenerate]
    exact Lottery.expectedUtility_le_of_concaveOn u hcon p

/-!
## The printed sentence over a general prize space — ledger `L08-C2-book`

The book-literal half of the two-entry disposition: printed p. 116's Claim
registered over a generic prize space, **verbatim and untouched**, with no
condition added to rescue it. Our corrected version is
`riskAverse_iff_concaveOn` above, which carries `hZ : Convex ℝ Z` openly.

**Vocabulary (the STEP 3 check).** Every term of the printed sentence has a
registered rendering at the object type this sentence applies it to, and this
declaration is written from those and from nothing else: *"a preference on
`L(Z)`"* is `WeakPreference (Lottery Z)`; *"represented by the vNM utility
function `u`"* is `Represents w (Lottery.expectedUtility u)`; *"is risk averse"*
is `WeakPreference.RiskAverse`; *"`u` is concave"* is `ConcaveOn ℝ Z u`.

**Inherited elections, disclosed.** Two of those renderings elect between
non-equivalent readings of the book's printed words.

1. *"for any lottery `p`, `[E(p)] ≽ p`"* (printed p. 115) → **guarded**, not
   asserted. **Electing entry:** `L08-C2` — this file's `RiskAverse`, whose
   section comment carries the election and its warrant. **Gate artifact:**
   `guard_reading_falsifies_the_printed_claim`, at finding **F1** of the
   `2026-08-02 — AUDIT-VERDICT of L08-C2
   (Rubinstein.Lecture01.WeakPreference.riskAverse_iff_concaveOn)` entry whose
   Verdict line reads **PASS** (`ledger/audit-log/Lecture08.md`).
2. *"`u` is concave"* (printed p. 116, never defined there) → `ConcaveOn ℝ Z u`,
   which bundles `Convex ℝ Z`, rather than the printed inequality alone.
   **Electing entry:** `L08-C2`, its `— (conclusion) —` row. **Gate artifact:**
   finding **F2** of that same entry.

**What the falsity claim is conditional on, and what it is not.** It is
conditional on **election 1**: under the *asserted* reading of printed p. 115
this printed sentence is a **theorem over an arbitrary prize space, with no
condition on `Z`** — the compiling witness is
`printed_claim_is_a_theorem_under_assert`, with its provenance in this
lecture's tracked audit log (`ledger/audit-log/Lecture08.md`). It does **not**
turn on election 2 in the direction that would matter: the refuting instances in
the section comment above refute the sentence under `ConcaveOn ℝ Z u` (the
registered reading), and one of them refutes under the **unguarded** printed
inequality too. On a **third** reading — that same inequality **guarded** by
membership of the convex combination in `Z` — the `Δ`-grid instance is silent: at
`u = id` the two sides of that inequality are the same number, so that reading's
"concave" holds there.
-/

/-- **Claim** (Lecture 8, printed p. 116): *"Let `≽` be a preference on `L(Z)`
represented by the vNM utility function `u`. The preference relation `≽` is risk
averse iff `u` is concave."* — the printed sentence, registered over a generic
prize space exactly as the book states it, with **no** condition on `Z` and
nothing else added.

**This is the book-literal record of the two-entry discipline** (ledger
`L08-C2-book`): the item stays `BOOK-ISSUE` and is never `DONE`. Our corrected
self-set target is `riskAverse_iff_concaveOn` above, which adds
`hZ : Convex ℝ Z` openly. -/
theorem _root_.Rubinstein.Lecture01.WeakPreference.riskAverse_iff_concaveOn_book
    (w : WeakPreference (Lottery Z)) (u : ℝ → ℝ)
    (hrep : Represents w (Lottery.expectedUtility u)) :
    w.RiskAverse ↔ ConcaveOn ℝ Z u := by
  sorry

end Rubinstein.Lecture08

namespace Rubinstein.Lecture08

open Rubinstein.Lecture01 Rubinstein.Lecture02

variable {Z : Set ℝ}

/-- (Internal helper, not a book item.) The preference on `L(Z)`
represented by `Eu(·, u)`: `p ≽ q` iff `Eu(p) ≥ Eu(q)`. A proof-internal data
scaffold (a `def`, since a preference is data). Reflexivity, completeness and
transitivity come from `≥` on `ℝ` being a total preorder; the same construction as
`longevityPreference` in `Lecture07/Problems/LongevityQuality.lean`. -/
noncomputable def euPreference (Z : Set ℝ) (u : ℝ → ℝ) : WeakPreference (Lottery Z) where
  rel a b := a.expectedUtility u ≥ b.expectedUtility u
  refl _ := le_refl _
  complete a b _ := le_total (b.expectedUtility u) (a.expectedUtility u)
  trans _ _ _ hab hbc := le_trans hbc hab

/-- (Internal helper, not a book item.) `Eu(·, u)` represents
`euPreference Z u` — by construction. -/
lemma euPreference_represents (u : ℝ → ℝ) :
    Represents (euPreference Z u) (Lottery.expectedUtility u) := fun _ _ => Iff.rfl

/-- (Internal helper, not a book item.) Printed p. 113's
monotonicity of `≽` — *"if `a > b` then `[a] ≻ [b]`"* — transported through an
`Eu` representation: it holds exactly when `u` is strictly increasing on the
prizes. -/
lemma aux_monotone_iff_strictMonoOn (w : WeakPreference (Lottery Z)) (u : ℝ → ℝ)
    (hrep : Represents w (Lottery.expectedUtility u)) :
    (∀ (a b : ℝ) (ha : a ∈ Z) (hb : b ∈ Z), b < a →
        w.Strict (Lottery.degenerate a ha) (Lottery.degenerate b hb))
      ↔ StrictMonoOn u Z := by
  constructor
  · intro hM a ha b hb hab
    have h2 := (hM b a hb ha hab).2
    by_contra hcon
    push Not at hcon
    refine h2 ((hrep _ _).mpr ?_)
    rw [Lottery.expectedUtility_degenerate, Lottery.expectedUtility_degenerate]
    exact hcon
  · intro hS a b ha hb hba
    constructor
    · refine (hrep _ _).mpr ?_
      rw [Lottery.expectedUtility_degenerate, Lottery.expectedUtility_degenerate]
      exact le_of_lt (hS hb ha hba)
    · intro h
      have h' := (hrep _ _).mp h
      rw [Lottery.expectedUtility_degenerate, Lottery.expectedUtility_degenerate] at h'
      exact absurd (hS hb ha hba) (not_lt.mpr h')

-- (Internal helper, not a book item.)
lemma Lottery.support_degenerate_subset (x : ℝ) (hx : x ∈ Z) :
    Function.support (Lottery.degenerate x hx).prob ⊆ {x} := by
  intro z hz
  rw [Function.mem_support] at hz
  by_contra hne
  simp only [Set.mem_singleton_iff] at hne
  exact hz (by simp [Lottery.degenerate, hne])

end Rubinstein.Lecture08
