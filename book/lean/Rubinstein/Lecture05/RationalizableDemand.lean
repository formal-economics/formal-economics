/-
Lecture 5 — Demand: Consumer Choice — rationalizable demand functions and the
revealed-preference Comment.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 5, § "Rationalizable Demand Functions", printed
pp. 72–75 (PDF pp. 82–85); the demand-function definition printed p. 66 (PDF
p. 76); budget-set setting printed p. 66; monotonicity from Lecture 4 (printed
p. 49).

This file is the concept file for **rationalizability of a demand function** —
the section's question of whether a demand function (the p. 66 primitive: any
single-valued, homogeneous-of-degree-zero choice function on budget sets) is
consistent with the rational-man model.

The standing setting is the consumer setting of `ConsumerProblem.lean`,
continued: the commodity space is `nonnegOrthant K` (`L04-D1`), the preference
relation is Lecture 1's `WeakPreference` (`L01-D2`) with its derived strict
preference `WeakPreference.Strict`, the budget set is `budgetSet` (`L05-C1`,
printed p. 66), and monotonicity is Lecture 4's `WeakPreference.IsMonotone`
(printed p. 49 — the *weak* notion, as in `L05-C6`).

Why its own file (CLAUDE.md §2.3, §3.1): the rationalizability section treats
the demand function as a **primitive datum** — an arbitrary choice function on
budget sets, examined for consistency with preference maximization — a distinct
concept from `DemandFunction.lean`'s *induced* demand function (p. 70: the
maximizer of a *given* preference, under the unique-solution standing
assumption; that file is past the ≈300-line split threshold) and from the
single-budget-set claims of `ConsumerProblem.lean` (likewise past the
threshold).

Binder naming: as in the sibling Lecture-5 files, the book reserves `w` for
*wealth*, so the preference binder is `pref` (its `rel` is the book's `≿`); the
demand function binder is `demand` (the book's `x(·,·)` — the letter `x` is
kept for bundles).
-/

import Rubinstein.Lecture03.Choice
import Rubinstein.Lecture04.Monotonicity
import Rubinstein.Lecture05.ConsumerProblem
import Rubinstein.Lecture05.WalrasLaw
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Rubinstein.Lecture05

open Rubinstein.Lecture01 Rubinstein.Lecture04

/-!
## "Being rationalizable" — bare maximality (Lecture 5, printed p. 72)

The book (printed p. 72, § "Rationalizable Demand Functions"), between the
*fully rationalize* sentence and the *rationalize* sentence:

> "Alternatively, we can say that "being rationalizable" means that there are
> preferences such that the consumer's behavior is consistent with maximizing
> those preferences, that is, for any `(p, w)` the bundle `x(p, w)` is a
> `≿`-maximal bundle (though not necessarily unique) within `B(p, w)`. This
> definition is "empty" since any demand function is consistent with maximizing
> the "total indifference" preference."

### Modeling decisions

* **The relation, not the existential.** The printed sentence puts *"there are
  preferences such that …"* around a relation between one `≿` and one `x`, and
  its *"that is,"* clause states that relation: *"for any `(p, w)` the bundle
  `x(p, w)` is a `≿`-maximal bundle (though not necessarily unique) within
  `B(p, w)`"*. That relation is what is registered here, matching the shape of
  the same page's two other formulations (`WeakPreference.FullyRationalizes`,
  `WeakPreference.Rationalizes`), each of which likewise takes a `≿` and an `x`.
* **One clause, and no uniqueness conjunct.** *"the bundle `x(p, w)` is a
  `≿`-maximal bundle … within `B(p, w)`"* is `WeakPreference.IsBestIn`
  (Lecture 3) at `budgetSet` (`L05-C1`) — the rendering this folder already
  fixes for the book's phrase *"the `≿`-best bundle in `B(p, w)`"* (printed
  p. 67). *"(though not necessarily unique)"* is printed, so no uniqueness
  conjunct is added; that conjunct is the same page's *fully rationalize*.
* **No condition on `≿`.** The printed sentence carries none. Monotonicity is
  printed in the *next* sentence, and belongs to that sentence's notion
  (`WeakPreference.Rationalizes`).
* **Domain.** *"for any `(p, w)`"* is the demand function's printed domain
  `ℝ^{K+1}₊₊` (printed p. 70: *"The domain of the demand function is `RK+1 ++`
  and its range is `RK +`"*), carried as the two positivity antecedents — the
  house form of `L05-C1`–`L05-C10`.
* **`K` is left free**, as in `WeakPreference.Rationalizes` and
  `WeakPreference.FullyRationalizes`.
-/

/-- **"Being rationalizable" — bare maximality** (Lecture 5, printed p. 72):
*"we can say that "being rationalizable" means that there are preferences such
that the consumer's behavior is consistent with maximizing those preferences,
that is, for any `(p, w)` the bundle `x(p, w)` is a `≿`-maximal bundle (though
not necessarily unique) within `B(p, w)`."*

`pref` (whose `rel` is the book's `≿`) is consistent with maximizing by
`demand` (the book's `x(·,·)`) when, at every price vector with all coordinates
strictly positive and every strictly positive wealth — the printed domain
`ℝ^{K+1}₊₊` — the bundle `demand p w` is `≿`-best in `B(p, w)`.

This is the printed *"that is,"* clause and nothing more: no uniqueness
conjunct, the page printing *"(though not necessarily unique)"*, and no
condition on `≿`. The same page's other two formulations add exactly one clause
each — `WeakPreference.FullyRationalizes` the uniqueness of the maximizer,
`WeakPreference.Rationalizes` the monotonicity of `≿`. Of this one the page
says: *"This definition is "empty" since any demand function is consistent with
maximizing the "total indifference" preference."* See the section docstring for
the modeling decisions. -/
def _root_.Rubinstein.Lecture01.WeakPreference.ConsistentWithMaximizing {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K))
    (demand : (Fin K → ℝ) → ℝ → ↥(nonnegOrthant K)) : Prop :=
  ∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
    pref.IsBestIn (budgetSet p w) (demand p w)

/-!
## "Rationalize" (Lecture 5, printed p. 72)

The book (printed p. 72, § "Rationalizable Demand Functions"), having just
rejected the bare-maximality formulation as *"empty"*:

> "This is why we usually say that the preferences `≿` rationalize the demand
> function `x` if they are monotonic, and for any `(p, w)` the bundle `x(p, w)`
> is a `≿`-maximal bundle within `B(p, w)`."

### Modeling decisions

* **Two clauses, matching the printed sentence clause for clause.** *"they are
  monotonic"* is `WeakPreference.IsMonotone`, Lecture 4's *weak* monotonicity
  (printed p. 49: *"The relation `≿` satisfies monotonicity if for all
  `x, y ∈ X`, if `xₖ ≥ yₖ` for all `k`, then `x ≿ y`, and if `xₖ > yₖ` for all
  `k`, then `x ≻ y`"*) — **not** `WeakPreference.IsStronglyMonotone`, which
  renders the *"strong monotonicity"* the same page defines separately and which
  this sentence does not name (CLAUDE.md §7 red line 4). *"the bundle `x(p, w)`
  is a `≿`-maximal bundle within `B(p, w)`"* is `WeakPreference.IsBestIn`
  (Lecture 3) at `budgetSet` (`L05-C1`) — the rendering this folder already fixes
  for the book's phrase *"the `≿`-best bundle in `B(p, w)`"* (printed p. 67).
* **Monotonicity belongs to the definiens, not beside it.** The printed sentence
  makes it one of the two conditions under which `≿` *rationalizes* `x`, so it
  is part of what the term means; carrying it instead as a separate premise on a
  statement about this notion would hand the caller a condition the notion
  itself is asking for (CLAUDE.md §2.5).
* **No uniqueness clause.** The printed sentence asks for *a* `≿`-maximal
  bundle, not *the* one. That is what separates this notion from the same page's
  *fully rationalize* (`WeakPreference.FullyRationalizes`), defined there with
  *"the **unique** `≿`-maximal bundle within `B(p, w)`"* and with no condition
  on `≿` at all — *"without imposing any restrictions that fit the context of
  the consumer"*.
* **Domain.** *"for any `(p, w)`"* is the demand function's printed domain
  `ℝ^{K+1}₊₊` (printed p. 70: *"The domain of the demand function is `RK+1 ++`
  and its range is `RK +`"*), carried as the two positivity antecedents — the
  house form of `L05-C1`–`L05-C10`.
* **`K` is left free**, as in `L04-D1`, `L05-C1`–`L05-C10` and
  `WeakPreference.FullyRationalizes`.
* **Relation to `L05-C9`.** The same notion enters this file's two
  revealed-preference theorems `rel_of_eq_demand_of_mem_budgetSet` and
  `strict_of_eq_demand_of_cost_lt_wealth` as the separate hypotheses `hmono`,
  `hdemand` and `hrat`, for the reason their own section docstring records:
  *"the two hypotheses together are that `IsBestIn` statement."* Those two are
  another item's registered statements and are left exactly as they stand.
-/

/-- **Rationalize** (Lecture 5, printed p. 72): *"we usually say that the
preferences `≿` rationalize the demand function `x` if they are monotonic, and
for any `(p, w)` the bundle `x(p, w)` is a `≿`-maximal bundle within
`B(p, w)`."*

`pref` (whose `rel` is the book's `≿`) rationalizes `demand` (the book's
`x(·,·)`) when `pref` is monotonic and, at every price vector with all
coordinates strictly positive and every strictly positive wealth — the printed
domain `ℝ^{K+1}₊₊` — the bundle `demand p w` is `≿`-best in `B(p, w)`.

Both conditions are the printed sentence's own, and there are no others. There
is **no** uniqueness clause — that is the same page's *fully rationalize*
(`WeakPreference.FullyRationalizes`), which asks for *the unique* `≿`-maximal
bundle and imposes nothing on `≿`. Monotonicity is Lecture 4's *weak*
monotonicity (printed p. 49), not that page's *strong monotonicity*. See the
section docstring for the modeling decisions. -/
def _root_.Rubinstein.Lecture01.WeakPreference.Rationalizes {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K))
    (demand : (Fin K → ℝ) → ℝ → ↥(nonnegOrthant K)) : Prop :=
  pref.IsMonotone ∧
    ∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
      pref.IsBestIn (budgetSet p w) (demand p w)

/-!
## The revealed-preference Comment (Lecture 5, printed p. 75)

The book (printed p. 75, § "Rationalizable Demand Functions", the section's
closing paragraph before "Decreasing Demand"):

> "**Comment:** The more standard definition of rationalizability requires
> finding monotonic preferences `≿` such that for any `(p, w)`,
> `x(p, w) ≿ y` for all `y ∈ B(p, w)`. We can then infer from the existence of
> a budget set `B(p, w)`, for which `a = x(p, w)` and `b ∈ B(p, w)`, only that
> `a` is weakly preferred to `b`. However, if `p·b < w` as well, then we can
> further infer that `a` is strongly preferred to `b`."

The setting: `x` is a **demand function** — the p. 66 primitive: "a function
`x(p, w)` that assigns to every vector of positive numbers (of length `K + 1`)
a unique bundle in `B(p, w)`", restricted to satisfy `x(p, w) = x(λp, λw)`
("homogeneous of degree zero") — and `≿` is a **monotonic** preference relation
(Lecture 4's monotonicity, printed p. 49) that **rationalizes** `x` in the
standard sense the Comment itself restates (matching the p. 72 "rationalize"
definition): for every `(p, w)`, `x(p, w) ≿ y` for all `y ∈ B(p, w)`. Two
**one-way** inferences, each with a hypothesis **existential in `(p, w)`**, for
all bundles `a, b`:

1. **(weak part)** if `a = x(p, w)` and `b ∈ B(p, w)` for some `(p, w)`, then
   `a ≿ b`;
2. **(strict part)** if additionally `p·b < w`, then `a ≻ b`.

No converse is claimed; the book asserts both inferences without proof.

### Modeling decisions

* **The demand function is a quantified datum with the p. 66 definitional
  clauses as hypotheses** — the witness-datum pattern of `L05-C3`–`L05-C7`.
  `demand : (Fin K → ℝ) → ℝ → ↥(nonnegOrthant K)` is the book's `x(·,·)`;
  "assigns … a **unique** bundle" is borne by `demand` being a Lean *function*
  (single-valued by type, as against the correspondence); `hdemand` is the
  valuedness clause `x(p, w) ∈ B(p, w)`, and `hhomog` the homogeneity-of-degree-
  zero clause `x(λp, λw) = x(p, w)` for `λ > 0`. `demand` is total over all
  `(p, w)`, but every clause — and the witnessing pair of each inference —
  carries the book's domain `ℝ^{K+1}₊₊` (every price `pₖ > 0`, wealth `w > 0`,
  the p. 66 standing setting) as explicit positivity conditions; off that
  domain the values are unreferenced junk that changes no mathematics
  (playbook A5, the `budgetSet` precedent).
* **Homogeneity is carried although the Comment's own sentence never uses
  it**: it is part of the book's defined term "demand function" (p. 66), and
  the Comment quantifies over demand functions; trimming it would restate the
  Comment about a wider class of functions than the book's. (It is expected to
  be idle in the eventual derivation — a faithful-but-unused book premise, like
  `hmono` in the weak part.)
* **"Monotonic" = `IsMonotone`, the *weak* Lecture-4 monotonicity** (printed
  p. 49): (i) `(∀ k, xₖ ≥ yₖ) → x ≿ y`; (ii) `(∀ k, xₖ > yₖ) → x ≻ y` —
  matching the p. 72 rationalizability definition and
  `L05-C6`. **Not** `IsStronglyMonotone` (§7 red line 4).
* **Rationalizability = the Comment's own restated clause** (`hrat`): for
  every admissible `(p, w)`, `x(p, w) ≿ y` for all `y ∈ B(p, w)` — global over
  all budget sets, exactly as the book states it, not merely at the witnessing
  pair. The bare `∀`-clause is used (not `IsBestIn`): membership of `x(p, w)`
  in `B(p, w)` is the demand function's own p. 66 clause (`hdemand`), so
  nothing of p. 72's "`≿`-maximal bundle **within** `B(p, w)`" is dropped —
  the two hypotheses together are that `IsBestIn` statement. No uniqueness of
  the maximizer: this is the "standard" rationalizability, deliberately weaker
  than the book's "fully rationalize".
* **The existential-in-`(p, w)` hypothesis is rendered curried**: the
  witnessing pair enters as quantified data `(p, w)` with its conditions
  (`hp`, `hw`, `ha`, `hb`, and for the strict part `hcost`) as hypotheses —
  logically equivalent to the book's "from the existence of a budget set
  `B(p, w)` …" (a theorem `(∃ p w, …) → C` curried; the extractor's
  equivalence note), and the house form of `L05-C1`–`L05-C8`.
* **The bundles `a`, `b` are named inputs bound by the book's own clauses**
  (`ha : a = demand p w`, `hb : b ∈ budgetSet p w`) — the Comment's literal
  shape ("for which `a = x(p, w)` and `b ∈ B(p, w)`").
* **The strict part keeps the book's redundant-looking pair** `b ∈ B(p, w)`
  **and** `p·b < w` (the extractor kept the book's form: jointly they amount
  to `b ∈ X` and `p·b < w`, since the carrier already carries `b ≥ 0`); the
  strict inequality is written with the same explicit inner product
  `∑ₖ pₖ bₖ` as `budgetSet`.
* **"Strongly preferred" = the derived strict preference** `a ≻ b`
  (`WeakPreference.Strict`, `a ≿ b ∧ ¬ b ≿ a`) — the book defines no separate
  "strong preference" between bundles; `≻` is its only strict notion (the
  extractor's flag, resolved so).
* **Only the two positive inferences are stated.** The Comment's word "only"
  ("we can infer … *only* that `a` is weakly preferred") is rhetorical — a
  contrast with full rationalizability — and no formal "nothing stronger can
  be inferred" claim is extracted or stated (the extractor's scope note).
* `K : ℕ` is left a free datum (no `K ≥ 1`, the extractor's mild inferred
  flag), matching `L05-C1`–`L05-C8`: at `K = 0` no monotone preference exists
  on the one-point carrier (`IsMonotone`'s strict clause has a vacuously true
  antecedent yet demands the irreflexive `x ≻ x`, as recorded at `L05-C6`), so
  both inferences hold vacuously there; for `K ≥ 1` they are contentful, so
  leaving `K` free is a faithful generalization containing the book's claim.
-/

/-- **Comment, weak part** (Lecture 5, printed p. 75): *"We can then infer from
the existence of a budget set `B(p, w)`, for which `a = x(p, w)` and
`b ∈ B(p, w)`, only that `a` is weakly preferred to `b`."*

If `demand` is a demand function (printed p. 66: valued in its budget set on
the domain `ℝ^{K+1}₊₊` — `hdemand` — and homogeneous of degree zero —
`hhomog`; single-valuedness borne by the function type), and the consumer's
preference relation `pref` (`pref.rel` is the book's `≿`) on the commodity
space `X = ℝ^K₊` is monotonic (`WeakPreference.IsMonotone`, Lecture 4's *weak*
monotonicity, printed p. 49) and rationalizes `demand` in the standard sense
(`hrat`: for every admissible `(p, w)`, `demand p w ≿ y` for all
`y ∈ B(p, w)` — the Comment's own restatement of the p. 72 definition), then
for all bundles `a, b`: if some admissible `(p, w)` has `a = demand p w` and
`b ∈ B(p, w)`, then `a ≿ b`.

One-way; the witnessing pair `(p, w)` enters curried (equivalent to the book's
existential phrasing). See the section docstring and ledger `L05-C9` for the
modeling decisions. -/
theorem rel_of_eq_demand_of_mem_budgetSet {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K)) (hmono : pref.IsMonotone)
    (demand : (Fin K → ℝ) → ℝ → ↥(nonnegOrthant K))
    (hdemand : ∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
      demand p w ∈ budgetSet p w)
    (hhomog : ∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
      ∀ lam : ℝ, 0 < lam → demand (fun k => lam * p k) (lam * w) = demand p w)
    (hrat : ∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
      ∀ y ∈ budgetSet p w, pref.rel (demand p w) y)
    (a b : ↥(nonnegOrthant K))
    (p : Fin K → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w)
    (ha : a = demand p w) (hb : b ∈ budgetSet p w) :
    pref.rel a b := by
  subst ha
  exact hrat p hp w hw b hb

/-- (Internal helper, not a book item — CLAUDE.md §2.8.) **Mixed transitivity of
`≿` and `≻`**: from `a ≿ b'` and `b' ≻ b`, conclude `a ≻ b`. Both parts follow
from transitivity of `≿` (`pref.trans`) alone: the weak part is `a ≿ b' ≿ b`;
the strict part is contrapositive — `b ≿ a` together with `a ≿ b'` would give
`b ≿ b'`, contradicting the `¬ b ≿ b'` component of `b' ≻ b`. This is the
companion of `WeakPreference.Strict.trans` (the strict+strict case); no project
or Mathlib lemma supplies this weak+strict combination on the bespoke
`WeakPreference.Strict`. -/
lemma aux_rel_strict_trans {X : Type*} (pref : WeakPreference X) {a b' b : X}
    (hab' : pref.rel a b') (hb'b : pref.Strict b' b) : pref.Strict a b :=
  ⟨pref.trans a b' b hab' hb'b.1, fun hba => hb'b.2 (pref.trans b a b' hba hab')⟩

/-- **Comment, strict part** (Lecture 5, printed p. 75): *"However, if
`p·b < w` as well, then we can further infer that `a` is strongly preferred to
`b`."*

Under the same setting as the weak part (`rel_of_eq_demand_of_mem_budgetSet`:
`demand` a demand function, `pref` monotonic and rationalizing it), if some
admissible `(p, w)` has `a = demand p w`, `b ∈ B(p, w)`, **and** `b` costs
strictly less than the wealth — `p·b = ∑ₖ pₖ bₖ < w` (`hcost`; `hb` is kept
alongside it, the book's own redundant-looking form) — then `a ≻ b`
("strongly preferred" = the derived strict preference `WeakPreference.Strict`,
the book's only strict notion between bundles).

One-way; the book asserts the inference without proof (its reliance on
monotonicity is left implicit there). See the section docstring and ledger
`L05-C9` for the modeling decisions. -/
theorem strict_of_eq_demand_of_cost_lt_wealth {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K)) (hmono : pref.IsMonotone)
    (demand : (Fin K → ℝ) → ℝ → ↥(nonnegOrthant K))
    (hdemand : ∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
      demand p w ∈ budgetSet p w)
    (hhomog : ∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
      ∀ lam : ℝ, 0 < lam → demand (fun k => lam * p k) (lam * w) = demand p w)
    (hrat : ∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
      ∀ y ∈ budgetSet p w, pref.rel (demand p w) y)
    (a b : ↥(nonnegOrthant K))
    (p : Fin K → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w)
    (ha : a = demand p w) (hb : b ∈ budgetSet p w)
    (hcost : ∑ k, p k * b.val k < w) :
    pref.Strict a b := by
  subst ha
  rcases isEmpty_or_nonempty (Fin K) with hempty | hne
  · -- `K = 0`: the strict clause fires vacuously, forcing the irreflexive `b ≻ b`.
    exact absurd (hmono.2 b b (fun k => hempty.elim k))
      (WeakPreference.Strict.irrefl pref b)
  · -- `K ≥ 1`: the uniform bump `b' ≻ b` is affordable (`walras_perturb`), and
    -- rationalizability gives `demand p w ≿ b'`; mixed transitivity closes it.
    haveI := hne
    have hpos : 0 < ∑ k, p k := Finset.sum_pos (fun k _ => hp k) Finset.univ_nonempty
    obtain ⟨b', hb'gt, hb'mem⟩ := walras_perturb p w b hpos hcost
    exact aux_rel_strict_trans pref (hrat p hp w hw b' hb'mem) (hmono.2 b' b hb'gt)

end Rubinstein.Lecture05
