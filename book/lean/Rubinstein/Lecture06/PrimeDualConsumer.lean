/-
Lecture 6 — The Prime and Dual Consumers: the prime problem `P(p, w)` and demand
`x(p, w)`; the dual problem `D(p, z)`, the Hicksian demand `h(p, z)` and the
expenditure function `e(p, z)`; and the prime–dual equivalence Claim.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 6 "More Economic Agents", Part II "A Dual
Consumer", §§ "The Prime Consumer" / "The Dual Consumer" and the labelled
"Claim:", printed pp. 87–88 (PDF pp. 97–98).

This file formalizes the *prime* and *dual* consumers of Part II — the consumer
problem of Lecture 5 re-framed as the "prime" side of the prime/dual duality, and
its cost-minimizing dual:

> "Consider first a consumer who possesses a preference relation `≽` (satisfying
> the classical assumptions of monotonicity, continuity and strict convexity) and
> initial wealth `w`. Given the price vector `p`, he can trade `w` for any bundle
> `x`, such that `p·x ≤ w`. We refer to the problem of choosing a `≽`-best bundle
> from the set `{x | p·x ≤ w}` as the consumer's prime problem and denote it by
> `P(p, w)`. The problem has a solution and when the solution is unique, we denote
> it by `x(p, w)`."

The prime problem `P(p, w)` is exactly Lecture 5's consumer problem: its budget
set `{x | p·x ≤ w}` is `budgetSet p w` (`L05-C1`, printed p. 66), and a *solution*
to `P(p, w)` is a `≽`-best bundle of `B(p, w)` — `pref.IsBestIn (budgetSet p w)`
(Lecture 3, reused; no new predicate, matching `ConsumerProblem.lean`). The
genuinely new object of this Definition is the **demand `x(p, w)`** — the prime
problem's unique solution — formalized here (`demand`, `L06-D4`).

This is the companion to `PrimeDualTurtle.lean` (`L06-C5`, the p. 86 prime↔dual
metaphor). It houses the prime consumer (`demand`, `L06-D4`), the dual consumer
(`IsDualSolution` / `hicksianDemand` / `expenditure`, `L06-D5`), and the
prime–dual equivalence Claim (`isBestIn_budgetSet_iff_isDualSolution_self`,
`L06-CL2`, printed p. 88) that ties the two together.

Standing setting (Lecture 4/5, continued): the commodity space is `ℝ^K₊`
(`nonnegOrthant K`, `L04-D1`) and the preference relation is Lecture 1's
`WeakPreference` (`L01-D2`). The classical assumptions on `≽` — monotonicity
(the *weak* `IsMonotone`, `L04-D2`), continuity (`IsContinuous`, `L04-D4`) and
strict convexity (`IsStrictlyConvex`, `L04-D8`) — are the consumer's standing
description; see the section docstring for why the *definition of `x(p, w)`*
carries none of them.

Import narrowly (CLAUDE.md §3.4): `Rubinstein.Lecture05.ConsumerProblem` supplies
`budgetSet` (and, transitively, `nonnegOrthant` (Lecture 4), `WeakPreference`
(Lecture 1), and `WeakPreference.IsBestIn` (Lecture 3)); `Rubinstein.Lecture02.ContourContinuity`
supplies `WeakPreference.upperContour` (the dual problem's feasible set
`{x | x ≽ z}`). The demand / Hicksian demand are the unique optimal bundles,
extracted from an `∃!` well-definedness datum with the core `ExistsUnique` API.
Dependencies run one way: Lecture 6 imports Lectures 5 and 2 (CLAUDE.md §3.3).
-/
import Rubinstein.Lecture05.ConsumerProblem
import Rubinstein.Lecture02.ContourContinuity

namespace Rubinstein.Lecture06

open Rubinstein.Lecture01 Rubinstein.Lecture04 Rubinstein.Lecture05

/-!
## The Prime Consumer — the prime problem `P(p, w)` and the demand `x(p, w)`
### (Lecture 6, printed p. 87 — Part II, § "The Prime Consumer")

> "Consider first a consumer who possesses a preference relation `≽` (satisfying
> the classical assumptions of monotonicity, continuity and strict convexity) and
> initial wealth `w`. Given the price vector `p`, he can trade `w` for any bundle
> `x`, such that `p·x ≤ w`. We refer to the problem of choosing a `≽`-best bundle
> from the set `{x | p·x ≤ w}` as the consumer's prime problem and denote it by
> `P(p, w)`. The problem has a solution and when the solution is unique, we denote
> it by `x(p, w)`."

### Modeling decisions

**The prime problem `P(p, w)` reuses Lecture 5's consumer problem — no new
predicate.** The book's `P(p, w)` is "the problem of choosing a `≽`-best bundle
from the set `{x | p·x ≤ w}`". Its budget set is Lecture 5's `budgetSet p w`
(`{x ∈ ℝ^K₊ | ∑ₖ pₖ xₖ ≤ w}`, `L05-C1`), and "`x` is a solution to `P(p, w)`"
is "`x` is a `≽`-best bundle of `B(p, w)`" — literally `pref.IsBestIn
(budgetSet p w) x` (Lecture 3: `x ∈ B(p, w) ∧ ∀ y ∈ B(p, w), x ≽ y`). This is
exactly `ConsumerProblem.lean`'s reading of "the consumer problem"; the problem
carries no mathematical content beyond this pair, so it is reused directly rather
than wrapped in a redundant predicate (CLAUDE.md §2.1).

**The demand `x(p, w)` is the unique `≽`-best bundle, choice-extracted from an
`∃!` well-definedness datum `hwd`** (playbook A6; the `L06-D2` `indirectUtility`
/ `L06-D1` `indirectPreference` construction pattern). The book denotes the
solution `x(p, w)` "when the solution is unique"; a partial selection made total
in Lean by carrying its well-definedness as an explicit premise. Here that
premise is `hwd : ∃! x, pref.IsBestIn (budgetSet p w) x` — the prime problem has
a *unique* solution — and `x(p, w) := demand pref p w hwd` is that bundle. Its
two defining properties are `demand_isBestIn` (it solves `P(p, w)`) and
`demand_unique` (every solution equals it); these are basic properties of the
definition, not registered book items (CLAUDE.md §2.8).

**Existence is asserted, not laundered (extractor Flag 1/2).** `hwd : ∃!` bundles
*existence* — the book's asserted "The problem has a solution" (its existence
half; under continuity this is `L05-C1`,
`exists_isBestIn_budgetSet_of_isContinuous`, already established — not a new
proof obligation folded into this Definition) — with *uniqueness* — the book's
conditional "when the solution is unique". `hwd` is the exact, minimal condition
under which the notation `x(p, w)` is well-defined, mirroring `L06-D1`/`L06-D2`'s
`∃!`-per-problem well-definedness; the Definition asserts neither that existence
is conditional nor that uniqueness always holds — the caller supplies the
combined `∃!` precisely where the book denotes `x(p, w)`.

**The definition carries only `hwd` — NOT the classical assumptions
(monotonicity / continuity / strict convexity).** The construction references
only `hwd`, so — exactly as `L06-D2` (`indirectUtility`) and `L06-D3`
(`budgetIndirectPreference`) omit the same standing assumptions absent from their
defining clauses — the classical assumptions are not premises of the definition.
They are *sufficient conditions for `hwd`* (continuity ⇒ existence, `L05-C1`;
strict convexity ⇒ uniqueness, `L05-C2` part 2, `eq_of_isBestIn_budgetSet_of_isStrictlyConvex`),
the standing setup a caller uses to discharge `hwd`, not something the
construction needs. Imposing them would be an unused strengthening that
over-restricts where `x(p, w)` is defined (CLAUDE.md §2.5, §7 red line 4). The
carrier `↥(nonnegOrthant K)` (Flag 4) is the ambient commodity space `ℝ^K₊`, not
a hypothesis; monotonicity, where it is the standing setup, is the book's *weak*
`IsMonotone` (`L04-D2`, extractor Flag 5).

**Positivity of `p, w` is not a definition premise (extractor Flag 3).** The
domain of `p` (`p ≫ 0`) and `w` (`w > 0`) is left implicit in the passage;
`demand` is totalized over every `p : Fin K → ℝ` and `w : ℝ` (the `budgetSet`
precedent, playbook A5). Any positivity needed for the solution to exist and be
unique is already carried inside `hwd`; the standing `p ≫ 0`, `w > 0` are the
concern of whoever discharges `hwd` (and of the downstream claims), never filled
into this Definition. `K : ℕ` is a free datum (no `K ≥ 1`), matching `L04-D1`,
`L05-C1`, and `L06-D3`.
-/

/-- **The demand `x(p, w)`** (Lecture 6, printed p. 87, § "The Prime Consumer"):
the solution of the consumer's *prime problem* `P(p, w)` — the problem of
choosing a `≽`-best bundle from the budget set `B(p, w) = {x | p·x ≤ w}`
(`budgetSet`, `L05-C1`) — when that solution exists and is unique.

The well-definedness datum `hwd : ∃! x, pref.IsBestIn (budgetSet p w) x` says the
prime problem has a *unique* solution (existence — the book's asserted "The
problem has a solution", under continuity `L05-C1` — together with uniqueness —
the book's "when the solution is unique"); `demand pref p w hwd` is that unique
`≽`-best bundle. A `≽`-best bundle of `B(p, w)` (a *solution to* `P(p, w)`) is the
reused `pref.IsBestIn (budgetSet p w)` (Lecture 3), so the prime problem needs no
new predicate.

The definition carries only `hwd`; the consumer's classical assumptions
(monotonicity / continuity / strict convexity of `≽`) are the standing setup that
*discharges* `hwd` (continuity ⇒ existence, `L05-C1`; strict convexity ⇒
uniqueness, `L05-C2`), not premises of the construction — see the section
docstring above and ledger `L06-D4` for the full rationale (in particular why
existence is not laundered and the classical assumptions are deliberately not
imposed). -/
noncomputable def demand {K : ℕ} (pref : WeakPreference ↥(nonnegOrthant K))
    (p : Fin K → ℝ) (w : ℝ)
    (hwd : ∃! x, pref.IsBestIn (budgetSet p w) x) : ↥(nonnegOrthant K) :=
  hwd.exists.choose

/-- Basic property of the demand (not a book item, so unregistered — CLAUDE.md
§2.8): the demand `x(p, w)` *solves the prime problem* `P(p, w)` — it is a
`≽`-best bundle of the budget set `B(p, w)`. -/
lemma demand_isBestIn {K : ℕ} (pref : WeakPreference ↥(nonnegOrthant K))
    (p : Fin K → ℝ) (w : ℝ) (hwd : ∃! x, pref.IsBestIn (budgetSet p w) x) :
    pref.IsBestIn (budgetSet p w) (demand pref p w hwd) :=
  hwd.exists.choose_spec

/-- Basic property of the demand (not a book item, so unregistered — CLAUDE.md
§2.8): the demand `x(p, w)` is the *unique* solution of the prime problem — every
`≽`-best bundle of `B(p, w)` equals it. -/
lemma demand_unique {K : ℕ} (pref : WeakPreference ↥(nonnegOrthant K))
    (p : Fin K → ℝ) (w : ℝ) (hwd : ∃! x, pref.IsBestIn (budgetSet p w) x)
    {y : ↥(nonnegOrthant K)} (hy : pref.IsBestIn (budgetSet p w) y) :
    y = demand pref p w hwd :=
  hwd.unique hy hwd.exists.choose_spec

/-!
## The Dual Consumer — the dual problem `D(p, z)`, the Hicksian demand `h(p, z)`,
## and the expenditure function `e(p, z)` (Lecture 6, printed p. 87, § "The Dual Consumer")

> "First consider a consumer who possesses a preference relation `≽` (satisfying
> the classical assumptions of monotonicity, continuity and strict convexity) and
> has in mind a bundle `z`. The consumer wishes to consume the cheapest bundle
> (given a price vector `p`) which for him is at least as good as `z`.
> We refer to the problem of `min_x {p·x | x ≽ z}` as the dual problem and denote
> it by `D(p, z)`. Assuming that a solution exists and is unique (which occurs, for
> example, when preferences are strictly convex and continuous), we denote the
> solution as `h(p, z)` and refer to it as the Hicksian demand function. The
> function `e(p, z) = p·h(p, z)` is called the expenditure function."

The dual companion to the prime consumer above (`L06-D4`): where the prime problem
`P(p, w)` maximizes `≽` over the *budget set* `B(p, w) = {x | p·x ≤ w}`, the dual
problem `D(p, z)` minimizes *cost* `p·x` over the *upper contour set*
`{x | x ≽ z}`. `D5` bundles three named objects — the dual problem `D(p, z)`, the
Hicksian demand `h(p, z)`, the expenditure function `e(p, z)`.

### Modeling decisions

**The dual problem `D(p, z)` reuses the upper contour set — no new feasible-set
object.** The book's `D(p, z)` is the cost-minimization `min_x {p·x | x ≽ z}`. Its
feasible set `{x | x ≽ z}` is the **upper contour set** `pref.upperContour z`
(`{y | y ≽ z}`, Problem Set 2 Definition C3, reused), and `p·x` is the standard
inner product `∑ₖ pₖxₖ` written out (the `budgetSet` idiom, `L05-C1`). "`x` solves
`D(p, z)`" is `IsDualSolution pref p z x` — `x` is feasible and cost-minimal among
feasible bundles — the **cost-minimizing dual** of the prime problem's
`pref.IsBestIn (budgetSet p w)` (Lecture 3: `≽`-maximal in the budget set). This
mirrors the prime consumer: the *problem* itself carries no Lean object; its
*solution notion* is the registered handle.

**`IsDualSolution` is a first-class cost-minimizer predicate, not Mathlib's
`IsMinOn` / `IsLeast`.** It is written out explicitly (`x` feasible ∧ `x`
cost-minimal), paralleling `IsBestIn`. The minimization order sits on the **cost
`ℝ`**, not on the carrier, so — unlike Mathlib's `IsLeast` / `Minimal` / `IsMin`,
which need an `LE` / `Preorder` typeclass on the carrier (the reason
`WeakPreference.IsMinimalIn` is a first-class def, `Lecture02/Utility.lean`) — no
typeclass is imposed on the commodity space `↥(nonnegOrthant K)` (playbook A2/A3).

**The Hicksian demand `h(p, z)` is the unique dual solution, choice-extracted from
an `∃!` well-definedness datum `hwd`** (playbook A6; the exact `L06-D4` `demand`
pattern). The book denotes the solution `h(p, z)` "assuming that a solution exists
and is unique"; a partial selection made total in Lean by carrying its
well-definedness as an explicit premise `hwd : ∃! x, IsDualSolution pref p z x` —
the dual problem has a *unique* solution — and `h(p, z) := hicksianDemand pref p z
hwd` is that bundle. Its basic properties `hicksianDemand_isDualSolution` (it solves
`D(p, z)`) and `hicksianDemand_unique` (every solution equals it) pin the definiendum
(unregistered, §2.8).

**The expenditure function `e(p, z) = p·h(p, z)`** is the *value* of the dual
problem — `∑ₖ pₖ·hₖ(p, z)`, the cost of the Hicksian bundle — defined wherever
`h(p, z)` is (the same `hwd`).

**Existence is asserted, not laundered (extractor Flag 1).** `hwd : ∃!` bundles the
book's "a solution exists" with "and is unique". Existence is genuine, not vacuous:
the feasible set `{x | x ≽ z}` always contains `z` itself (`z ≽ z` by reflexivity,
Flag 5), so it is nonempty. The book's parenthetical "which occurs, for example,
when preferences are strictly convex and continuous" names *sufficient conditions*
for `hwd`, not premises of the definition.

**The definition carries only `hwd` — NOT the classical assumptions (monotonicity /
continuity / strict convexity of `≽`) (Flags 1, 3).** The construction references
only `hwd`; the classical assumptions are the standing description that *discharges*
it (strict convexity + continuity ⇒ `∃!`, the book's own parenthetical), not
premises — exactly the `L06-D4` `demand` / `L06-D2` / `L06-D3` treatment. Imposing
them would over-restrict where `h`/`e` are defined (§2.5, §7 red line 4). In
particular **monotonicity**, a standing classical assumption, is *not consumed* by
the definitional content (Flag 3): only `∃!` (which strict convexity + continuity
give) is what defining `h`/`e` relies on.

**Positivity of `p` is not a definition premise (extractor Flag 2).** `p ≫ 0` is
left implicit in the passage; `h`/`e` are totalized over every `p : Fin K → ℝ` (the
`budgetSet` / `demand` precedent, playbook A5), any positivity needed for `hwd`
carried by whoever discharges it. `K : ℕ` is a free datum (no `K ≥ 1`), matching
`L04-D1`, `L05-C1`, `L06-D4`.

**"Solution to `D(p, z)`" = the argmin *bundle* here (extractor Flag 4).** Within
this Definition `h(p, z)` is the minimizing *bundle* (`IsDualSolution` /
`hicksianDemand`) and `e(p, z)` its *value* (`expenditure`); the later Claim (p. 88)
that reuses "a solution to `D(p, x*)`" for a *scalar* (the minimal-expenditure value)
is a separate item — no ambiguity within `D5`.
-/

/-- **A solution to the dual problem `D(p, z)`** (Lecture 6, printed p. 87, § "The
Dual Consumer"): `x` solves the cost-minimization `D(p, z) = min_x {p·x | x ≽ z}`
when `x` is *feasible* — at least as good as `z` (`x ∈ pref.upperContour z`, i.e.
`x ≽ z`) — and *cost-minimal* among feasible bundles: `p·x ≤ p·y` for every `y ≽ z`,
with `p·x = ∑ₖ pₖ xₖ` the inner product written out (the `budgetSet` idiom).

The cost-minimizing dual of the prime problem's `pref.IsBestIn (budgetSet p w)`
(Lecture 3: `≽`-maximal in the budget set). The minimization order sits on the cost
(`ℝ`), not on the carrier, so no typeclass is imposed on the commodity space. -/
def IsDualSolution {K : ℕ} (pref : WeakPreference ↥(nonnegOrthant K))
    (p : Fin K → ℝ) (z x : ↥(nonnegOrthant K)) : Prop :=
  x ∈ pref.upperContour z ∧
    ∀ y ∈ pref.upperContour z, (∑ k, p k * x.val k) ≤ (∑ k, p k * y.val k)

/-- **The Hicksian demand `h(p, z)`** (Lecture 6, printed p. 87, § "The Dual
Consumer"): the solution of the *dual problem* `D(p, z) = min_x {p·x | x ≽ z}` —
the cheapest bundle (at prices `p`) at least as good as `z` — when that solution
exists and is unique.

The well-definedness datum `hwd : ∃! x, IsDualSolution pref p z x` is the book's
"Assuming that a solution exists and is unique": existence (the feasible set
`{x | x ≽ z}` is nonempty — it contains `z`, since `z ≽ z` by reflexivity) together
with uniqueness; `hicksianDemand pref p z hwd` is that unique dual solution.

The definition carries only `hwd`; the consumer's classical assumptions
(monotonicity / continuity / strict convexity of `≽`) are the standing setup that
*discharges* `hwd` (the book's own "which occurs, for example, when preferences are
strictly convex and continuous"), not premises of the construction — the exact
`L06-D4` `demand` treatment. See the section docstring above and ledger `L06-D5` for
the full rationale (why existence is not laundered and the classical assumptions are
deliberately not imposed). -/
noncomputable def hicksianDemand {K : ℕ} (pref : WeakPreference ↥(nonnegOrthant K))
    (p : Fin K → ℝ) (z : ↥(nonnegOrthant K))
    (hwd : ∃! x, IsDualSolution pref p z x) : ↥(nonnegOrthant K) :=
  hwd.exists.choose

/-- Basic property of the Hicksian demand (not a book item, so unregistered —
CLAUDE.md §2.8): the Hicksian demand `h(p, z)` *solves the dual problem* `D(p, z)` —
it is feasible (at least as good as `z`) and cost-minimal among bundles at least as
good as `z`. -/
lemma hicksianDemand_isDualSolution {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K)) (p : Fin K → ℝ)
    (z : ↥(nonnegOrthant K)) (hwd : ∃! x, IsDualSolution pref p z x) :
    IsDualSolution pref p z (hicksianDemand pref p z hwd) :=
  hwd.exists.choose_spec

/-- Basic property of the Hicksian demand (not a book item, so unregistered —
CLAUDE.md §2.8): the Hicksian demand `h(p, z)` is the *unique* solution of the dual
problem — every dual solution equals it. -/
lemma hicksianDemand_unique {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K)) (p : Fin K → ℝ)
    (z : ↥(nonnegOrthant K)) (hwd : ∃! x, IsDualSolution pref p z x)
    {y : ↥(nonnegOrthant K)} (hy : IsDualSolution pref p z y) :
    y = hicksianDemand pref p z hwd :=
  hwd.unique hy hwd.exists.choose_spec

/-- **The expenditure function `e(p, z) = p·h(p, z)`** (Lecture 6, printed p. 87,
§ "The Dual Consumer"): the *value* of the dual problem — the minimal expenditure
`∑ₖ pₖ·hₖ(p, z)` needed to attain a bundle at least as good as `z`, i.e. the cost of
the Hicksian bundle `h(p, z)` at prices `p`. Defined wherever `h(p, z)` is (the same
`hwd`). Note the book's stated analogy with the indirect utility function
(`L06-D2`). -/
noncomputable def expenditure {K : ℕ} (pref : WeakPreference ↥(nonnegOrthant K))
    (p : Fin K → ℝ) (z : ↥(nonnegOrthant K))
    (hwd : ∃! x, IsDualSolution pref p z x) : ℝ :=
  ∑ k, p k * (hicksianDemand pref p z hwd).val k

/-!
## The prime–dual equivalence Claim
### (Lecture 6, printed p. 88 — Part II, § "A Dual Consumer", the labelled "Claim:")

> "**Claim:** Consider a consumer who has preferences satisfying monotonicity and
> continuity. Then, the bundle `x*` is a solution to `P(p, w*)` if and only if
> `w*` is a solution to `D(p, x*)`."

The equivalence the Part-II duality aims at: solving the prime problem `P(p, w*)`
(maximize `≽` on the budget set — `L06-D4`'s solution notion) and solving the dual
problem `D(p, x*)` (minimize expenditure on the upper contour set — `L06-D5`'s
solution notion) are two descriptions of the same situation.

### Modeling decisions

**"`w*` is a solution to `D(p, x*)`" — the scalar reading (the item's central
interpretive call).** The dual problem's solution was defined as a *bundle*
(`h(p, z)`, `L06-D5`); the Claim asserts solutionhood of the *scalar* `w*`. The
candidate readings: **(A)** the value reading — the minimum of `{p·x | x ≽ x*}`
exists and equals `w*`; **(B)** the lower-bound reading — every `x ≽ x*` costs at
least `w*`; **(C)** the attained-at-`x*` reading — `x*` itself solves `D(p, x*)`
and `w* = p·x*`. The Claim is rendered with reading **(C)**, on three grounds:

* **The book's own proof uses (C).** In *both* directions the exhibited witness of
  "`w*` is *not* a solution to `D(p, x*)`" is a bundle at least as good as `x*`
  that is strictly cheaper *than `x*`* — the proof writes `p(x + ε) < p·x*`
  (first direction) and `p·(x − ε) < p·x* ≤ w*` (second direction): the benchmark
  is `p·x*`, not `w*`. The second direction's step `p·x* ≤ w*` is supplied by (C)
  (where `w* = p·x*`) but by neither (A) (which yields only the reverse
  `w* ≤ p·x*`, via the feasibility of `x*` itself) nor (B).
* **Under (A) or (B) the Claim is false** under exactly its stated hypotheses, so
  neither can be its content. Against (A): for `u(x) = max(x₁, x₂)` (monotone and
  continuous, but with kinked indifference curves whose cheapest point lies away
  from `x*`), `x* = (1,1)`, `p = (1,1)`: the dual minimum is `1` (attained at
  `(1,0)`), yet `x*` does not solve `P(p, 1)` — it is not even affordable
  (`p·x* = 2 > 1`). Against (B): any `w*` at or below the dual minimum is a lower
  bound — e.g. `u(x) = x₁ + x₂`, `x* = (1,1)`, `p = (1,1)`, `w* = 1` — while `x*`
  again fails to be affordable at `w*`.
* **(C) contains the plain-wording content of (A):** it says the dual minimum is
  attained at `x*` itself with value `w* = p·x*` — hence in particular that the
  minimal expenditure of `D(p, x*)` exists and equals `w*`, which is what the
  sentence's surface reading asserts; (C) adds the attainment at `x*` that the
  book's proof visibly relies on.

**RHS in registered vocabulary — no new predicate.** Reading (C) is
`IsDualSolution pref p x* x* ∧ ∑ₖ pₖ·x*ₖ = w*`: `L06-D5`'s dual-solution predicate
at the bundle `x*` itself, plus the value equation `p·x* = w*` (written in the
budget-exhaustion orientation of `L06-CL1`). The feasibility conjunct `x* ≽ x*`
inside `IsDualSolution` holds by reflexivity — a fact, not an added assumption. No
first-class "scalar dual value" predicate is introduced (CLAUDE.md §2.2): this
Claim is that vocabulary's only consumer, and the explicit conjunction keeps every
condition visible. Likewise the LHS "`x*` is a solution to `P(p, w*)`" is the
registered `pref.IsBestIn (budgetSet p w*)` (`L06-D4`'s reading — no new
predicate).

**The hypotheses are the Claim's own two, plus the standing domain.** The Claim's
sentence redeclares its hypotheses as **monotonicity and continuity only**; the
surrounding section's framing ("monotonicity, continuity and strict convexity")
notwithstanding, **strict convexity is deliberately absent** — the book's own
restatement drops it and its proof never uses it. Nothing about existence or
uniqueness of solutions to either problem is assumed (no `∃!`/`hwd` anywhere: the
Claim is about a *given* pair `(x*, w*)`, so `hicksianDemand` / `expenditure` —
which carry an `∃!` datum — are not used). The standing Lecture-5 domain —
`p ≫ 0` and `w* > 0` — is carried explicitly (`hp`, `hwstar`), the claims
convention of `L06-C4` / `L06-C6` / `L06-CL1` over the totalized definitions;
price positivity is load-bearing (with a zero price the "if" direction fails:
`u = x₁ + x₂`, `p = (1, 0)` — `x* = (0,1)` solves the dual at value `0`, yet not
`P(p, 0)`, since `(0, 2)` is affordable and strictly better). `K` stays a free
datum (no `K ≥ 1`), the L04/L05/L06 convention; at `K = 0` the strict clause of
monotonicity is unsatisfiable on the one-point carrier, so no degenerate instance
arises.
-/

/-- (Internal helper, not a book item — CLAUDE.md §2.8.) Upward perturbation for the
prime–dual equivalence: from budget slack `∑ₖ pₖxₖ < c` (and `0 < ∑ₖ pₖ`, which holds
when `K ≥ 1`), the uniform bump `δ := (c − ∑ₖ pₖxₖ)/(∑ₖ pₖ) > 0` gives a bundle
`y := x + δ·𝟙` strictly larger than `x` in every coordinate with `∑ₖ pₖyₖ ≤ c`. (Same
construction as Lecture 5's `walras_perturb` / this lecture's `aux_wealth_perturb`,
reproved locally so the file keeps its narrow imports; cf. the mirrored-sibling
precedent, playbook C2/C4.) -/
lemma aux_pd_perturb {K : ℕ} (p : Fin K → ℝ) (c : ℝ)
    (x : ↥(nonnegOrthant K)) (hpos : 0 < ∑ k, p k)
    (hlt : ∑ k, p k * x.val k < c) :
    ∃ y : ↥(nonnegOrthant K), (∀ k, x.val k < y.val k) ∧ ∑ k, p k * y.val k ≤ c := by
  set S := ∑ k, p k * x.val k with hS
  set δ := (c - S) / (∑ k, p k) with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]; exact div_pos (sub_pos.mpr hlt) hpos
  refine ⟨⟨fun k => x.val k + δ, fun k => add_nonneg (x.2 k) (le_of_lt hδpos)⟩, ?_, ?_⟩
  · intro k
    exact lt_add_of_pos_right (x.val k) hδpos
  · change ∑ k, p k * (x.val k + δ) ≤ c
    have hdist : ∑ k, p k * (x.val k + δ) = S + δ * (∑ k, p k) := by
      rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    have hcancel : δ * (∑ k, p k) = c - S := by
      rw [hδdef, div_mul_cancel₀ _ (ne_of_gt hpos)]
    rw [hdist, hcancel]; linarith

/-- (Internal helper, not a book item — CLAUDE.md §2.8.) Downward continuity
perturbation, the analytic kernel of the dual → prime direction: if `y ≻ xstar` and `y`
has a strictly positive coordinate `j`, then lowering coordinate `j` by a small `δ > 0`
yields a bundle `y'` that is still strictly preferred to `xstar` (by continuity of `≽`)
and strictly cheaper, `∑ₖ pₖ y'ₖ < ∑ₖ pₖ yₖ`. The distance from `y'` to `y` is exactly
`δ` (a single lowered coordinate), so `y'` sits inside the continuity ball around `y`,
while `xstar` sits (trivially, distance `0`) in the ball around itself. -/
lemma aux_strict_cheaper_of_strict {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K)) (hcont : pref.IsContinuous)
    (p : Fin K → ℝ) (hp : ∀ k, 0 < p k)
    (y xstar : ↥(nonnegOrthant K)) (hys : pref.Strict y xstar)
    (j : Fin K) (hj : 0 < y.val j) :
    ∃ y' : ↥(nonnegOrthant K),
      pref.Strict y' xstar ∧ ∑ k, p k * y'.val k < ∑ k, p k * y.val k := by
  obtain ⟨ε, hε, hball⟩ := hcont y xstar hys
  set δ : ℝ := min (ε / 2) (y.val j) with hδdef
  have hδpos : 0 < δ := by rw [hδdef]; exact lt_min (by linarith) hj
  have hδlt : δ < ε := by
    rw [hδdef]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδle : δ ≤ y.val j := by rw [hδdef]; exact min_le_right _ _
  have hfmem : ∀ k, 0 ≤ Function.update y.val j (y.val j - δ) k := by
    intro k
    by_cases hk : k = j
    · rw [hk, Function.update_self]; linarith
    · rw [Function.update_of_ne hk]; exact y.2 k
  refine ⟨⟨Function.update y.val j (y.val j - δ), hfmem⟩, ?_, ?_⟩
  · -- `y' ≻ xstar` by continuity: `y'` is within `δ < ε` of `y`, and `xstar` of itself.
    have hd1 : Real.sqrt
        (∑ k, (Function.update y.val j (y.val j - δ) k - y.val k) ^ 2) < ε := by
      have hsum : ∑ k, (Function.update y.val j (y.val j - δ) k - y.val k) ^ 2 = δ ^ 2 := by
        rw [Finset.sum_eq_single j]
        · rw [Function.update_self]; ring
        · intro b _ hb; rw [Function.update_of_ne hb]; ring
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hsum, Real.sqrt_sq hδpos.le]; exact hδlt
    have hd2 : Real.sqrt (∑ k, (xstar.val k - xstar.val k) ^ 2) < ε := by
      have hz : ∑ k, (xstar.val k - xstar.val k) ^ 2 = 0 :=
        Finset.sum_eq_zero (fun k _ => by ring)
      rw [hz, Real.sqrt_zero]; exact hε
    exact hball ⟨Function.update y.val j (y.val j - δ), hfmem⟩ xstar ⟨hd1, hd2⟩
  · -- `y'` is strictly cheaper: its cost is `∑ₖ pₖyₖ − pⱼ·δ`.
    change ∑ k, p k * Function.update y.val j (y.val j - δ) k < ∑ k, p k * y.val k
    have hcorr : ∑ k, p k * (Function.update y.val j (y.val j - δ) k - y.val k)
        = - (p j * δ) := by
      rw [Finset.sum_eq_single j]
      · rw [Function.update_self]; ring
      · intro b _ hb; rw [Function.update_of_ne hb]; ring
      · intro h; exact absurd (Finset.mem_univ j) h
    have hsplit : ∑ k, p k * Function.update y.val j (y.val j - δ) k
        = ∑ k, (p k * y.val k + p k * (Function.update y.val j (y.val j - δ) k - y.val k)) :=
      Finset.sum_congr rfl (fun k _ => by ring)
    have hcost : ∑ k, p k * Function.update y.val j (y.val j - δ) k
        = (∑ k, p k * y.val k) - p j * δ := by
      rw [hsplit, Finset.sum_add_distrib, hcorr]; ring
    rw [hcost]; linarith [mul_pos (hp j) hδpos]

/-- **The prime–dual equivalence Claim** (Lecture 6, printed p. 88, Part II "A
Dual Consumer"): for a consumer whose preference relation `≽` on `X = ℝ^K₊`
satisfies monotonicity and continuity, and for every strictly positive price
vector `p`, bundle `x*`, and positive wealth `w*`: the bundle `x*` is a solution
to the prime problem `P(p, w*)` — a `≽`-best bundle of the budget set `B(p, w*)`
(`L06-D4`'s solution notion) — **iff** `w*` is a solution to the dual problem
`D(p, x*)` — the dual minimum is attained at `x*` itself and its value is `w*`,
i.e. `IsDualSolution pref p x* x*` together with `p·x* = w*` (`L06-D5`'s solution
notion; the scalar reading of the book's phrase — see the section docstring for
why this, and not the bare value or lower-bound reading, is the book's content).

Hypotheses are the Claim's own monotonicity + continuity and the standing
positive price/wealth domain; no strict convexity, and no existence or uniqueness
of solutions to either problem is assumed. -/
theorem isBestIn_budgetSet_iff_isDualSolution_self {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K))
    (hmono : pref.IsMonotone) (hcont : pref.IsContinuous)
    (p : Fin K → ℝ) (hp : ∀ k, 0 < p k)
    (xstar : ↥(nonnegOrthant K)) (wstar : ℝ) (hwstar : 0 < wstar) :
    pref.IsBestIn (budgetSet p wstar) xstar ↔
      IsDualSolution pref p xstar xstar ∧ ∑ k, p k * xstar.val k = wstar := by
  rcases isEmpty_or_nonempty (Fin K) with hemp | hne
  · -- `K = 0`: monotonicity is contradictory on the one-point carrier (its strict clause
    -- fires with a vacuous antecedent, forcing the irreflexive `x* ≻ x*`), so the whole
    -- biconditional holds vacuously.
    exact absurd (hmono.2 xstar xstar (fun k => hemp.elim k))
      (WeakPreference.Strict.irrefl pref xstar)
  · haveI := hne
    have hpos : 0 < ∑ k, p k := Finset.sum_pos (fun k _ => hp k) Finset.univ_nonempty
    constructor
    · -- (→) `x*` best in `B(p, w*)` ⟹ `w*` solves `D(p, x*)`.
      intro hbest
      have hb1 : ∑ k, p k * xstar.val k ≤ wstar := hbest.1
      -- Budget exhaustion (Walras' Law, inlined): `p·x* = w*`.
      have hval : ∑ k, p k * xstar.val k = wstar := by
        refine le_antisymm hb1 (not_lt.mp fun hlt => ?_)
        obtain ⟨z, hzlarger, hzle⟩ := aux_pd_perturb p wstar xstar hpos hlt
        exact (hmono.2 z xstar hzlarger).2 (hbest.2 z hzle)
      refine ⟨⟨pref.refl xstar, ?_⟩, hval⟩
      -- Cost-minimality: every `y ≽ x*` costs at least `p·x*`.
      intro y hy
      have hyr : pref.rel y xstar := hy
      refine not_lt.mp (fun hlt2 => ?_)
      obtain ⟨z, hzlarger, hzle⟩ :=
        aux_pd_perturb p (∑ k, p k * xstar.val k) y hpos hlt2
      have hzy : pref.Strict z y := hmono.2 z y hzlarger
      have hzx : pref.Strict z xstar :=
        ⟨pref.trans z y xstar hzy.1 hyr,
          fun hxz => hzy.2 (pref.trans y xstar z hyr hxz)⟩
      exact hzx.2 (hbest.2 z (le_trans hzle hb1))
    · -- (←) `w*` solves `D(p, x*)` ⟹ `x*` best in `B(p, w*)`.
      rintro ⟨hdual, hval⟩
      refine ⟨le_of_eq hval, ?_⟩
      intro y hyb
      have hyb' : ∑ k, p k * y.val k ≤ wstar := hyb
      by_contra hn
      -- `hn : ¬ x* ≽ y`; completeness gives `y ≽ x*`, hence `y ≻ x*`.
      have hne' : xstar ≠ y := by
        intro h; apply hn; rw [← h]; exact pref.refl xstar
      have hyx : pref.rel y xstar := (pref.complete xstar y hne').resolve_left hn
      have hys : pref.Strict y xstar := ⟨hyx, hn⟩
      -- `y` is dual-feasible, so `p·x* ≤ p·y`; with `p·y ≤ w* = p·x*`, `y` exhausts too.
      have hcost_ge : ∑ k, p k * xstar.val k ≤ ∑ k, p k * y.val k := hdual.2 y hyx
      have hwle : wstar ≤ ∑ k, p k * y.val k := by rw [← hval]; exact hcost_ge
      have hyw : ∑ k, p k * y.val k = wstar := le_antisymm hyb' hwle
      have hypos : 0 < ∑ k, p k * y.val k := by rw [hyw]; exact hwstar
      -- Some coordinate of `y` is strictly positive (else its cost would be `0 < w*`).
      obtain ⟨j, hj⟩ : ∃ j, 0 < y.val j := by
        by_contra hcon
        have hall : ∀ k, y.val k = 0 := by
          intro k
          have h2 : ¬ 0 < y.val k := fun h => hcon ⟨k, h⟩
          exact le_antisymm (not_lt.mp h2) (y.2 k)
        have hsum0 : ∑ k, p k * y.val k = 0 :=
          Finset.sum_eq_zero (fun k _ => by rw [hall k]; ring)
        linarith
      -- Continuity kernel: a strictly cheaper `y' ≻ x*`, contradicting cost-minimality.
      obtain ⟨y', hy'x, hy'cost⟩ :=
        aux_strict_cheaper_of_strict pref hcont p hp y xstar hys j hj
      have hcost_ge' : ∑ k, p k * xstar.val k ≤ ∑ k, p k * y'.val k := hdual.2 y' hy'x.1
      linarith

end Rubinstein.Lecture06
