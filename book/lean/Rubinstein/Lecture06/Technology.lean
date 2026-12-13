/-
Lecture 6 — A Producer: technology (Part III, § "Technology").

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 6, printed pp. 88–89 (PDF pp. 98–99).

Part III of Lecture 6 introduces the *producer*, an economic agent able to
transform one vector of commodities into another. This file formalizes the
opening subsection *Technology* (printed pp. 88–89):

* the **technology** `Z` — the producer's choice set, an arbitrary subset of the
  commodity space `ℝ^K` (rendered `Set (Fin K → ℝ)`; see below);
* the book's **menu of five assumptions** "often placed on the technology space
  `Z`" — each a *separate* condition, imposed only where a result needs it, never
  bundled into the definition of technology;
* the parenthetical **non-increasing returns to scale** claim of assumption 5:
  a convex technology containing `0` is closed under scaling every feasible plan
  *down* (`nonIncreasingReturnsToScale`);
* the closing two paragraphs (printed p. 89): the **single-output case** and its
  two paired constructions — the **production function derived from a
  technology**, `f(v) = max {x | (−v, x) ∈ Z}` (`SingleOutput`,
  `producibleOutputs`, `productionFunction`), and the **"technology" derived
  from a production function**, `Z(f)` (`derivedTechnology`).

## Modeling

**Commodity space `ℝ^K` = `Fin K → ℝ`, the FULL space (not the orthant).** A
production combination is a vector `z ∈ ℝ^K` in which positive components are
outputs and negative components are inputs (printed p. 88); this sign convention
is purely interpretive and imposes *no* constraint, so `z` ranges over all of
`Fin K → ℝ` and "production combination" needs no separate definition. Unlike the
consumer's commodity space `ℝ^K₊` (`nonnegOrthant`, L04-D1), the producer's plans
carry negative (input) components, so the ambient space here is the *full*
`Fin K → ℝ`, with its product order `≤` (componentwise), its product topology
(= the Euclidean topology on `ℝ^K` — all norms on a finite-dimensional real space
are equivalent, so `IsClosed` faithfully renders assumption 4), and its
`ℝ`-module structure (carrying the scalar multiple `λ • z` and convex
combinations).

**Technology `Z` = an arbitrary `Set (Fin K → ℝ)`.** The book's base definition of
technology is exactly "a subset `Z ⊆ ℝ^K`", nothing more, so it is rendered as a
bare `Set (Fin K → ℝ)` with no bundled structure and no separate `def` (the
mathematical content lives in the five assumptions). The five assumptions are a
**menu** ("The restrictions are *often* placed on `Z`"), not a package: baking them
into the definition of technology would silently strengthen every downstream
result, so each is a *separate* condition a caller imposes only when needed
(CLAUDE.md §2.5 — hypothesis discipline). Three of the five are already Mathlib /
primitive notions and are reused directly, not re-wrapped: assumption 1 is
`(0 : Fin K → ℝ) ∈ Z`; assumption 4 is `IsClosed Z`; assumption 5 is
`Convex ℝ Z`. The remaining two are given first-class definitions here under their
economic names: `NoFreeLunch` (assumption 2, `Z ∩ ℝ^K₊ ⊆ {0}` — genuinely bespoke,
with no ready Mathlib equivalent) and `FreeDisposal` (assumption 3), the latter
**reusing** Mathlib's `IsLowerSet` (a downward-closed set is exactly free disposal)
definitionally under the economic name (§2.1).

The nonnegative orthant `ℝ^K₊` of assumption 2 is Lecture 4's `nonnegOrthant`
(L04-D1), reused rather than redefined; the componentwise order `z′ ≤ z` of
assumption 3 (free disposal) is the product order on `Fin K → ℝ`.

Import narrowly (CLAUDE.md §3.4): `Rubinstein.Lecture04.Monotonicity` supplies
`nonnegOrthant` (and, transitively, the product order on `Fin K → ℝ`);
`Mathlib.Analysis.Convex.Basic` supplies `Convex` together with the `ℝ`-module
structure on `Fin K → ℝ` carrying `λ • z` and convex combinations;
`Mathlib.Data.Fin.Tuple.Basic` supplies `Fin.snoc` (the book's pair notation
`(−v, x)`); `Mathlib.Order.Bounds.Defs` supplies `IsGreatest` (the book's
attained `max`). The dependency runs one way (L06 on L04; CLAUDE.md §3.3 — no
cycle).
-/

import Rubinstein.Lecture04.Monotonicity
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Bounds.Defs

namespace Rubinstein.Lecture06

open Rubinstein.Lecture04

/-!
## The technology `Z` and the five assumptions (printed pp. 88–89)

The producer's **technology** is his choice set — an arbitrary subset `Z ⊆ ℝ^K`
of the commodity space, reflecting the production constraints (printed p. 88). It
is rendered as a bare `Set (Fin K → ℝ)`; there is deliberately no separate `def`,
because the base notion is exactly "an arbitrary subset" and the content lives in
the five *separately-imposable* assumptions below.

The book lists five restrictions "often placed on the technology space `Z`"
(printed p. 89, fig. 6.2). They form a **menu**, not a fixed package: each is a
separate condition, imposed by a downstream result only where that result needs it
(CLAUDE.md §2.5). Their renderings:

1. `0 ∈ Z` (the producer can remain "idle") — `(0 : Fin K → ℝ) ∈ Z`.
2. No production with no resources — `NoFreeLunch Z` (below).
3. Free disposal — `FreeDisposal Z` (= Mathlib `IsLowerSet Z`; below).
4. `Z` is closed (Euclidean topology) — `IsClosed Z` (Mathlib).
5. `Z` is convex — `Convex ℝ Z` (Mathlib).
-/

/-- **Assumption 2 — "no production with no resources"** (Rubinstein, printed
p. 89, item 2): the only feasible plan that uses no inputs is the idle plan. A
plan uses no inputs exactly when all its components are nonnegative, i.e. it lies
in the nonnegative orthant `ℝ^K₊` (`nonnegOrthant`, L04-D1); the condition says the
only such *feasible* plan is `0`. Written as the set inclusion `Z ∩ ℝ^K₊ ⊆ {0}`
— the book's "there is no `z ∈ Z ∩ ℝ^K₊` besides the vector `0`". This is the
standard "no free lunch" of production theory.

Stated alone this is `⊆ {0}`, **not** `= {0}`: it asserts no *nonzero* nonnegative
plan is feasible, but does not itself assert `0 ∈ Z`; the equality
`Z ∩ ℝ^K₊ = {0}` follows only together with assumption 1, which is kept separate
(the menu discipline above). -/
def NoFreeLunch {K : ℕ} (Z : Set (Fin K → ℝ)) : Prop :=
  Z ∩ nonnegOrthant K ⊆ {0}

/-- **Assumption 3 — "free disposal"** (Rubinstein, printed p. 89, item 3): if a
plan `z` is feasible and `z′ ≤ z` componentwise, then `z′` is feasible too —
nothing prevents the producer from being inefficient, using more resources than
necessary. This says exactly that `Z` is downward-closed under the componentwise
(product) order `≤` on `ℝ^K`, which is precisely Mathlib's `IsLowerSet` (needs only
`[LE]`, which `Fin K → ℝ` has). We therefore **reuse** `IsLowerSet` (§2.1) under this
economic name rather than re-state the condition: `IsLowerSet Z` unfolds to
`∀ ⦃a b⦄, b ≤ a → a ∈ Z → b ∈ Z`, which is the book's condition on the product
order verbatim, and `FreeDisposal Z` is *definitionally* `IsLowerSet Z`, so
`IsLowerSet`'s API is available on it directly. -/
def FreeDisposal {K : ℕ} (Z : Set (Fin K → ℝ)) : Prop :=
  IsLowerSet Z

/-!
## Non-increasing returns to scale (printed p. 89, assumption 5, parenthetical)

The parenthetical to assumption 5: convexity "together with `0 ∈ Z` … implies
non-increasing returns to scale: if `z ∈ Z`, then for all `λ < 1`, `λz ∈ Z`."
Scaling a feasible activity *down* keeps it feasible.

**On the range of `λ` (faithfulness note, flagged).** The book writes the range as
"`λ < 1`", but a lower bound `0 ≤ λ` is required and is left implicit: the literal
range (which admits `λ < 0`) is **false** under convexity `+ 0 ∈ Z`. For example,
on the convex `Z = {x : ℝ² | x₁ ≤ 0}` (which contains `0`), `z = (−1, 5) ∈ Z` but
`(−1) • z = (1, −5) ∉ Z`. The faithful, intended reading — and the economic meaning
of scaling an activity *down* — is `λ ∈ [0, 1)`; the book's strict `< 1` is kept (at
`λ = 1` the conclusion is the trivial `z ∈ Z`). Mathematically, `λz = λ • z +
(1−λ) • 0` is a convex combination of `z ∈ Z` and `0 ∈ Z`, which is exactly why
convexity `+ 0 ∈ Z` yields the result and why the faithful range is `0 ≤ λ < 1`.

Only assumptions 5 (`hconv`) and 1 (`h0`) are the genuine hypotheses; `hz`, `ht0`,
`ht1` are the universally-quantified conclusion's domain (`∀ z ∈ Z`, `∀ λ` with
`0 ≤ λ < 1`), not laundered premises. -/
theorem nonIncreasingReturnsToScale {K : ℕ} (Z : Set (Fin K → ℝ))
    (hconv : Convex ℝ Z) (h0 : (0 : Fin K → ℝ) ∈ Z)
    {z : Fin K → ℝ} (hz : z ∈ Z) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t • z ∈ Z :=
  -- `t • z = t • z + (1 − t) • 0` is a convex combination of `z ∈ Z` and `0 ∈ Z`
  -- with weights `t ≥ 0`, `1 − t ≥ 0` summing to 1; `Convex.smul_mem_of_zero_mem`
  -- packages exactly this for a convex set containing `0` and a scalar in `[0,1]`.
  hconv.smul_mem_of_zero_mem h0 hz ⟨ht0, le_of_lt ht1⟩

/-!
## The production function (printed p. 89, final two paragraphs)

The book describes the producer's abilities by a **production function**, framed
in the **single-output case**: "the case in which commodity `K` is produced from
commodities `1, 2, …, K − 1`, that is, for all `z ∈ Z`, `z_K ≥ 0` and for all
`k ≠ K`, `z_k ≤ 0`. The production function specifies, for any positive vector
of inputs `v ∈ ℝ^{K−1}₊`, the maximum amount of commodity `K` that can be
produced." Two paired constructions follow:

* from a technology `Z`, the derived production function
  `f(v) = max {x | (−v, x) ∈ Z}` (`productionFunction`, via the section set
  `producibleOutputs`);
* from a production function `f`, the derived "technology" (the book's own scare
  quotes) `Z(f) = {(−w, x) | x ≤ y and w ≥ v for some y = f(v)}`
  (`derivedTechnology`).

Neither direction asserts anything about the relation between the two
constructions (no round-trip claim is made). The follow-on sentence — "If the
function `f` is increasing, continuous and concave and satisfies the assumption
of `f(0) = 0`, then `Z(f)` satisfies the above assumptions" — is the separate
item `L06-C7` and is not encoded in these definitions.

### Modeling

**Dimension: `{n : ℕ}` with ambient space `Fin (n + 1) → ℝ` (book `K = n + 1`).**
The passage distinguishes the *last* commodity `K` (the output) from the inputs
`1, …, K − 1`, and the book's pair notation `(−v, x)` — first `K − 1` coordinates
the negated input vector, last coordinate the output amount; standard notation
the book leaves undefined — is Mathlib's `Fin.snoc (-v) x`. `Fin.snoc` lives on
`Fin (n + 1)`, so the item is parameterized by the number of *inputs* `n`, with
commodity space `Fin (n + 1) → ℝ`: inputs at the indices `k ≠ Fin.last n`,
output at `Fin.last n`. This encodes exactly the passage's own presupposition
that the distinguished output commodity `K` exists (`K = n + 1 ≥ 1`) and imposes
no further bound: the degenerate one-commodity case `K = 1` (`n = 0`, no inputs,
`ℝ^0` a single point) remains representable; only `K = 0`, where "commodity `K`"
is ill-formed, is excluded (LEAN-ONLY; ledger `L06-D7`).

**Domain `ℝ^{K−1}₊` = `nonnegOrthant n` (the nonnegative reading).** The book's
prose says "any *positive* vector of inputs" while its symbol is the orthant
`ℝ^{K−1}₊`; the two readings (strictly positive vs. nonnegative) genuinely
differ. Resolved to *nonnegative* (`v ∈ nonnegOrthant n`, L04-D1 reused), on
three grounds: the book's `ℝ₊`-orthant notation elsewhere includes `0` (on this
very page, assumption 2's `Z ∩ ℝ^K₊` contains the vector `0`); when the book
means strictly positive it says so explicitly ("positive vector `ε` (i.e.,
`ε_k > 0` for all `k`)", printed p. 88); decisively, the follow-on condition
`f(0) = 0` (printed p. 89, the `L06-C7` sentence) evaluates `f` at `0`, which
requires `0` to lie in `f`'s domain — the strictly-positive reading would leave
`f(0)` undefined.

**The book's `max` = Mathlib's `IsGreatest` (attained maximum), its existence an
explicit premise.** `max {x | (−v, x) ∈ Z}` presupposes the section set has a
greatest element — nonempty, bounded above, and attained — and the book states
nothing to secure this. Following the `demand` / `hicksianDemand` pattern
(`L06-D4` / `L06-D5`, playbook A6), the derived `f` carries the presupposition
as the explicit premise `hwd : ∀ v ∈ nonnegOrthant n, ∃ y, IsGreatest
(producibleOutputs Z v) y`. `IsGreatest s y = y ∈ s ∧ y ∈ upperBounds s` is
exactly "attained maximum", and a greatest element of a set of reals is unique
(`IsGreatest.unique`), so `∃` suffices and the definition extracts the witness
by choice. `sSup` was deliberately *not* used: it renders "max" as a possibly
unattained supremum with junk value `0` on empty / unbounded sections, silently
dissolving the presupposition instead of surfacing it. The five menu assumptions
above are *not* imposed to secure `hwd` (e.g. closedness or free disposal):
they are the terrain of the follow-on claim `L06-C7`, never premises of these
definitions.

**The derived `Z(f)` is transcribed literally, looseness included.** The book
itself puts "technology" in scare quotes: as literally defined, `Z(f)` imposes
no lower bound on the output coordinate `x` (any `x ≤ f(v)` qualifies, negative
included) and constrains `w` only by `w ≥ v` componentwise, so `Z(f)` need not
satisfy the single-output condition that framed the other direction. The
definition transcribes this exactly rather than repairing it. `f` enters as a
total function `(Fin n → ℝ) → ℝ` (the `budgetSet` / `demand` totalization
precedent, playbook A5): the defining existential reads `f` only on
`nonnegOrthant n` (the book's domain for a production function), so values off
the orthant are never referenced; the codomain `ℝ` follows from "the maximum
amount of commodity `K`" (no `f ≥ 0` is stated by the book, and none is
imposed). No property of `f` — increasing / continuous / concave / `f(0) = 0` —
is a hypothesis of either definition; those belong exclusively to `L06-C7`.
-/

/-- **The single-output case** (Rubinstein, printed p. 89): "the case in which
commodity `K` is produced from commodities `1, 2, …, K − 1`, that is, for all
`z ∈ Z`, `z_K ≥ 0` and for all `k ≠ K`, `z_k ≤ 0`" — every feasible plan has a
nonnegative output coordinate (the last commodity, `Fin.last n`) and
nonpositive coordinates everywhere else (the input commodities). The framing
condition of the production-function passage, kept a *separate* imposable
condition on `Z` in the style of the five-assumption menu above — never bundled
into the technology. -/
def SingleOutput {n : ℕ} (Z : Set (Fin (n + 1) → ℝ)) : Prop :=
  ∀ z ∈ Z, 0 ≤ z (Fin.last n) ∧ ∀ k, k ≠ Fin.last n → z k ≤ 0

/-- **The producible outputs from inputs `v`** (Rubinstein, printed p. 89): the
section set `{x | (−v, x) ∈ Z}` of the book's defining formula
`f(v) = max {x | (−v, x) ∈ Z}` — the amounts `x` of the output commodity that
the technology `Z` can produce from the input vector `v`. The book's pair
`(−v, x)` (first `K − 1` coordinates the negated inputs, last coordinate the
output) is `Fin.snoc (-v) x`, with `-v` the pointwise negation. -/
def producibleOutputs {n : ℕ} (Z : Set (Fin (n + 1) → ℝ)) (v : Fin n → ℝ) :
    Set ℝ :=
  { x | Fin.snoc (-v) x ∈ Z }

/-- **The production function derived from a technology** (Rubinstein, printed
p. 89): "If we start from technology `Z`, we can derive the production function
by defining `f(v) = max {x | (−v, x) ∈ Z}`" — for an input vector
`v ∈ ℝ^{K−1}₊` (`hv`; the nonnegative reading, see the section docstring),
`f(v)` is the maximum amount of the output commodity producible from `v`.

The passage frames the construction in the single-output case, carried as
`_hsector` (the book's own "that is …" clause; the defining formula does not
consume it — the `L06-D2` unused-but-faithful pattern). The book's `max`
presupposes an attained greatest element of the section set; that
presupposition is the explicit premise `hwd` (`IsGreatest` = membership + upper
bound; unique by `IsGreatest.unique`, so the choice-extracted value is *the*
maximum — see the section docstring and ledger `L06-D7` for why this row is
LEAN-ONLY and why `sSup` was not used). None of the five menu assumptions is
imposed. Its basic properties `productionFunction_isGreatest` (the value is the
attained maximum of the producible outputs) and `productionFunction_unique`
(every attained maximum equals it) pin the definiendum (unregistered, §2.8 —
the `L06-D4`/`L06-D5` pattern). -/
noncomputable def productionFunction {n : ℕ} (Z : Set (Fin (n + 1) → ℝ))
    (_hsector : SingleOutput Z)
    (hwd : ∀ v ∈ nonnegOrthant n, ∃ y, IsGreatest (producibleOutputs Z v) y)
    (v : Fin n → ℝ) (hv : v ∈ nonnegOrthant n) : ℝ :=
  (hwd v hv).choose

/-- Basic property of the derived production function (not a book item, so
unregistered — CLAUDE.md §2.8): `f(v)` *is the attained maximum* of the
producible outputs — the greatest element of `producibleOutputs Z v` (it is a
producible output, and every producible output is `≤` it). This is the book's
defining clause `f(v) = max {x | (−v, x) ∈ Z}` as usable API. -/
lemma productionFunction_isGreatest {n : ℕ} (Z : Set (Fin (n + 1) → ℝ))
    (hsector : SingleOutput Z)
    (hwd : ∀ v ∈ nonnegOrthant n, ∃ y, IsGreatest (producibleOutputs Z v) y)
    (v : Fin n → ℝ) (hv : v ∈ nonnegOrthant n) :
    IsGreatest (producibleOutputs Z v) (productionFunction Z hsector hwd v hv) :=
  (hwd v hv).choose_spec

/-- Basic property of the derived production function (not a book item, so
unregistered — CLAUDE.md §2.8): the maximum is unique — every greatest element
of `producibleOutputs Z v` equals `f(v)` (per `IsGreatest.unique` on `ℝ`), so
`productionFunction` is *the* maximum of the book's defining formula. -/
lemma productionFunction_unique {n : ℕ} (Z : Set (Fin (n + 1) → ℝ))
    (hsector : SingleOutput Z)
    (hwd : ∀ v ∈ nonnegOrthant n, ∃ y, IsGreatest (producibleOutputs Z v) y)
    (v : Fin n → ℝ) (hv : v ∈ nonnegOrthant n)
    {y : ℝ} (hy : IsGreatest (producibleOutputs Z v) y) :
    y = productionFunction Z hsector hwd v hv :=
  hy.unique (productionFunction_isGreatest Z hsector hwd v hv)

/-- **The "technology" derived from a production function** (Rubinstein,
printed p. 89): "If we start from the production function `f`, we can derive
the 'technology' by defining `Z(f) = {(−w, x) | x ≤ y and w ≥ v for some
y = f(v)}`" — the plans `(−w, x)` such that some input vector `v` in `f`'s
domain (`ℝ^{K−1}₊` per the preceding sentence, the nonnegative orthant — see the
section docstring) has `x ≤ f(v)` and `w ≥ v` (componentwise; the single
existential over `v` binds both conjuncts, the only coherent parse of the
book's prose).

Transcribed literally, looseness included (hence the book's own scare quotes):
no lower bound on `x`, `w` bounded only below by `v`, and no property of `f` —
increasing / continuous / concave / `f(0) = 0` belong exclusively to the
follow-on claim (`L06-C7`), never to this definition. `f` is totalized over
`Fin n → ℝ` (playbook A5); the defining existential reads it only on the
orthant. -/
def derivedTechnology {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Set (Fin (n + 1) → ℝ) :=
  { z | ∃ (w : Fin n → ℝ) (x : ℝ), z = Fin.snoc (-w) x ∧
      ∃ v ∈ nonnegOrthant n, x ≤ f v ∧ v ≤ w }

end Rubinstein.Lecture06
