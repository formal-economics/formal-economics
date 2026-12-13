/-
Lecture 6 — A Producer: the supply function of the profit-maximizing producer
(Part III, § "The Supply Function of the Profit-Maximizing Producer").

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 6 "More Economic Agents", Part III "A Producer",
printed p. 91 (PDF p. 101).

The closing subsection of Part III specializes the producer to the classical
**profit maximizer** (example 7 of the "Producer Behavior" list, whose preferences
care only about profit `π`) and defines his behavior directly, by a scalar
objective over the technology, rather than through the general preference apparatus
of `ProducerBehavior.lean`:

> "The producer's problem is defined as `max_{z∈Z} p∙z`. … When the producer's
> problem has a unique solution, we denote it by `z(p)` and refer to the relation
> between `p` and `z` as the supply function. … The profit function is
> `π(p) = max_{z∈Z} p∙z`."

Three objects are defined for the profit maximizer:

* the **producer's problem** `max_{z∈Z} p∙z` — rendered by its *solution notion*
  `IsProducerSolution Z p z`: a feasible plan `z ∈ Z` whose profit `p∙z` is
  greatest over the technology;
* the **profit function** `π(p) = max_{z∈Z} p∙z` (`profitFunction`) — the optimal
  *value* of the producer's problem, the attained maximum of the profit over `Z`;
* the **supply function** `z(p)` (`supplyFunction`) — the *unique* maximizing plan,
  defined only where the producer's problem has a unique solution.

The subsection's closing **Comment** (printed p. 92, PDF p. 102; Fig. 6.4 "Cost
Minimization") adds a fourth object — a *reduced-form* representation of a producer
who is discussed "only in the output market (but not in the input markets)":

* the **cost function** `c(p, y)` (`costFunction`) — the minimal input cost of
  producing a given output combination `y` at input prices `p`:
  `c(p, y) = min_a {p∙a | (−a, y) ∈ Z}` — the min *value* of the input-cost
  minimization over the feasible input vectors `a`. This is the direct min→max dual
  of `profitFunction`.

## Modeling

**Commodity space `ℝ^K` = `Fin K → ℝ`, the FULL space; technology `Z` = a bare
`Set (Fin K → ℝ)`.** The producer's plans carry negative (input) components, so the
ambient space is the full `Fin K → ℝ` and the technology is L06-D6's bare set
(`Technology.lean`), positive components outputs and negative inputs. None of
p. 89's five menu assumptions is imposed — the profit-maximizer subsection assumes
none (extractor flag 3); `Z` is an arbitrary set. The technology being a bare
*type* (`Set (Fin K → ℝ)`), no import is needed for it.

**Profit `p∙z = ∑ₖ pₖ zₖ`, written out on `ℝ`.** The inner product is the explicit
sum (the L05 `budgetSet` / L06 `producerChoiceSet` convention, playbook A2): no
`Matrix` / `EuclideanSpace` import, no instance on any carrier. The order in which
"max" / "greatest" is taken sits on the profit codomain `ℝ`, never on the plan
carrier `Fin K → ℝ` (playbook A2/A3).

**Price vector `p` unrestricted over `Fin K → ℝ` (extractor flag 2).** The passage
places no restriction on `p` (e.g. `p ≥ 0`); `p` ranges over all of `Fin K → ℝ`,
the `budgetSet` / `demand` / `producerChoiceSet` totalization (playbook A5). Any
positivity a caller wants is its own antecedent, not a premise of these
definitions.

**The producer's-problem solution notion `IsProducerSolution` — a first-class
argmax predicate, the profit-side twin of `IsDualSolution` (L06-D5).** The book
states the problem directly as maximizing the scalar `p∙z` over `Z` (the classical
profit-maximizer case). "`z` solves `max_{z∈Z} p∙z`" is rendered as the explicit
`z ∈ Z ∧ ∀ z' ∈ Z, p∙z' ≤ p∙z` — feasibility bundled with profit-maximality,
mirroring `IsDualSolution`'s feasible-∧-cost-minimal shape with the inequality
flipped and the feasible set taken to be `Z` itself. The order sits on the profit
`ℝ` (no carrier typeclass), so — unlike Mathlib's `IsMaxOn` (which does NOT bundle
`z ∈ Z`) or `IsGreatest` on the plan carrier (which would need `LE` on
`Fin K → ℝ`) — the predicate carries exactly the book's two conditions and nothing
more. Routing through the general preference producer
(`IsRationalProducerChoiceAt`, L06-D8) is deliberately avoided: the book states a
direct scalar max, and the general route would drag in a whole `WeakPreference` on
`↥Z × ℝ` that would then have to be *constructed* to be the profit-only preference
— far heavier than the book's text.

**The profit function `π(p)` — the attained max VALUE, carried by an
existence-of-max premise (the `productionFunction` pattern, L06-D7).** `π(p) =
max_{z∈Z} p∙z` is the *value* of the producer's problem, and requires only that a
maximum value exist (a maximizer), NOT that it be unique — value uniqueness is
automatic (a greatest element of a set of reals is unique, `IsGreatest.unique`). So
`profitFunction` carries the explicit premise `hex : ∃ y, IsGreatest ({p∙z | z ∈ Z})
y` — the profit image `(fun z => ∑ₖ pₖ zₖ) '' Z` has an attained greatest element —
and returns that element (`.choose`), pinned by the basic properties
`profitFunction_isGreatest` / `profitFunction_unique`. This is exactly L06-D7's
`productionFunction`: `IsGreatest` = "attained maximum" (membership + upper bound),
the presupposition surfaced as a premise. `sSup` was NOT used, for the same reason
`productionFunction` rejected it — it returns junk `0` on an empty / unbounded
profit image, silently dissolving the "max exists" presupposition instead of
surfacing it.

**The supply function `z(p)` — the UNIQUE maximizer, carried by an `∃!` premise (the
`demand` / `hicksianDemand` pattern, L06-D4 / L06-D5).** The book denotes the
solution `z(p)` "when the producer's problem has a unique solution"; a partial
selection made total by carrying its well-definedness as the explicit premise
`hwd : ∃! z, IsProducerSolution Z p z` and extracting the witness by choice, pinned
by `supplyFunction_isProducerSolution` / `supplyFunction_unique`. The returned plan
is a raw production vector `Fin K → ℝ` in the ambient space (its feasibility
`z(p) ∈ Z` is the first conjunct of `IsProducerSolution`, delivered by
`supplyFunction_isProducerSolution`), so it "specifies both the producer's supply of
outputs and his demand for inputs" — the positive and negative components of one
vector.

**`π` needs only `∃` (existence of the max value); `z(p)` needs `∃!` (a unique
maximizer) — kept distinct.** The profit function is defined wherever the max value
exists (possibly several maximizing plans, all sharing that value); the supply
function only where the maximizer is unique. Using `∃!` for `π` would over-restrict
where the value is defined; using bare `∃` for `z(p)` would leave the selection
ill-defined. This is the `productionFunction`-vs-`demand` split (extractor: "The
profit function `π(p)` requires only that a maximum value exist, not that it be
unique").

**Nonemptiness of `Z` (extractor flag 1) is subsumed, not a separate premise.** For
`max_{z∈Z} p∙z` to be well-defined at all, `Z` must be nonempty; here that is
carried *inside* the existence data — `hex` (a max value exists) and `hwd` (a unique
solution exists) each entail `Z` nonempty. No separate `Z.Nonempty` hypothesis is
added (it would launder a fact the existence premise already delivers).

**The existence/uniqueness remark is NOT rendered as a theorem (extractor's type
call; flag 4).** The book adds, non-committally, that a unique solution "requires
some additional assumptions, e.g. that `Z` be bounded from above … and that `Z` be
strictly convex". This is an `e.g.` remark, not a proved proposition — it asserts no
`bounded + strictly convex ⇒ ∃! maximizer` implication and claims no necessity — so
it is deliberately left unformalized: its two conditions are illustrative examples,
not premises of any definition here, and turning it into a hypothesis-laden theorem
would fabricate a claim the book does not make. (Were it ever formalized as its own
item, the book's strict-convexity phrasing omits `z ≠ z'`, extractor flag 4 — the
standard reading requires distinctness, Mathlib's `StrictConvex ℝ Z` — a resolution
that item, not this Definition, would own.)

Import narrowly (CLAUDE.md §3.4): `Mathlib.Algebra.BigOperators.Group.Finset.Basic`
for the profit / cost sum `∑ₖ pₖ zₖ`, `Mathlib.Data.Real.Basic` for `ℝ`,
`Mathlib.Order.Bounds.Defs` for `IsGreatest` / `IsLeast` (the book's attained `max`
/ `min`), `Mathlib.Data.Fin.Tuple.Basic` for `Fin.append` (the cost function's pair
notation `(−a, y)`), and `Rubinstein.Lecture04.Monotonicity` for `nonnegOrthant`
(the output domain `ℝ^{K−L}₊`; L06 on L04, no cycle — CLAUDE.md §3.3). This file is
a sink (nothing imports it); dependencies run one way.
-/

import Rubinstein.Lecture04.Monotonicity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Bounds.Defs

namespace Rubinstein.Lecture06

open Rubinstein.Lecture04

/-- **A solution to the producer's problem `max_{z∈Z} p∙z`** (Rubinstein, printed
p. 91): the plan `z` solves the profit-maximizing producer's problem at prices `p`
when it is *feasible* — `z ∈ Z` — and *profit-maximal* among feasible plans:
`p∙z' ≤ p∙z` for every `z' ∈ Z`, with `p∙z = ∑ₖ pₖ zₖ` the inner product written out
(the `budgetSet` / `producerChoiceSet` idiom).

The profit-side twin of the dual consumer's `IsDualSolution` (L06-D5, cost
*minimization*): feasibility bundled with extremality, the order on the profit `ℝ`,
so no typeclass is imposed on the plan space `Fin K → ℝ`. The book states the profit
maximizer directly by this scalar objective (example 7), so the general
preference-producer apparatus (`IsRationalProducerChoiceAt`, L06-D8) is not used —
see the file docstring. -/
def IsProducerSolution {K : ℕ} (Z : Set (Fin K → ℝ)) (p z : Fin K → ℝ) : Prop :=
  z ∈ Z ∧ ∀ z' ∈ Z, (∑ k, p k * z' k) ≤ (∑ k, p k * z k)

/-- **The profit function `π(p) = max_{z∈Z} p∙z`** (Rubinstein, printed p. 91): the
*value* of the profit-maximizing producer's problem — the attained maximum of the
profit `p∙z = ∑ₖ pₖ zₖ` over the technology `Z`.

The book's `max` presupposes an attained greatest element of the profit image
`{p∙z | z ∈ Z}`; that presupposition is the explicit premise `hex` (`IsGreatest` =
membership + upper bound, so "attained maximum"), following L06-D7's
`productionFunction`. Only the max *value* need exist, not a unique maximizer (value
uniqueness is automatic, `IsGreatest.unique`); its basic properties
`profitFunction_isGreatest` / `profitFunction_unique` pin the definiendum
(unregistered, §2.8). `sSup` was not used — it would junk-value an empty / unbounded
profit image and dissolve the presupposition (see the file docstring and ledger
L06-D9). -/
noncomputable def profitFunction {K : ℕ} (Z : Set (Fin K → ℝ)) (p : Fin K → ℝ)
    (hex : ∃ y, IsGreatest ((fun z => ∑ k, p k * z k) '' Z) y) : ℝ :=
  hex.choose

/-- Basic property of the profit function (not a book item, so unregistered —
CLAUDE.md §2.8): `π(p)` *is the attained maximum* of the profit image — the greatest
element of `{p∙z | z ∈ Z}` (a value some feasible plan attains, and an upper bound
on the profit of every feasible plan). This is the book's defining clause
`π(p) = max_{z∈Z} p∙z` as usable API. -/
lemma profitFunction_isGreatest {K : ℕ} (Z : Set (Fin K → ℝ)) (p : Fin K → ℝ)
    (hex : ∃ y, IsGreatest ((fun z => ∑ k, p k * z k) '' Z) y) :
    IsGreatest ((fun z => ∑ k, p k * z k) '' Z) (profitFunction Z p hex) :=
  hex.choose_spec

/-- Basic property of the profit function (not a book item, so unregistered —
CLAUDE.md §2.8): the maximum value is unique — every attained maximum of the profit
image equals `π(p)` (`IsGreatest.unique` on `ℝ`), so `profitFunction` is *the* value
`max_{z∈Z} p∙z`. -/
lemma profitFunction_unique {K : ℕ} (Z : Set (Fin K → ℝ)) (p : Fin K → ℝ)
    (hex : ∃ y, IsGreatest ((fun z => ∑ k, p k * z k) '' Z) y)
    {y : ℝ} (hy : IsGreatest ((fun z => ∑ k, p k * z k) '' Z) y) :
    y = profitFunction Z p hex :=
  hy.unique (profitFunction_isGreatest Z p hex)

/-- **The supply function `z(p)`** (Rubinstein, printed p. 91): the *unique*
solution of the profit-maximizing producer's problem `max_{z∈Z} p∙z` — the plan that
maximizes profit over the technology — defined where that solution is unique.

The well-definedness datum `hwd : ∃! z, IsProducerSolution Z p z` is the book's
"When the producer's problem has a unique solution": existence together with
uniqueness of the maximizing plan; `supplyFunction Z p hwd` is that plan. It is a raw
production vector in `Fin K → ℝ` (its feasibility `z(p) ∈ Z` is the first conjunct of
`IsProducerSolution`, delivered by `supplyFunction_isProducerSolution`), so it
"specifies both the producer's supply of outputs and his demand for inputs" — the
positive and negative components of one vector. Its basic properties
`supplyFunction_isProducerSolution` / `supplyFunction_unique` pin the definiendum
(unregistered, §2.8; the L06-D4 `demand` / L06-D5 `hicksianDemand` pattern). -/
noncomputable def supplyFunction {K : ℕ} (Z : Set (Fin K → ℝ)) (p : Fin K → ℝ)
    (hwd : ∃! z, IsProducerSolution Z p z) : Fin K → ℝ :=
  hwd.exists.choose

/-- Basic property of the supply function (not a book item, so unregistered —
CLAUDE.md §2.8): the supply `z(p)` *solves the producer's problem* — it is a
feasible, profit-maximal plan of `Z` at prices `p`. -/
lemma supplyFunction_isProducerSolution {K : ℕ} (Z : Set (Fin K → ℝ))
    (p : Fin K → ℝ) (hwd : ∃! z, IsProducerSolution Z p z) :
    IsProducerSolution Z p (supplyFunction Z p hwd) :=
  hwd.exists.choose_spec

/-- Basic property of the supply function (not a book item, so unregistered —
CLAUDE.md §2.8): the supply `z(p)` is the *unique* solution — every solution of the
producer's problem equals it. -/
lemma supplyFunction_unique {K : ℕ} (Z : Set (Fin K → ℝ)) (p : Fin K → ℝ)
    (hwd : ∃! z, IsProducerSolution Z p z)
    {y : Fin K → ℝ} (hy : IsProducerSolution Z p y) :
    y = supplyFunction Z p hwd :=
  hwd.unique hy hwd.exists.choose_spec

/-!
## The cost function `c(p, y)` (the closing Comment, printed p. 92, PDF p. 102)

The subsection's closing **Comment** introduces the producer's **reduced-form** cost
representation, illustrated in Fig. 6.4:

> "When discussing the producer's behavior only in the output market (but not in the
> input markets) we often represent the producer in a reduced form by means of a
> **cost function** rather than a technology. For a producer with a technology `Z`,
> where commodities `1, .., L` are inputs and `L + 1, …, K` are outputs, define
> `c(p, y)` to be the minimal cost associated with the production of the combination
> `y ∈ ℝ^{K−L}₊` given the price vector `p ∈ ℝ^L₊₊` of the input commodities
> `1, …, L`. In other words, `c(p, y) = min_a {p∙a | (−a, y) ∈ Z}`."

### Modeling

**Input/output partition `L | M` and ambient space `Fin (L + M) → ℝ` (book
`K = L + M`).** The Comment partitions the `K` commodities into the *first* `L`
inputs (`1, …, L`) and the *last* `K − L` outputs (`L + 1, …, K`). We parameterize
by the number of inputs `L` and the number of outputs `M := K − L`, so the ambient
commodity space is `Fin (L + M) → ℝ` (= `ℝ^K`, the FULL space — plans carry negative
input components, L06-D6). This encodes the partition exactly and imposes **no**
dimensional side-condition: the book's narrative presupposes `1 ≤ L` and `L < K`
(i.e. both inputs and outputs present), but the definition is coherent without them
— the degenerate cases `L = 0` (no inputs) and `M = 0` (no outputs) stay
representable, so no `L ≥ 1` / `M ≥ 1` guard is added (playbook D2/A3 — never add a
guard the book omits when the boundary is fine; the `productionFunction` treatment
of the implicit `K ≥ 1`, L06-D7).

**The pair `(−a, y)` = `Fin.append (-a) y.val`.** The book's production vector
`(−a, y)` has its first `L` coordinates the *negated* input amounts `−a` (inputs
enter with negative sign, L06-D6's sign convention) and its last `M` coordinates the
outputs `y`. This two-block concatenation is Mathlib's `Fin.append` (the multi-output
analogue of `productionFunction`'s single-output `Fin.snoc`): `Fin.append (-a) y.val`
reads `-a` on the first `L` indices (`Fin.append_left`) and `y.val` on the last `M`
(`Fin.append_right`), exactly the book's `(−a, y)`. Here `-a` is pointwise negation.

**Output `y : ↥(nonnegOrthant M)` — the book's `y ∈ ℝ^{K−L}₊`.** The output
combination is a nonnegative vector, rendered by the subtype carrier
`↥(nonnegOrthant M)` (L04-D1, reused) — the exact `expenditure` / `hicksianDemand`
treatment of the target bundle `z : ↥(nonnegOrthant K)` (L06-D5). Its nonnegativity
is thus part of its type (`y ∈ ℝ^{K−L}₊`), and `y.val : Fin M → ℝ` feeds the
`Fin.append`.

**Input price `p : Fin L → ℝ` — totalized (the value-function precedent), positivity
a caller's antecedent.** The book types the input prices `p ∈ ℝ^L₊₊` (strictly
positive). Following the standing precedent for producer/consumer value functions —
`profitFunction` / `supplyFunction` (this file), `demand` / `hicksianDemand` /
`expenditure` (L06-D4/D5), all of which totalize the price over the full space
(playbook A5) — `p` ranges over all of `Fin L → ℝ`, with strict positivity carried by
a *caller* as an antecedent wherever a downstream claim about `c` needs it (there is
no Mathlib/project strictly-positive-orthant object to reuse). This is a faithful
generalization: a Definition has no conclusion to weaken, and the totalized `c`
agrees with the book's `c` on its stated domain `p ∈ ℝ^L₊₊` (playbook A3 corollary).
[FLAGGED for gate (a): the book here writes `p ∈ ℝ^L₊₊` *explicitly* (unlike the
siblings' implicit standing positivity); the alternative rendering carries
`hp : ∀ i, 0 < p i` as an explicit domain hypothesis.]

**The minimization variable `a` is unrestricted — the literal reading.** The book
writes `min_a {p∙a | (−a, y) ∈ Z}` with the *sole* constraint `(−a, y) ∈ Z` and no
`a ≥ 0`. Faithful to the literal text (CLAUDE.md §6.1), `a` ranges over *all*
`a ∈ ℝ^L` with `Fin.append (-a) y.val ∈ Z` — the feasible set
`{a | Fin.append (-a) y.val ∈ Z}`, not intersected with the nonnegative orthant. The
economics-motivated reading (`a ≥ 0`, since inputs are used in nonnegative amounts)
is deliberately **not** imposed: the book states only `(−a, y) ∈ Z`, and adding
`a ≥ 0` would restrict the feasible set beyond the book's text. [FLAGGED for
gate (a): extractor Ambiguity 2, resolved to the literal reading (i).]

**The book's `min` = Mathlib's `IsLeast` (attained minimum), its existence an
explicit premise `hex` — the direct min→max dual of `profitFunction`.**
`c(p, y) = min_a {p∙a | …}` presupposes the input-cost image
`{p∙a | (−a, y) ∈ Z} ⊆ ℝ` has an *attained* least element (nonempty + bounded below +
attained), and the book states nothing to secure it. Following `profitFunction`
(L06-D9) / `productionFunction` (L06-D7), that presupposition is the explicit premise
`hex` (`IsLeast s v = v ∈ s ∧ v ∈ lowerBounds s`, so "attained minimum"), and
`costFunction` returns that value (`.choose`), pinned by the basic properties
`costFunction_isLeast` / `costFunction_unique`. Only the min *value* need exist, not a
unique minimizer (value uniqueness is automatic, `IsLeast.unique` on `ℝ`). `sInf` was
**not** used — it returns junk `0` on an empty / unbounded cost image, silently
dissolving the "min exists" presupposition instead of surfacing it (the
`productionFunction` / `profitFunction` reason). The order sits on the cost codomain
`ℝ` (`IsLeast` needs only `[LE ℝ]`), never on the plan space `Fin L → ℝ` — so no
typeclass is smuggled onto the commodity carrier (playbook A2/A3).

**None of p. 89's five technology assumptions is imposed.** `Z` is L06-D6's bare
`Set (Fin (L + M) → ℝ)`, carrying none of `0 ∈ Z` / `NoFreeLunch` / `FreeDisposal` /
`IsClosed` / `Convex`. In particular none is quietly assumed to secure the `min` of
`hex` (that would smuggle conditions the book does not state here — extractor
Inferred 3).
-/

/-- **The cost function `c(p, y) = min_a {p∙a | (−a, y) ∈ Z}`** (Rubinstein, printed
p. 92, the closing Comment; Fig. 6.4): the reduced-form representation of a producer
in the output market — the minimal input cost of producing the output combination
`y ∈ ℝ^{K−L}₊` at input prices `p ∈ ℝ^L₊₊`, the min *value* of the input cost `p∙a`
over the input vectors `a` whose plan `(−a, y)` is technologically feasible.

The `K` commodities are partitioned into the first `L` inputs and the last `M := K−L`
outputs (ambient `Fin (L + M) → ℝ`, book `K = L + M`); the plan `(−a, y)` is
`Fin.append (-a) y.val` (first `L` coordinates the negated inputs, last `M` the
outputs). The output `y : ↥(nonnegOrthant M)` renders `y ∈ ℝ^{K−L}₊` (L04-D1); the
input price `p` is totalized over `Fin L → ℝ` (positivity a caller's antecedent, the
`profitFunction` / `expenditure` precedent); the minimization variable `a` is
unrestricted (only `(−a, y) ∈ Z`, the literal reading). The book's `min` presupposes
an attained least element of the input-cost image `{p∙a | (−a, y) ∈ Z}`; that
presupposition is the explicit premise `hex` (`IsLeast` = membership + lower bound,
so "attained minimum"; unique by `IsLeast.unique`, so the choice-extracted value is
*the* minimum — the direct min→max dual of L06-D9's `profitFunction`; see the section
docstring and ledger `L06-D10` for why `sInf` was rejected and why `hex` is
LEAN-ONLY). None of the five menu assumptions on `Z` is imposed. Its basic properties
`costFunction_isLeast` (the value is the attained minimum of the input-cost image) and
`costFunction_unique` (every attained minimum equals it) pin the definiendum
(unregistered, §2.8 — the L06-D7 / L06-D9 pattern). -/
noncomputable def costFunction {L M : ℕ} (Z : Set (Fin (L + M) → ℝ)) (p : Fin L → ℝ)
    (y : ↥(nonnegOrthant M))
    (hex : ∃ v, IsLeast ((fun a => ∑ i, p i * a i) ''
      {a | Fin.append (-a) y.val ∈ Z}) v) : ℝ :=
  hex.choose

/-- Basic property of the cost function (not a book item, so unregistered —
CLAUDE.md §2.8): `c(p, y)` *is the attained minimum* of the input-cost image — the
least element of `{p∙a | (−a, y) ∈ Z}` (a cost some feasible input vector attains, and
a lower bound on the cost of every feasible input vector). This is the book's defining
clause `c(p, y) = min_a {p∙a | (−a, y) ∈ Z}` as usable API. -/
lemma costFunction_isLeast {L M : ℕ} (Z : Set (Fin (L + M) → ℝ)) (p : Fin L → ℝ)
    (y : ↥(nonnegOrthant M))
    (hex : ∃ v, IsLeast ((fun a => ∑ i, p i * a i) ''
      {a | Fin.append (-a) y.val ∈ Z}) v) :
    IsLeast ((fun a => ∑ i, p i * a i) '' {a | Fin.append (-a) y.val ∈ Z})
      (costFunction Z p y hex) :=
  hex.choose_spec

/-- Basic property of the cost function (not a book item, so unregistered —
CLAUDE.md §2.8): the minimum value is unique — every attained minimum of the
input-cost image equals `c(p, y)` (`IsLeast.unique` on `ℝ`), so `costFunction` is
*the* value `min_a {p∙a | (−a, y) ∈ Z}`. -/
lemma costFunction_unique {L M : ℕ} (Z : Set (Fin (L + M) → ℝ)) (p : Fin L → ℝ)
    (y : ↥(nonnegOrthant M))
    (hex : ∃ v, IsLeast ((fun a => ∑ i, p i * a i) ''
      {a | Fin.append (-a) y.val ∈ Z}) v)
    {c : ℝ} (hc : IsLeast ((fun a => ∑ i, p i * a i) ''
      {a | Fin.append (-a) y.val ∈ Z}) c) :
    c = costFunction Z p y hex :=
  hc.unique (costFunction_isLeast Z p y hex)

end Rubinstein.Lecture06
