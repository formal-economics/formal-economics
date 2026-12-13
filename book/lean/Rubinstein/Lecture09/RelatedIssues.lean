/-
Lecture 9 — Social Choice: "Related Issues" (survey), the formalizable inline
definitions.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 9 "Social Choice", printed pp. 133–134 (PDF
pp. 143–144), § "Related Issues".

After Arrow's theorem the book surveys *"three other interesting impossibility
results"* — Muller–Satterthwaite (1977); Gibbard–Satterthwaite; Dutta, Jackson and
Le Breton (2001) — as literature citations, stated informally and without proof.
Along the way it introduces several inline notions. This file renders as
first-class Definitions these four of them:

* the **social choice function (SCF)** — a map attaching a single alternative to
  every profile (printed p. 133, result 2) — `SCF`;
* **straightforwardness** of an SCF — no individual ever gains, by his true
  preference, from misrepresenting it (printed p. 133, result 2) —
  `Straightforward`;
* **unanimity** of a profile-indexed choice function `Ch` — a within-`A`
  unanimously dominated alternative is never chosen from `A` (printed p. 134,
  result 3) — `Unanimity`;
* **invariance to the procedure** of `Ch` — the partition/two-stage choice and the
  one-shot choice agree (printed p. 134, result 3) — `InvariantToProcedure`,
  rendered by reuse of the Problem-Set-3 path-independence condition
  (`ChoiceFunction.SatisfiesPathIndependence`), which is the same condition stated
  by the book itself with its clauses explicit (printed p. 44).

Three further inline notions are **not** rendered. In each case the passage applies
a term at an object type for which the words it prints fix no predicate, and for
which this development registers no rendering:

* **monotonicity of an SWF** (result 1) — of the printed gloss, what is checkable
  against those very words is that they fix neither the scope of the profile
  "change" nor the sense of "lowers the ranking of `a` relative to `c`", and the
  readings of each give different predicates;
* **dictatorship for an SCF** (result 2) — the sentence's own appositive gloss,
  *"a function that consistently picks the dictator's most preferred
  alternatives"*, names **no set** for its superlative: it fixes the quantifier
  (one individual, fixed across all profiles) and the relation (that individual's
  ordering) and leaves the comparison set open, so what those words determine is a
  one-parameter family of predicates, not a predicate;
* **dictatorship for a profile-indexed choice function** `Ch` (result 3) — the
  sentence's own page (printed p. 134) prints no gloss of the term for that object,
  and no dictatorship rendering at that object type is declared anywhere in
  `book/lean/Rubinstein/`.

Each of the three cited theorems names one of those three notions — in a hypothesis
(result 1) or in its conclusion (results 2 and 3) — so writing a signature for any
of them would have to supply, from outside the passage, the predicate the passage
leaves open (CLAUDE.md §2.5, §7 red line 5). **None is registered**; each is
recorded instead as a declaration-free book-literal record carrying the printed
sentence verbatim, its per-line correspondence, and the compiling counterexample
that earns it. Each refutation carries its own scope, named — a bound over
readings, or one named reading — never a claim against all readings at large:

* **result 1 (Muller–Satterthwaite)** — on two alternatives with three individuals
  the pairwise majority rule satisfies `Par` and is no dictatorship, which refutes
  the printed sentence at every reading of its gloss that rule satisfies; ledger
  `L09-C3(MS)`.
* **result 2 (Gibbard–Satterthwaite)** — on any carrier with two distinct
  alternatives and any index type with two distinct individuals, the rule picking
  the second alternative exactly when every individual ranks it above the first is
  straightforward and is a dictatorship under **no** reading of the gloss whose
  comparison set contains the rule's own range; ledger `L09-C3(GS)`.
* **result 3 (Dutta–Jackson–Le Breton)** — on two alternatives with three
  individuals the majority-winner `Ch` satisfies unanimity and invariance to the
  procedure and is no dictatorship at the one candidate reading the record names
  and labels as ours; ledger `L09-C3(DJL)`.

The per-result dispositions, with the counterexamples and their provenance, are in
ledger `L09-C3(MS)`, `L09-C3(GS)` and `L09-C3(DJL)`
(`ledger/book-reference/Lecture09.md`). Registering a *repaired* version of any of
the three would be a separate, openly disclosed self-set target; none is stated
here.

This file reuses the Lecture-9 basic-model vocabulary (`Profile`,
`LinearPreference`, `SWF`) from `SocialChoice.lean`, the Lecture-1 induced strict
preference `WeakPreference.Strict`, and the Lecture-3 choice-function framework
(`Context`, `ChoiceFunction`) together with the
Problem-Set-3 path-independence predicate from `Choice.lean`;
dependencies run one way (CLAUDE.md §3.3).
-/

import Rubinstein.Lecture09.SocialChoice
import Rubinstein.Lecture03.Choice

namespace Rubinstein.Lecture09

open Rubinstein.Lecture01
open Rubinstein.Lecture03

/-!
## The Muller–Satterthwaite sentence (Lecture 9, printed p. 133 — § "Related Issues", result 1)

The passage's first cited theorem is printed as:

> *"Monotonicity is another axiom that has been widely discussed in the
> literature. Consider a “change” in a profile so that an alternative `a`, which
> individual `i` ranked below `b`, is now ranked by `i` above `b`. Monotonicity
> requires that there is no alternative `c` such that this change lowers the
> ranking of `a` relative to `c`. Muller and Satterthwaite (1977)’s theorem shows
> that the only SWF’s satisfying `Par` and monotonicity are dictatorships."*

RECORD-SHAPE: NO DECLARATION — the book defines no "monotonicity" at this object type; nothing is registered under this ID.

The object type this sentence applies "monotonicity" to is `SWF X N`
(`= Profile X N → WeakPreference X`, printed p. 129). Its other terms are
registered — `SWF` and `Par` (printed pp. 129–130) and the p. 131 inline
"dictatorial" (`Dictatorial`) — but every `Monoton*` rendering
this development declares is a condition on a `WeakPreference` (Lecture 4's
commodity bundles, Lecture 7's bets, Lecture 8's lotteries), a different object
type. Of the printed gloss quoted above, what is checkable against those very words
is that they fix neither the scope of the profile "change" nor the sense of "lowers
the ranking of `a` relative to `c`"; electing one reading and filing it under the
book's name would author content those words do not fix (CLAUDE.md §2.5, §7 red
line 5).

The printed sentence is moreover **false inside its own printed scope**. The
passage — printed pp. 133–134, the two pages quoted across this file — prints no
cardinality condition on `X`; Arrow's Claim prints `|X| ≥ 3` at p. 131 and this
passage does not restate it. Inside that scope the sentence is refuted **at a
bound**: on two alternatives with three individuals the pairwise majority rule
satisfies `Par` and is no dictatorship, which refutes the sentence at every reading
of its gloss that rule satisfies. (The book itself notes at p. 131 that *"For
|X| = 2, the majority rule satisfies Par and IIA and induces a (trivial) transitive
relation."*)

The per-line correspondence, the eligibility evidence for this record shape, the
bound the falsity claim is stated at, and the provenance of that compiling
counterexample are in ledger `L09-C3(MS)` (`ledger/book-reference/Lecture09.md`)
and in the tracked audit-log slice `ledger/audit-log/Lecture09.md`. A repaired
companion, if the owner elects one, is a separate and openly disclosed self-set
target; none is stated here.
-/

/-!
## The social choice function (SCF) (Lecture 9, printed p. 133 — § "Related Issues", result 2)

The Gibbard–Satterthwaite paragraph opens by contrasting an SCF with an SWF:

> *"An SWF specifies a preference relation for every profile. A social choice
> function (SCF) attaches an alternative to every profile."*

Where an `SWF` outputs a whole social *preference relation*
(`SWF X N = Profile X N → WeakPreference X`, printed p. 129), an **SCF** outputs a
single *social alternative* — one element of `X` per profile. That is exactly the
function type `Profile X N → X`.

Like `SWF` and `Profile`, this is a transparent, **finiteness-free** type synonym:
the book's standing "`N` finite" lives on `SocialChoiceModel` and is not re-imposed
on a Definition (a Definition has no conclusion to weaken — CLAUDE.md §2.5,
playbook A3). The carrier `X` carries no typeclass.
-/

/-- **Social choice function (SCF)** (Lecture 9, printed p. 133, § "Related Issues",
result 2): a function attaching to every profile a **single social alternative** —
one element of `X`.

Contrast `SWF X N` (`= Profile X N → WeakPreference X`), which outputs a whole
social preference relation; an SCF outputs one alternative. Totality on all
profiles ("every profile") is the totality of a Lean function. A transparent,
finiteness-free type synonym; no typeclass on `X` or `N`. -/
abbrev SCF (X N : Type*) := Profile X N → X

/-!
## Straightforwardness of an SCF (Lecture 9, printed p. 133 — result 2)

> *"A SCF is straightforwad* [sic] *if it is never worthwhile for an individual to
> misrepresent his preferences, that is, it is never the case that for some
> individual `i` with preferences `≻ᵢ` it is better to present himself as if he has
> the preferences `≻′ᵢ` since `C(≻₁, …, ≻′ᵢ, …, ≻ₙ) ≻ᵢ C(≻₁, …, ≻ᵢ, …, ≻ₙ)`."*

So an SCF `C` is **straightforward** iff no individual ever strictly gains, *judged
by his own true preference*, from misreporting: for the true profile
`p = (≻₁, …, ≻ₙ)`, any individual `i`, and any misreport `≻′ᵢ` (producing the
profile that equals `p` off `i`), it is never the case that `C(p′) ≻ᵢ C(p)` —
where `≻ᵢ` is `i`'s **true** preference `p i`.

### Modeling decisions

* **The misreport as a profile `p′` agreeing with `p` off `i`.** The book's changed
  profile `(≻₁, …, ≻′ᵢ, …, ≻ₙ)` differs from `p` only in individual `i`'s report.
  We render it as a second profile `p′` carrying the explicit side condition
  `∀ j ≠ i, p′ j = p j` (its value `p′ i` is the arbitrary misreport `≻′ᵢ`). This
  is exactly the book's single-coordinate change, and it needs **no**
  `[DecidableEq N]` — which a `Function.update p i ≻′ᵢ` rendering would drag in, an
  instance this passage does not call for (CLAUDE.md §7 red 6, playbook A3). The
  quantification does not exclude `p′ i = p i`; there the two outcomes coincide and
  `≻ᵢ` is irreflexive, so the degenerate instance is vacuous.
* **Judged by `i`'s TRUE preference.** The comparison `≻ᵢ` is the strict part
  (`WeakPreference.Strict`) of `i`'s **true** ordering `p i` — not `p′ i`. The
  manipulation is evaluated against what `i` actually wants, exactly as the book's
  subscript `≻ᵢ` denotes.
* **A one-way "never".** Straightforwardness is the negation `¬ C(p′) ≻ᵢ C(p)`,
  quantified over all `p, i, p′` — literally "it is never the case that
  `C(p′) ≻ᵢ C(p)`". No cardinality condition, finiteness-free, no typeclass on `X`
  or `N`.
-/

/-- **Straightforward SCF** (Lecture 9, printed p. 133, § "Related Issues",
result 2): `C` is *straightforward* iff no individual ever strictly gains by
misrepresenting his preferences. For the true profile `p`, any individual `i`, and
any misreport profile `p′` that agrees with `p` except at `i` (so `p′ i` is `i`'s
misreport `≻′ᵢ`), it is never the case that the misreport outcome is strictly
better than the truthful outcome by `i`'s **true** preference `p i` — i.e.
`¬ (C p′) ≻ᵢ (C p)`, where `≻ᵢ = (p i).toWeakPreference.Strict`.

The single-coordinate change is rendered by the side condition `∀ j ≠ i, p′ j = p j`
(so **no** `[DecidableEq N]` is needed); the comparison uses `i`'s true ordering
`p i`, not the misreport `p′ i`. A one-way "never", finiteness-free, no typeclass on
`X` or `N`. See the section docstring and ledger `L09-C3`. -/
def Straightforward {X N : Type*} (C : SCF X N) : Prop :=
  ∀ (p p' : Profile X N) (i : N),
    (∀ j : N, j ≠ i → p' j = p j) →
      ¬ (p i).toWeakPreference.Strict (C p') (C p)

/-!
## The Gibbard–Satterthwaite sentence (Lecture 9, printed p. 133 — § "Related Issues", result 2)

The passage's second cited theorem is printed as:

> *"The Gibbard-Satterthwaite theorem states that under any straightforward SCF is
> a dictatorship, i.e. a function that consistently picks the dictator's most
> preferred alternatives."*

RECORD-SHAPE: NO DECLARATION — the book defines no "dictatorship" at this object type; nothing is registered under this ID.

The object type this sentence applies "dictatorship" to is `SCF X N`
(`= Profile X N → X`, printed p. 133, registered above). Its other terms are
registered at exactly that object type — `SCF` and `Straightforward`, both above.
No dictatorship rendering at that object type is registered in this development.

What the sentence's own appositive fixes and what it leaves open is checkable
against the quoted words. It fixes the quantifier (*"consistently … the
dictator's"* — one individual, fixed across all profiles) and the relation (that
individual's ordering), and names **no set** for its superlative. *"Best in all of
`X`"* and *"best in the rule's range"* both stand on those words and are **not
equivalent**: on a carrier with two distinct alternatives, and with at least one
individual, a constant rule is a dictatorship under the second reading and not
under the first — its range is a singleton and its pick is best in that singleton
by reflexivity. Both halves of that bound are load-bearing and neither may be
dropped: on a carrier with no two distinct alternatives every pick is best in all
of `X`, and with no individual at all both readings are empty; in either case
nothing separates them. So what the appositive determines is a one-parameter family
of predicates, not a predicate, and electing one member and filing it under the
book's name would author the conclusion those words do not fix (CLAUDE.md §2.5,
§7 red line 5).

The printed sentence is moreover **false inside its own printed scope**, and false
under **every** reading of its gloss whose comparison set contains the rule's own
range — the two readings named above included. The passage — printed pp. 133–134,
the two pages quoted across this file — prints no condition on the SCF's range and
no cardinality condition on `X`; Arrow's Claim prints `|X| ≥ 3` at p. 131 and this
passage does not restate it. Inside that scope: for any carrier with two distinct
alternatives and any index type with two distinct individuals, the SCF picking the
second alternative exactly when every individual ranks it above the first is
straightforward, while no fixed individual has its pick best among the alternatives
the rule attains (for whichever individual is proposed as the dictator, take the
profile at which that individual ranks the second alternative above the first and
every other individual ranks the first above the second: there the pick is the
first alternative, which is not best for that individual among the alternatives the
rule attains). Being best in a set descends to a subset only for an element that
still belongs to the subset — being best in a set includes belonging to it, so that
side condition cannot be dropped — and the pick always lies in the rule's own
range, which discharges it. So refuting the superlative at the rule's own range
refutes it at every comparison set containing that range, which is what puts the
falsity claim at a bound rather than at one elected reading. That construction
carries no typeclass and no condition beyond those two distinctness conditions, so
it runs unchanged at every larger `X` and `N`. Both of its minima are genuine, and are
stated rather than glossed over: on a carrier with no two distinct alternatives
every SCF is already a dictatorship under both readings, given any individual at
all to serve as dictator; and with a single individual this same rule is itself a
dictatorship at the rule's own range.

The per-line correspondence, the eligibility evidence for this record shape, the
bound the falsity claim is stated at, and the provenance of the compiling
counterexamples are in ledger `L09-C3(GS)` (`ledger/book-reference/Lecture09.md`)
and in the tracked audit-log slice `ledger/audit-log/Lecture09.md`. A repaired
companion, if the owner elects one, is a separate and openly disclosed self-set
target — it must author the missing conclusion notion as well as add the missing
condition; none is stated here.
-/

/-!
## Unanimity of a profile-indexed choice function `Ch` (Lecture 9, printed p. 134 — result 3)

The Dutta–Jackson–Le Breton paragraph introduces a third aggregation concept and
its unanimity condition:

> *"A concept similar to SWF is the following: Let `Ch(≻₁, …, ≻ₙ)` be a function
> that assigns a choice function to every profile of orderings on `X`. We say that
> `Ch` satisfies unanimity if for every `(≻₁, …, ≻ₙ)` and for any `x, y ∈ A`, if
> `y ≻ᵢ x` for all `i`, then `x ≠ Ch(≻₁, …, ≻ₙ)(A)`."*

The object `Ch` assigns to every profile a **choice function** on `X` — the
Lecture-3 notion `ChoiceFunction` for a fixed context `(X, D)` (L03-D2): to each
admissible choice set `A ∈ D` it assigns a chosen element `Ch(p)(A) ∈ A`. Thus
`Ch` is a function `Profile X N → ChoiceFunction ctx`.

`Ch` satisfies **unanimity** iff a within-`A` unanimously dominated alternative is
never chosen: for every profile `p`, every choice set `A ∈ D`, and `x, y ∈ A`, if
every individual strictly prefers `y` to `x` (`y ≻ᵢ x` for all `i`), then `x` is
not the element chosen from `A` (`x ≠ Ch(p)(A)`).

### Modeling decisions

* **`Ch` reuses the Lecture-3 choice function.** "A choice function" is exactly
  `ChoiceFunction ctx` (Lecture 3, printed p. 24) — a total, single-valued selector
  with `Ch(p)(A) ∈ A` on a context's admissible domain `D = ctx.domain`
  (CLAUDE.md §2.1, reuse before reinvention; the concept the passage points to).
  The context `ctx : Context X` is a genuine datum — the `(X, D)` the choice
  functions live over — shared by all profiles and left a **free parameter**: this
  passage prints no domain, so no particular domain (e.g. the universal one) is
  imposed. The bundled nonemptiness of every `A ∈ D`
  (`ctx.domain_isChoiceProblem`) is the reused book concept's own well-posedness
  condition (a choice from `∅` is undefined), inherited, not added.
* **The choice set `A` ranges over `ctx.domain`.** The book writes "for any
  `x, y ∈ A`" with `A` unbound; this rendering binds `A` universally, over the
  admissible domain on which `Ch(p)` is defined (`A ∈ ctx.domain`), so that
  `Unanimity Ch` is a property of `Ch` alone. Binding it universally is our
  reading, not a uniqueness claim: an existential binding is a proposition too, and
  a different one. That reading is disclosed and classified in ledger `L09-C3`.
  Both `x` and `y` range over `A` (`x ∈ A`, `y ∈ A`), exactly as the book writes.
* **`≻ᵢ` the individual strict preference; the conclusion is only about `x`.**
  `y ≻ᵢ x` is the strict part (`WeakPreference.Strict`) of individual `i`'s
  ordering `p i`; the conclusion `x ≠ Ch(p)(A)` is the literal book inequality —
  nothing is asserted about `y` being chosen. Finiteness-free; no typeclass on `X`
  or `N` (the model's "`N` finite" stays on `SocialChoiceModel`).
-/

/-- **Unanimity of a profile-indexed choice function** (Lecture 9, printed p. 134,
§ "Related Issues", result 3). The object `Ch : Profile X N → ChoiceFunction ctx` —
the book's "function that assigns a choice function to every profile" (a concept
similar to `SWF`, reusing the Lecture-3 `ChoiceFunction` over a context `(X, D)`) —
*satisfies unanimity* iff a within-`A` unanimously dominated alternative is never
chosen: for every profile `p`, every admissible choice set `A ∈ ctx.domain`, and
`x, y ∈ A`, if every individual strictly prefers `y` to `x` (`y ≻ᵢ x`, i.e.
`(p i).toWeakPreference.Strict y x`, for all `i`), then `x` is not the element
chosen from `A` (`x ≠ (Ch p).choose A hA`). Nothing is asserted about `y`.

`ctx : Context X` is the shared context the choice functions live over, a free
parameter (the book leaves the domain unspecified); `A` ranges over its admissible
domain. Finiteness-free; no typeclass on `X` or `N`. See the section docstring and
ledger `L09-C3`. -/
def Unanimity {X N : Type*} {ctx : Context X}
    (Ch : Profile X N → ChoiceFunction ctx) : Prop :=
  ∀ (p : Profile X N) (A : Set X) (hA : A ∈ ctx.domain) (x y : X),
    x ∈ A → y ∈ A → (∀ i : N, (p i).toWeakPreference.Strict y x) →
      x ≠ (Ch p).choose A hA

/-!
## Invariance to the procedure (Lecture 9, printed p. 134 — result 3)

> *"We say that `Ch` is invariant to the procedure if, for every profile and for
> every choice set `A`, the following two 'approaches' lead to the same outcome:
> a. Partition `A` into two sets `A′` and `A″`. Choose an element from `A′` and
> another from `A″` and then choose one of them. b. Choose an element from the
> unpartitioned set `A`."*

All choosing at a fixed profile `p` is done by the one selector in play, `Ch(p)`:
approach (a) is `Ch(p)({Ch(p)(A′), Ch(p)(A″)})` and approach (b) is `Ch(p)(A)`.
This condition on a single choice function is **exactly** the *path independence*
property of Problem Set 3, Problem 2 (printed p. 44), where the book itself states
it with the clauses explicit — *"for every set `A` and a partition of `A` into
`A₁` and `A₂` (`A₁, A₂ ≠ ∅`, `A = A₁ ∪ A₂` and `A₁ ∩ A₂ = ∅`) we have
`C(A) = C(C(A₁) ∪ C(A₂))`"*, reading `C(A₁) ∪ C(A₂)` for a choice *function* as
the two-element set `{C(A₁), C(A₂)}` (*"The definition applies also to choice
functions."*).

### Modeling decisions

* **Reuse of `ChoiceFunction.SatisfiesPathIndependence` (PS3-P2).** The two book
  labels — "invariant to the procedure" here, "path independence" at printed
  p. 44 — name the same condition: the same partition of `A` into two nonempty
  disjoint pieces, the same two-stage-vs-one-shot equation. Per reuse before
  reinvention (CLAUDE.md §2.1), `Ch` is invariant to the procedure iff **each**
  `Ch(p)` satisfies path independence. This identification of the two labels is a
  deliberate, disclosed design call (ledger `L09-C3`).
* **What the reused predicate carries** (read off its source declaration
  `ChoiceFunction.SatisfiesPathIndependence`): the partition clauses `A′ ≠ ∅`, `A″ ≠ ∅`,
  `A = A′ ∪ A″`, `A′ ∩ A″ = ∅` — the standard meaning of "partition `A` into two
  sets", explicit in the book's own p. 44 statement; and domain-membership
  guards (`hA, hA₁, hA₂, hU`) under which each of the four applications of `Ch(p)`
  is defined — the equation is asserted exactly where all four sets are
  admissible, imposing **no** closure condition on `D` (at the context whose domain
  is all nonempty subsets of `X`, each guard is nonemptiness of the set concerned).
  No typeclass on any carrier.
* **Profile-indexed packaging.** The book quantifies "for every profile and for
  every choice set `A`"; the outer `∀ p` supplies the profile, and the reused
  predicate supplies the `∀ A` and the partition quantifiers.
-/

/-- **Invariance to the procedure** (Lecture 9, printed p. 134, § "Related
Issues", result 3): `Ch` is *invariant to the procedure* iff for every profile
`p` and every choice set `A`, partitioning `A` into two (nonempty, disjoint,
covering) sets `A′, A″`, choosing an element from each, and then choosing one of
the two picks, leads to the same outcome as choosing from the unpartitioned `A` —
`Ch(p)({Ch(p)(A′), Ch(p)(A″)}) = Ch(p)(A)`.

Rendered as: every `Ch p` satisfies **path independence**
(`ChoiceFunction.SatisfiesPathIndependence`, Problem Set 3 Problem 2, printed
p. 44) — the book's own explicit statement of the same condition, reused per
CLAUDE.md §2.1; the label identification is a disclosed design call. The reused
predicate carries the book's partition clauses verbatim and domain-membership
guards that impose no closure on the domain. Finiteness-free; no typeclass on `X`
or `N`. See the section docstring and ledger `L09-C3`. -/
def InvariantToProcedure {X N : Type*} {ctx : Context X}
    (Ch : Profile X N → ChoiceFunction ctx) : Prop :=
  ∀ p : Profile X N, (Ch p).SatisfiesPathIndependence

/-!
## The Dutta–Jackson–Le Breton sentence (Lecture 9, printed p. 134 — § "Related Issues", result 3)

The passage's third cited theorem is the closing paragraph of its numbered item 3:

> *"Dutta, Jackson, and Le Breton (2001) show that only dictatorships satisfy both
> unanimity and invariance to the procedure."*

RECORD-SHAPE: NO DECLARATION — the book defines no "dictatorship" at this object type; nothing is registered under this ID.

The object type this sentence applies "dictatorship" to is the type of the object
the passage itself introduces one paragraph earlier — a map
`Ch : Profile X N → ChoiceFunction ctx` assigning a whole *choice function* to every
profile. Its two **hypotheses** are the passage's own inline notions and are
registered just above, at exactly that object type: `Unanimity` and
`InvariantToProcedure`. Its **conclusion** is not. No dictatorship rendering at that
object type is registered in this development. The nearest printed gloss, the SCF
appositive of printed p. 133 (*"a function that consistently picks the dictator's
most preferred alternatives"*), is at a different object type again **and** names no
comparison set for its superlative, so nothing is registered for it either (see the
Gibbard–Satterthwaite section above); and the sentence's own page, printed p. 134,
prints no gloss of the term for the object `Ch` it introduces. Electing a reading —
the standard literature notion is the obvious candidate — and filing it under the
book's name would therefore author the conclusion this passage does not supply
(CLAUDE.md §2.5, §7 red line 5).

Read at the standard literature meaning of that undefined conclusion — one fixed
voter whose most preferred element *of each menu* is the pick, a reading authored by
us and registered nowhere — the printed sentence is moreover **false inside its own
printed scope**. The passage — printed pp. 133–134, the two pages quoted across this
file — prints no cardinality condition on `X` and no independence condition on `Ch`;
Arrow's Claim prints `|X| ≥ 3` at p. 131 and this passage does not restate it.
Inside that scope, on two alternatives with three individuals a majority-driven `Ch`
satisfies unanimity and invariance to the procedure while being no dictatorship at
that reading. Two things about that refutation are stated rather than hidden: it is
conditional on reading the book's undefined conclusion at the one candidate meaning
just named, and on two alternatives the invariance clause is automatically met — the
only partition of a choice set into two nonempty disjoint pieces is into the two
singletons, whose stage-one picks are the two alternatives themselves — so the force
comes from unanimity and the negated conclusion, which are established separately.

The per-line correspondence, the eligibility evidence for this record shape, and the
provenance of that compiling counterexample are in ledger `L09-C3(DJL)`
(`ledger/book-reference/Lecture09.md`) and in the tracked audit-log slice
`ledger/audit-log/Lecture09.md`. A repaired companion, if the owner elects one, is a
separate and openly disclosed self-set target — it must author the missing conclusion
notion as well as add the missing conditions; none is stated here.
-/

end Rubinstein.Lecture09
