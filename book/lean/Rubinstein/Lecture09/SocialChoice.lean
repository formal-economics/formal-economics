/-
Lecture 9 — Social Choice: the basic model.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 9 "Social Choice", printed p. 129 (PDF p. 139),
§ "The Basic Model".

This file formalizes the lecture's opening framework — the *basic model of social
choice* (which the book presents as a five-component definitional list) together
with the first of the SWF **Properties**, the Pareto condition. So far it contains:

* the **ordering** `≻ᵢ` — a preference relation with no (off-diagonal)
  indifferences (printed p. 129) — `LinearPreference` (the book's word "ordering"
  is renamed to avoid the clash with the core `Ordering` type; see its docstring);
* the **profile** `(≻₁, …, ≻ₙ)` — an `N`-indexed tuple of orderings (printed
  p. 129) — `Profile`;
* the **social welfare function (SWF)** — a total function from profiles to social
  preference relations (printed p. 129, with output constraints from Note 4) —
  `SWF`;
* the **basic model of social choice** itself — the bundle of alternatives `X`,
  a finite set of individuals `N`, and an SWF `F` (printed p. 129) —
  `SocialChoiceModel`;
* the **Pareto condition** `Par` — the property of an SWF that unanimous strict
  individual preference implies strict social preference (printed p. 130) — `Par`;
* the **IIA condition** (Independence of Irrelevant Alternatives) — the property of
  an SWF that its social ranking of a pair `x, y` is determined by the individuals'
  strict rankings of that same pair (printed pp. 130–131) — `IIA`.

Further Lecture-9 concepts (Arrow's Impossibility Theorem, …) are
added to this lecture's folder as they are formalized, reusing the vocabulary
defined here (CLAUDE.md §2.3, §3.1 — grow on demand). In particular the `|X| ≥ 3`
condition and the Pareto / IIA axioms are hypotheses of the *later* Arrow item,
**not** part of the basic model itself (see the `SocialChoiceModel`, `Par`, and
`IIA` docstrings).

It imports Lecture 1's `WeakPreference` (Definition 2, the book's preference
relation `≽` — complete, reflexive, transitive) together with its induced
indifference `WeakPreference.Indiff` (`∼`) and strict preference
`WeakPreference.Strict` (`≻`); the dependency runs one way (CLAUDE.md §3.3). An
ordering is exactly a `WeakPreference` with the extra no-indifference condition, and
the SWF's social output is again a `WeakPreference` — so the whole model is built on
the Lecture-1 preference vocabulary rather than a bundled Mathlib order typeclass
(see the `LinearPreference` docstring, CLAUDE.md §2.1).

Import narrowly (CLAUDE.md §3.4): add the specific `Mathlib.*` modules each item
needs — never a bare `import Mathlib`.
-/

import Rubinstein.Lecture01.Indifference
import Mathlib.Data.Finite.Defs

namespace Rubinstein.Lecture09

open Rubinstein.Lecture01

/-!
## The ordering `≻ᵢ` (Lecture 9, printed p. 129)

The third bullet of the basic model defines each individual's preference:

> *"`≻ᵢ`: individual `i`'s ordering on `X` (an ordering is a preference relation
> with no indifferences, i.e., for no `x ≠ y` is `x ∼ᵢ y`)."*

So an **ordering** is a Definition-2 preference relation `≽` (`WeakPreference X` —
complete, reflexive, transitive) carrying one extra condition: it has **no
off-diagonal indifference**. Here `x ∼ᵢ y` is the induced indifference
`WeakPreference.Indiff` (`x ≽ᵢ y ∧ y ≽ᵢ x`), so the condition is
`∀ x y, x ≠ y → ¬ (x ∼ᵢ y)`.

The `x ≠ y` restriction is load-bearing and exactly the book's: reflexive
indifference `x ∼ᵢ x` **remains** (it is forced by reflexivity `x ≽ᵢ x`), and only
*distinct* elements are barred from being indifferent. Equivalently the weak
relation `≽ᵢ` is **antisymmetric** — a total/linear order — and its strict part
`≻ᵢ = WeakPreference.Strict` (`x ≽ᵢ y ∧ ¬ y ≽ᵢ x`) is a strict total order. The
book names the ordering by that strict symbol `≻ᵢ`; the weak `≽ᵢ` and strict `≻ᵢ`
carry the same information (each is recoverable from the other) precisely because
there are no ties.

### Modeling decision (the central choice — see ledger `L09-D1`)

We build the ordering **on top of the Lecture-1 preference relation**
`WeakPreference X`, adding exactly the one book condition as a field — *not* on a
bundled Mathlib order typeclass. Mathlib's `LinearOrder` would be the "convenient"
reuse, but it bundles conditions the book does not state here — decidability
(`DecidableLE`/`DecidableEq`) and its own `le_antisymm`/`le_total` packaging — and
it would sever the ordering from the `≽`/`∼`/`≻` vocabulary in which the book states
both the individual orderings *and* the SWF's social output. Reusing `LinearOrder`
would therefore smuggle in a decidability instance the book never requires
(CLAUDE.md §7 red line 6) and fragment the library (CLAUDE.md §2.1, §6.1 —
faithfulness over convenience). So `LinearPreference` extends `WeakPreference` with
the single field `no_indiff`, carrying no typeclass on `X`.

The book's word for this object is "ordering"; we name the Lean type
`LinearPreference` to avoid the clash with the core `Ordering` type (`lt`/`eq`/`gt`)
— the two are unrelated, and downstream files `open Rubinstein.Lecture09`.
-/

/-- **Ordering** (Lecture 9, printed p. 129): the book's *ordering* `≻ᵢ` — a
Definition-2 preference relation `≽` (`WeakPreference X`: complete, reflexive,
transitive) with **no off-diagonal indifference**.

The `no_indiff` field is the book's condition "for no `x ≠ y` is `x ∼ᵢ y`", where
`∼ᵢ` is the induced indifference `WeakPreference.Indiff` (`x ≽ y ∧ y ≽ x`). The
`x ≠ y` restriction is the book's: reflexive indifference `x ∼ x` is *not* barred
(it is forced by reflexivity). Equivalently the underlying `toWeakPreference` is
antisymmetric (a linear order) and its strict part `WeakPreference.Strict` (`≻`) is
a strict total order — the symbol `≻ᵢ` by which the book names the ordering.

Named `LinearPreference` (not `Ordering`) only to avoid the clash with the core
`Ordering` type; it is built on `WeakPreference`, carrying **no** typeclass on `X`
(the book imposes none) and reusing no Mathlib order typeclass that would smuggle in
decidability or antisymmetry-as-a-bundle. See the section docstring and ledger
`L09-D1`. -/
structure LinearPreference (X : Type*) extends WeakPreference X where
  /-- **No off-diagonal indifference** (book): for distinct `x, y`, not `x ∼ᵢ y`,
  i.e. not `x ≽ y ∧ y ≽ x`. Reflexive indifference `x ∼ x` is not barred (it is
  forced by reflexivity); this is exactly antisymmetry of `≽`. -/
  no_indiff : ∀ x y : X, x ≠ y → ¬ toWeakPreference.Indiff x y

/-!
## The profile `(≻₁, …, ≻ₙ)` (Lecture 9, printed p. 129)

The fourth bullet defines a profile:

> *"Profile: an `n`-tuple of orderings `(≻₁, …, ≻ₙ)` taken to be a particular
> 'state of society'."*

An `n`-tuple of orderings indexed by the `n = |N|` individuals is exactly a
function `N → LinearPreference X` — the assignment to each individual `i ∈ N` of an
ordering `≻ᵢ` on `X`. Different individuals' orderings are independent, and a
profile ranges over **all** such tuples.

This is a transparent type synonym for the book's named concept "profile"; it needs
no finiteness of `N` to be well-formed (a definition has no conclusion to weaken —
CLAUDE.md §2.5 discipline, playbook A3), so `Profile` is finiteness-free. The book's
standing "`N` finite" is recorded once, on `SocialChoiceModel` below.
-/

/-- **Profile** (Lecture 9, printed p. 129): a *profile* `(≻₁, …, ≻ₙ)` — an
`N`-indexed tuple of orderings, i.e. the assignment to each individual `i ∈ N` of an
ordering `≻ᵢ` on `X` (`= LinearPreference X`). Read as one "state of society". -/
abbrev Profile (X N : Type*) := N → LinearPreference X

/-!
## The social welfare function (SWF) (Lecture 9, printed p. 129, Note 4)

The fifth bullet defines the aggregation object:

> *"SWF (Social Welfare Function): a function that assigns a single (social)
> preference relation (probably with indifferences) to every profile."*

and Note 4 pins the output type:

> *"The SWF is required to produce a preference relation (which is complete,
> reflexive and transitive)."*

So an **SWF** is a total function `Profile X N → WeakPreference X`:

* **domain** = the set of *all* profiles (every existing or virtual profile — Note
  3). A Lean function is defined on its whole domain, so this totality is automatic;
* **codomain** = a *social* preference relation, which (Note 4) is again a
  Definition-2 preference relation — complete, reflexive, transitive, and (unlike an
  ordering) permitted to have indifferences. That is exactly `WeakPreference X`.

Note that the domain restricts inputs to profiles of *strict* orderings; the book
(Note 2) states this "is made only for simplicity of presentation". It is
nonetheless how the basic model is defined, so the faithful rendering keeps the
domain `Profile X N` (tuples of orderings). Like `Profile`, `SWF` is a transparent,
finiteness-free type synonym; `N`-finiteness is recorded on `SocialChoiceModel`.
-/

/-- **Social welfare function (SWF)** (Lecture 9, printed p. 129; output type from
Note 4): a total function assigning to every profile a single social preference
relation. The domain is *all* profiles (`Profile X N`); the codomain is a preference
relation `WeakPreference X` — complete, reflexive, transitive, possibly with
indifferences (Note 4). Totality (the SWF is defined on every profile) is the
totality of a Lean function. -/
abbrev SWF (X N : Type*) := Profile X N → WeakPreference X

/-!
## The basic model of social choice (Lecture 9, printed p. 129)

> *"A basic model of social choice consists of the following: `X` a set of social
> alternatives; `N` a finite set of individuals (denote the number of elements in
> `N` by `n`); `≻ᵢ` individual `i`'s ordering on `X`; a Profile; an SWF."*

The constitutive data, once orderings and profiles are unfolded, is: the
alternatives `X`, the individuals `N` (finite), and the SWF `F`. We bundle exactly
this, following the project idiom for framework definitions (a carrier `Type` is a
*parameter*, never a universe-hostile structure field — cf. Lecture 3's
`Context X`): `X` and `N` are the type parameters, `[Finite N]` records "`N` a
finite set", and the sole field is the SWF `swf`.

### Faithfulness notes (the resolved flags — see ledger `L09-D1`)

* **`X` carries no condition.** The basic model imposes nothing on `X` — not
  nonemptiness, not `|X| ≥ 3`. `|X| ≥ 3` is a hypothesis of the *later* Arrow item
  (printed p. 130), not of this model; we do **not** import it here.
* **`N` is finite, and nothing more.** `[Finite N]` is the book's own "`N` a finite
  set" (so a faithful instance, not a smuggled one — CLAUDE.md §7 red line 6). The
  book never states `N ≠ ∅` (`n ≥ 1`), so we add **no** `Nonempty N`; `n := Nat.card
  N` is the book's notation for `|N|`. `Finite` (mere finiteness) is preferred over
  `Fintype` (a computable enumeration the book does not demand — playbook A3).
* **The SWF has no axioms here.** Pareto and IIA are conditions of the *later*
  axiomatic analysis, not part of the basic model, so `swf` is an unconstrained
  total function (CLAUDE.md §2.5 — nothing the book proves or later assumes is
  laundered into this definition).
-/

/-- **The basic model of social choice** (Lecture 9, printed p. 129, § "The Basic
Model"): the data of alternatives `X`, a finite set of individuals `N`, and a social
welfare function `swf` on them.

`X` and `N` are the type parameters (a carrier is a parameter, never a structure
field). `[Finite N]` is the book's "`N` a finite set" (`n := Nat.card N`); no
`Nonempty N` is added (the book states none). The single field `swf : SWF X N` is
the SWF `F`. The model imposes **no** condition on `X` (in particular not `|X| ≥ 3`,
which belongs to the later Arrow item) and **no** axiom on `swf` (Pareto / IIA come
later). See the section docstring and ledger `L09-D1`. -/
structure SocialChoiceModel (X N : Type*) [Finite N] where
  /-- The social welfare function `F` of the model: a total function from profiles
  (`N`-tuples of orderings) to social preference relations. -/
  swf : SWF X N

/-!
## The Pareto condition `Par` (Lecture 9, printed p. 130)

After the basic model, the book opens its "Properties" section with the standing
convention *"Let `F` be an SWF. We often use `≽` as a short form for
`F(≻₁, …, ≻ₙ)`"* and states the first property an SWF may or may not satisfy:

> *"Condition Par (Pareto): For all `x, y ∈ X` and every profile `(≻ᵢ)ᵢ∈N`, if
> `x ≻ᵢ y` for all `i`, then `x ≻ y`."* — glossed *"Par requires that if all
> individuals prefer one alternative over another, then the social preferences do
> as well."*

So `Par` is a **property of an SWF `F`**: a universally quantified, **one-way**
implication (not an iff) over all pairs `x, y` and all profiles — *unanimous
individual strict preference implies strict social preference*.

* The individual antecedent `x ≻ᵢ y` is the **strict part** of individual `i`'s
  ordering `p i` (`= LinearPreference X`): `(p i).toWeakPreference.Strict x y`
  (`WeakPreference.Strict`, i.e. `(p i).rel x y ∧ ¬ (p i).rel y x`).
* The social consequent `x ≻ y` is the **strict part of the weak social relation**
  `≽ = F(p)`: `(F p).Strict x y`. The book's `≻` here is the induced strict part of
  the SWF's (weak) output `≽` — per the standing convention just introduced — not a
  separate primitive social strict relation.

### Faithfulness notes (see ledger `L09-D2`)

* **One-way implication**, exactly the book's "if … then …" — not a biconditional.
* **All pairs, no `x ≠ y` guard.** `Par` quantifies over *all* `x, y`; on the
  diagonal `x = y` the antecedent `x ≻ᵢ y` is impossible (`WeakPreference.Strict` is
  irreflexive), so the implication holds vacuously there and no exclusion is needed.
* **No cardinality condition.** `Par` carries **no** `|X| ≥ 3` and **no** `n ≥ 1`;
  `|X| ≥ 3` is a hypothesis of the *later* Arrow item (printed p. 130), listed there
  as an ingredient independent of `Par`, so nothing of the kind is added here.
* **Finiteness-free.** Stating `Par F` needs no `[Finite N]` — `∀ i : N` ranges over
  any `N`. `Par` is a predicate on `SWF X N` with **no** typeclass on `X` or `N`; the
  model's standing "`N` finite" lives on `SocialChoiceModel`, not on this property (a
  Definition has no conclusion to weaken — CLAUDE.md §2.5, playbook A3).
-/

/-- **Condition Par (Pareto)** (Lecture 9, printed p. 130): the property of a social
welfare function `F` that *unanimous strict individual preference implies strict
social preference*. `F` satisfies `Par` iff for all alternatives `x, y` and every
profile `p`, if every individual `i` strictly prefers `x` to `y` (`x ≻ᵢ y` — the
strict part `WeakPreference.Strict` of the ordering `p i`) then society strictly
prefers `x` to `y` (`x ≻ y` — the strict part of the weak social relation `≽ = F p`).

A **one-way** implication (not an iff), quantified over **all** pairs `x, y` (no
`x ≠ y` guard: the antecedent is vacuous on the diagonal) and all profiles. Carries
**no** cardinality condition (`|X| ≥ 3` belongs to the later Arrow item) and **no**
typeclass on `X` or `N` (stating it requires no finiteness of `N`). See the section
docstring and ledger `L09-D2`. -/
def Par {X N : Type*} (F : SWF X N) : Prop :=
  ∀ (x y : X) (p : Profile X N),
    (∀ i : N, (p i).toWeakPreference.Strict x y) → (F p).Strict x y

/-!
## The IIA condition (Independence of Irrelevant Alternatives) (Lecture 9, printed pp. 130–131)

The second SWF property in the "Properties" section, under the same standing
convention *"Let `F` be an SWF"* (here the book writes `≿` for `F(P)` and `⊵` for
`F(P′)` — two glyphs for the one weak social relation `≽`, one per profile):

> *"Condition IIA (Independence of Irrelevant Alternatives): For any `x, y ∈ X` and
> any two profiles `P = (≻ᵢ)ᵢ∈N` and `P′ = (▷ᵢ)ᵢ∈N`, if for all `i`,
> `x ≻ᵢ y ⟺ x ▷ᵢ y`, then `x ≿ y ⟺ x ⊵ y`."*

So `IIA` is a **property of an SWF `F`**: a universally quantified, **one-way**
implication over all pairs `x, y` and all *pairs* of profiles `P, P′`, whose
antecedent and consequent are each a biconditional — *if the two profiles' individual
strict rankings of the ordered pair `(x, y)` agree for every individual, then the two
resulting social weak relations agree on `(x, y)`*.

### The strict-individual / weak-social asymmetry (the load-bearing point)

* The **antecedent** compares the individuals' **strict** preferences `≻ᵢ`, `▷ᵢ`:
  `(p i).toWeakPreference.Strict x y ↔ (p' i).toWeakPreference.Strict x y`
  (`WeakPreference.Strict`, the strict part of individual `i`'s ordering).
* The **consequent** compares the **weak** social relations `≿ = F(P)`, `⊵ = F(P′)`
  ("at least as good as"): `(F p).rel x y ↔ (F p').rel x y` — the plain `rel` of the
  SWF's (weak) output, **not** its strict part.

This asymmetry is the book's and is deliberate: contrast `Par`, whose consequent uses
the **strict** social `≻` (`(F p).Strict`). Here the conclusion is the weak `≿` — the
proof header on printed p. 131 writes *"≿ instead of `F(P)` and ⊵ instead of `F(P′)`"*,
where `F(P)` is the (weak, possibly-indifferent) social preference relation.

### Faithfulness notes (see ledger `L09-D3`)

* **One-way implication with an iff antecedent and an iff consequent** — exactly the
  book's "if `(x ≻ᵢ y ⟺ x ▷ᵢ y)` then `(x ≿ y ⟺ x ⊵ y)`"; the outer connective is a
  single implication, not a biconditional.
* **The antecedent is the single ordered-pair biconditional** `x ≻ᵢ y ⟺ x ▷ᵢ y`, as
  literally written — the reverse-pair condition `y ≻ᵢ x ⟺ y ▷ᵢ x` is **not** added:
  it is recovered by instantiating the outer `∀ x y` at `(y, x)`, so writing it here
  would be redundant, not more faithful.
* **All pairs, no `x ≠ y` guard.** On the diagonal `x = y` both sides are trivially
  equivalent (strict: both false; weak: both true by reflexivity), so quantifying over
  all `x, y` — as the book does — is faithful and needs no exclusion.
* **No cardinality condition, finiteness-free.** `IIA` carries **no** `|X| ≥ 3`,
  **no** `n ≥ 1`, and **no** typeclass on `X` or `N` — `∀ i : N`, `∀ p p'` range over
  any `N`; the model's standing "`N` finite" stays on `SocialChoiceModel` (a
  Definition has no conclusion to weaken — CLAUDE.md §2.5, playbook A3). `|X| ≥ 3`
  belongs to the *later* Arrow item.
-/

/-- **Condition IIA (Independence of Irrelevant Alternatives)** (Lecture 9, printed
pp. 130–131): the property of a social welfare function `F` that its social ranking of
a pair is determined solely by the individuals' **strict** rankings of that same pair.
`F` satisfies `IIA` iff for all alternatives `x, y` and every two profiles `p, p'`, if
for each individual `i` the strict individual preferences agree on `(x, y)`
(`x ≻ᵢ y ⟺ x ▷ᵢ y`, i.e. `(p i).Strict x y ↔ (p' i).Strict x y`), then the two **weak**
social relations agree on `(x, y)` (`x ≿ y ⟺ x ⊵ y`, i.e.
`(F p).rel x y ↔ (F p').rel x y`).

The antecedent uses the individual **strict** preference (`WeakPreference.Strict`); the
consequent uses the **weak** social preference (`WeakPreference.rel`, "at least as good
as") — this strict-individual / weak-social asymmetry is the book's and is deliberate
(contrast `Par`, whose consequent is the strict social `≻`). A **one-way** implication
(not an iff), quantified over **all** pairs `x, y` (no `x ≠ y` guard) and all pairs of
profiles. Carries **no** cardinality condition (`|X| ≥ 3` belongs to the later Arrow
item) and **no** typeclass on `X` or `N`. See the section docstring and ledger
`L09-D3`. -/
def IIA {X N : Type*} (F : SWF X N) : Prop :=
  ∀ (x y : X) (p p' : Profile X N),
    (∀ i : N, (p i).toWeakPreference.Strict x y ↔ (p' i).toWeakPreference.Strict x y) →
      ((F p).rel x y ↔ (F p').rel x y)

end Rubinstein.Lecture09
