/-
Lecture 3 — Choice: Choice Correspondences.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition).

This file formalizes Lecture 3's *choice correspondence* sub-topic (§ "Choice
Correspondences", printed p. 31, PDF p. 41) — the set-valued generalization of the
choice function. Where a `ChoiceFunction` (`Lecture03/Choice.lean`, L03-D2) assigns to
each admissible problem `A ∈ D` a single element of `A`, a *choice correspondence*
assigns to each `A ∈ D` a nonempty subset of `A`.

So far it contains:

* **page 31 (PDF p. 41), § "Choice Correspondences"** — the *choice correspondence*
  `C` for a context `(X, D)`: a total, set-valued map on the domain `D` with
  `∅ ≠ C(A) ⊆ A` (`ChoiceCorrespondence`).
* **page 32 (PDF p. 42), § "Choice Correspondences"** — the *induced choice
  correspondence* `C≽` of a preference relation `≽`: the choice correspondence that
  assigns to each `A ∈ D` the set of its `≽`-best elements,
  `C≽(A) = {x ∈ A | x ≽ y for all y ∈ A}`, under the book's stated "never empty"
  assumption (`inducedChoiceCorrespondence`).
* **page 32 (PDF p. 42), § "Choice Correspondences"** — the *Weak Axiom of Revealed
  Preference* (WA) for a choice correspondence: `C` satisfies WA when, for all
  admissible `A, B ∈ D` and all `x, y ∈ A ∩ B`, `x ∈ C(A)` and `y ∈ C(B)` together
  imply `x ∈ C(B)` (`ChoiceCorrespondence.SatisfiesWA`).
* **page 33 (PDF p. 43), § "Choice Correspondences"** — *Condition α* for a choice
  correspondence `C`: for admissible `A, B ∈ D` with `A ⊂ B` and any alternative `a`,
  if `a ∈ A` and `a ∈ C(B)` then `a ∈ C(A)` — the set-valued analogue of the
  choice-function Condition α (L03-D5) (`ChoiceCorrespondence.SatisfiesConditionAlpha`).
* **page 33 (PDF p. 43), § "Choice Correspondences"** — *Condition β* for a choice
  correspondence `C`: for admissible `A, B ∈ D` with `A ⊂ B` and any alternatives
  `a, b`, if `a, b ∈ A`, `a, b ∈ C(A)`, and `b ∈ C(B)`, then `a ∈ C(B)` — the second of
  the book's "two properties of choice correspondences", a **separate, independent**
  property from Condition α (`ChoiceCorrespondence.SatisfiesConditionBeta`).
* **page 33 (PDF p. 43), § "Choice Correspondences"** — the book's "Verify" exercise: for a
  choice correspondence `C` whose domain is **closed under intersection**, Conditions α and
  β **together** are equivalent to WA — `(α ∧ β) ↔ WA`
  (`conditionAlpha_conditionBeta_iff_satisfiesWA`).
* **page 33 (PDF p. 43), § "Choice Correspondences"** — a *rationalizable* choice
  correspondence `C`: some preference relation `≽` on `X` induces it — there is a `≽`
  (together with the proof its induced `C≽` is never empty on `D`) with `C = C≽` on all
  of `D` (`ChoiceCorrespondence.IsRationalizable`). This is the correspondence analogue
  of the book's p. 27 "can be rationalized" notion for choice functions
  (`ChoiceFunction.IsRationalizable`); the book states it inline as the Proposition's
  conclusion.
* **pages 33–34 (PDF pp. 43–44), § "Choice Correspondences"** — the Proposition: a
  choice correspondence whose domain includes at least all nonempty subsets of size ≤ 3
  and that satisfies **both** Condition α and Condition β is rationalizable
  (`rationalizable_of_conditionAlpha_conditionBeta_of_small_subsets`) — the set-valued
  counterpart of the choice-function Proposition (L03-P1), which needs only Condition α.

Further correspondence items are added to this same concept file as they are
formalized (one concept per file, CLAUDE.md §2.3).

Import narrowly (CLAUDE.md §3.4): this file reuses the context `(X, D)` and the
`ChoiceFunction` primitive of `Lecture03/Choice.lean`, so it imports
`Rubinstein.Lecture03.Choice` (an allowed intra-lecture one-way edge, CLAUDE.md §3.3);
never a bare `import Mathlib`. The induced correspondence `C≽` additionally reuses
Lecture 1's preference relation `≽` (`WeakPreference`) and the `≽`-best predicate
`WeakPreference.IsBestIn`, both reached transitively through that same import
(`open Rubinstein.Lecture01` brings `WeakPreference` into scope).
-/

import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Card
import Rubinstein.Lecture03.Choice

namespace Rubinstein.Lecture03

open Rubinstein.Lecture01

/-!
## The choice correspondence `C` (Lecture 3, p. 31 — § "Choice Correspondences")

*"A choice correspondence `C` is required to assign to every nonempty `A ∈ D` a
nonempty subset of `A`, that is, `∅ ≠ C(A) ⊆ A`."*

A choice correspondence is the **set-valued** generalization of the choice function
(L03-D2). The book motivates it precisely because a rational agent whose preference
`≽` has indifferences may face a problem `A` with *more than one* `≽`-maximal element,
so the single-valued induced `C≽` can be undefined; the correspondence replaces "a
unique element of `A`" with "a nonempty subset of `A`". Like the choice function it is
a **preference-free** primitive of the lecture — no preference relation appears here.

### Modeling decisions

**Over a `Context`, mirroring `ChoiceFunction`.** A `ChoiceCorrespondence` is defined
for a fixed context `ctx : Context X` (L03-D1), reusing the grand set `X` and the
admissible domain `D = ctx.domain`, exactly as `ChoiceFunction` (L03-D2) does. The map
is `choose : (A : Set X) → A ∈ ctx.domain → Set X` — the only change from the choice
function is the **codomain**: `Set X` (a subset of alternatives) in place of `X` (a
single alternative). Totality on `D` is rendered by the same dependent-domain style
`(A : Set X) → A ∈ ctx.domain → …` (an assignment for *every* member of `D`, mirroring
`domain_isChoiceProblem : ∀ A ∈ domain, …`); by proof irrelevance on
`hA : A ∈ ctx.domain` the value depends only on `A`.

**Two nonemptinesses, kept distinct.** The book's "every **nonempty** `A ∈ D`" and its
condition "`∅ ≠ C(A)`" are two *different* nonemptiness statements, living in two
different places:

* nonemptiness of the **problem** `A` — the standing convention that every `A ∈ D` is
  a choice problem, hence nonempty. This is **inherited** from
  `ctx.domain_isChoiceProblem` (L03-D1) and is **not** re-imposed here, exactly as in
  `ChoiceFunction`;
* nonemptiness of the **value** `C(A)` — the genuine defining condition `∅ ≠ C(A)`,
  carried by the field `choose_nonempty`.

**The two defining conditions as two fields.** The compact `∅ ≠ C(A) ⊆ A` is the
conjunction of `C(A) ⊆ A` (field `choose_subset`) and `∅ ≠ C(A)` (field
`choose_nonempty`), each constitutive of *being* a choice correspondence — mirroring
how `ChoiceFunction` renders its single defining condition `C(A) ∈ A` as the field
`choose_mem`. The nonemptiness `∅ ≠ C(A)` is stated as `(choose A hA).Nonempty`, the
idiomatic Mathlib form used throughout the lecture (`IsChoiceProblem A := A.Nonempty`);
it is equivalent to the book's `C(A) ≠ ∅` (`Set.nonempty_iff_ne_empty`), so the glyph
choice changes no mathematics.

**What is deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md
§2.5): no preference relation (the correspondence is preference-free — an *induced*
correspondence `C≽` is a later item); no finiteness / decidability / order typeclass on
`X`; no closure/coverage condition on `D` (inherited from `Context` unchanged); `C(A)`
is **not** required to be a strict/proper subset of `A` (the book allows `C(A) = A`).
-/

/-- A *choice correspondence* `C` for a context `(X, D)` (Lecture 3, p. 31 —
§ "Choice Correspondences"): to **each** admissible choice problem `A ∈ D = ctx.domain`
it assigns a subset `choose A hA : Set X` of `X` — the set of chosen alternatives —
subject to the two defining conditions `∅ ≠ C(A) ⊆ A`, i.e. `C(A) ⊆ A` (`choose_subset`)
and `C(A)` nonempty (`choose_nonempty`).

It is the **set-valued generalization** of the choice function (L03-D2): the codomain
is `Set X` in place of `X`, so the correspondence assigns a nonempty *subset* of `A`
rather than a single element. Like the choice function it is the preference-free
selector primitive of the lecture (no preference relation involved). Nonemptiness of
each **problem** `A ∈ D` is inherited from `ctx.domain_isChoiceProblem` and is not
re-imposed; nonemptiness of the **value** `C(A)` is the separate defining condition
`choose_nonempty`. See the section docstring above for the full modeling rationale. -/
structure ChoiceCorrespondence {X : Type*} (ctx : Context X) where
  /-- The selection map: to each admissible problem `A ∈ D` (membership witness `hA`)
  it assigns the chosen set `choose A hA : Set X`. Total on `D`; by proof irrelevance
  on `hA : A ∈ ctx.domain` it depends only on `A`. -/
  choose : (A : Set X) → A ∈ ctx.domain → Set X
  /-- Defining condition (i): the chosen set is a subset of the problem — `C(A) ⊆ A`. -/
  choose_subset : ∀ (A : Set X) (hA : A ∈ ctx.domain), choose A hA ⊆ A
  /-- Defining condition (ii): the chosen set is nonempty — `∅ ≠ C(A)`
  (rendered `(C(A)).Nonempty`, equivalent to `C(A) ≠ ∅` via `Set.nonempty_iff_ne_empty`). -/
  choose_nonempty : ∀ (A : Set X) (hA : A ∈ ctx.domain), (choose A hA).Nonempty

/-!
## The induced choice correspondence `C≽` (Lecture 3, p. 32 — § "Choice Correspondences")

*"Given a preference relation `≽`, we define the induced choice correspondence
(assuming it is never empty) as `C≽(A) = {x ∈ A | x ≽ y for all y ∈ A}`."*

This is a *definition*: given a context `(X, D)` and a fixed preference relation `≽`,
it constructs a `ChoiceCorrespondence` (L03-D7) — the *induced* choice correspondence
`C≽`, whose value on each `A ∈ D` is the set of the `≽`-best elements of `A`. The
preference `≽` is the Lecture-1 Definition-2 notion (`WeakPreference`: reflexivity +
completeness-on-distinct + transitivity, ledger `L01-D2`); it is **not** strengthened
to an "ordering".

### Modeling decisions

**Value = the book's greatest-element set, via `IsBestIn`.** The value is written
literally as the book's set `C≽(A) = {x ∈ A | x ≽ y for all y ∈ A}`, rendered
`{a | w.IsBestIn A a}`. Since `WeakPreference.IsBestIn` (`Lecture03/Choice.lean`) is
`a ∈ A ∧ ∀ x ∈ A, w.rel a x`, the set-builder `{a | w.IsBestIn A a}` is *exactly*
`{x ∈ A | ∀ y ∈ A, x ≽ y}` — the membership condition `a ∈ A` is already inside
`IsBestIn`, so no extra `a ∈ A` conjunct is written. This is the **greatest-element
(`≽`-best) form**, reused verbatim from `inducedChoiceFunction` (L03-D3); it is **not**
a "no strictly-better element" (`¬∃ y, y ≻ x`) maximality form. (Under a complete `≽`
the two coincide, but the book's literal formula is the greatest-element one, and that
is what is transcribed.)

**Set-valued relaxation of `inducedChoiceFunction` (L03-D3): no uniqueness required.**
The single-valued induced choice *function* `C≽` (L03-D3) carries
`hwd : ∀ A ∈ D, ∃! a, w.IsBestIn A a` — existence **and uniqueness** of the `≽`-best
element — because a function must return one definite element. The *correspondence*
returns the **whole set** of `≽`-best elements, so ties are allowed and **no
uniqueness is required**: this is precisely the D3 → D8 relaxation. Consequently
`C≽(A)` need not be a singleton, and `hwd`'s uniqueness half is dropped.

**`choose_subset` is derived, not assumed.** The defining condition `C≽(A) ⊆ A` is
**constructed** in the field body from `IsBestIn`'s first conjunct (`a ∈ A`); it is a
genuine consequence of the value's definition, never a hypothesis. Only nonemptiness
of the value is assumed.

**Nonemptiness `hne` is the book's stated assumption, carried explicitly — never a
finiteness instance.** The book's parenthetical *"(assuming it is never empty)"* —
`C≽(A) ≠ ∅` for every `A ∈ D` — is a **genuine external side condition** on the pair
`(≽, D)`: it can *fail* on an infinite `A` with no `≽`-greatest element (e.g. `ℕ`
under `≥`), so it is **not** determined by `≽` being a preference relation and **not**
derivable. It is carried as the explicit hypothesis
`hne : ∀ A ∈ ctx.domain, {a | w.IsBestIn A a}.Nonempty` — mirroring exactly how
`inducedChoiceFunction` (L03-D3) carries its well-definedness `hwd`. It is emphatically
**not** rendered as a `[Finite X]` / `[Fintype X]` instance: that would silently
strengthen the definition (CLAUDE.md §2.5, §7 red line 6) — an infinite `A` with a
`≽`-greatest element is perfectly admissible. This value-nonemptiness is exactly the
`choose_nonempty` field of `ChoiceCorrespondence` (L03-D7), so `hne` discharges that
field directly. A `def` has no conclusion, so this is not laundering.

**Reading of "(assuming it is never empty)".** Taken as a **global side condition** on
`(≽, D)` (reading (a) of the extractor's ambiguity flag): `C≽` is a choice
correspondence precisely when its best-set is nonempty on every `A ∈ D`, matching the
total-on-`D` `ChoiceCorrespondence` type — **not** an implicit restriction of the
domain (reading (b)).

**No strengthening; no typeclass; computable.** `≽` is the plain L01-D2
`WeakPreference`, not an ordering (no asymmetry/antisymmetry). No finiteness /
decidability / order typeclass is imposed on `X`. Unlike `inducedChoiceFunction`
(which picks *the* unique best element via `Classical.choice`, hence `noncomputable`),
the value here is the set `{a | w.IsBestIn A a}` itself — a predicate on `X` — so **no**
`Classical.choice` is used and the `def` needs no `noncomputable` marker.
-/

/-- **The induced choice correspondence `C≽`** (Lecture 3, p. 32, § "Choice
Correspondences"). Given a context `(X, D)` and a fixed preference relation `≽`
(`w : WeakPreference X`), and *assuming it is never empty* — every `A ∈ D` has at least
one `≽`-best element (`hne`) — `C≽` is the `ChoiceCorrespondence` (L03-D7) that assigns
to each `A ∈ D` the set of its `≽`-best elements,
`C≽(A) = {x ∈ A | x ≽ y for all y ∈ A} = {a | w.IsBestIn A a}` — the book's literal
greatest-element formula.

It is the **set-valued** counterpart of the induced choice *function* `C≽` (L03-D3):
D3 returns *the* unique best element (needing well-definedness `∃!`), while this
correspondence returns the *whole set* of best elements, so ties are allowed and **no
uniqueness** is required. The subset condition `C≽(A) ⊆ A` is derived from `IsBestIn`
(not assumed); the nonemptiness `hne` is the book's own "(assuming it is never empty)"
side condition on `(≽, D)` — a genuine external input, **not** a finiteness instance
and **not** derived. `≽` is the weak preference of L01-D2, not an ordering; no typeclass
on `X`. See the section docstring above for the full modeling rationale. -/
def inducedChoiceCorrespondence {X : Type*}
    (ctx : Context X) (w : WeakPreference X)
    (hne : ∀ A ∈ ctx.domain, {a | w.IsBestIn A a}.Nonempty) :
    ChoiceCorrespondence ctx where
  choose A _ := {a | w.IsBestIn A a}
  choose_subset _ _ := fun _ ha => ha.1
  choose_nonempty A hA := hne A hA

/-!
## The Weak Axiom of Revealed Preference (WA) (Lecture 3, p. 32 — § "Choice Correspondences")

*"We say that `C` satisfies WA if whenever `x, y ∈ A ∩ B`, `x ∈ C(A)`, and
`y ∈ C(B)`, it is also true that `x ∈ C(B)`."*

The **Weak Axiom of Revealed Preference (WA)** is a **property of a choice
correspondence** `C` for a context `(X, D)` — the correspondence-level consistency
condition that, in the book's words, *"replaces"* Condition α (which was stated for
choice *functions*). Its motivating revealed-preference reading: `x` is *revealed at
least as good as* `y` when some problem containing both chooses `x` (`x, y ∈ A`,
`x ∈ C(A)`), and *revealed strictly better* when in addition `y ∉ C(A)`; WA requires
that if `x` is revealed at least as good as `y`, then `y` is not revealed strictly
better than `x`. That statement unfolds to exactly the operative "whenever" clause
transcribed here. Like the choice correspondence itself, WA is a **preference-free**
property — no preference relation `≽` appears.

### Modeling decisions

**The whenever-clause is the operative form; the revealed-preference wording is the
interpretation.** The book presents WA twice: first through the revealed-preference
relations (the motivation), then as the crisp "whenever `x, y ∈ A ∩ B`, `x ∈ C(A)`,
`y ∈ C(B)`, then `x ∈ C(B)`". The two are the *same* content; the crisp clause is what
is transcribed — `Prop`-valued and parallel to `ChoiceFunction.SatisfiesConditionAlpha`
(L03-D5), but on a `ChoiceCorrespondence`.

**`x, y ∈ A ∩ B` rendered by the literal intersection membership.** The book's
`x, y ∈ A ∩ B` becomes the two hypotheses `x ∈ A ∩ B` and `y ∈ A ∩ B`, using Lean's
set intersection `A ∩ B` (defeq `{a | a ∈ A ∧ a ∈ B}`) — a glyph-exact transcription
of the book's `∩`.

**No intersection-closure / no domain condition on `A ∩ B`.** WA quantifies `A, B`
over the *entire* domain `D`, with **no** requirement that `A ∩ B ∈ D`. The membership
`x ∈ A ∩ B` is a condition on the *element* `x` (namely `x ∈ A ∧ x ∈ B`), not on the
set `A ∩ B`, so no domain-membership witness for `A ∩ B` is needed or imposed. The
intersection-closure condition appears only later — in the proposition equating
(α ∧ β) with WA — and is deliberately **not** folded into WA's definition.

**Full quantifier range; `A = B` permitted.** `A` and `B` range over *all* of `D` and
need **not** be distinct — `A = B` is allowed (and then the clause is trivially
satisfied). The weaker version the book remarks on (restricted to `A ⊂ B` with `A` a
two-element set, which would suffice for the next proposition) is **not** WA and is not
what is transcribed; the full quantifier range is.

**Nonemptiness / subset conditions are not restated.** `∅ ≠ C(A) ⊆ A` is the standing
`ChoiceCorrespondence` invariant (fields `choose_nonempty`, `choose_subset`), inherited
from the correspondence — **not** a hypothesis of WA and never re-imposed here.

**Nothing added.** No preference relation, no completeness / transitivity, no finiteness
/ decidability / order typeclass on `X`; WA is a plain `Prop`, needing no `noncomputable`
marker.
-/

/-- **The Weak Axiom of Revealed Preference (WA)** (Lecture 3, p. 32, § "Choice
Correspondences"). The choice correspondence `C` for a context `(X, D)` *satisfies WA*
when, for any two admissible problems `A, B ∈ D = ctx.domain` and any alternatives
`x, y`, if `x ∈ A ∩ B`, `y ∈ A ∩ B`, `x ∈ C(A)`, and `y ∈ C(B)`, then `x ∈ C(B)`.

This is the book's correspondence-level replacement for Condition α; its
revealed-preference reading — "if `x` is revealed at least as good as `y`, then `y` is
not revealed strictly better than `x`" — unfolds to exactly this clause. WA is
preference-free (no `≽`). `A` and `B` range over the whole domain and need not be
distinct (`A = B` allowed); **no** intersection-closure or domain condition on `A ∩ B`
is imposed (`x ∈ A ∩ B` is element membership, `x ∈ A ∧ x ∈ B`); and the
correspondence's standing `∅ ≠ C(A) ⊆ A` is inherited, not restated. No typeclass on
`X`. See the section docstring above for the full modeling rationale. -/
def ChoiceCorrespondence.SatisfiesWA {X : Type*} {ctx : Context X}
    (C : ChoiceCorrespondence ctx) : Prop :=
  ∀ (A B : Set X) (hA : A ∈ ctx.domain) (hB : B ∈ ctx.domain) (x y : X),
    x ∈ A ∩ B → y ∈ A ∩ B → x ∈ C.choose A hA → y ∈ C.choose B hB →
      x ∈ C.choose B hB

/-!
## Condition α for choice correspondences (Lecture 3, p. 33 — § "Choice Correspondences")

*"Condition α: If `a ∈ A ⊂ B` and `a ∈ C(B)`, then `a ∈ C(A)`."*

**Condition α** (correspondence version) is a **property of a choice correspondence** `C`
for a context `(X, D)` — one of the "two properties of choice correspondences" the book
introduces after WA (the other being Condition β). It is the **set-valued analogue** of
the choice-function Condition α (L03-D5): where the function version equates the two
single choices (`A ⊂ B ∧ C(B) ∈ A ⇒ C(A) = C(B)`), the correspondence version is a
**membership** condition — an alternative `a` chosen from the larger problem `B` and still
available in the smaller problem `A` must also be chosen from `A`. Like the correspondence
itself, Condition α is **preference-free** — no preference relation `≽` appears.

### Modeling decisions

**Parallel to `ChoiceFunction.SatisfiesConditionAlpha` (L03-D5), but on a
`ChoiceCorrespondence`.** A `Prop`-valued predicate quantifying `A, B` over the whole
domain `D`, exactly as the choice-function version — only the inner clause differs
(membership `a ∈ C(A)` in place of the single-choice equality `C(A) = C(B)`), reflecting
the move from a choice *function* to a choice *correspondence*.

**`a ∈ A` is a genuine, non-redundant premise — kept explicit.** From `a ∈ C(B)` and the
standing `C(B) ⊆ B` (`choose_subset`) one obtains only `a ∈ B`, **not** `a ∈ A`;
membership in the smaller set `A` is a separate load-bearing hypothesis. Dropping it would
*strengthen* the property (it would then claim `a ∈ C(A)` even for `a ∉ A`, impossible
since `C(A) ⊆ A`), so it appears explicitly.

**`A ⊂ B` rendered by the literal proper-subset `⊂`** (`HasSSubset.SSubset` on `Set X`),
matching L03-D5. The strict and non-strict (`⊆`) readings are **logically equivalent**:
the extra `A = B` case is vacuous (the clause becomes `a ∈ A → a ∈ C(A) → a ∈ C(A)`,
trivially true), so the glyph is immaterial. The `⊂` is taken for parallelism with the
choice-function Condition α.

**Kept separate from WA and Condition β.** Condition α is its own named property; the
book's Claim that WA *implies* α is a distinct result, **not** folded into this definition,
and Condition β is a separate later item. The standing `∅ ≠ C(A) ⊆ A` invariant (fields
`choose_nonempty`, `choose_subset`) is inherited from the correspondence — not a hypothesis
of Condition α and never restated here.

**Nothing added.** No preference relation, no completeness / transitivity, no finiteness /
decidability / order typeclass on `X`; Condition α is a plain `Prop`, needing no
`noncomputable` marker.
-/

/-- **Condition α for choice correspondences** (Lecture 3, p. 33, § "Choice
Correspondences"). The choice correspondence `C` for a context `(X, D)` *satisfies
Condition α* when, for any two admissible problems `A, B ∈ D = ctx.domain` and any
alternative `a`, if `A ⊂ B`, `a ∈ A`, and `a ∈ C(B)`, then `a ∈ C(A)`.

This is the **set-valued analogue** of the choice-function Condition α (L03-D5): where the
function version equates the two single choices (`A ⊂ B ∧ C(B) ∈ A ⇒ C(A) = C(B)`), the
correspondence version is the membership condition transcribed here. The premise `a ∈ A`
is load-bearing — `a ∈ C(B)` gives only `a ∈ B` via `choose_subset`, not `a ∈ A` — and is
kept explicit; `A ⊂ B` is the literal proper-subset `⊂` (strict/non-strict equivalent, the
`A = B` case vacuous). Condition α is preference-free (no `≽`); the standing `∅ ≠ C(A) ⊆ A`
is inherited from the correspondence, not restated; no typeclass on `X`. See the section
docstring above for the full modeling rationale. -/
def ChoiceCorrespondence.SatisfiesConditionAlpha {X : Type*} {ctx : Context X}
    (C : ChoiceCorrespondence ctx) : Prop :=
  ∀ (A B : Set X) (hA : A ∈ ctx.domain) (hB : B ∈ ctx.domain) (a : X),
    A ⊂ B → a ∈ A → a ∈ C.choose B hB → a ∈ C.choose A hA

/-!
## Condition β for choice correspondences (Lecture 3, p. 33 — § "Choice Correspondences")

*"Condition β: If `a, b ∈ A ⊂ B`, `a, b ∈ C(A)`, and `b ∈ C(B)`, then `a ∈ C(B)`."*

**Condition β** is a **property of a choice correspondence** `C` for a context `(X, D)` —
the **second** of the "two properties of choice correspondences" the book introduces
after WA (the first being Condition α). It is a **separate, independent** property from
Condition α: the book stresses "the two properties are independent" and exhibits two
correspondences, one satisfying α but not β, the other β but not α. So β is given its own
named predicate here and is emphatically **not** folded into, or defined in terms of,
Condition α or WA.

Intuitively, β is an *expansion*-consistency condition (dual to α's contraction): if `a`
and `b` are both chosen from the smaller problem `A`, and `b` survives as a chosen element
of the larger problem `B`, then `a` must survive in `B` as well — chosen elements of `A`
stand or fall together when the problem expands.

### Modeling decisions

**Parallel to `ChoiceCorrespondence.SatisfiesConditionAlpha` (L03-D10), but a distinct
property.** A `Prop`-valued predicate quantifying `A, B` over the whole domain `D` and
`a, b` over all of `X`, mirroring the shape (domain-membership witnesses `hA hB`, literal
`⊂`) of the correspondence-level Condition α — only the inner clause differs. It stays
**separate** from α: neither implies the other.

**Both elements `a, b` and both memberships, exactly as the book writes them.** The book's
single clause `a, b ∈ A ⊂ B, a, b ∈ C(A), b ∈ C(B) ⇒ a ∈ C(B)` is transcribed verbatim:
two alternatives `a b : X`, the subset `A ⊂ B`, the four antecedents `a ∈ A`, `b ∈ A`,
`a ∈ C(A)`, `b ∈ C(A)`, `b ∈ C(B)`, and the consequent `a ∈ C(B)`.

**`a ∈ A`, `b ∈ A` kept explicit — a faithful, verbatim transcription (note: logically
redundant here).** Unlike Condition α, where `a ∈ A` is *load-bearing* (there `a ∈ C(B)`
gives only `a ∈ B`), in β the clauses `a ∈ A` and `b ∈ A` are **logically redundant**: they
already follow from `a ∈ C(A)`, `b ∈ C(A)` and the standing `C(A) ⊆ A` (`choose_subset`).
The book states them anyway (they record, via `A ⊂ B`, that `a, b ∈ B`), so they are kept
**explicit** to transcribe the book's sentence exactly and to parallel Condition α. A
redundant premise leaves the property **logically equivalent** to the version without it —
it neither strengthens nor weakens Condition β — so keeping it changes no mathematics;
being book-faithful when the choice is immaterial (CLAUDE.md §6.1) settles it in favour of
the verbatim rendering.

**`A ⊂ B` rendered by the literal proper-subset `⊂`** (`HasSSubset.SSubset` on `Set X`),
matching L03-D10 / L03-D5. The strict and non-strict (`⊆`) readings are **logically
equivalent**: the extra `A = B` case is trivial (the clause becomes
`… → a ∈ C(A) → … → a ∈ C(A)`, discharged by the `a ∈ C(A)` premise, since then `C(B) = C(A)`),
so the glyph is immaterial. `⊂` is taken for parallelism with Condition α.

**Kept separate from WA and Condition α.** The book's exercise that **α and β together are
equivalent to WA** (for a domain closed under intersection) is a *distinct* result, **not**
folded into this definition. The standing `∅ ≠ C(A) ⊆ A` invariant (fields
`choose_nonempty`, `choose_subset`) is inherited from the correspondence — not a hypothesis
of Condition β and never restated here.

**Nothing added.** No preference relation, no completeness / transitivity, no finiteness /
decidability / order typeclass on `X`; Condition β is a plain `Prop`, needing no
`noncomputable` marker.
-/

/-- **Condition β for choice correspondences** (Lecture 3, p. 33, § "Choice
Correspondences"). The choice correspondence `C` for a context `(X, D)` *satisfies
Condition β* when, for any two admissible problems `A, B ∈ D = ctx.domain` and any
alternatives `a, b`, if `A ⊂ B`, `a ∈ A`, `b ∈ A`, `a ∈ C(A)`, `b ∈ C(A)`, and
`b ∈ C(B)`, then `a ∈ C(B)`.

This is the **second** of the book's "two properties of choice correspondences" (after
Condition α), a **separate, independent** property — the book shows α and β do not imply
one another — so it is a distinct predicate, not defined via α or WA. Intuitively it is an
expansion-consistency condition: chosen elements of the smaller problem `A` survive
together into the larger `B`. The premises `a ∈ A`, `b ∈ A` are kept explicit to transcribe
the book verbatim, though here (unlike Condition α) they are *logically redundant* —
already implied by `a, b ∈ C(A)` and `choose_subset` — so they change no mathematics;
`A ⊂ B` is the literal proper-subset `⊂` (strict/non-strict equivalent, the `A = B` case
trivial). Condition β is preference-free (no `≽`); the standing `∅ ≠ C(A) ⊆ A` is inherited
from the correspondence, not restated; no typeclass on `X`. See the section docstring above
for the full modeling rationale. -/
def ChoiceCorrespondence.SatisfiesConditionBeta {X : Type*} {ctx : Context X}
    (C : ChoiceCorrespondence ctx) : Prop :=
  ∀ (A B : Set X) (hA : A ∈ ctx.domain) (hB : B ∈ ctx.domain) (a b : X),
    A ⊂ B → a ∈ A → b ∈ A → a ∈ C.choose A hA → b ∈ C.choose A hA →
      b ∈ C.choose B hB → a ∈ C.choose B hB

-- Shared auxiliary lemmas about the correspondence Conditions α/β. Used BOTH by the
-- `α ∧ β ⇔ WA` theorem immediately below AND by the rationalizability Proposition L03-P3
-- further down, so they are declared here, above the first user. Auxiliary lemmas of those
-- proofs — not book items — hence NOT registered in the ledger (CLAUDE.md §2.8). They are
-- the set-valued analogues of the single-valued `ChoiceFunction` helpers of `Choice.lean`
-- (`choose_congr`, `choose_eq_of_subset`), re-derived for `ChoiceCorrespondence`.

-- The chosen set depends only on the *set*, not on its membership witness (proof
-- irrelevance on `hA : A ∈ ctx.domain`); so equal sets have equal chosen sets.
lemma choose_congr_corr {X : Type*} {ctx : Context X} (C : ChoiceCorrespondence ctx)
    {A A' : Set X} (h : A = A') (hA : A ∈ ctx.domain) (hA' : A' ∈ ctx.domain) :
    C.choose A hA = C.choose A' hA' := by
  subst h; rfl

-- Condition-α consequence for correspondences: if `A ⊆ B` (both admissible) and `a ∈ A`
-- is chosen from `B`, then `a` is chosen from `A`. (`A = B` case: proof irrelevance via
-- `choose_congr_corr`; `A ⊂ B` case: Condition α directly.) Uses ONLY α.
lemma mem_choose_of_subset {X : Type*} {ctx : Context X} (C : ChoiceCorrespondence ctx)
    (hα : C.SatisfiesConditionAlpha) {A B : Set X} (hA : A ∈ ctx.domain)
    (hB : B ∈ ctx.domain) (a : X) (hsub : A ⊆ B) (haA : a ∈ A)
    (haB : a ∈ C.choose B hB) : a ∈ C.choose A hA := by
  rcases Set.eq_or_ssubset_of_subset hsub with heq | hss
  · rw [choose_congr_corr C heq hA hB]; exact haB
  · exact hα A B hA hB a hss haA haB

-- Condition-β consequence for correspondences: if `A ⊆ B` (both admissible), `a, b ∈ A`
-- with `a, b ∈ C(A)`, and `b ∈ C(B)`, then `a ∈ C(B)`. (`A = B` case: proof irrelevance
-- transports `a ∈ C(A)` via `choose_congr_corr`; `A ⊂ B` case: Condition β directly.)
-- Uses ONLY β.
lemma mem_choose_of_subset_beta {X : Type*} {ctx : Context X}
    (C : ChoiceCorrespondence ctx) (hβ : C.SatisfiesConditionBeta) {A B : Set X}
    (hA : A ∈ ctx.domain) (hB : B ∈ ctx.domain) (a b : X) (hsub : A ⊆ B) (haA : a ∈ A)
    (hbA : b ∈ A) (haCA : a ∈ C.choose A hA) (hbCA : b ∈ C.choose A hA)
    (hbCB : b ∈ C.choose B hB) : a ∈ C.choose B hB := by
  rcases Set.eq_or_ssubset_of_subset hsub with heq | hss
  · rw [← choose_congr_corr C heq hA hB]; exact haCA
  · exact hβ A B hA hB a b hss haA hbA haCA hbCA hbCB

/-!
## α and β together ⇔ WA on an intersection-closed domain (Lecture 3, p. 33)

*"Verify that conditions α and β together are equivalent to WA for any choice
correspondence with a domain satisfying that if `A` and `B` are included in the domain,
then so is their intersection."*

The book's **"Verify" exercise** — a Claim with genuine content in *both* directions of the
biconditional. For a choice correspondence `C` whose domain `D` is **closed under
intersection**, Conditions α and β **together** are equivalent to WA: `(α ∧ β) ↔ WA`.

* **`WA ⇒ α ∧ β`** (the book's "The Weak Axiom trivially implies … α … β"): needs **no**
  intersection-closure. It uses only the standing nonemptiness of the chosen sets `C(A)`
  (`ChoiceCorrespondence.choose_nonempty`); WA references only `C(A)`, `C(B)`, never a
  chosen set on an intersection, so `A ∩ B ∈ D` is not needed for this direction.
* **`α ∧ β ⇒ WA`**: this is the direction that consumes the intersection-closure. Given
  `x, y ∈ A ∩ B` with `x ∈ C(A)`, `y ∈ C(B)`, one forms the intersection `A ∩ B` — which is
  admissible by closure and nonempty (it contains `x`) — and applies Conditions α and β to
  it.

### Modeling decisions

**Intersection-closure, nonempty-guarded — the faithful rendering of the book's "domain
closed under intersection".** The hypothesis is
`hcap : ∀ A B ∈ D, (A ∩ B).Nonempty → A ∩ B ∈ D` — closure applied **only where the
intersection is nonempty**. The guard is forced by the standing `Context` convention that
*every* `A ∈ D` is a choice problem, hence nonempty (`domain_isChoiceProblem`, L03-D1).
Under that convention the book's literal words "if `A, B ∈ D` then `A ∩ B ∈ D`" would
*entail* that every pairwise intersection `A ∩ B` is nonempty — a strong, plainly
unintended restriction (it fails for the book's own example domains "all subsets of `X`"
and "all subsets of size ≤ 3", where e.g. `{a} ∩ {b} = ∅`). Rubinstein means the mild
structural property "the intersection of two admissible problems, when it is itself a
(nonempty) problem, is again admissible"; the `(A ∩ B).Nonempty` guard captures exactly
that and strips out only the empty-intersection artifact. It is precisely the closure the
`α ∧ β ⇒ WA` argument invokes — there the intersection contains the WA witnesses `x, y`,
so is nonempty — so nothing the proof needs is lost. This is a **faithful** reading of the
book's intersection-closure, neither strengthening nor weakening its intended content; it
is called out for the gate-(a) faithfulness checkpoint as a resolved encoding of the
domain-closure hypothesis.

**The biconditional is the claim; both directions are genuine content.** The conclusion is
a real `↔` (`(α ∧ β) ↔ WA`), not a one-way implication: `WA ⇒ α ∧ β` and `α ∧ β ⇒ WA` are
both asserted, matching the book's "α and β together are equivalent to WA".

**Nothing added.** `C` is the plain choice correspondence of L03-D7; α, β, WA are reused
verbatim (`SatisfiesConditionAlpha` L03-D10, `SatisfiesConditionBeta` L03-D11, `SatisfiesWA`
L03-D9). No preference relation, no completeness / transitivity, no finiteness /
decidability / order typeclass on `X`; the correspondence's `∅ ≠ C(A) ⊆ A` invariant is
inherited from `C`, not restated. The intersection-closure `hcap` is the single added
hypothesis — a genuine external input on `D` (the "if …" datum the caller supplies),
exactly like the union-closure of the choice-function Proposition L03-P2.
-/

/-- **Conditions α and β together are equivalent to WA on an intersection-closed domain**
(Lecture 3, p. 33, § "Choice Correspondences"; the book's "Verify …" exercise). For a
choice correspondence `C` on a context `(X, D)` whose domain is closed under intersection —
whenever `A, B ∈ D` and `A ∩ B` is nonempty, `A ∩ B ∈ D` (`hcap`) — Conditions α (L03-D10)
and β (L03-D11) hold **together** if and only if `C` satisfies WA (L03-D9):
`(C.SatisfiesConditionAlpha ∧ C.SatisfiesConditionBeta) ↔ C.SatisfiesWA`.

The biconditional has genuine content both ways: `WA ⇒ α ∧ β` needs no closure (only the
standing nonemptiness of the chosen sets), while `α ∧ β ⇒ WA` consumes `hcap` (it forms the
admissible, nonempty intersection `A ∩ B` and applies α, β to it). The intersection-closure
is **nonempty-guarded** — the faithful rendering of the book's "if `A, B ∈ D` then
`A ∩ B ∈ D`" under the standing convention that `D` holds only nonempty problems (without
the guard, the literal form would spuriously force every pairwise intersection nonempty);
see the section docstring for the full rationale. `C` is the plain correspondence of
L03-D7; α/β/WA are reused verbatim; no preference relation and no typeclass on `X`. -/
theorem conditionAlpha_conditionBeta_iff_satisfiesWA {X : Type*} {ctx : Context X}
    (C : ChoiceCorrespondence ctx)
    (hcap : ∀ A B : Set X, A ∈ ctx.domain → B ∈ ctx.domain → (A ∩ B).Nonempty →
      A ∩ B ∈ ctx.domain) :
    (C.SatisfiesConditionAlpha ∧ C.SatisfiesConditionBeta) ↔ C.SatisfiesWA := by
  constructor
  · -- α ∧ β ⇒ WA: form the admissible, nonempty intersection `A ∩ B` and apply α then β.
    rintro ⟨hα, hβ⟩
    intro A B hA hB x y hxAB hyAB hxCA hyCB
    have hI : A ∩ B ∈ ctx.domain := hcap A B hA hB ⟨x, hxAB⟩
    -- `x` is chosen from `B` and lies in `A ∩ B ⊆ B`, so (Condition α) `x ∈ C(A ∩ B)`.
    have hxI : x ∈ C.choose (A ∩ B) hI :=
      mem_choose_of_subset C hα hI hA x Set.inter_subset_left hxAB hxCA
    -- Symmetrically `y ∈ C(A ∩ B)` from `y ∈ C(B)` and `A ∩ B ⊆ B`.
    have hyI : y ∈ C.choose (A ∩ B) hI :=
      mem_choose_of_subset C hα hI hB y Set.inter_subset_right hyAB hyCB
    -- Now `x, y ∈ C(A ∩ B)`, `y ∈ C(B)`, `A ∩ B ⊆ B`: Condition β gives `x ∈ C(B)`.
    exact mem_choose_of_subset_beta C hβ hI hB x y Set.inter_subset_right hxAB hyAB hxI hyI hyCB
  · -- WA ⇒ α ∧ β: needs no intersection-closure, only nonemptiness of the chosen sets.
    intro hWA
    refine ⟨?_, ?_⟩
    · -- WA ⇒ α. Pick any `w ∈ C(A)`; apply WA to `(B, A)` with `x := a`, `y := w`.
      intro A B hA hB a hAB haA haCB
      obtain ⟨w, hw⟩ := C.choose_nonempty A hA
      have hwA : w ∈ A := C.choose_subset A hA hw
      have hsubAB : A ⊆ B := hAB.subset
      exact hWA B A hB hA a w ⟨hsubAB haA, haA⟩ ⟨hsubAB hwA, hwA⟩ haCB hw
    · -- WA ⇒ β. Apply WA to `(A, B)` with `x := a`, `y := b`.
      intro A B hA hB a b hAB haA hbA haCA _hbCA hbCB
      have hsubAB : A ⊆ B := hAB.subset
      exact hWA A B hA hB a b ⟨haA, hsubAB haA⟩ ⟨hbA, hsubAB hbA⟩ haCA hbCB

/-!
## Rationalizable choice correspondences (Lecture 3, p. 33 — § "Choice Correspondences")

*The Proposition's conclusion: "there is a preference `≽` such that `C = C≽`."*

**Rationalizability** is a **property of a choice correspondence** `C` for a context
`(X, D)` — the set-valued analogue of the book's p. 27 "a choice function can be
rationalized" (`ChoiceFunction.IsRationalizable`, L03-D4). It holds exactly when some
preference relation `≽` on `X` induces `C`: the induced choice correspondence `C≽`
(L03-D8, `inducedChoiceCorrespondence`) coincides with `C` on every problem in the
domain. The book does not give this a separate name for correspondences — it states it
inline as the Proposition's conclusion ("there is a preference `≽` such that `C = C≽`");
it is named here as a first-class property so the Proposition (below) can conclude
`C.IsRationalizable`, mirroring the choice-function development.

### Modeling decisions

**The existential witness bundles `(≽, hne)`, not `≽` alone.** The induced choice
correspondence `C≽ = inducedChoiceCorrespondence ctx w hne` (L03-D8) is only a
`ChoiceCorrespondence` *given* the book's "(assuming it is never empty)" proof `hne` —
every `A ∈ D` has at least one `≽`-best element. So the existential ranges over pairs
`(w, hne)` — a preference `≽` together with the proof that its `C≽` is never empty on
`D`. This is the book's own proviso on `C≽`, **not** a strengthening; it makes `hne` a
witness *asserted to exist inside the conclusion*, and therefore **never** a hypothesis
of the Proposition — folding the never-empty condition into the premises would launder
it. It mirrors exactly how `ChoiceFunction.IsRationalizable` (L03-D4) bundles `(≽, hwd)`.
(The value of `C≽` — the best-set `{a | w.IsBestIn A a}` — does not itself depend on
`hne`, but writing `C≽` literally via `inducedChoiceCorrespondence` requires it, and its
existence is genuinely part of what "`C = C≽`" asserts, since `C≽` must *be* a choice
correspondence.)

**`C = C≽` = pointwise agreement on `D`.** The book spells the equality out as
`C(A) = C≽(A)` for every `A` in the domain, so it is rendered as the explicit
`∀ A ∈ D, C(A) = C≽(A)` (an equality of the two chosen *sets*), not raw structure
equality of the two correspondences. Both `C` and `C≽` are correspondences for the same
`ctx`, so agreement is checked on exactly `dom(C) = D`, as the book writes.

**A property, with no strengthening of `≽`.** The witness `≽` is the Lecture-1 weak
preference (`WeakPreference`, L01-D2) — complete + transitive, exactly the preference the
book constructs — **not** an ordering (no antisymmetry/asymmetry). No typeclass is imposed
on `X`. `IsRationalizable` is a `Prop`, so it needs no `noncomputable` marker.
-/

/-- **A rationalizable choice correspondence** (Lecture 3, p. 33, § "Choice
Correspondences"; the Proposition's conclusion "there is a preference `≽` such that
`C = C≽`"). The choice correspondence `C` for a context `(X, D)` is *rationalizable* when
there is a preference relation `≽` on `X` (`w : WeakPreference X`) such that:

* its induced choice correspondence `C≽` is never empty on `D` — every `A ∈ D` has at
  least one `≽`-best element (`hne`); and
* `C` agrees with `C≽` on every problem — `C(A) = C≽(A)` for all `A ∈ D`,

i.e. `C = C≽`. `C≽` is the induced choice correspondence of L03-D8
(`inducedChoiceCorrespondence ctx w hne`). This is the set-valued analogue of the
choice-function `ChoiceFunction.IsRationalizable` (L03-D4). The existential bundles
`(≽, hne)` because `C≽` is only a choice correspondence once its never-empty proof is
supplied; that proof is the book's own "(assuming it is never empty)" proviso, asserted
to exist inside the conclusion — **not** a laundered premise. `≽` is the weak preference
of L01-D2 (complete + transitive), not an ordering; no typeclass on `X`. See the section
docstring for the full modeling rationale. -/
def ChoiceCorrespondence.IsRationalizable {X : Type*} {ctx : Context X}
    (C : ChoiceCorrespondence ctx) : Prop :=
  ∃ (w : WeakPreference X) (hne : ∀ A ∈ ctx.domain, {a | w.IsBestIn A a}.Nonempty),
    ∀ (A : Set X) (hA : A ∈ ctx.domain),
      C.choose A hA = (inducedChoiceCorrespondence ctx w hne).choose A hA

/-!
## α ∧ β + small subsets ⇒ rationalizable (Lecture 3, pp. 33–34 — § "Choice Correspondences")

*The Proposition of the "Choice Correspondences" subsection.* If the domain `D` contains
(at least) every **nonempty** subset of `X` of size **at most 3**, and the choice
correspondence `C` satisfies **both** Condition α and Condition β, then `C` is
rationalizable — there is a preference relation `≽` on `X` with `C = C≽` on all of `D`.

This is the correspondence-level counterpart of the choice-function Proposition
`rationalizable_of_conditionAlpha_of_small_subsets` (L03-P1). The book constructs the
witness `≽` by `x ≽ y :⇔ x ∈ C({x, y})`, using the size-≤-3 problems (`{x}`, `{x, y}`,
`{x, y, z}`) to read off reflexivity, completeness and transitivity (transitivity uses
**both** α and β), and then α and β to extend the agreement `C = C≽` to every `A ∈ D`.
The single-valued analogue L03-P1 needs only Condition α; the set-valued version needs
Condition β as well (for transitivity of `≽` and for the `C≽(B) ⊆ C(B)` inclusion).

### Modeling decisions

**"`D` contains all nonempty subsets of size ≤ 3" via `Set.encard`.** The domain-richness
hypothesis is rendered `hdom : ∀ A : Set X, A.Nonempty → A.encard ≤ 3 → A ∈ ctx.domain`,
identically to L03-P1. Size is the *extended* cardinality `Set.encard A : ℕ∞` (`⊤` on an
infinite set), so `A.encard ≤ 3` means exactly "`A` is finite with at most 3 elements" —
imposing **no** finiteness on `X` and **no** `DecidableEq`/`Fintype` instance (`encard`
needs none). `A.Nonempty` is load-bearing: a choice correspondence is defined only on
nonempty problems, so without it `A = ∅` (`encard ∅ = 0 ≤ 3`) would be forced into
`ctx.domain`, contradicting `ctx.domain_isChoiceProblem` and making `hdom` unsatisfiable
(vacuous). With it, the family is exactly the singletons, pairs and triples the book's
construction uses. `Set.ncard` would be *wrong* here (it is `0` on an infinite set, so
`A.ncard ≤ 3` would spuriously admit infinite `A`).

**Both α and β are genuine, independent hypotheses.** The book assumes "`C` satisfies
properties α and β"; both are reused verbatim as `hα` (L03-D10) and `hβ` (L03-D11).
Neither follows from the other — the book stresses α and β are independent and exhibits
correspondences satisfying one but not the other — and the proof genuinely uses both, so
each is an honest external input.

**Nothing else added.** `C` is the plain choice correspondence of L03-D7; the conclusion
is `C.IsRationalizable`: the witness preference `≽`, the proof its induced `C≽` is never
empty on `D`, and the completeness/transitivity `≽` carries are all produced **inside**
the conclusion's existential, never assumed — so nothing (in particular the never-empty
condition) is laundered into a premise. No finiteness of `X`, no ordering/antisymmetry,
no closure on `D` beyond the stated size-≤-3 richness, no typeclass on `X`.
-/

-- Internal helpers for `rationalizable_of_conditionAlpha_conditionBeta_of_small_subsets`
-- (below). These are auxiliary lemmas of the Proposition's proof — not book items — so they
-- are NOT registered in the ledger (CLAUDE.md §2.8). They build the set-valued
-- revealed-preference relation `x ≽ y :⇔ x ∈ C({x, y})` and its order properties from
-- Conditions α and β together with the size-≤-3 domain richness. The `ChoiceFunction`-typed
-- `revealedRel` of `Choice.lean` is single-valued and NOT reusable here, so the set-valued
-- analogue is re-derived for `ChoiceCorrespondence`. Only `pair_mem_domain` /
-- `triple_mem_domain` (Choice.lean, generic in `ctx`/`hdom`) are reused. The shared
-- Condition-α/β subset helpers (`choose_congr_corr`, `mem_choose_of_subset`,
-- `mem_choose_of_subset_beta`) are declared above (before the α ∧ β ⇔ WA theorem, since it
-- uses them too).

-- The set-valued revealed-preference relation `x ≽ y :⇔ x ∈ C({x, y})` (the book's
-- construction; ties allowed — no antisymmetry, unlike the choice-function `revealedRel`).
def revealedRelCorr {X : Type*} {ctx : Context X} (C : ChoiceCorrespondence ctx)
    (hdom : ∀ A : Set X, A.Nonempty → A.encard ≤ 3 → A ∈ ctx.domain) (x y : X) : Prop :=
  x ∈ C.choose ({x, y} : Set X) (pair_mem_domain hdom x y)

-- Reflexivity of `≽`: a witness of the nonempty `C({x, x})` lies in `{x, x} = {x}`, hence
-- equals `x`, so `x ∈ C({x, x})`.
lemma revealedRelCorr_refl {X : Type*} {ctx : Context X} (C : ChoiceCorrespondence ctx)
    (hdom : ∀ A : Set X, A.Nonempty → A.encard ≤ 3 → A ∈ ctx.domain) (x : X) :
    revealedRelCorr C hdom x x := by
  unfold revealedRelCorr
  obtain ⟨w₀, hw₀⟩ := C.choose_nonempty ({x, x} : Set X) (pair_mem_domain hdom x x)
  have hsub := C.choose_subset ({x, x} : Set X) (pair_mem_domain hdom x x) hw₀
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hsub
  rwa [hsub] at hw₀

-- Completeness of `≽` (for all distinct pairs): a witness of the nonempty `C({x, y})` lies
-- in `{x, y}`, so it is `x` (giving `x ≽ y`) or `y` (giving `y ≽ x`, after `{x, y} = {y, x}`).
lemma revealedRelCorr_complete {X : Type*} {ctx : Context X}
    (C : ChoiceCorrespondence ctx)
    (hdom : ∀ A : Set X, A.Nonempty → A.encard ≤ 3 → A ∈ ctx.domain) (x y : X)
    (_h : x ≠ y) : revealedRelCorr C hdom x y ∨ revealedRelCorr C hdom y x := by
  obtain ⟨w₀, hw₀⟩ := C.choose_nonempty ({x, y} : Set X) (pair_mem_domain hdom x y)
  have hsub := C.choose_subset ({x, y} : Set X) (pair_mem_domain hdom x y) hw₀
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsub
  rcases hsub with hx | hy
  · refine Or.inl ?_
    unfold revealedRelCorr
    rwa [hx] at hw₀
  · refine Or.inr ?_
    unfold revealedRelCorr
    rw [choose_congr_corr C (Set.pair_comm y x) (pair_mem_domain hdom y x)
      (pair_mem_domain hdom x y)]
    rwa [hy] at hw₀

-- Transitivity of `≽` (the crux; uses BOTH α and β, in that order). From
-- `hxy : x ∈ C({x, y})` and `hyz : y ∈ C({y, z})`, first show `x ∈ C({x, y, z})`: the
-- nonempty `C({x, y, z}) ⊆ {x, y, z}` gives a witness `= x`, `y`, or `z`. In the `= y` case
-- α gives `y ∈ C({x, y})` and β then `x ∈ C({x, y, z})`; the `= z` case reduces to `= y`
-- (α: `z ∈ C({y, z})`, β: `y ∈ C({x, y, z})`). Finally α on `{x, z} ⊆ {x, y, z}` gives
-- `x ∈ C({x, z})`, i.e. `x ≽ z`.
lemma revealedRelCorr_trans {X : Type*} {ctx : Context X}
    (C : ChoiceCorrespondence ctx)
    (hdom : ∀ A : Set X, A.Nonempty → A.encard ≤ 3 → A ∈ ctx.domain)
    (hα : C.SatisfiesConditionAlpha) (hβ : C.SatisfiesConditionBeta) (x y z : X)
    (hxy : revealedRelCorr C hdom x y) (hyz : revealedRelCorr C hdom y z) :
    revealedRelCorr C hdom x z := by
  unfold revealedRelCorr at hxy hyz ⊢
  have hT : ({x, y, z} : Set X) ∈ ctx.domain := triple_mem_domain hdom x y z
  have hsub_xy : ({x, y} : Set X) ⊆ {x, y, z} := by
    intro a ha; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢; tauto
  have hsub_yz : ({y, z} : Set X) ⊆ {x, y, z} := by
    intro a ha; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢; tauto
  have hsub_xz : ({x, z} : Set X) ⊆ {x, y, z} := by
    intro a ha; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢; tauto
  have hx_xy : x ∈ ({x, y} : Set X) := by simp
  have hy_xy : y ∈ ({x, y} : Set X) := by simp
  have hy_yz : y ∈ ({y, z} : Set X) := by simp
  have hz_yz : z ∈ ({y, z} : Set X) := by simp
  have hx_xz : x ∈ ({x, z} : Set X) := by simp
  -- From `y ∈ C({x, y, z})` derive `x ∈ C({x, y, z})` (α then β).
  have key_y : y ∈ C.choose ({x, y, z} : Set X) hT →
      x ∈ C.choose ({x, y, z} : Set X) hT := by
    intro hyT
    have hy_xyC : y ∈ C.choose ({x, y} : Set X) (pair_mem_domain hdom x y) :=
      mem_choose_of_subset C hα (pair_mem_domain hdom x y) hT y hsub_xy hy_xy hyT
    exact mem_choose_of_subset_beta C hβ (pair_mem_domain hdom x y) hT x y hsub_xy
      hx_xy hy_xy hxy hy_xyC hyT
  -- `x ∈ C({x, y, z})` in all cases.
  have hxT : x ∈ C.choose ({x, y, z} : Set X) hT := by
    obtain ⟨w₀, hw₀⟩ := C.choose_nonempty ({x, y, z} : Set X) hT
    have hmem := C.choose_subset ({x, y, z} : Set X) hT hw₀
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with hwx | hwy | hwz
    · rwa [hwx] at hw₀
    · rw [hwy] at hw₀; exact key_y hw₀
    · rw [hwz] at hw₀
      have hz_yzC : z ∈ C.choose ({y, z} : Set X) (pair_mem_domain hdom y z) :=
        mem_choose_of_subset C hα (pair_mem_domain hdom y z) hT z hsub_yz hz_yz hw₀
      have hyT : y ∈ C.choose ({x, y, z} : Set X) hT :=
        mem_choose_of_subset_beta C hβ (pair_mem_domain hdom y z) hT y z hsub_yz
          hy_yz hz_yz hyz hz_yzC hw₀
      exact key_y hyT
  -- α on `{x, z} ⊆ {x, y, z}`: `x ∈ C({x, z})`.
  exact mem_choose_of_subset C hα (pair_mem_domain hdom x z) hT x hsub_xz hx_xz hxT

-- `C(A) ⊆ C≽(A)`: every chosen `x` is `≽`-best in `A` (uses ONLY α, via
-- `mem_choose_of_subset` on each pair `{x, y} ⊆ A`).
lemma choose_subset_best {X : Type*} {ctx : Context X} (C : ChoiceCorrespondence ctx)
    (hdom : ∀ A : Set X, A.Nonempty → A.encard ≤ 3 → A ∈ ctx.domain)
    (hα : C.SatisfiesConditionAlpha) {A : Set X} (hA : A ∈ ctx.domain) {x : X}
    (hx : x ∈ C.choose A hA) : x ∈ A ∧ ∀ y ∈ A, revealedRelCorr C hdom x y := by
  refine ⟨C.choose_subset A hA hx, ?_⟩
  intro y hy
  unfold revealedRelCorr
  have hsub : ({x, y} : Set X) ⊆ A := by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact C.choose_subset A hA hx
    · exact hy
  have hx_xy : x ∈ ({x, y} : Set X) := by simp
  exact mem_choose_of_subset C hα (pair_mem_domain hdom x y) hA x hsub hx_xy hx

-- `C≽(A) ⊆ C(A)`: every `≽`-best element of `A` is chosen (uses α AND β). Take any chosen
-- `y₀ ∈ C(A)`; if `y₀ = x` done, else `x ≽ y₀` gives `x ∈ C({x, y₀})`, α gives
-- `y₀ ∈ C({x, y₀})`, and β (`A' = {x, y₀} ⊆ A`) yields `x ∈ C(A)`.
lemma best_subset_choose {X : Type*} {ctx : Context X} (C : ChoiceCorrespondence ctx)
    (hdom : ∀ A : Set X, A.Nonempty → A.encard ≤ 3 → A ∈ ctx.domain)
    (hα : C.SatisfiesConditionAlpha) (hβ : C.SatisfiesConditionBeta) {A : Set X}
    (hA : A ∈ ctx.domain) {x : X}
    (hbest : x ∈ A ∧ ∀ y ∈ A, revealedRelCorr C hdom x y) : x ∈ C.choose A hA := by
  obtain ⟨hxA, hxbest⟩ := hbest
  obtain ⟨y₀, hy₀⟩ := C.choose_nonempty A hA
  have hy₀A : y₀ ∈ A := C.choose_subset A hA hy₀
  by_cases hxy₀ : x = y₀
  · rwa [hxy₀]
  · have hx_xy₀ : x ∈ C.choose ({x, y₀} : Set X) (pair_mem_domain hdom x y₀) :=
      hxbest y₀ hy₀A
    have hsub : ({x, y₀} : Set X) ⊆ A := by
      intro a ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · exact hxA
      · exact hy₀A
    have hx_mem : x ∈ ({x, y₀} : Set X) := by simp
    have hy₀_mem : y₀ ∈ ({x, y₀} : Set X) := by simp
    have hy₀_xy₀ : y₀ ∈ C.choose ({x, y₀} : Set X) (pair_mem_domain hdom x y₀) :=
      mem_choose_of_subset C hα (pair_mem_domain hdom x y₀) hA y₀ hsub hy₀_mem hy₀
    exact mem_choose_of_subset_beta C hβ (pair_mem_domain hdom x y₀) hA x y₀ hsub
      hx_mem hy₀_mem hx_xy₀ hy₀_xy₀ hy₀

/-- **α and β with a rich enough domain imply rationalizability** (Lecture 3, pp. 33–34,
§ "Choice Correspondences"; the Proposition of the subsection). If the domain `D` of the
context `(X, D)` contains every **nonempty** subset of `X` of size **at most 3** (`hdom`),
and the choice correspondence `C` satisfies both Condition α (`hα`, L03-D10) and Condition
β (`hβ`, L03-D11), then `C` is rationalizable (`ChoiceCorrespondence.IsRationalizable`):
some preference relation `≽` on `X` has `C = C≽` on all of `D`.

This is the set-valued counterpart of the choice-function Proposition L03-P1
(`rationalizable_of_conditionAlpha_of_small_subsets`), which needs only Condition α; the
correspondence version needs Condition β as well. The size-≤-3 richness is measured by the
extended cardinality `Set.encard` (`⊤` on an infinite set), so it imposes **no** finiteness
on `X` and no typeclass on the carrier; `A.Nonempty` restricts the family to the
singletons/pairs/triples the book's construction (`x ≽ y :⇔ x ∈ C({x, y})`) uses and keeps
`hdom` satisfiable. `C` is the plain choice correspondence of L03-D7, and `hα`/`hβ` reuse
Conditions α/β (L03-D10/L03-D11); the witness `≽`, the never-empty proof for its `C≽`, and
its completeness/transitivity are produced inside the conclusion's existential, not assumed.
See the section docstring above for the full modeling rationale. -/
theorem rationalizable_of_conditionAlpha_conditionBeta_of_small_subsets {X : Type*}
    {ctx : Context X} (C : ChoiceCorrespondence ctx)
    (hdom : ∀ A : Set X, A.Nonempty → A.encard ≤ 3 → A ∈ ctx.domain)
    (hα : C.SatisfiesConditionAlpha) (hβ : C.SatisfiesConditionBeta) :
    C.IsRationalizable := by
  -- The revealed-preference weak order `≽` (`x ≽ y :⇔ x ∈ C({x, y})`) is a
  -- `WeakPreference`: reflexive, complete, and transitive (transitivity uses α and β).
  let w : WeakPreference X :=
    ⟨revealedRelCorr C hdom, revealedRelCorr_refl C hdom, revealedRelCorr_complete C hdom,
      revealedRelCorr_trans C hdom hα hβ⟩
  -- `C≽` is never empty on `D`: `C(A)` is nonempty and each of its elements is `≽`-best.
  have hne : ∀ A ∈ ctx.domain, {a | w.IsBestIn A a}.Nonempty := by
    intro A hA
    obtain ⟨x, hx⟩ := C.choose_nonempty A hA
    exact ⟨x, choose_subset_best C hdom hα hA hx⟩
  refine ⟨w, hne, ?_⟩
  intro A hA
  -- `C(A) = C≽(A) = {a | w.IsBestIn A a}`: ⊆ by `choose_subset_best`, ⊇ by
  -- `best_subset_choose`.
  apply Set.Subset.antisymm
  · intro x hx
    exact choose_subset_best C hdom hα hA hx
  · intro x hx
    exact best_subset_choose C hdom hα hβ hA hx

end Rubinstein.Lecture03
