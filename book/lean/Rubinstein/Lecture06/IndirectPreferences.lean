/-
Lecture 6 — Indirect preferences ("More Economic Agents", Part I,
§ "An Agent Choosing Between Choice Sets").

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition).

This file formalizes Lecture 6's opening concept, *indirect preferences* — the
preference an agent holds over choice problems (sets of alternatives), induced from
his basic preference over the alternatives themselves. So far it contains:

* **page 82 (PDF p. 92), § "An Agent Choosing Between Choice Sets"** — the
  *indirect preference relation* `≽*` induced from `≽` on a domain `D` of choice
  problems: `A ≽* B` iff `C≽(A) ≽ C≽(B)` (`indirectPreference`);
* **page 82 (PDF p. 92), same section** — the running-text Claim that `≽*` is
  itself a preference relation on `D` — reflexive, complete on distinct pairs,
  transitive (`indirectPreference_isPreferenceRelation`);
* **page 82 (PDF p. 92), same section** — the *indirect utility function* `v` on
  `D`, defined from a utility `u` representing `≽` by `v(A) = u(C≽(A))`
  (`indirectUtility`);
* **page 82 (PDF p. 92), same section** — the running-text Claim that `v`
  represents `≽*`: for all `A, B ∈ D`, `A ≽* B` iff `v(A) ≥ v(B)`
  (`indirectUtility_represents_indirectPreference`);
* **pages 82–83 (PDF pp. 92–93), same section (claim sentence at the top of
  p. 83)** — the running-text Claim that the choice from `A` can be read off the
  strict indirect preference against `A − {a}`: if `A ∈ D`, `a ∈ A`,
  `A − {a} ∈ D`, and `A ≻* A − {a}`, then `C≽(A) = a`
  (`choose_eq_of_strict_indirectPreference_diff_singleton`).

Further Lecture-6 items on this concept are added to this same file as they are
formalized (one concept per file, CLAUDE.md §2.3).

Import narrowly (CLAUDE.md §3.4): the definitions reuse Lecture 3's context `(X, D)`
and induced choice function `C≽` — and, through them, Lecture 1's preference
relation `≽` — so this file imports `Rubinstein.Lecture03.Choice`; the indirect
utility function additionally reuses Lecture 2's utility-representation predicate
`Represents`, so it imports `Rubinstein.Lecture02.Utility` (later lectures importing
earlier ones: allowed one-way edges, CLAUDE.md §3.3).
-/

import Rubinstein.Lecture02.Utility
import Rubinstein.Lecture03.Choice

namespace Rubinstein.Lecture06

open Rubinstein.Lecture01 Rubinstein.Lecture02 Rubinstein.Lecture03

/-!
## The indirect preferences `≽*` induced from `≽`
### (Lecture 6, p. 82 — § "An Agent Choosing Between Choice Sets")

*"Let `X` be a set of alternatives and `D` a set of non-empty subsets of `X` (choice
problems). … Assuming that the decision maker has a preference relation `≽` defined
over `X` … He prefers a set `A` over a set `B` if the alternative he would choose
from `A` is preferable (according to his basic preference `≽` defined over `X`) over
what he would choose from `B`. This leads to the following definition of `≽*`, a
relation which we will refer to as the indirect preferences induced from `≽`:
`A ≽* B` if `C≽(A) ≽ C≽(B)`."*

This is a *definition*: it introduces a new binary relation `≽*` on `D`, comparing
two choice problems by comparing — under the basic `≽` on `X` — the elements the
agent would choose from each. The left-hand relation being defined relates the
*sets* `A, B ∈ D`; the right-hand comparison is the *basic* relation `≽` on `X`,
applied to the two chosen *elements* `C≽(A), C≽(B) ∈ X`.

### Modeling decisions

**Setup reused verbatim from Lecture 3.** "`X` a set of alternatives and `D` a set
of non-empty subsets of `X` (choice problems)" is literally the Lecture-3 context
`(X, D)` — `ctx : Context X` (L03-D1). Nothing is re-imposed: no typeclass on `X`,
and no condition on `D` beyond the member-nonemptiness the context already carries
(`D` need not contain all non-empty subsets, satisfy any closure property, be
finite, or be nonempty).

**A binary relation on `D` = a relation on the subtype `↥ctx.domain`.** The book
defines `≽*` as a relation *over `D`*, so its carrier is rendered as the type of
elements of `D` — the subtype `↥ctx.domain` (`A : ctx.domain` bundles the set `A.1`
with its membership witness `A.2`; by proof irrelevance the witness adds no data,
so the relation depends only on the sets). This makes `≽*` literally a binary
relation on `D`, over which later assertions about `≽*` (e.g. that it is a
preference relation) are directly statable.

**`C≽` reused literally.** The choice function applied on the right-hand side is
Lecture 3's induced (rational) choice function `C≽ = inducedChoiceFunction ctx w hwd`
(L03-D3), assigning to each `A ∈ D` *the* `≽`-best element of `A`.

**Well-definedness `hwd` — the inherited Lecture-3 proviso.** The defining sentence
applies `C≽` to arbitrary `A, B ∈ D`, presupposing `C≽` is defined throughout `D`;
the Lecture-3 concept itself carries "Assuming that it is well-defined", and the
book's very next sentence on p. 82 ("If `u` represents `≽` and **the choice function
is well defined**, then `v(A) = u(C≽(A))` represents `≽*`") confirms it is a live
condition in this passage. It is carried as the explicit hypothesis
`hwd : ∀ A ∈ ctx.domain, ∃! a, w.IsBestIn A a` — exactly L03-D3's shape: a genuine
external input on the pair `(≽, D)` (existence of a `≽`-best element fails e.g. for
`ℕ` under `≥`; uniqueness fails under total indifference), never smuggled in by
strengthening `≽` (antisymmetry would be a DRIFT).

**Definitional "if" read as "iff".** The book writes "`A ≽* B` **if**
`C≽(A) ≽ C≽(B)`" — the standard definitional "if". Rendered as a `def`, so
`A ≽* B` holds *exactly when* `C≽(A) ≽ C≽(B)` (by definitional equality), making
the biconditional reading structural rather than an added axiom.

**Nothing added.** No monotonicity / continuity / convexity (those belong to the
budget-set specialization on p. 83, a separate item), no nonemptiness of `X` or `D`,
no finiteness, no typeclass on `X`. `≽` is the plain Lecture-1 preference relation
(`WeakPreference`, L01-D2), not strengthened. `indirectPreference` is `Prop`-valued,
so it needs no `noncomputable` marker even though `C≽` does.
-/

/-- **The indirect preferences `≽*` induced from `≽`** (Lecture 6, p. 82, § "An
Agent Choosing Between Choice Sets"). Given a context `(X, D)` (`ctx`, L03-D1), a
basic preference relation `≽` on `X` (`w : WeakPreference X`, L01-D2), and the
inherited Lecture-3 proviso that the induced choice function `C≽` is well-defined
throughout `D` — every `A ∈ D` has a unique `≽`-best element (`hwd`, exactly
L03-D3's hypothesis) — the *indirect preference relation* `≽*` on `D` relates
`A ≽* B` exactly when the element the agent would choose from `A` is weakly
preferred, under the basic `≽` on `X`, to the element he would choose from `B`:

`A ≽* B  ↔  C≽(A) ≽ C≽(B)`,   with `C≽ = inducedChoiceFunction ctx w hwd` (L03-D3).

The carrier is the subtype `↥ctx.domain` — a binary relation literally *on `D`*,
as the book defines it; by proof irrelevance it depends only on the sets `A.1`,
`B.1`. The book's definitional "if" is rendered as a `def`, so the biconditional
holds by definitional equality. No typeclass on `X`; nothing beyond the book's
setup is imposed. See the section docstring above for the full modeling
rationale. -/
def indirectPreference {X : Type*} (ctx : Context X) (w : WeakPreference X)
    (hwd : ∀ A ∈ ctx.domain, ∃! a, w.IsBestIn A a)
    (A B : ctx.domain) : Prop :=
  w.rel ((inducedChoiceFunction ctx w hwd).choose A.1 A.2)
        ((inducedChoiceFunction ctx w hwd).choose B.1 B.2)

/-!
## Claim — `≽*` is a preference relation
### (Lecture 6, p. 82 — § "An Agent Choosing Between Choice Sets")

*"Obviously, `≽*` is a preference relation."*

The sentence immediately after the displayed definition of `≽*` (L06-D1,
`indirectPreference` above): under the section's standing setup — a set `X` of
alternatives, a set `D` of non-empty subsets of `X` (the context `(X, D)`), a
preference relation `≽` on `X`, and the inherited Lecture-3 proviso that the
induced choice function `C≽` is well-defined throughout `D` — the indirect
preference relation `≽*` on `D` is itself a preference relation. It is a one-way
implication: nothing is claimed about `≽*` being a preference relation *only*
under these conditions. The book asserts it as evident ("Obviously") and gives no
argument; nothing about *why* it holds is folded into the statement.

### Modeling decisions

**"Is a preference relation" = the three Definition-2 conditions, spelled out.**
The book's "preference relation" is Lecture 1's notion. Lecture 1 gives two
equivalent formalizations (the questionnaire form, L01-D1, and the binary-relation
form, L01-D2; equivalence L01-T1) and the book does not say which is meant here;
since `≽*` is introduced as a binary relation, the binary-relation form is the
evident reading, and the L01-T1 equivalence makes the choice mathematically
neutral (extractor flag (ii), recorded in ledger `L06-C1` — resolved this way,
not silently). The conclusion is rendered as the explicit conjunction of the
three Definition-2 conditions, each conjunct the verbatim field shape of
`WeakPreference` (L01-D2) instantiated at the relation `indirectPreference ctx w
hwd` on the carrier `↥ctx.domain`:

* **reflexivity** — every `A ∈ D` satisfies `A ≽* A`;
* **completeness on distinct pairs** — for `A ≠ B` in `D`, `A ≽* B` or `B ≽* A`
  (inclusive "or", exactly as in L01-D2);
* **transitivity** — `A ≽* B` and `B ≽* C` imply `A ≽* C`.

An equivalent packaging (`∃ p : WeakPreference ↥ctx.domain, p.rel =
indirectPreference ctx w hwd`) states the same content — packing/unpacking the
structure translates between the two — but the explicit conjunction keeps each
book condition visible in the conclusion itself, checkable one-by-one against
Definition 2, so it is the transcription-exact rendering chosen here.

**Distinctness on the subtype carrier.** Completeness quantifies over *distinct*
choice problems `A, B ∈ D`; on the subtype `↥ctx.domain` the hypothesis `A ≠ B`
is, by `Subtype.ext` / proof irrelevance, exactly distinctness of the underlying
sets — the book's "pair of distinct elements of `D`".

**Hypotheses = exactly L06-D1's setup, nothing more.** The premises are the
standing assumptions under which `≽*` is defined — the same four inputs as
L06-D1: no typeclass on `X`; no condition on `D` beyond the member-nonemptiness
the context already carries; `≽` the plain L01-D2 preference relation (not
strengthened); and the well-definedness proviso `hwd` inherited from L03-D3,
without which `A ≽* B` is not even defined. No finiteness, no nonemptiness of
`D`, no decidability anywhere.
-/

/-- **Claim** (Lecture 6, p. 82, § "An Agent Choosing Between Choice Sets"):
*"Obviously, `≽*` is a preference relation."* Given a context `(X, D)` (`ctx`,
L03-D1), a preference relation `≽` on `X` (`w`, L01-D2), and the inherited
proviso that `C≽` is well-defined throughout `D` (`hwd`, exactly L03-D3's
hypothesis — the same setup under which `≽*` is defined, L06-D1), the indirect
preference relation `≽* = indirectPreference ctx w hwd` is a preference relation
on `D`: it satisfies the three Definition-2 conditions of L01-D2 on the carrier
`↥ctx.domain` —

* **reflexivity**: `A ≽* A` for every `A ∈ D`;
* **completeness on distinct pairs**: for `A ≠ B`, `A ≽* B` or `B ≽* A`;
* **transitivity**: if `A ≽* B` and `B ≽* C` then `A ≽* C`.

Each conjunct is the verbatim `WeakPreference` field shape instantiated at `≽*`;
`A ≠ B` on the subtype is distinctness of the underlying sets. See the section
docstring above for the full modeling rationale. -/
theorem indirectPreference_isPreferenceRelation {X : Type*} (ctx : Context X)
    (w : WeakPreference X) (hwd : ∀ A ∈ ctx.domain, ∃! a, w.IsBestIn A a) :
    (∀ A : ctx.domain, indirectPreference ctx w hwd A A) ∧
    (∀ A B : ctx.domain, A ≠ B →
      indirectPreference ctx w hwd A B ∨ indirectPreference ctx w hwd B A) ∧
    (∀ A B C : ctx.domain,
      indirectPreference ctx w hwd A B → indirectPreference ctx w hwd B C →
      indirectPreference ctx w hwd A C) := by
  -- `indirectPreference ctx w hwd A B` is definitionally `w.rel (C≽ A) (C≽ B)`, so all
  -- three conditions are pullbacks of the `WeakPreference` fields `refl`/`complete`/`trans`
  -- along `A ↦ C≽ A`. The only non-trivial conjunct is completeness: `A ≠ B` need not give
  -- `C≽ A ≠ C≽ B`, so we case-split on the *images* and cover the equal-image case by `refl`.
  refine ⟨fun A => w.refl _, fun A B _ => ?_,
    fun A B C hAB hBC => w.trans _ _ _ hAB hBC⟩
  rcases eq_or_ne ((inducedChoiceFunction ctx w hwd).choose A.1 A.2)
      ((inducedChoiceFunction ctx w hwd).choose B.1 B.2) with h | h
  · -- equal images `C≽ A = C≽ B`: `A ≽* B` reduces to `w.rel (C≽ A) (C≽ A)`, i.e. `refl`
    left
    change w.rel _ _
    rw [h]
    exact w.refl _
  · -- distinct images: completeness of `≽` on the distinct pair `C≽ A ≠ C≽ B`
    exact w.complete _ _ h

/-!
## The indirect utility function `v`
### (Lecture 6, p. 82 — § "An Agent Choosing Between Choice Sets")

*"If `u` represents `≽` and the choice function is well defined, then
`v(A) = u(C≽(A))` represents `≽*`. We will refer to `v` as the indirect utility
function."*

This is a *definition* (inline, in running text): under the section's standing
setup it introduces the function `v` on `D` by the displayed formula
`v(A) = u(C≽(A))` and christens it the *indirect utility function*. There is no
conclusion to prove. The same book sentence *also* asserts that `v` represents
`≽*`; that representation assertion is a **separate item** (the companion Claim)
and is deliberately **not** folded into this definition (extractor flag (iii)) —
the formula defining `v` does not mention `≽*` at all.

### Modeling decisions

**Setup reused verbatim from L06-D1.** The same four inputs under which this
section works: the context `(X, D)` (`ctx : Context X`, L03-D1, no typeclass on
`X`, no condition on `D` beyond member-nonemptiness), the plain preference
relation `≽` (`w : WeakPreference X`, L01-D2, not strengthened), and the
inherited Lecture-3 proviso `hwd` that `C≽` is well-defined throughout `D` —
explicit in this item's own sentence ("…and the choice function is well
defined…"), read (extractor flag (i)) as the induced `C≽` of the section having,
for every `A ∈ D`, a unique `≽`-best element — exactly L03-D3's hypothesis, a
genuine external input on `(≽, D)`.

**"`u` represents `≽`" — Lecture 2's predicate, reused.** The premise is the
L02-D1 concept: `u : X → ℝ` with `x ≽ y ⟺ u(x) ≥ u(y)`, i.e.
`Represents w u` (Lecture02/Utility.lean). This fixes `v`'s codomain as `ℝ`
(extractor flag (ii): the book writes only the formula; real-valuedness is the
Lecture-1/2 utility-function concept, resolved here, not silently filled in).

**`_hu` carried in the signature, unused by the body.** The defining formula
`u(C≽(A))` does not consume the representation property — but the book introduces
`v` (and confers the name "indirect utility function") only under it, so dropping
it would be an unfaithful weakening of the definitional setup. It is carried as
the binder `_hu : Represents w u` (leading underscore: referenced by no part of
the body), exactly the project's `satisficingChoiceFunction` pattern for an
unused-but-faithful book datum (`_hO`, L03-D8). Note `v` is parameterized by the
data `(≽, D, u)`: a different representing `u` yields a different `v`.

**`v` is a function on `D`.** Its domain is the subtype `↥ctx.domain` — the same
carrier as `≽*` (L06-D1); "defined on all of `D`" is extractor flag (ii),
immediate from the displayed formula ranging over choice problems, resolved here.
By proof irrelevance `v` depends only on the set `A.1`.

**Nothing added.** No monotonicity / continuity / convexity (those enter only in
the budget-set specialization on p. 83, separate items), no typeclass on `X`, no
condition on `D` or `X` beyond the standing setup. The body reads *the* chosen
element through `C≽ = inducedChoiceFunction ctx w hwd` (L03-D3), which uses
classical choice, so the def is `noncomputable` — a use of `Classical.choice`,
**not** a typeclass on `X`.
-/

/-- **The indirect utility function `v`** (Lecture 6, p. 82, § "An Agent Choosing
Between Choice Sets"): *"If `u` represents `≽` and the choice function is well
defined, then `v(A) = u(C≽(A))` … We will refer to `v` as the indirect utility
function."* Given a context `(X, D)` (`ctx`, L03-D1), a preference relation `≽`
on `X` (`w`, L01-D2), the inherited proviso that `C≽` is well-defined throughout
`D` (`hwd`, exactly L03-D3's hypothesis), and a utility function `u : X → ℝ`
representing `≽` (`_hu : Represents w u`, L02-D1), the *indirect utility
function* is the function `v` on `D` given by

`v(A) = u(C≽(A))`,   with `C≽ = inducedChoiceFunction ctx w hwd` (L03-D3):

the utility of the element the agent would choose from `A`. Its domain is the
subtype `↥ctx.domain` (the carrier of `≽*`, L06-D1) and its codomain `ℝ`; the
representation premise `_hu` is the book's own condition for introducing `v` —
carried in the signature though the defining formula does not consume it (leading
underscore; the `_hO` pattern of L03-D8). The companion assertion that `v`
represents `≽*` is a separate item, not folded in here. See the section docstring
above for the full modeling rationale. -/
noncomputable def indirectUtility {X : Type*} (ctx : Context X)
    (w : WeakPreference X) (hwd : ∀ A ∈ ctx.domain, ∃! a, w.IsBestIn A a)
    (u : X → ℝ) (_hu : Represents w u)
    (A : ctx.domain) : ℝ :=
  u ((inducedChoiceFunction ctx w hwd).choose A.1 A.2)

/-!
## Claim — `v` represents `≽*`
### (Lecture 6, p. 82 — § "An Agent Choosing Between Choice Sets")

*"If `u` represents `≽` and the choice function is well defined, then
`v(A) = u(C≽(A))` represents `≽*`."*

The *representation assertion* of the sentence whose definitional content is
L06-D2 (`indirectUtility` above) — the book's single sentence bundles the
definition of `v` with this Claim, and the two are registered as separate items
(extractor's scope note): under the section's standing setup — a set `X` of
alternatives, a set `D` of non-empty subsets of `X` (the context `(X, D)`), a
preference relation `≽` on `X` — **if** the induced choice function `C≽` is well
defined on `D` (explicit in the sentence's if-clause) **and** `u` represents `≽`
(explicit in the sentence's if-clause), **then** the indirect utility function
`v(A) = u(C≽(A))` represents the indirect preference relation `≽*`. This is a
**one-way** implication (hypotheses ⇒ representation) whose *conclusion* is the
universally quantified biconditional that is Lecture 2's content of "represents":
for all `A, B ∈ D`, `A ≽* B` **iff** `v(A) ≥ v(B)`.

### Modeling decisions

**"Represents" = the L02-D1 shape, spelled out at `(≽*, v)`.** Lecture 2's
predicate `Represents` (L02-D1) takes a bundled `WeakPreference`, but `≽*` here
is the raw relation `indirectPreference ctx w hwd` on `↥ctx.domain`, and the book
does **not** condition this claim on `≽*` being a preference relation — that is
the neighbouring, *separate* Claim (L06-C1, `indirectPreference_isPreferenceRelation`
above), not a premise of this one (extractor's non-hypothesis check). Bundling
`≽*` into a `WeakPreference ↥ctx.domain` just to reuse the predicate would demand
its reflexivity / completeness / transitivity — L06-C1's content — smuggled either
into the statement or into an added premise the book does not state. So the
conclusion is the **verbatim defining shape of `Represents`**
(`∀ x y, rel x y ↔ U x ≥ U y`, L02-D1) instantiated at the relation `≽*` and the
function `v = indirectUtility` on the carrier `↥ctx.domain` — exactly the book's
"for all `A, B ∈ D`, `A ≽* B` iff `v(A) ≥ v(B)`", with `≥` on `ℝ` on the utility
side; no condition is acquired or lost in the unfolding. (Same transcription-exact
choice as L06-C1's explicit conjunction.)

**Hypotheses = the section's standing setup + the sentence's own two if-clauses,
nothing more.** The same inputs as L06-D2: no typeclass on `X`; no condition on
`D` beyond the member-nonemptiness the context carries; `≽` the plain L01-D2
preference relation (not strengthened); `hwd` — here **explicit** in the book's
if-clause "the choice function is well defined", read per Lecture 3 as: every
`A ∈ D` has a unique `≽`-best element (exactly L03-D3's hypothesis, the
extractor's unique-best reading of "well defined"); and the sentence's first
if-clause "`u` represents `≽`" as the datum `u : X → ℝ` with
`hu : Represents w u` (L02-D1; real-valuedness of `u` — hence of `v` — is the
Lecture-2 concept, per the extractor). `hu` is consumed by the statement itself:
it is `indirectUtility`'s `_hu` argument. No finiteness, no nonemptiness of `D`,
no decidability, no injectivity / monotonicity / continuity of `u`.
-/

/-- **Claim** (Lecture 6, p. 82, § "An Agent Choosing Between Choice Sets"): *"If
`u` represents `≽` and the choice function is well defined, then
`v(A) = u(C≽(A))` represents `≽*`."* Given a context `(X, D)` (`ctx`, L03-D1), a
preference relation `≽` on `X` (`w`, L01-D2), the proviso — explicit in this
sentence's if-clause — that `C≽` is well defined throughout `D` (`hwd`, exactly
L03-D3's hypothesis), and a utility function `u : X → ℝ` representing `≽`
(`hu : Represents w u`, L02-D1), the indirect utility function
`v = indirectUtility ctx w hwd u hu` (L06-D2) represents the indirect preference
relation `≽* = indirectPreference ctx w hwd` (L06-D1): for all `A, B ∈ D`,

`A ≽* B  ↔  v(A) ≥ v(B)` —

the verbatim L02-D1 `Represents` shape instantiated at `(≽*, v)` on the carrier
`↥ctx.domain`. The book does not premise this claim on `≽*` being a preference
relation (that is the separate L06-C1), so the raw-relation unfolding — not the
bundled predicate — is the faithful rendering; see the section docstring above
for the full modeling rationale. -/
theorem indirectUtility_represents_indirectPreference {X : Type*} (ctx : Context X)
    (w : WeakPreference X) (hwd : ∀ A ∈ ctx.domain, ∃! a, w.IsBestIn A a)
    (u : X → ℝ) (hu : Represents w u) :
    ∀ A B : ctx.domain,
      indirectPreference ctx w hwd A B ↔
        indirectUtility ctx w hwd u hu A ≥ indirectUtility ctx w hwd u hu B :=
  -- Both sides are, definitionally, statements about the *same* two chosen elements
  -- `C≽ A`, `C≽ B`: `indirectPreference … A B` is `w.rel (C≽ A) (C≽ B)` (L06-D1) and
  -- `indirectUtility … A ≥ indirectUtility … B` is `u (C≽ A) ≥ u (C≽ B)` (L06-D2). The
  -- representation hypothesis `hu : Represents w u` is exactly `∀ x y, w.rel x y ↔ u x ≥ u y`
  -- (L02-D1), applied here at the two chosen elements.
  fun _A _B => hu _ _

/-!
## Claim — reconstructing `C≽` from a strict indirect preference
### (Lecture 6, pp. 82–83 — § "An Agent Choosing Between Choice Sets")

*"Note that in some cases (depending on the domain `D` of the choice function) one
can reconstruct the choice function `C≽(A)` from the indirect preferences `≽*`. For
example, [if] `A ∈ D`, `a ∈ A`, `A − {a} ∈ D` and `A ≻* A − {a}`, then one can
conclude that `C≽(A) = a`."* (claim sentence at the top of p. 83)

The concrete illustration the book gives of the general remark that `C≽` can
sometimes be recovered from `≽*`. It is a **one-directional** ("if … then")
running-text Claim: from the four hypotheses it concludes the element chosen from
`A` is exactly the removed alternative `a`. The book states it as an example and
supplies no argument; nothing about *why* it holds is folded into the statement.

### Modeling decisions

**`A − {a}` = the set difference `A.1 \ {a}`.** The book's `A − {a}` is the choice
problem `A` with the alternative `a` removed, rendered as `A.1 \ {a}` on the
underlying set (`{a} : Set X` the singleton). Hypothesis (iii) `A − {a} ∈ D` is
carried as `hA' : A.1 \ {a} ∈ ctx.domain`, and the `D`-element `A − {a}` is the
subtype element `⟨A.1 \ {a}, hA'⟩ : ↥ctx.domain`. Hypothesis (i) `A ∈ D` is carried
by `A : ctx.domain` itself (its subtype membership `A.2`).

**`A ≻* (A − {a})` = the strict part of `≽*`, spelled out at the raw relation.**
`≻*` is the strict (asymmetric) part of the indirect preference
`≽* = indirectPreference ctx w hwd` (L06-D1): `A ≻* B ↔ A ≽* B ∧ ¬ (B ≽* A)`. It is
rendered as the explicit conjunction
`indirectPreference ctx w hwd A B ∧ ¬ indirectPreference ctx w hwd B A` (with
`B = ⟨A.1 \ {a}, hA'⟩`) — the strict part of the **raw relation**, *not*
`WeakPreference.Strict` of a bundled `≽*`. Bundling `≽*` into a
`WeakPreference ↥ctx.domain` to reuse `WeakPreference.Strict` would demand its
reflexivity / completeness / transitivity — the content of the neighbouring,
*separate* Claim L06-C1 ("Obviously, `≽*` is a preference relation") — smuggled in as
an added premise the book does **not** state for this claim. So the raw-relation
unfolding is the faithful rendering, exactly as for L06-C2
(`indirectUtility_represents_indirectPreference`). By `indirectPreference`'s
definitional equality this conjunction is precisely `C≽(A) ≽ C≽(A − {a})` together
with `¬ (C≽(A − {a}) ≽ C≽(A))`, i.e. `C≽(A) ≻ C≽(A − {a})`.

**Strict, not weak (extractor flag B).** The relation in hypothesis (iv) is `≻*`
(strict), confirmed against the rendered page. The distinction is load-bearing: with
weak `≽*` the conclusion fails (e.g. if `C≽(A) ∼ C≽(A − {a})`).

**`A − {a}` nonempty is entailed, not assumed (extractor flag C).** Hypotheses (ii)
`a ∈ A` and (iii) `A − {a} ∈ D` (whose members are nonempty by
`ctx.domain_isChoiceProblem`) together force `A − {a}` nonempty, hence `A` has at
least two elements. This is a *consequence* of the listed hypotheses, not an added
condition, so no such condition appears in the signature.

**Hypotheses = the section's standing setup + the claim's own three.** The same
setup as L06-D1/C1/D2/C2 — no typeclass on `X`; no condition on `D` beyond the
member-nonemptiness the context already carries; `≽` the plain L01-D2 preference
relation (not strengthened); the inherited well-definedness proviso `hwd` (exactly
L03-D3's, without which `A ≽* B` and `C≽(A)` are not even defined) — together with
this claim's own `a ∈ A`, `A − {a} ∈ D`, and `A ≻* (A − {a})`. No finiteness, no
nonemptiness of `D`, no decidability, no monotonicity / continuity / convexity
(those enter only in the budget-set specialization later on p. 83, separate items).
-/

/-- **Claim** (Lecture 6, pp. 82–83, § "An Agent Choosing Between Choice Sets"):
*"… one can reconstruct the choice function `C≽(A)` from the indirect preferences
`≽*`. For example, [if] `A ∈ D`, `a ∈ A`, `A − {a} ∈ D` and `A ≻* A − {a}`, then …
`C≽(A) = a`."* Given a context `(X, D)` (`ctx`, L03-D1), a preference relation `≽`
on `X` (`w`, L01-D2), the inherited proviso that `C≽` is well-defined throughout `D`
(`hwd`, exactly L03-D3's hypothesis), a choice problem `A ∈ D` (`A : ctx.domain`),
and an alternative `a ∈ A` (`_ha`) whose removal keeps the problem in the domain —
`A − {a} ∈ D` (`hA'`) — **if** `A` is strictly indirectly preferred to `A − {a}`
(`hstrict`, the strict part of `≽* = indirectPreference ctx w hwd`, L06-D1:
`A ≽* (A − {a})` and `¬ ((A − {a}) ≽* A)`), **then** the element chosen from `A` is
exactly `a`:

`C≽(A) = a`,   with `C≽ = inducedChoiceFunction ctx w hwd` (L03-D3).

`A − {a}` is the set difference `A.1 \ {a}`; `≻*` is spelled out at the raw relation
`≽*` (not `WeakPreference.Strict` of a bundled `≽*`), because the book does not
premise this claim on `≽*` being a preference relation (that is the separate L06-C1)
— the same faithful rendering as L06-C2. See the section docstring above for the full
modeling rationale. -/
theorem choose_eq_of_strict_indirectPreference_diff_singleton {X : Type*}
    (ctx : Context X) (w : WeakPreference X)
    (hwd : ∀ A ∈ ctx.domain, ∃! a, w.IsBestIn A a)
    (A : ctx.domain) (a : X) (_ha : a ∈ A.1)
    (hA' : (A.1 \ {a}) ∈ ctx.domain)
    (hstrict : indirectPreference ctx w hwd A ⟨A.1 \ {a}, hA'⟩ ∧
        ¬ indirectPreference ctx w hwd ⟨A.1 \ {a}, hA'⟩ A) :
    (inducedChoiceFunction ctx w hwd).choose A.1 A.2 = a := by
  -- `C≽(A)` is `≽`-best in `A`, and `C≽(A − {a})` is `≽`-best in `A − {a}` — the classical
  -- witnesses of `hwd`, the same `(hwd _ _).exists.choose_spec` idiom as L03-C1
  -- (`inducedChoiceFunction_satisfiesConditionAlpha`). Uses none of `w.refl`/`w.complete`/
  -- `w.trans`, and consumes only the strict half `hstrict.2` — matching the book's bare
  -- "one can conclude".
  have best_A : w.IsBestIn A.1 ((inducedChoiceFunction ctx w hwd).choose A.1 A.2) :=
    (hwd A.1 A.2).exists.choose_spec
  have best_A' : w.IsBestIn (A.1 \ {a})
      ((inducedChoiceFunction ctx w hwd).choose (A.1 \ {a}) hA') :=
    (hwd (A.1 \ {a}) hA').exists.choose_spec
  -- Suppose `C≽(A) ≠ a`. Then `C≽(A) ∈ A − {a}` (it is in `A` and is not `a`), so being
  -- `≽`-best in `A − {a}` forces `C≽(A − {a}) ≽ C≽(A)`, i.e. `(A − {a}) ≽* A`
  -- (definitionally). That contradicts the strict `A ≻* (A − {a})` recorded by `hstrict.2`.
  by_contra hne
  have hmem : (inducedChoiceFunction ctx w hwd).choose A.1 A.2 ∈ A.1 \ {a} :=
    Set.mem_sdiff_singleton.2 ⟨best_A.1, hne⟩
  exact hstrict.2 (best_A'.2 _ hmem)

end Rubinstein.Lecture06
