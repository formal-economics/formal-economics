/-
Lecture 2 — Contour sets (Definitions C3 and C4).

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition).

Problem Set 2, Problem 1 introduces two further definitions of a *continuous
preference relation* and asks that the lecture's two definitions C1 and C2
(printed pp. 16–17; `WeakPreference.Continuous` / `WeakPreference.ContinuousGraph`
in `Continuity.lean`) be shown equivalent to them:

* the **upper contour** `{y | y ≿ x}` and **lower contour** `{y | x ≿ y}` of a
  point — names the problem itself introduces — as first-class sets
  (`WeakPreference.upperContour`, `WeakPreference.lowerContour`);
* **Definition C3** — `≿` is continuous if for every `x ∈ X` the upper and lower
  contours of `x` are closed sets in `X` (`WeakPreference.ContinuousContours`);
* **Definition C4** — `≿` is continuous if for every `x ∈ X` the sets
  `{y | y ≻ x}` and `{y | x ≻ y}` are open sets in `X`
  (`WeakPreference.ContinuousStrictContours`).

It is a *separate concept file* from `Continuity.lean`: that file holds the
lecture's own continuity notions (C1, C2, their equivalence) and is already past
the ≈300-line guideline, so per CLAUDE.md §§2.3, 3.1 the problem-set's further
characterizations — a coherent concept of their own, the *contour-set* forms —
split into this file, which imports `Continuity.lean` directly (one-way
dependency: the problem-set content builds on the lecture's, CLAUDE.md §3.3).

Import narrowly (CLAUDE.md §3.4): `Mathlib.Topology.MetricSpace.Defs` supplies
the `MetricSpace` typeclass — the same carrier structure C1 and C2 already live
on (`L02-D3` / `L02-D4`) — and, transitively, `IsClosed` / `IsOpen`; the
Lecture-1 `Indifference` import supplies the standing strict relation
`WeakPreference.Strict` (and, transitively, `WeakPreference` itself); the
Lecture-2 `Continuity` import supplies C1 (`WeakPreference.Continuous`), C2
(`WeakPreference.ContinuousGraph`), and their equivalence
(`WeakPreference.continuous_iff_continuousGraph`).
-/

import Mathlib.Topology.MetricSpace.Defs
import Rubinstein.Lecture01.Indifference
import Rubinstein.Lecture02.Continuity

namespace Rubinstein.Lecture02

open Rubinstein.Lecture01

/-!
## Upper and lower contour sets (Problem Set 2, Problem 1(d), p. 21)

Definition C3 introduces, by name, *"the upper and lower contours, the sets
`{y | y ≿ x}` and `{y | x ≿ y}`"* of a point `x`. Since the problem itself names
these sets, they are rendered as first-class `def`s (CLAUDE.md §2.2) rather than
inlined set-builders: they are the reusable vocabulary in which C3 is stated.

### Modeling decisions

**Bare sets, no topology.** The contour sets themselves are mere subsets of `X`
determined by `≿` — no topological structure is needed to *form* them, so they
are defined for an arbitrary carrier `X : Type*`. Topology enters only in C3
(where they are required *closed*).

**Set-builder variables range over `X`.** The book writes `{y | y ≿ x}` with `y`
implicitly ranging over `X` (extractor note); rendered as `Set X` set-builders,
whose variable ranges over exactly `X`.
-/

variable {X : Type*}

/-- The **upper contour** of `x` (Problem Set 2, Problem 1(d), Definition C3,
p. 21): the set `{y | y ≿ x}` of alternatives at least as preferred as `x` under
the preference `w` (`w.rel` is the book's `≿`). A name the problem itself
introduces; a bare subset of `X`, no topology involved in its formation. -/
def _root_.Rubinstein.Lecture01.WeakPreference.upperContour
    (w : WeakPreference X) (x : X) : Set X :=
  { y | w.rel y x }

/-- The **lower contour** of `x` (Problem Set 2, Problem 1(d), Definition C3,
p. 21): the set `{y | x ≿ y}` of alternatives that `x` is at least as preferred
as, under the preference `w` (`w.rel` is the book's `≿`). The mirror of
`WeakPreference.upperContour`. -/
def _root_.Rubinstein.Lecture01.WeakPreference.lowerContour
    (w : WeakPreference X) (x : X) : Set X :=
  { y | w.rel x y }

/-!
## Definition C3 — closed contour sets (Problem Set 2, Problem 1(d), p. 21)

> **Definition C3:** A preference relation `≿` on `X` is *continuous* if for any
> `x ∈ X`, the upper and lower contours, the sets `{y | y ≿ x}` and
> `{y | x ≿ y}`, are closed sets in `X`.

Both sets use the **weak** relation `≿` (extractor glyph-verification: weak `≽`
in both sets of C3).

### Modeling decisions

**Carrier `[MetricSpace X]` — the C1/C2 carrier, unchanged.** The book's ambient
frame for the whole continuity section is `X` a subset of a Euclidean space; the
project's established rendering of that frame is `[MetricSpace X]`, fixed when C1
and C2 were formalized (`L02-D3` / `L02-D4`) and reused verbatim by the C1 ⟺ C2
Claim (`L02-C5`). C3 and C4 must live on the *same* carrier or the problem's
equivalences could not even be stated, so they carry the identical
`[MetricSpace X]` — no more (no `ℝⁿ`/convexity/completeness), no less.

**"Closed sets in X" = `IsClosed` in `X`'s own topology (extractor flag 7).**
The book's "closed in `X`" is closedness relative to `X` (the subspace topology
of the ambient Euclidean space). Since the carrier here *is* the type `X` with
its own metric topology, `IsClosed : Set X → Prop` is exactly closedness in `X`
— the relative topology is automatic, not a separate condition.

**Predicate on `w`, definitional.** As with C1 and C2, C3 is the property being
*defined* of a preference relation: a `Prop`-valued `def` on
`w : WeakPreference X`, imposing no condition on `w` beyond its standing
Definition-2 laws (CLAUDE.md §2.5).
-/

variable [MetricSpace X]

/-- **Definition C3 — continuous preference relation, closed-contour form**
(Problem Set 2, Problem 1(d), p. 21). The preference `w` (`w.rel` is the book's
`≿`) on a metric space `X` is *continuous* when, for every `x : X`, the upper
contour `{y | y ≿ x}` and the lower contour `{y | x ≿ y}` are closed sets in `X`
(`IsClosed` in `X`'s own topology — the book's "closed sets in `X`"). Both
contours use the **weak** relation `≿`, exactly as the book writes them.

Named `WeakPreference.ContinuousContours` — dot-namespaced on the relation
(matching C1's `WeakPreference.Continuous` and C2's
`WeakPreference.ContinuousGraph`), so it reads `w.ContinuousContours`; the
`Contours` suffix marks the closed-contour form, letting all four continuity
notions coexist (their equivalences are the content of Problem 1(d)). -/
def _root_.Rubinstein.Lecture01.WeakPreference.ContinuousContours
    (w : WeakPreference X) : Prop :=
  ∀ x : X, IsClosed (w.upperContour x) ∧ IsClosed (w.lowerContour x)

/-!
## Definition C4 — open strict contour sets (Problem Set 2, Problem 1(d), p. 21)

> **Definition C4:** A preference relation `≿` on `X` is *continuous* if for any
> `x ∈ X`, the sets `{y | y ≻ x}` and `{y | x ≻ y}` are open sets in `X`.

Both sets use the **strict** relation `≻` (extractor glyph-verification: strict
`≻` in both sets of C4). The problem does not name these two sets (only the weak
contours of C3 receive the "upper/lower contour" names), so they are rendered as
inline set-builders, not further `def`s.

### Modeling decisions

**`≻` = `WeakPreference.Strict`, the standing Lecture-1 strict relation.** The
book's C4 writes the bare `≻` with no inline gloss, so the standing definition
of `≻` applies — Lecture 1's Summary (printed p. 9): `x ≻ y` iff `x ≿ y` and not
`y ≿ x`, the project's `WeakPreference.Strict` (`Indifference.lean`), reused
verbatim (CLAUDE.md §2.1). (Contrast C1, whose *own text* glosses `a ≻ b`
parenthetically as `¬ (b ≿ a)` and was transcribed in that surface form,
`L02-D3`; for a preference relation the two renderings coincide via completeness
and reflexivity — the difference is
surface form only, each transcribing its own book text.)

**Carrier and relative openness.** Same `[MetricSpace X]` carrier as C1/C2/C3;
"open sets in `X`" is `IsOpen` in `X`'s own topology, exactly as C3's
closedness (extractor flag 7).
-/

/-- **Definition C4 — continuous preference relation, open-strict-contour form**
(Problem Set 2, Problem 1(d), p. 21). The preference `w` (`w.rel` is the book's
`≿`) on a metric space `X` is *continuous* when, for every `x : X`, the sets
`{y | y ≻ x}` and `{y | x ≻ y}` are open sets in `X` (`IsOpen` in `X`'s own
topology — the book's "open sets in `X`"). The strict `≻` is the standing
Lecture-1 relation `WeakPreference.Strict` (`x ≻ y` iff `x ≿ y ∧ ¬ y ≿ x`,
Summary p. 9), since the book's C4 writes the bare `≻` with no inline gloss.

Named `WeakPreference.ContinuousStrictContours` — the strict-contour companion
of C3's `WeakPreference.ContinuousContours`. -/
def _root_.Rubinstein.Lecture01.WeakPreference.ContinuousStrictContours
    (w : WeakPreference X) : Prop :=
  ∀ x : X, IsOpen { y | w.Strict y x } ∧ IsOpen { y | w.Strict x y }

/-- *Auxiliary / internal lemma — mixed transitivity, weak-then-strict (not a book
item; not registered in `book-reference.md`, CLAUDE.md §2.8).* If `x ≿ y` and
`y ≻ z` then `x ≻ z`: the weak part is `w.trans`; the strict part holds because
`z ≿ x` together with `x ≿ y` would give `z ≿ y`, contradicting `y ≻ z`. The mixed
companion of `WeakPreference.Strict.trans` (`Indifference.lean`), stated for a
general carrier (no metric). -/
theorem aux_rel_strict_trans {Z : Type*} (w : WeakPreference Z) {x y z : Z}
    (hxy : w.rel x y) (hyz : w.Strict y z) : w.Strict x z :=
  ⟨w.trans x y z hxy hyz.1, fun hzx => hyz.2 (w.trans z x y hzx hxy)⟩

end Rubinstein.Lecture02
