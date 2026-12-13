/-
Lecture 2 — Debreu's Theorem (the continuous-utility-representation Proposition).

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition).

This file formalizes the *Debreu's Theorem* section of Lecture 2 (printed
pp. 18–20, PDF pp. 28–30):

* **printed p. 18, "Proposition (Debreu)"** — a continuous preference relation on a
  subset `X ⊆ ℝⁿ` has a *continuous* utility representation. The book states this with `X`
  **convex** (the boldface Proposition) and then re-proves it under the strictly weaker `X`
  **connected** (calling connectedness "the weaker assumption"). Both are established by the
  book, so both are registered here as first-class main items (see the connected-vs-convex
  modeling note below):
  - `exists_continuous_representation_of_continuous` — the **connected** version, the
    stronger result the book also establishes under the weaker hypothesis
    (`IsPreconnected X`). Ledger `L02-P1b`.
  - `exists_continuous_representation_of_continuous_of_convex` — the **convex** version,
    matching the boldface Proposition literally (`Convex ℝ X`). Ledger `L02-P1a`.
  Neither carries the other's hypothesis on top of its own (convex ⇒ connected, so pairing
  them would silently strengthen the weaker item). The connected version is declared
  **first** in this file: since `Convex ℝ X → IsPreconnected X`, the convex version
  reduces to it, and a depended-on result must be declared above its user — the
  within-one-file analogue of the acyclic import discipline (CLAUDE.md §3.3).
* the proof's three internal **Lemmas 1–3** (printed pp. 18–19) and the "Completing the
  Proof" assembly step (printed p. 20) are formalized here as named top-level auxiliary
  lemmas (`debreu_lemma1_exists_strict_between`, `debreu_lemma2_exists_strict_between_dense`,
  `debreu_lemma3_exists_dense_representation`, `debreu_extend_representation`), each a
  step that exists only to prove the Proposition. They are **not** book items in the
  ledger sense (CLAUDE.md §2.8): each is marked inline "not a book item, internal to
  L02-P1", and none is registered in `book-reference.md`. Lemma 3 and the extension step
  are stated in the **dense-range** form — the property of the book's dyadic range that
  the book's own proof actually uses (see the design notes on those two lemmas) — and
  Lemmas 2–3 and the extension step take `Y` dense **in `X − E`** (pp. 19–20; rendered
  `Eᶜ ⊆ closure Y` — see Lemma 2's design note on this rendering and on the book's
  literal-vs-applied statement of Lemma 2).

The preference `≿` reuses Lecture 1's `WeakPreference X` (its field `rel`), its strict
part `≻` reuses `WeakPreference.Strict` (`Indifference.lean`), and the two continuity
notions C1 / C2 reuse `WeakPreference.Continuous` / `WeakPreference.ContinuousGraph`
(`Continuity.lean`); the representation notions reuse `Represents` /
`HasUtilityRepresentation` (`Utility.lean`). So this file imports those directly
(CLAUDE.md §2.1 reuse; §3.3 one-way dependency, Lecture 2 on Lecture 1 and on its own
earlier Lecture-2 concept files). It is a *separate concept file* — the Debreu
representation theorem assembles utility, continuity, and the topology of `ℝⁿ`, a
distinct concept from any single one of them, and both `Utility.lean` and
`Continuity.lean` are already at/past the ≈300-line guideline (CLAUDE.md §§2.3, 3.1).

### Modeling decision — `X ⊆ ℝⁿ` as a set in Euclidean space; `≿` on the subtype

The book's carrier is `X`, "a … subset of `ℝⁿ`". Two structures are in play and must
live on different objects:

* **convexity / connectedness / density-of-a-subset** are properties of the *set*
  `X` sitting inside the *ambient* space `ℝⁿ`, so they need `ℝⁿ` present, not just an
  abstract metric space. `ℝⁿ` is rendered `EuclideanSpace ℝ (Fin n)` (Mathlib's
  `n`-dimensional real inner-product space, the standard `ℝⁿ`), and `X` is a
  `Set (EuclideanSpace ℝ (Fin n))`. `Convex ℝ X` and `IsPreconnected X` are then the
  ambient-space predicates, and the density of `Y` in `X − E` (the book's p. 18 notion:
  a set is dense *in* a set when every nonempty open subset of the latter contains an
  element of the former) is rendered `Eᶜ ⊆ closure Y` inside the subtype `↥X` — for
  `Y ⊆ Eᶜ` this says exactly that every nonempty relatively open subset of `X − E`
  contains an element of `Y` (Mathlib's idiom for relative density; there is no
  first-class `DenseIn`).
* **the preference `≿`, its continuity C1 / C2, and the utility function's continuity**
  live on `X` *as a space in its own right*. The subtype `↥X` of a metric space is
  itself a `MetricSpace` (Mathlib's `Subtype.metricSpace`), so `≿ : WeakPreference ↥X`
  is exactly the earlier `[MetricSpace X]` setup of C1 / C2 (`L02-D3` / `L02-D4`)
  instantiated at the subtype: `w.Continuous`, `w.ContinuousGraph`, and
  `Continuous (U : ↥X → ℝ)` all apply with the subtype's inherited metric, no extra
  instance needed.

This split — ambient `ℝⁿ` for the geometric hypotheses, subtype `↥X` for the
preference and the representation — is what lets convexity/connectedness/density and
continuity *coexist* faithfully in one statement. It adds **no** hypothesis the
Proposition does not need: the only structure demanded of `X` is that it is a subset of
`ℝⁿ` (the book's own setting), which supplies the Euclidean metric on `↥X` and the
ambient geometry on `X`.

### Modeling decision — the connected-vs-convex fork: BOTH versions registered

The boldface Proposition is *stated* with `X` **convex**. But immediately after
Lemma 1 the book gives a second proof that "replaces [convexity] by the weaker
assumption that `X` is a connected subset of `ℝⁿ`", explicitly calling connectedness
"the weaker assumption". Since `Convex ℝ X → IsPreconnected X` (Mathlib
`Convex.isPreconnected`), convexity is strictly stronger than connectedness — the book
thus establishes **two** results: the boldface Proposition under convex, and a strictly
stronger result under the weaker connected hypothesis it highlights. Both are genuine book
content, so **both are registered as first-class main items** (owner's gate-(a) ruling):

* `exists_continuous_representation_of_continuous_of_convex` — hypothesis `Convex ℝ X`,
  matching the boldface Proposition **literally** (ledger `L02-P1a`).
* `exists_continuous_representation_of_continuous` — hypothesis `IsPreconnected X`, the
  **stronger** result under the book's "weaker assumption" (ledger `L02-P1b`).

Faithfulness discipline governs how the two relate. Rubinstein proves strong results under
deliberately weak conditions, and silently strengthening a hypothesis is forbidden
(CLAUDE.md §2.5, red line 4; be book-faithful, §6.1). So **neither theorem carries the
other's hypothesis on top of its own**: the convex version states only `Convex ℝ X`, the
connected version states only `IsPreconnected X`. In particular the connected version is
*not* given `Convex ℝ X` (which — since `Convex ℝ X → IsPreconnected X` — would silently
strengthen it back to the convex statement and erase the weaker result the book highlights),
and the convex version is *not* given `IsPreconnected X` as a second, redundant hypothesis.
Each stands alone under exactly the one hypothesis the corresponding book statement uses.

The internal Lemma 1 (`debreu_lemma1_exists_strict_between`) and the rest of the proof
scaffolding are stated under `IsPreconnected X` — the general case, shared by both versions
(the convex version reaches them via `Convex.isPreconnected`). This is the item's
substantive faithfulness call, confirmed by the owner at gate (a).

### Modeling decision — continuity of `U` is in the CONCLUSION (never a hypothesis)

The Proposition is an **existence** result: it asserts that a continuous representing
`U` *exists*. Both the existence of `U` and its continuity are the content *proven*,
so both sit in the conclusion (`∃ U : ↥X → ℝ, Represents w U ∧ Continuous U`) — neither
is a premise (CLAUDE.md §2.5). The trivial-case split (`≿` total indifference ⇒ a
constant `U`) is a *proof-internal* case analysis, not an added hypothesis.

Import narrowly (CLAUDE.md §3.4): `Mathlib.Analysis.InnerProductSpace.PiL2` supplies
`EuclideanSpace ℝ (Fin n)` (the space `ℝⁿ`) with its metric and its subtype metric
instance; `Mathlib.Analysis.Convex.Topology` supplies `Convex` (via `Convex.Basic`) and
`IsPreconnected`; `Mathlib.Analysis.Convex.PathConnected` supplies `Convex.isPreconnected`
(the convex ⇒ connected bridge the convex version's proof uses to reach the shared
connected scaffolding); `Mathlib.Topology.Bases` supplies
`TopologicalSpace.exists_countable_dense` (any subset of `ℝⁿ` — a separable space — has
a countable dense subset; applied to `X − E` it is the background fact that produces
`Y`, the book's "Let `Y` be a countable dense set in `X − E`", pp. 19–20); the Lecture-1 imports
supply `WeakPreference` (`Preferences`) and `WeakPreference.Strict` (`Indifference`);
the Lecture-2 imports supply the continuity notions (`Continuity`) and the
representation notions (`Utility`).
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Bases
import Rubinstein.Lecture01.Indifference
import Rubinstein.Lecture02.Continuity
import Rubinstein.Lecture02.Utility

namespace Rubinstein.Lecture02

open Rubinstein.Lecture01
open scoped Topology

/-!
## Debreu's Proposition and its proof scaffolding (Lecture 2, pp. 18–20)

The Proposition (printed p. 18) states: a continuous preference relation `≿` on a
connected subset `X ⊆ ℝⁿ` has a continuous utility representation. Its proof runs
through three Lemmas and a final assembly step, all internal to this one Proposition
(they are the auxiliary lemmas below, not book items — CLAUDE.md §2.8).

Throughout: `X : Set (EuclideanSpace ℝ (Fin n))` is the book's `X ⊆ ℝⁿ`, `≿` is
`w.rel` on the subtype `↥X`, and `≻` is `w.Strict` (the asymmetric part). The
continuity hypothesis is C1 (`w.Continuous`, `L02-D3`); C2 (`w.ContinuousGraph`,
`L02-D4`) is the same hypothesis via `continuous_iff_continuousGraph` (`L02-C5`), so
either form is available inside the proofs.
-/

variable {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}

/-- *Auxiliary / internal lemma — the strict-preference ↔ ¬(weak) bridge. Not a book
item; internal to `L02-P1`; not registered in `book-reference.md` (CLAUDE.md §2.8).*

`x ≻ y` (i.e. `w.Strict x y`) is equivalent to `¬ y ≿ x` (i.e. `¬ w.rel y x`). The
`→` direction is the second component of `w.Strict`; the `←` direction uses
completeness (`w.complete`) — `¬ y ≿ x` forces `x ≠ y` (else `w.refl` would give
`y ≿ x`), so completeness yields `x ≿ y`, and together with `¬ y ≿ x` that is `x ≻ y`.
This bridge is used throughout the Debreu proof to move between the goal's `w.Strict`
and the C1-continuity predicate's `¬ w.rel` (`L02-D3`). -/
theorem strict_iff_not_rel {Z : Type*} (w : WeakPreference Z) (x y : Z) :
    w.Strict x y ↔ ¬ w.rel y x := by
  refine ⟨fun h => h.2, fun h => ?_⟩
  refine ⟨?_, h⟩
  have hne : x ≠ y := by rintro rfl; exact h (w.refl x)
  rcases w.complete x y hne with h1 | h2
  · exact h1
  · exact absurd h2 h

/-- *Auxiliary / internal lemma — openness of the "strictly below `y`" set. Not a
book item; internal to `L02-P1`; not registered in `book-reference.md`
(CLAUDE.md §2.8).*

The set `{a | y ≻ a}`, rendered via the bridge (`strict_iff_not_rel`) as
`{a | ¬ w.rel a y}`, is open, directly from C1-continuity (`w.Continuous`, `L02-D3`):
for `a₀` with `¬ w.rel a₀ y`, C1 (applied at `y, a₀`) supplies balls around `y` and
`a₀` on which `¬ w.rel · ·`; the ball around `a₀` lies in the set (using `y` itself,
via `mem_ball_self`, in the ball around `y`). -/
theorem isOpen_strict_lt (w : WeakPreference ↥X) (hcont : w.Continuous) (y : ↥X) :
    IsOpen {a : ↥X | ¬ w.rel a y} := by
  rw [Metric.isOpen_iff]
  intro a₀ ha₀
  simp only [Set.mem_setOf_eq] at ha₀
  obtain ⟨rₐ, hrₐ, r_b, hr_b, hball⟩ := hcont y a₀ ha₀
  exact ⟨r_b, hr_b, fun a ha => hball y (Metric.mem_ball_self hrₐ) a ha⟩

/-- *Auxiliary / internal lemma — openness of the "strictly above `x`" set. Not a
book item; internal to `L02-P1`; not registered in `book-reference.md`
(CLAUDE.md §2.8).*

The set `{a | a ≻ x}`, rendered via the bridge (`strict_iff_not_rel`) as
`{a | ¬ w.rel x a}`, is open, directly from C1-continuity (`w.Continuous`, `L02-D3`):
for `a₀` with `¬ w.rel x a₀`, C1 (applied at `a₀, x`) supplies balls around `a₀` and
`x` on which `¬ w.rel · ·`; the ball around `a₀` lies in the set (using `x` itself,
via `mem_ball_self`, in the ball around `x`). -/
theorem isOpen_strict_gt (w : WeakPreference ↥X) (hcont : w.Continuous) (x : ↥X) :
    IsOpen {a : ↥X | ¬ w.rel x a} := by
  rw [Metric.isOpen_iff]
  intro a₀ ha₀
  simp only [Set.mem_setOf_eq] at ha₀
  obtain ⟨rₐ, hrₐ, r_b, hr_b, hball⟩ := hcont a₀ x ha₀
  exact ⟨rₐ, hrₐ, fun a ha => hball a ha x (Metric.mem_ball_self hr_b)⟩

/-- *Auxiliary / internal lemma — Lemma 1 (Lecture 2, p. 18). Not a book item;
internal to `L02-P1` (the Debreu Proposition); not registered in `book-reference.md`
(CLAUDE.md §2.8).*

If `x ≻ y` then there is a `z ∈ X` strictly between: `x ≻ z ≻ y`. Stated under the
book's **weaker** hypothesis that `X` is **connected** (`IsPreconnected X`) — the
general case the book proves for Lemma 1 immediately after the convex proof, and the
hypothesis the assembled Proposition uses. The book's connected proof: were there no
such `z`, `X` would split as the two disjoint nonempty open sets `{a | a ≻ y}` and
`{a | x ≻ a}`, contradicting connectedness (openness from continuity C1). `≻` is
`w.Strict`; the continuity hypothesis is C1 (`w.Continuous`, `L02-D3`). -/
theorem debreu_lemma1_exists_strict_between (w : WeakPreference ↥X)
    (hconn : IsPreconnected X) (hcont : w.Continuous)
    (x y : ↥X) (hxy : w.Strict x y) :
    ∃ z : ↥X, w.Strict x z ∧ w.Strict z y := by
  -- The book's connected proof: were there no `z` with `x ≻ z ≻ y`, `↥X` would be the
  -- union of the two disjoint nonempty open sets `U = {a | a ≻ y}` and `V = {a | x ≻ a}`
  -- (open by C1), contradicting connectedness.
  by_contra hno
  push Not at hno
  -- hno : ∀ z, w.Strict x z → ¬ w.Strict z y
  haveI := Subtype.preconnectedSpace hconn
  -- `U = {a | a ≻ y} = {a | ¬ w.rel y a}` (bridge), `V = {a | x ≻ a} = {a | ¬ w.rel a x}`.
  set U : Set ↥X := {a | ¬ w.rel y a} with hU
  set V : Set ↥X := {a | ¬ w.rel a x} with hV
  have hUopen : IsOpen U := isOpen_strict_gt w hcont y
  have hVopen : IsOpen V := isOpen_strict_lt w hcont x
  -- Disjoint: an `a ∈ U ∩ V` would be an `a` with `x ≻ a ≻ y`, which `hno` forbids.
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    intro a haU haV
    have h1 : w.Strict a y := (strict_iff_not_rel w a y).mpr haU
    have h2 : w.Strict x a := (strict_iff_not_rel w x a).mpr haV
    exact hno a h2 h1
  -- Cover: any `a ∉ U ∪ V` would give `y ≿ a` and `a ≿ x`, hence `y ≿ x` by transitivity,
  -- contradicting `x ≻ y`.
  have hcover : (Set.univ : Set ↥X) ⊆ U ∪ V := by
    intro a _
    simp only [Set.mem_union, hU, hV, Set.mem_setOf_eq]
    by_contra hc
    push Not at hc
    obtain ⟨hya, hax⟩ := hc
    exact hxy.2 (w.trans y a x hya hax)
  -- Connectedness forces the whole space into `U` or into `V`; either way `refl` breaks it.
  rcases IsPreconnected.subset_or_subset hUopen hVopen hdisj hcover isPreconnected_univ with
    hall | hall
  · have hy : y ∈ U := hall (Set.mem_univ y)
    rw [hU, Set.mem_setOf_eq] at hy
    exact hy (w.refl y)
  · have hx : x ∈ V := hall (Set.mem_univ x)
    rw [hV, Set.mem_setOf_eq] at hx
    exact hx (w.refl x)

/-- *Auxiliary / internal lemma — Lemma 2 (Lecture 2, p. 19). Not a book item;
internal to `L02-P1`; not registered in `book-reference.md` (CLAUDE.md §2.8).*

`E` is the set of `≿`-maxima and `≿`-minima of `X` (given as the set `E : Set ↥X` with
its defining equation `hE`). Let `Y` be dense **in `X − E`** (rendered
`hYd : Eᶜ ⊆ closure Y`, closure in `↥X`: every open set of `↥X` that meets `Eᶜ`
contains an element of `Y` — for a `Y ⊆ Eᶜ` this is exactly the book's p. 18 relative
density, "every nonempty open subset of `X − E` contains an element of `Y`", though
`Y ⊆ Eᶜ` itself is not needed and hence not assumed here). Then for all `x, y ∈ X`
with `x ≻ y` there is a `z ∈ Y` strictly between: `x ≻ z ≻ y`. The book's proof:
Lemma 1 gives a strict intermediate `z' ∈ X`; C1-continuity gives a nonempty open
"strictly between" set around `z'`; that set avoids `E` (an element strictly between
two others is neither a `≿`-maximum nor a `≿`-minimum), so the density of `Y` in
`X − E` puts an element of `Y` in it.

**Design note — density in `X − E`, not the book's literal "dense in `X`".** The book
*states* Lemma 2 as "Let `Y` be dense in `X`", but *applies* it (Lemma 3's proof and
"Completing the Proof", pp. 19–20) to a `Y` that is only "a countable dense set in
`X − E`" — and a `Y ⊆ X − E` dense in all of `X` need not exist (`E` can have
nonempty interior: e.g. `X = [0,1]` with `≿` induced by a continuous utility constant
on `[0,¼]` and on `[¾,1]`), so the literal form cannot serve the book's own proof. The
lemma is therefore stated in the applied form, under the **weaker** density hypothesis
`Eᶜ ⊆ closure Y`; the book's literal form is the special case `closure Y = univ`
(a `Y` dense in `X` satisfies `Eᶜ ⊆ Set.univ = closure Y`), so no generality claimed
by the book is lost. `≻` is `w.Strict`; the continuity hypothesis is C1
(`w.Continuous`, `L02-D3`); the connectedness of `X` is in force because Lemma 2's
proof invokes Lemma 1. -/
theorem debreu_lemma2_exists_strict_between_dense (w : WeakPreference ↥X)
    (hconn : IsPreconnected X) (hcont : w.Continuous)
    (E : Set ↥X) (hE : E = {a | (∀ b, w.rel b a) ∨ (∀ b, w.rel a b)})
    (Y : Set ↥X) (hYd : Eᶜ ⊆ closure Y)
    (x y : ↥X) (hxy : w.Strict x y) :
    ∃ z ∈ Y, w.Strict x z ∧ w.Strict z y := by
  -- Lemma 1 (connectedness) supplies a strict intermediate `z' ∈ X`.
  obtain ⟨z', hxz', hz'y⟩ := debreu_lemma1_exists_strict_between w hconn hcont x y hxy
  -- The "strictly between" set `{a | x ≻ a} ∩ {a | a ≻ y}` (bridge-rendered) is open by C1.
  have hSopen : IsOpen ({a : ↥X | ¬ w.rel a x} ∩ {a : ↥X | ¬ w.rel y a}) :=
    (isOpen_strict_lt w hcont x).inter (isOpen_strict_gt w hcont y)
  -- A strictly-between point is neither a `≿`-minimum (it beats `y`) nor a
  -- `≿`-maximum (`x` beats it), so it lies in `Eᶜ` — hence in `closure Y`.
  have hz'E : z' ∈ Eᶜ := by
    simp only [Set.mem_compl_iff, hE, Set.mem_setOf_eq, not_or]
    exact ⟨fun hmin => hz'y.2 (hmin y), fun hmax => hxz'.2 (hmax x)⟩
  -- The open strictly-between set contains `z' ∈ closure Y`, so it meets `Y`.
  obtain ⟨z, hzS, hzY⟩ := mem_closure_iff.mp (hYd hz'E) _ hSopen ⟨hxz'.2, hz'y.2⟩
  exact ⟨z, hzY, (strict_iff_not_rel w x z).mpr hzS.1, (strict_iff_not_rel w z y).mpr hzS.2⟩

/-- *Auxiliary / internal lemma — Lemma 3 (Lecture 2, p. 19). Not a book item;
internal to `L02-P1`; not registered in `book-reference.md` (CLAUDE.md §2.8).*

`E` is the set of `≿`-maxima and `≿`-minima of `X` (given to the lemma as the set
`E : Set ↥X` with its defining equation `hE`). Let `Y` be a countable dense set **in
`X − E`** — the book's "Let `Y` be a countable dense set in `X − E`" (rendered:
`Y : Set ↥X`, `Y ⊆ Eᶜ`, `Y.Countable`, and `Eᶜ ⊆ closure Y`; with `Y ⊆ Eᶜ` the last
is exactly density in `X − E` — see Lemma 2's design note on this rendering) — and let
some strict pair `x ≻ y` exist (the nontrivial case — the total-indifference case is
disposed of separately, by a constant `U`, in the main proof; without a strict pair `Y`
could be empty and the dense-range conclusion below false). Then `≿` restricted to `Y`
has a utility representation `u : ↥X → ℝ`: on `Y` it represents `≿`, takes values in
the open interval `(0,1)`, and its **range on `Y` is dense in `(0,1)`** — every
nonempty open interval `(c,d) ⊆ [0,1]` contains an attained value `u a` with `a ∈ Y`.

**Design note — dense range, not the book's dyadic range.** The book's Lemma 3
constructs `u` with range *exactly the dyadic fractions `k/2ˡ` in `(0,1)`*, and
immediately remarks "note that this set is dense in `(0,1)`" — density is the only
property of the range the rest of the proof (the p. 20 "Completing the Proof" step)
uses; the dyadic *form* is a device of the book's inductive construction, not
load-bearing. Being internal scaffolding rather than a registered book item, the lemma
is stated by the property used — which the book's own construction delivers, since the
dyadics in `(0,1)` are dense in `(0,1)`. `≻` is `w.Strict`; the continuity hypothesis
is C1; `X` connected is in force (Lemma 3's proof uses Lemma 2). -/
theorem debreu_lemma3_exists_dense_representation (w : WeakPreference ↥X)
    (hconn : IsPreconnected X) (hcont : w.Continuous)
    (E : Set ↥X) (hE : E = {a | (∀ b, w.rel b a) ∨ (∀ b, w.rel a b)})
    (Y : Set ↥X) (hYsub : Y ⊆ Eᶜ) (hYc : Y.Countable) (hYd : Eᶜ ⊆ closure Y)
    (x y : ↥X) (hxy : w.Strict x y) :
    ∃ u : ↥X → ℝ,
      (∀ a ∈ Y, ∀ b ∈ Y, w.rel a b ↔ u a ≥ u b) ∧
      (∀ a ∈ Y, u a ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ c d : ℝ, 0 ≤ c → d ≤ 1 → c < d → ∃ a ∈ Y, u a ∈ Set.Ioo c d) := by
  classical
  -- Restrict `≿` to the subtype `↥Y`, flipped into a local `≤` (more preferred = larger),
  -- and quotient by indifference: a countable linear order.
  letI : Preorder ↥Y :=
    { le := fun a b => w.rel b.1 a.1
      le_refl := fun a => w.refl a.1
      le_trans := fun a b c hab hbc => w.trans c.1 b.1 a.1 hbc hab }
  haveI : @Std.Total ↥Y (· ≤ ·) := by
    refine ⟨fun a b => ?_⟩
    by_cases hab : a.1 = b.1
    · exact Or.inl (by change w.rel b.1 a.1; rw [hab]; exact w.refl b.1)
    · rcases w.complete a.1 b.1 hab with h | h
      · exact Or.inr h
      · exact Or.inl h
  haveI : Countable ↥Y := hYc.to_subtype
  haveI : Countable (Antisymmetrization ↥Y (· ≤ ·)) :=
    Function.Surjective.countable (f := toAntisymmetrization (· ≤ ·)) Quot.mk_surjective
  -- `<` on `↥Y` is the strict preference, flipped: `p < q ↔ q.1 ≻ p.1`.
  have hltiff : ∀ p q : ↥Y, p < q ↔ w.Strict q.1 p.1 := fun p q => Iff.rfl
  -- Every element of `Y` avoids `E`: it has a strictly better and a strictly worse
  -- element (unpacked from `Y ⊆ Eᶜ`), so the quotient has no top and no bottom;
  -- Lemma 2 also makes it densely ordered, and the strict pair makes it nonempty.
  have hnotE : ∀ p : ↥Y, (∃ b, ¬ w.rel b p.1) ∧ (∃ b, ¬ w.rel p.1 b) := by
    intro p
    have hp : p.1 ∉ E := hYsub p.2
    rw [hE] at hp
    simp only [Set.mem_setOf_eq, not_or] at hp
    push Not at hp
    exact hp
  haveI : Nonempty (Antisymmetrization ↥Y (· ≤ ·)) := by
    obtain ⟨z, hzY, -, -⟩ :=
      debreu_lemma2_exists_strict_between_dense w hconn hcont E hE Y hYd x y hxy
    exact ⟨toAntisymmetrization (· ≤ ·) (⟨z, hzY⟩ : ↥Y)⟩
  haveI : DenselyOrdered (Antisymmetrization ↥Y (· ≤ ·)) := by
    constructor
    intro p q hpq
    obtain ⟨a, rfl⟩ := Quotient.exists_rep p
    obtain ⟨b, rfl⟩ := Quotient.exists_rep q
    have hab : w.Strict b.1 a.1 := (hltiff a b).mp hpq
    obtain ⟨z, hzY, hbz, hza⟩ :=
      debreu_lemma2_exists_strict_between_dense w hconn hcont E hE Y hYd b.1 a.1 hab
    refine ⟨toAntisymmetrization (· ≤ ·) (⟨z, hzY⟩ : ↥Y), ?_, ?_⟩
    · exact toAntisymmetrization_lt_toAntisymmetrization_iff.mpr
        ((hltiff a ⟨z, hzY⟩).mpr hza)
    · exact toAntisymmetrization_lt_toAntisymmetrization_iff.mpr
        ((hltiff ⟨z, hzY⟩ b).mpr hbz)
  haveI : NoMinOrder (Antisymmetrization ↥Y (· ≤ ·)) := by
    constructor
    intro p
    obtain ⟨a, rfl⟩ := Quotient.exists_rep p
    obtain ⟨b, hb⟩ := (hnotE a).1
    have hab : w.Strict a.1 b := (strict_iff_not_rel w a.1 b).mpr hb
    obtain ⟨z, hzY, haz, -⟩ :=
      debreu_lemma2_exists_strict_between_dense w hconn hcont E hE Y hYd a.1 b hab
    exact ⟨toAntisymmetrization (· ≤ ·) (⟨z, hzY⟩ : ↥Y),
      toAntisymmetrization_lt_toAntisymmetrization_iff.mpr
        ((hltiff ⟨z, hzY⟩ a).mpr haz)⟩
  haveI : NoMaxOrder (Antisymmetrization ↥Y (· ≤ ·)) := by
    constructor
    intro p
    obtain ⟨a, rfl⟩ := Quotient.exists_rep p
    obtain ⟨b, hb⟩ := (hnotE a).2
    have hba : w.Strict b a.1 := (strict_iff_not_rel w b a.1).mpr hb
    obtain ⟨z, hzY, -, hza⟩ :=
      debreu_lemma2_exists_strict_between_dense w hconn hcont E hE Y hYd b a.1 hba
    exact ⟨toAntisymmetrization (· ≤ ·) (⟨z, hzY⟩ : ↥Y),
      toAntisymmetrization_lt_toAntisymmetrization_iff.mpr
        ((hltiff a ⟨z, hzY⟩).mpr hza)⟩
  -- Cantor's isomorphism theorem: the quotient is order-isomorphic to `ℚ ∩ (0,1)`.
  haveI : Nonempty ↥(Set.Ioo (0:ℚ) 1) := ⟨⟨1/2, by norm_num⟩⟩
  obtain ⟨e⟩ := Order.iso_of_countable_dense
    (α := Antisymmetrization ↥Y (· ≤ ·)) (β := ↥(Set.Ioo (0:ℚ) 1))
  refine ⟨fun a => if h : a ∈ Y
    then ((e (toAntisymmetrization (· ≤ ·) (⟨a, h⟩ : ↥Y)) : ℚ) : ℝ) else 0, ?_, ?_, ?_⟩
  · -- representation on Y
    intro a ha b hb
    simp only [dif_pos ha, dif_pos hb]
    rw [ge_iff_le, Rat.cast_le, Subtype.coe_le_coe, e.le_iff_le,
      toAntisymmetrization_le_toAntisymmetrization_iff]
    exact Iff.rfl
  · -- values in (0,1)
    intro a ha
    simp only [dif_pos ha]
    have hmem := (e (toAntisymmetrization (· ≤ ·) (⟨a, ha⟩ : ↥Y))).2
    rw [Set.mem_Ioo] at hmem ⊢
    exact ⟨by exact_mod_cast hmem.1, by exact_mod_cast hmem.2⟩
  · -- range dense in (0,1): every (c,d) ⊆ [0,1] contains an attained rational value
    intro c d hc hd hcd
    obtain ⟨q, hcq, hqd⟩ := exists_rat_btwn hcd
    have hq01 : q ∈ Set.Ioo (0:ℚ) 1 := by
      rw [Set.mem_Ioo]
      constructor
      · exact_mod_cast lt_of_le_of_lt hc hcq
      · exact_mod_cast lt_of_lt_of_le hqd hd
    obtain ⟨zz, hzz⟩ := Quotient.exists_rep (e.symm ⟨q, hq01⟩)
    obtain ⟨z, hzY⟩ := zz
    refine ⟨z, hzY, ?_⟩
    have he : e (toAntisymmetrization (· ≤ ·) (⟨z, hzY⟩ : ↥Y)) = ⟨q, hq01⟩ := by
      have h' : toAntisymmetrization (· ≤ ·) (⟨z, hzY⟩ : ↥Y) = e.symm ⟨q, hq01⟩ := hzz
      rw [h', OrderIso.apply_symm_apply]
    have he' : (e (toAntisymmetrization (· ≤ ·) (⟨z, hzY⟩ : ↥Y)) : ℚ) = q := by rw [he]
    simp only [dif_pos hzY, he']
    rw [Set.mem_Ioo]
    exact ⟨hcq, hqd⟩

/-- *Auxiliary / internal lemma — a bound for the extension's `sup`. Not a book item;
internal to `L02-P1` (a step of `debreu_extend_representation`); not registered in
`book-reference.md` (CLAUDE.md §2.8).* All values `u` attains on `{z ∈ Y | x ≿ z}` lie
in `(0,1)`, so the sup is `≤ 1` (`Real.sSup_le` handles the empty set via `0 ≤ 1`). -/
theorem debreu_aux_sSup_le_one (w : WeakPreference ↥X) (Y : Set ↥X) (u : ↥X → ℝ)
    (hu_mem : ∀ a ∈ Y, u a ∈ Set.Ioo (0 : ℝ) 1) (x : ↥X) :
    sSup (u '' {z | z ∈ Y ∧ w.rel x z}) ≤ 1 := by
  refine Real.sSup_le ?_ zero_le_one
  rintro v ⟨z, hz, rfl⟩
  exact (hu_mem z hz.1).2.le

/-- *Auxiliary / internal lemma — a bound for the extension's `sup`. Not a book item;
internal to `L02-P1`; not registered in `book-reference.md` (CLAUDE.md §2.8).* The sup
is `≥ 0` — on a nonempty set because `u`'s values are positive, on the empty set (the
book's minima, value `0`) because `Real.sSup_empty : sSup ∅ = 0`. -/
theorem debreu_aux_sSup_nonneg (w : WeakPreference ↥X) (Y : Set ↥X) (u : ↥X → ℝ)
    (hu_mem : ∀ a ∈ Y, u a ∈ Set.Ioo (0 : ℝ) 1) (x : ↥X) :
    0 ≤ sSup (u '' {z | z ∈ Y ∧ w.rel x z}) := by
  refine Real.sSup_nonneg ?_
  rintro v ⟨z, hz, rfl⟩
  exact (hu_mem z hz.1).1.le

/-- *Auxiliary / internal lemma — the extension's `sup` from below. Not a book item;
internal to `L02-P1`; not registered in `book-reference.md` (CLAUDE.md §2.8).* If
`y₁ ∈ Y` and `x ≿ y₁`, the attained value `u y₁` bounds the sup from below
(`le_csSup`; the set is bounded above by `1`). -/
theorem debreu_aux_le_sSup (w : WeakPreference ↥X) (Y : Set ↥X) (u : ↥X → ℝ)
    (hu_mem : ∀ a ∈ Y, u a ∈ Set.Ioo (0 : ℝ) 1) {x y₁ : ↥X}
    (hy₁ : y₁ ∈ Y) (h : w.rel x y₁) :
    u y₁ ≤ sSup (u '' {z | z ∈ Y ∧ w.rel x z}) := by
  refine le_csSup ⟨1, ?_⟩ ⟨y₁, ⟨hy₁, h⟩, rfl⟩
  rintro v ⟨z, hz, rfl⟩
  exact (hu_mem z hz.1).2.le

/-- *Auxiliary / internal lemma — the extension's `sup` from above. Not a book item;
internal to `L02-P1`; not registered in `book-reference.md` (CLAUDE.md §2.8).* If
`y₂ ∈ Y` and `y₂ ≿ x`, then `u y₂` bounds the sup from above: every `z ∈ Y` with
`x ≿ z` has `y₂ ≿ z` by transitivity, so `u y₂ ≥ u z` by the representation on `Y`. -/
theorem debreu_aux_sSup_le (w : WeakPreference ↥X) (Y : Set ↥X) (u : ↥X → ℝ)
    (hu_rep : ∀ a ∈ Y, ∀ b ∈ Y, w.rel a b ↔ u a ≥ u b)
    (hu_mem : ∀ a ∈ Y, u a ∈ Set.Ioo (0 : ℝ) 1) {x y₂ : ↥X}
    (hy₂ : y₂ ∈ Y) (h : w.rel y₂ x) :
    sSup (u '' {z | z ∈ Y ∧ w.rel x z}) ≤ u y₂ := by
  refine Real.sSup_le ?_ (hu_mem y₂ hy₂).1.le
  rintro v ⟨z, hz, rfl⟩
  exact (hu_rep y₂ hy₂ z hz.1).mp (w.trans y₂ x z h hz.2)

/-- *Auxiliary / internal lemma — the book's "thus `x ≻ y₁`" (p. 20). Not a book item;
internal to `L02-P1`; not registered in `book-reference.md` (CLAUDE.md §2.8).* If
`y₁ ∈ Y` attains a value strictly below the sup at `x`, then `x ≻ y₁`: some `z ∈ Y`
with `x ≿ z` has `u z > u y₁` (`exists_lt_of_lt_csSup`), hence `z ≻ y₁` on `Y`, and
`x ≿ z ≻ y₁` gives `x ≻ y₁`. -/
theorem debreu_aux_strict_of_lt_sSup (w : WeakPreference ↥X) (Y : Set ↥X) (u : ↥X → ℝ)
    (hu_rep : ∀ a ∈ Y, ∀ b ∈ Y, w.rel a b ↔ u a ≥ u b)
    (hu_mem : ∀ a ∈ Y, u a ∈ Set.Ioo (0 : ℝ) 1) {x y₁ : ↥X}
    (hy₁ : y₁ ∈ Y) (h : u y₁ < sSup (u '' {z | z ∈ Y ∧ w.rel x z})) :
    w.Strict x y₁ := by
  have hne : (u '' {z | z ∈ Y ∧ w.rel x z}).Nonempty := by
    rcases Set.eq_empty_or_nonempty (u '' {z | z ∈ Y ∧ w.rel x z}) with he | hne
    · exfalso
      rw [he, Real.sSup_empty] at h
      exact absurd ((hu_mem y₁ hy₁).1.trans h) (lt_irrefl 0)
    · exact hne
  obtain ⟨v, ⟨z, hz, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne h
  have hzy₁ : w.rel z y₁ := (hu_rep z hz.1 y₁ hy₁).mpr hlt.le
  refine ⟨w.trans x z y₁ hz.2 hzy₁, fun hy₁x => ?_⟩
  exact absurd ((hu_rep y₁ hy₁ z hz.1).mp (w.trans y₁ x z hy₁x hz.2)) (not_le.mpr hlt)

/-- *Auxiliary / internal lemma — the book's "thus `y₂ ≻ x`" (p. 20). Not a book item;
internal to `L02-P1`; not registered in `book-reference.md` (CLAUDE.md §2.8).* If
`y₂ ∈ Y` attains a value strictly above the sup at `x`, then `y₂ ≻ x`: were `x ≿ y₂`,
the value `u y₂` would itself be in the sup's set, forcing `u y₂ ≤ sup`. -/
theorem debreu_aux_strict_of_sSup_lt (w : WeakPreference ↥X) (Y : Set ↥X) (u : ↥X → ℝ)
    (hu_mem : ∀ a ∈ Y, u a ∈ Set.Ioo (0 : ℝ) 1) {x y₂ : ↥X}
    (hy₂ : y₂ ∈ Y) (h : sSup (u '' {z | z ∈ Y ∧ w.rel x z}) < u y₂) :
    w.Strict y₂ x := by
  refine (strict_iff_not_rel w y₂ x).mpr fun hxy₂ => ?_
  exact absurd (debreu_aux_le_sSup w Y u hu_mem hy₂ hxy₂) (not_le.mpr h)

/-- *Auxiliary / internal lemma — monotonicity of the extension's `sup`. Not a book
item; internal to `L02-P1`; not registered in `book-reference.md` (CLAUDE.md §2.8).*
If `x ≿ y` then the sup at `y` is at most the sup at `x` (the `y`-set is contained in
the `x`-set by transitivity; the empty case is `sSup ∅ = 0 ≤ sup`). This is the `⇒`
half of the extension's representation property. -/
theorem debreu_aux_sSup_mono (w : WeakPreference ↥X) (Y : Set ↥X) (u : ↥X → ℝ)
    (hu_mem : ∀ a ∈ Y, u a ∈ Set.Ioo (0 : ℝ) 1) {x y : ↥X} (h : w.rel x y) :
    sSup (u '' {z | z ∈ Y ∧ w.rel y z}) ≤ sSup (u '' {z | z ∈ Y ∧ w.rel x z}) := by
  rcases Set.eq_empty_or_nonempty {z | z ∈ Y ∧ w.rel y z} with he | hne
  · rw [he, Set.image_empty, Real.sSup_empty]
    exact debreu_aux_sSup_nonneg w Y u hu_mem x
  · refine csSup_le_csSup ⟨1, ?_⟩ (hne.image u) (Set.image_mono ?_)
    · rintro v ⟨z, hz, rfl⟩
      exact (hu_mem z hz.1).2.le
    · rintro z ⟨hzY, hyz⟩
      exact ⟨hzY, w.trans x y z h hyz⟩

/-- *Auxiliary / internal lemma — "Completing the Proof" (Lecture 2, p. 20). Not a book
item; internal to `L02-P1`; not registered in `book-reference.md` (CLAUDE.md §2.8).*

Given a `u : ↥X → ℝ` as supplied by Lemma 3 on a `Y ⊆ X − E` dense **in `X − E`**
(rendered `hYsub : Y ⊆ Eᶜ` and `hYd : Eᶜ ⊆ closure Y` — see Lemma 2's design note on
this rendering) — on `Y` it
represents `≿`, takes values in `(0,1)`, and has range dense in `(0,1)` — there is a
`U : ↥X → ℝ` that is a *continuous representation* of `≿` on all of `X`. The book's
construction: assign `1` to maxima and `0` to minima (`E`), and
`U(x) = sup { u y | x ≿ y, y ∈ Y }` for `x ∉ E`; this `U` represents `≿` (via Lemma 2)
and is continuous (the book's ε-argument at `x`: the dense range supplies *attained*
values `u(y₁), u(y₂)` with `U(x) − ε < u(y₁) < U(x) < u(y₂) < U(x) + ε`, hence
`y₂ ≻ x ≻ y₁`, and C1 applied twice supplies a ball around `x` lying between `y₁` and
`y₂` in preference, whose `U`-values therefore stay within `ε` of `U(x)`). The
conclusion — the existence of a `U` with the Proposition's two conjuncts — is exactly
what the `sup`-construction produces.

**Design notes.** (1) The hypotheses on `u` are exactly Lemma 3's conclusion in its
dense-range form (see Lemma 3's design note): the book phrases them via the dyadic
range, of which only density in `(0,1)` is used by this step. (2) `Y.Countable` is
deliberately **not** a hypothesis: countability drives the construction of `u` inside
Lemma 3, but no part of this extension step — the `sup`, the representation argument,
the ε-argument — uses it, and an unused premise would misstate what the step needs.
`≻` is `w.Strict`; the continuity hypothesis is C1; `X` connected is in force (this
step invokes Lemma 2). -/
theorem debreu_extend_representation (w : WeakPreference ↥X)
    (hconn : IsPreconnected X) (hcont : w.Continuous)
    (E : Set ↥X) (hE : E = {a | (∀ b, w.rel b a) ∨ (∀ b, w.rel a b)})
    (Y : Set ↥X) (hYsub : Y ⊆ Eᶜ) (hYd : Eᶜ ⊆ closure Y)
    (u : ↥X → ℝ)
    (hu_rep : ∀ a ∈ Y, ∀ b ∈ Y, w.rel a b ↔ u a ≥ u b)
    (hu_mem : ∀ a ∈ Y, u a ∈ Set.Ioo (0 : ℝ) 1)
    (hu_dense : ∀ c d : ℝ, 0 ≤ c → d ≤ 1 → c < d → ∃ a ∈ Y, u a ∈ Set.Ioo c d) :
    ∃ U : ↥X → ℝ, Represents w U ∧ Continuous U := by
  classical
  -- The book's extension: `U x = sup { u z | z ∈ Y, x ≿ z }`. On a minimum the set is
  -- empty and `Real.sSup_empty` gives the book's value 0; on a maximum the sup is the
  -- book's value 1; no case split is needed in the definition.
  refine ⟨fun x => sSup (u '' {z | z ∈ Y ∧ w.rel x z}), fun x y => ?_, ?_⟩
  · -- `U` represents `≿` (book p. 20, via Lemma 2)
    change w.rel x y ↔
      sSup (u '' {z | z ∈ Y ∧ w.rel x z}) ≥ sSup (u '' {z | z ∈ Y ∧ w.rel y z})
    constructor
    · intro hxy
      exact debreu_aux_sSup_mono w Y u hu_mem hxy
    · intro hge
      by_contra hxy
      have hyx : w.Strict y x := (strict_iff_not_rel w y x).mpr hxy
      obtain ⟨z₁, hz₁Y, hyz₁, hz₁x⟩ :=
        debreu_lemma2_exists_strict_between_dense w hconn hcont E hE Y hYd y x hyx
      obtain ⟨z₂, hz₂Y, hyz₂, hz₂z₁⟩ :=
        debreu_lemma2_exists_strict_between_dense w hconn hcont E hE Y hYd y z₁ hyz₁
      have h1 : sSup (u '' {z | z ∈ Y ∧ w.rel x z}) ≤ u z₁ :=
        debreu_aux_sSup_le w Y u hu_rep hu_mem hz₁Y hz₁x.1
      have h2 : u z₁ < u z₂ :=
        not_le.mp fun hge' => hz₂z₁.2 ((hu_rep z₁ hz₁Y z₂ hz₂Y).mpr hge')
      have h3 : u z₂ ≤ sSup (u '' {z | z ∈ Y ∧ w.rel y z}) :=
        debreu_aux_le_sSup w Y u hu_mem hz₂Y hyz₂.1
      linarith
  · -- `U` is continuous (book p. 20: ε-sandwich via the dense range and C1)
    rw [Metric.continuous_iff']
    intro x ε hε
    by_cases hmax : ∀ b, w.rel x b
    · -- `x` is a ≿-maximum: one-sided argument from below 1
      obtain ⟨y₁, hy₁Y, hy₁m⟩ := hu_dense (max (1 - ε) 0) 1 (le_max_right _ _) le_rfl
        (max_lt (by linarith) one_pos)
      have hy₁x : ¬ w.rel y₁ x := fun hy₁x => hYsub hy₁Y (by
        rw [hE]; exact Or.inr fun b => w.trans y₁ x b hy₁x (hmax b))
      filter_upwards [(isOpen_strict_gt w hcont y₁).mem_nhds hy₁x] with a ha
      have haS : w.Strict a y₁ := (strict_iff_not_rel w a y₁).mpr ha
      have h1 : u y₁ ≤ sSup (u '' {z | z ∈ Y ∧ w.rel a z}) :=
        debreu_aux_le_sSup w Y u hu_mem hy₁Y haS.1
      have h2 : sSup (u '' {z | z ∈ Y ∧ w.rel a z}) ≤ 1 :=
        debreu_aux_sSup_le_one w Y u hu_mem a
      have h3 : u y₁ ≤ sSup (u '' {z | z ∈ Y ∧ w.rel x z}) :=
        debreu_aux_le_sSup w Y u hu_mem hy₁Y (hmax y₁)
      have h4 : sSup (u '' {z | z ∈ Y ∧ w.rel x z}) ≤ 1 :=
        debreu_aux_sSup_le_one w Y u hu_mem x
      have h5 : (1 : ℝ) - ε < u y₁ := lt_of_le_of_lt (le_max_left _ _) hy₁m.1
      simp only [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith
    · by_cases hmin : ∀ b, w.rel b x
      · -- `x` is a ≿-minimum: one-sided argument from above 0
        obtain ⟨y₂, hy₂Y, hy₂m⟩ := hu_dense 0 (min ε 1) le_rfl (min_le_right _ _)
          (lt_min hε one_pos)
        have hxy₂ : ¬ w.rel x y₂ := fun hxy₂ => hYsub hy₂Y (by
          rw [hE]; exact Or.inl fun b => w.trans b x y₂ (hmin b) hxy₂)
        filter_upwards [(isOpen_strict_lt w hcont y₂).mem_nhds hxy₂] with a ha
        have haS : w.Strict y₂ a := (strict_iff_not_rel w y₂ a).mpr ha
        have h1 : sSup (u '' {z | z ∈ Y ∧ w.rel a z}) ≤ u y₂ :=
          debreu_aux_sSup_le w Y u hu_rep hu_mem hy₂Y haS.1
        have h2 : 0 ≤ sSup (u '' {z | z ∈ Y ∧ w.rel a z}) :=
          debreu_aux_sSup_nonneg w Y u hu_mem a
        have h3 : sSup (u '' {z | z ∈ Y ∧ w.rel x z}) ≤ u y₂ :=
          debreu_aux_sSup_le w Y u hu_rep hu_mem hy₂Y (hmin y₂)
        have h4 : 0 ≤ sSup (u '' {z | z ∈ Y ∧ w.rel x z}) :=
          debreu_aux_sSup_nonneg w Y u hu_mem x
        have h5 : u y₂ < ε := lt_of_lt_of_le hy₂m.2 (min_le_left _ _)
        simp only [Real.dist_eq, abs_sub_lt_iff]
        constructor <;> linarith
      · -- `x ∉ E`: the book's two-sided ε-sandwich
        push Not at hmax hmin
        obtain ⟨b₁, hb₁⟩ := hmax
        obtain ⟨b₂, hb₂⟩ := hmin
        have hbx : w.Strict b₁ x := (strict_iff_not_rel w b₁ x).mpr hb₁
        have hxb : w.Strict x b₂ := (strict_iff_not_rel w x b₂).mpr hb₂
        -- 0 < U x < 1, via Lemma 2 on both sides
        obtain ⟨z₁, hz₁Y, -, hz₁x⟩ :=
          debreu_lemma2_exists_strict_between_dense w hconn hcont E hE Y hYd b₁ x hbx
        obtain ⟨z₂, hz₂Y, hxz₂, -⟩ :=
          debreu_lemma2_exists_strict_between_dense w hconn hcont E hE Y hYd x b₂ hxb
        have hUlt1 : sSup (u '' {z | z ∈ Y ∧ w.rel x z}) < 1 :=
          lt_of_le_of_lt (debreu_aux_sSup_le w Y u hu_rep hu_mem hz₁Y hz₁x.1)
            (hu_mem z₁ hz₁Y).2
        have hUgt0 : 0 < sSup (u '' {z | z ∈ Y ∧ w.rel x z}) :=
          lt_of_lt_of_le (hu_mem z₂ hz₂Y).1
            (debreu_aux_le_sSup w Y u hu_mem hz₂Y hxz₂.1)
        -- attained values within ε on each side of U x
        obtain ⟨y₁, hy₁Y, hy₁m⟩ := hu_dense
          (max (sSup (u '' {z | z ∈ Y ∧ w.rel x z}) - ε) 0)
          (sSup (u '' {z | z ∈ Y ∧ w.rel x z}))
          (le_max_right _ _) hUlt1.le (max_lt (by linarith) hUgt0)
        obtain ⟨y₂, hy₂Y, hy₂m⟩ := hu_dense
          (sSup (u '' {z | z ∈ Y ∧ w.rel x z}))
          (min (sSup (u '' {z | z ∈ Y ∧ w.rel x z}) + ε) 1)
          hUgt0.le (min_le_right _ _) (lt_min (by linarith) hUlt1)
        have hxy₁ : w.Strict x y₁ :=
          debreu_aux_strict_of_lt_sSup w Y u hu_rep hu_mem hy₁Y hy₁m.2
        have hy₂x : w.Strict y₂ x :=
          debreu_aux_strict_of_sSup_lt w Y u hu_mem hy₂Y hy₂m.1
        have hW : IsOpen ({a : ↥X | ¬ w.rel y₁ a} ∩ {a : ↥X | ¬ w.rel a y₂}) :=
          (isOpen_strict_gt w hcont y₁).inter (isOpen_strict_lt w hcont y₂)
        have hxW : x ∈ {a : ↥X | ¬ w.rel y₁ a} ∩ {a : ↥X | ¬ w.rel a y₂} :=
          ⟨hxy₁.2, hy₂x.2⟩
        filter_upwards [hW.mem_nhds hxW] with a ha
        have hay₁ : w.Strict a y₁ := (strict_iff_not_rel w a y₁).mpr ha.1
        have hy₂a : w.Strict y₂ a := (strict_iff_not_rel w y₂ a).mpr ha.2
        have h1 : u y₁ ≤ sSup (u '' {z | z ∈ Y ∧ w.rel a z}) :=
          debreu_aux_le_sSup w Y u hu_mem hy₁Y hay₁.1
        have h2 : sSup (u '' {z | z ∈ Y ∧ w.rel a z}) ≤ u y₂ :=
          debreu_aux_sSup_le w Y u hu_rep hu_mem hy₂Y hy₂a.1
        have h3 : sSup (u '' {z | z ∈ Y ∧ w.rel x z}) - ε < u y₁ :=
          lt_of_le_of_lt (le_max_left _ _) hy₁m.1
        have h4 : u y₁ < sSup (u '' {z | z ∈ Y ∧ w.rel x z}) := hy₁m.2
        have h5 : sSup (u '' {z | z ∈ Y ∧ w.rel x z}) < u y₂ := hy₂m.1
        have h6 : u y₂ < sSup (u '' {z | z ∈ Y ∧ w.rel x z}) + ε :=
          lt_of_lt_of_le hy₂m.2 (min_le_left _ _)
        simp only [Real.dist_eq, abs_sub_lt_iff]
        constructor <;> linarith

/-!
### Proposition (Debreu) — the file's two first-class main items, `L02-P1a` / `L02-P1b`

The four lemmas above assemble into the Proposition. The Proposition's own signature
does **not** mention `E`, `Y`, or `u` — those are proof machinery (the countable dense
subset of `X − E` exists by the separability of `ℝⁿ` —
`TopologicalSpace.exists_countable_dense`, applied to `X − E` — so it is derived
inside the proof, not a hypothesis). Two versions are stated, one per
hypothesis the book uses:

* `exists_continuous_representation_of_continuous` (`L02-P1b`) — the stronger result under
  the book's "weaker assumption", with `IsPreconnected X`. Declared **first**: the convex
  version reduces to it via `Convex.isPreconnected`, and a depended-on result is declared
  above its user (the within-one-file analogue of CLAUDE.md §3.3).
* `exists_continuous_representation_of_continuous_of_convex` (`L02-P1a`) — the boldface
  Proposition literally, with `Convex ℝ X`.

Each has exactly the hypotheses of its book statement: `X` convex resp. connected, `≿` a
preference (bundled in `WeakPreference ↥X`), `≿` continuous (C1). Neither carries the
other's geometric hypothesis (see the file docstring's connected-vs-convex note). Both
conclude the existence of a continuous representing `U`.
-/

/-- **Proposition (Debreu), connected version** (Lecture 2, p. 18 — the strictly stronger
result under the book's "weaker assumption", ledger `L02-P1b`). Let `≿` be a **continuous**
preference relation on `X`, a **connected** subset of `ℝⁿ`. Then `≿` has a **continuous**
utility representation: there exists `U : ↥X → ℝ` that `Represents w` (for all `x, y`,
`x ≿ y ⟺ U x ≥ U y`) **and** is `Continuous`.

`X` is `X : Set (EuclideanSpace ℝ (Fin n))` (a subset of `ℝⁿ`); `≿` is `w.rel` on the
subtype `↥X` (which carries the Euclidean metric, so C1-continuity and continuity of
`U : ↥X → ℝ` are meaningful); connectedness is `IsPreconnected X` on the ambient set;
continuity of `≿` is C1 (`w.Continuous`, `L02-D3`). The standing preference laws
(reflexivity / completeness / transitivity) come bundled in `WeakPreference ↥X`
(`L01-D2`), the standing meaning of "preference relation".

**Hypothesis `X` connected, not convex.** The book's boldface statement says convex, but
the book proves — and highlights — the result under the strictly weaker `connected`
(`Convex ℝ X → IsPreconnected X`); this version uses the weaker hypothesis and does **not**
also carry convex, so it is genuinely stronger than the convex version
(`exists_continuous_representation_of_continuous_of_convex`, `L02-P1a`). See the file
docstring's connected-vs-convex note. **Continuity of `U` and the existence of `U` are the
conclusion**, never laundered into a hypothesis (CLAUDE.md §2.5): the trivial
total-indifference case (a constant `U`) is handled inside the proof, not assumed away.

The book proves it via Lemmas 1–3 and the "Completing the Proof" step (the auxiliary
lemmas above), on a countable dense `Y ⊆ X − E` supplied by the separability of `ℝⁿ`.
-/
theorem exists_continuous_representation_of_continuous (w : WeakPreference ↥X)
    (hconn : IsPreconnected X) (hcont : w.Continuous) :
    ∃ U : ↥X → ℝ, Represents w U ∧ Continuous U := by
  classical
  by_cases htriv : ∀ a b : ↥X, w.rel a b
  · -- Trivial case (book p. 20): total indifference — a constant `U` represents `≿`
    -- (both sides of the representation iff are always true) and is continuous.
    exact ⟨fun _ => 0, fun a b => iff_of_true (htriv a b) le_rfl, continuous_const⟩
  · -- Nontrivial case: a strict pair exists (completeness via the bridge), so the
    -- internal lemmas apply with `E` the set of maxima/minima and `Y` a countable
    -- dense subset of `X − E` (subspace separability of `ℝⁿ`).
    push Not at htriv
    obtain ⟨a, b, hab⟩ := htriv
    have hstrict : w.Strict b a := (strict_iff_not_rel w b a).mpr hab
    set E : Set ↥X := {c | (∀ d, w.rel d c) ∨ (∀ d, w.rel c d)} with hE
    -- `↥(Eᶜ)` is a subspace of `↥X ⊆ ℝⁿ`, hence separable: it has a countable dense
    -- subset `s`, pushed forward along `Subtype.val` to a `Y ⊆ Eᶜ` with `Eᶜ ⊆ closure Y`.
    obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense ↥(Eᶜ)
    have hYsub : (Subtype.val '' s : Set ↥X) ⊆ Eᶜ := by
      rintro _ ⟨p, -, rfl⟩
      exact p.2
    have hYc : (Subtype.val '' s : Set ↥X).Countable := hsc.image _
    have hYd : Eᶜ ⊆ closure (Subtype.val '' s : Set ↥X) := fun c hc =>
      image_closure_subset_closure_image continuous_subtype_val ⟨⟨c, hc⟩, hsd _, rfl⟩
    -- Lemma 3 supplies the representation on `Y`; the extension step completes it.
    obtain ⟨u, hu_rep, hu_mem, hu_dense⟩ :=
      debreu_lemma3_exists_dense_representation w hconn hcont E hE
        (Subtype.val '' s) hYsub hYc hYd b a hstrict
    exact debreu_extend_representation w hconn hcont E hE
      (Subtype.val '' s) hYsub hYd u hu_rep hu_mem hu_dense

/-- **Proposition (Debreu), convex version** (Lecture 2, p. 18 — the boldface statement,
ledger `L02-P1a`). Let `≿` be a **continuous** preference relation on `X`, a **convex**
subset of `ℝⁿ`. Then `≿` has a **continuous** utility representation: there exists
`U : ↥X → ℝ` that `Represents w` (for all `x, y`, `x ≿ y ⟺ U x ≥ U y`) **and** is
`Continuous`.

This is the book's boldface Proposition transcribed **literally**, with `X` **convex**
(`Convex ℝ X` on the ambient set). Its only geometric hypothesis is convexity — it does
**not** also carry `IsPreconnected X` (that would be a redundant second hypothesis, since
`Convex ℝ X → IsPreconnected X`). The companion connected version
(`exists_continuous_representation_of_continuous`, `L02-P1b`, declared above) states the
strictly stronger result the book also proves under the weaker connected hypothesis; see
the file docstring's connected-vs-convex note for why both are registered and why neither
carries the other's hypothesis.

`X` is `X : Set (EuclideanSpace ℝ (Fin n))` (a subset of `ℝⁿ`); `≿` is `w.rel` on the
subtype `↥X` (which carries the Euclidean metric, so C1-continuity and continuity of
`U : ↥X → ℝ` are meaningful); convexity is `Convex ℝ X` on the ambient set; continuity of
`≿` is C1 (`w.Continuous`, `L02-D3`). The standing preference laws (reflexivity /
completeness / transitivity) come bundled in `WeakPreference ↥X` (`L01-D2`), the standing
meaning of "preference relation".

**Continuity of `U` and the existence of `U` are the conclusion**, never laundered into a
hypothesis (CLAUDE.md §2.5): the trivial total-indifference case (a constant `U`) is handled
inside the proof, not assumed away. The book proves it via Lemmas 1–3 and the "Completing
the Proof" step (the auxiliary lemmas above); the convex proof reaches that shared
connected scaffolding through `Convex.isPreconnected`. -/
theorem exists_continuous_representation_of_continuous_of_convex (w : WeakPreference ↥X)
    (hconv : Convex ℝ X) (hcont : w.Continuous) :
    ∃ U : ↥X → ℝ, Represents w U ∧ Continuous U := by
  -- The convex case reduces to the connected case (declared above) via
  -- `Convex.isPreconnected` — the file's declared design.
  exact exists_continuous_representation_of_continuous w hconv.isPreconnected hcont

end Rubinstein.Lecture02
