/-
Lecture 4 — Consumer Preferences: quasi-linear preferences.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition).

This file formalizes two adjacent subsections of Lecture 4's "Special Classes of
Preferences" — **Quasi-Linear Preferences** (quasi-linear in commodity 1) and
**Quasi-linearity in all commodities** (printed p. 58–60, PDF p. 68–70):

* the **definition** of a preference that is quasi-linear in commodity 1
  (`WeakPreference.IsQuasiLinear`, `L04-D15`, printed p. 58);
* the supporting **Lemma** (`exists_numeraireValue_indiff`, `L04-L1`, printed p. 59):
  under monotonicity, continuity, quasi-linearity, and strong monotonicity in commodity 1,
  every bundle `(0, x₂, …, x_K)` is indifferent to some point `(v, 0, …, 0)` on the first
  commodity axis — the Lemma the book uses to prove the quasi-linear-representation Claim
  (`L04-C9`). Its supporting vocabulary lives here too: the `IsStronglyMonotoneComm1`
  predicate (a **reader-supplied formalization of an undefined book term**), and the
  `zeroFirst` / `firstAxisPoint` bundle helpers;
* the representation **Claim** (`exists_quasiLinear_utility_representation`, `L04-C9`,
  printed p. 58): a monotonic, continuous, quasi-linear, and commodity-1-strongly-monotonic
  preference is represented by a utility function of the form `x₁ + v(x₂, …, x_K)`, with the
  `firstCoord` (the numeraire amount `x₁`) statement vocabulary it needs;
* the **definition** of a preference that is quasi-linear in **all** commodities
  (`WeakPreference.IsQuasiLinearAll`, `L04-D16`, printed p. 60, PDF p. 70), from the separate
  "Quasi-linearity in all commodities" subsection: the conjunction over every commodity `k` of
  the single-commodity condition, with its `k`-th-coordinate shift helper `addToCoord` — the
  generalization of `addToFirst` from commodity 1 (`k = 0`) to an arbitrary commodity
  `k : Fin K`;
* the **all-commodities representation Claim** (`exists_positiveLinear_utility_representation`,
  `L04-C10`, printed p. 60, PDF p. 70): a continuous, strongly monotonic, quasi-linear-in-all-
  commodities preference is represented by a *positive linear* utility `α·x = ∑ₖ αₖxₖ` with
  every `αₖ > 0` (`α·x` = `linearValue α`, the book's p. 56 inner product).

The book's Definition, with its `ε`-range clause, as the printing our file descends from
prints it — **the 2020 printing**, printed p. 55:

> A preference is quasi-linear in commodity 1 (referred to as the "numeraire") if
> `x ≿ y` implies `(x + εe₁) ≿ (y + εe₁)` **(where `e₁ = (1, 0, …, 0)` and ε is a real
> number (see fig. 4.4).**

Our own copy — the 2025 printing — prints that same sentence with the range clause gone
(printed p. 58):

> A preference is quasi-linear in commodity 1 (referred to as the "numeraire") if
> `x ≿ y` implies `(x + εe₁) ≿ (y + εe₁)` where `e₁ = (1, 0, …, 0)` **and ε.**

Both occurrences of the relation are the **weak** `≿` (verified against the rendered
page — the definition text uses the weak glyph in both places, **not** the strict `≻`
of Figure 4.4's caption). The implication is **one-directional** (a single
`x ≿ y ⇒ (x + εe₁) ≿ (y + εe₁)`, *not* an iff), universally quantified over the bundles
`x, y` and the shift `ε`, and `x + εe₁` adds `ε` to the **first coordinate only**.

### The `ε` range — lost by our printing, recovered from the printing our file descends from

**Our own copy — the 2025 printing — prints no range for `ε`:** the sentence ends "… where
`e₁ = (1, 0, …, 0)` and ε." — a period, mid-clause, its grammar incomplete (600-dpi render
of printed p. 58). The clause is carried intact by the
printing our file descends from.

* the **2020 printing**, printed p. 55, prints the clause **intact**: "… `(y + εe₁)`
  **(where `e₁ = (1, 0, …, 0)` and ε is a real number (see fig. 4.4).**" Our page's
  sentence is that sentence with the opening "`(`" and the run "is a real number (see
  fig. 4.4)" gone. Our file descends from that printing rather than from an older one:
  both carry the identical TeX fingerprint (`Creator: BaKoMa TeX 11.40
  27711P1748/166517659`, `Producer: Ariel Rubinstein`), where the 2015-and-earlier files
  were produced by an entirely different toolchain;
* the **2005 first edition** (sha256 `d464dd80…`), printed p. 47, prints an *earlier*,
  now superseded version of the clause — "(where `e₁ = (1, 0, …, 0)` and ε > 0). (See
  fig. 4.4.)" — which the 2018/2020 revision replaced;
* the **sibling definition one page earlier**, printed p. 57, carries exactly the clause
  shape p. 58 is missing — "The preferences ≿ are homothetic if `x ≿ y` implies that
  `tx ≿ ty` **for all t ≥ 0 (see fig. 4.3)**". This warrant needs no second printing.

So the range the book states at this spot is **"ε is a real number"**: `ε` **signed**, the
shift applied wherever it stays inside `X = ℝ^K₊`. That is the range the definition below
renders. Under an earlier printing's superseded `ε > 0` the definition would be the strictly
weaker one-directional condition on nonnegative shifts (`ε > 0` and `ε ≥ 0` define the same
predicate, the `ε = 0` instance being `x ≿ y → x ≿ y`); recovering the range from the
printing our own file descends from — decided by descent, not by headcount — is what fixes
it as the signed one.

A consequence worth stating because it is easy to miss: over a **signed** range the printed
one-way "implies" already **runs backwards**. Applying it at the shifted bundles with `−ε`
turns `x + εe₁ ≿ y + εe₁` back into `x ≿ y`, so the book's notion is a two-way,
translation-invariance condition even though the printed connective is a single implication.
Equivalently, the condition below is the translation-*iff* on nonnegative shifts,
`x ≿ y ↔ (x + εe₁) ≿ (y + εe₁)` for `ε ≥ 0` — the shape in which the same condition is
rendered locally at `K = 2` for Problem Set 4, Problem 2. One condition, two renderings of
it; this file renders the printed shape.

(Two earlier corroborations of the truncation are **withdrawn**, recorded here rather than
quietly dropped: a `pdftotext -bbox` xMax measurement — the "ε." line is paragraph-final, so
a short xMax is expected and proves nothing — and the absence of any "fig. 4.4"
cross-reference in the 2025 text, since "fig. 4.5" is likewise absent while Figure 4.5 is
present and was never truncated.)

Our own copy's sentence stays registered **verbatim and untouched** as the separate record
**`L04-D15-book`**: recovering the clause from another printing does not unprint the damage
in the edition this project formalizes, so both facts are kept on the record — what the
author wrote, and what our copy prints.

### `x + εe₁` is a partial operation on `X`, so the shift carries a domain guard

`X = ℝ^K₊` is not closed under a signed shift: for `ε < −x₁` the tuple `x + εe₁` has a
negative first coordinate and is no bundle at all, while `≿` is a relation on `X` and says
nothing about it. The book's sentence applies `≿` to `x + εe₁` and `y + εe₁`, which
presupposes both lie in `X`; the definition below carries that presupposition explicitly, as
two membership arguments, and asserts the implication exactly where the printed sentence can
assert it. The guard adds no restriction of ours — it is what makes the printed conclusion
denote — and for `ε ≥ 0` it is automatic. Its classification is the `LEAN-ONLY` row of ledger
entry `L04-D15` (a partial-operation / typing need, no mathematical content).

The all-commodities Definition (`IsQuasiLinearAll`, `L04-D16`, printed p. 60) further down
this file reads the same clause at every commodity, with the same signed range and the same
domain guard; its own classification lives in its own ledger entry `L04-D16`.

**Figure 4.4 is a recorded divergence, never a ground.** The definition renders the printed
*sentence*, whose two relations are both the **weak** `≿` (verified on the rendered page);
the figure's in-panel annotation is the **strict** `x ≻ y ⇒ x' ≻ y'`, a different relation and
a different sentence.

The **direction** of the implication is printed on p. 58 — "`x ≿ y` **implies** …", a
one-directional connective — and is rendered as such below; the same connective stands in the
2020 printing at printed p. 55. Only the **range** is missing from our own copy, and it is
recovered above. The per-row mapping is
the ledger entry `L04-D15`, with the printing record `L04-D15-book`.

### Not part of *the definition* (they are the Lemma's / Claim's hypotheses, not the definition's)

The bare quasi-linearity property (`IsQuasiLinear`) carries **no** continuity, monotonicity,
or strong monotonicity condition. The book's Lemma (`L04-L1`, below in this file) and its
very next Claim ("Any monotonic and continuous preference relation that also satisfies strong
monotonicity and quasi-linearity in commodity 1 can be represented by a utility function of
the form `x₁ + v(x₂, …, x_K)`", `L04-C9`) re-add those as *their* hypotheses — separate items,
not part of the `IsQuasiLinear` Definition. Likewise the "parallel indifference curves" /
`x₁ + v(x₂, …, x_K)` remarks around the definition are motivation, not part of it.

This is a Lecture-4 concept file distinct from monotonicity, convexity, continuity, and
homotheticity (its own book subsection, "Quasi-Linear Preferences"), so it lives in its
own file, gathering the quasi-linearity definition with the ε-shift vocabulary it needs
(CLAUDE.md §2.3 — one file per concept), reusing the commodity space `nonnegOrthant` and
the preference world `WeakPreference` defined earlier (§3.1 — grow on demand).

Import narrowly (CLAUDE.md §3.4): `Rubinstein.Lecture04.Monotonicity` supplies
`nonnegOrthant`, `WeakPreference.IsMonotone`, and (transitively) Lecture 1's
`WeakPreference` / `WeakPreference.Strict` / `WeakPreference.Indiff`, together with the
real-arithmetic (`add_nonneg`) used to keep the shifted bundle in the orthant;
`Rubinstein.Lecture04.Continuity` supplies `WeakPreference.IsContinuous` (a hypothesis of
the Lemma below); `Rubinstein.Lecture04.UtilityRepresentation` supplies the three general
`WeakPreference` order-composition and distance helpers
(`aux_not_rel_iff_strict`, `aux_strict_rel`, `aux_self_dist`) reused by the Lemma's proof;
`Rubinstein.Lecture04.AlgebraicLinearOrdering` supplies `linearValue` (`v·x = ∑ₖ vₖxₖ`, the
book's p. 56 inner product) reused to render the `α·x` conclusion of the all-commodities
representation Claim `L04-C10` below — never a bare `import Mathlib`. The dependency runs one
way (CLAUDE.md §3.3): `Monotonicity` (book p. 48–49), `Continuity` (book p. 49),
`AlgebraicLinearOrdering` (book p. 56), and `UtilityRepresentation` (`L04-C1`, book p. 50)
each precede this file (book p. 58–60) and **none of them imports or mentions `QuasiLinear`**,
so the import graph is acyclic.
-/

import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Rubinstein.Lecture04.Monotonicity
import Rubinstein.Lecture04.Continuity
import Rubinstein.Lecture04.UtilityRepresentation
import Rubinstein.Lecture04.AlgebraicLinearOrdering

namespace Rubinstein.Lecture04

open Rubinstein.Lecture01
open Rubinstein.Lecture02

/-!
## The first-coordinate shift `x + εe₁` (shared vocabulary)

The quasi-linearity definition speaks of the bundle `x + εe₁` where `e₁ = (1, 0, …, 0)`:
the bundle equal to `x` in every coordinate except the **first**, where `ε` is added.
Coordinatewise, `(x + εe₁)ₖ = xₖ + ε·(e₁)ₖ`, i.e. `x₁ + ε` at the first coordinate
(index `0`) and `xₖ` unchanged at every other coordinate.

### Why a bespoke operation, and not `x.val + ε • e₁`

The commodity space is modeled as the **`Set`-subtype** `↥(nonnegOrthant K)` of
`Fin K → ℝ` (`L04-D1`). The shift is therefore formed in **two steps**, because over the
book's signed range it is a **partial** operation on `X`:

* `shiftFirst ε x : Fin K → ℝ` is the shifted **tuple**, formed in the ambient space. It is
  always defined, for every real `ε`, and it is what the definition below quantifies over;
* a shifted tuple is a **bundle** only when it lies back in the orthant. For a signed `ε`
  that is a genuine side condition (`x₁ + ε ≥ 0`), so the definition below carries it as an
  explicit membership argument and repackages `⟨shiftFirst ε x, _⟩`; for `ε ≥ 0` it is
  automatic, and `addToFirst ε hε x` is that automatic case packaged once and for all.

The first coordinate is index `0`; we select it by `k.val = 0` (a `Nat` test, decidable
and `K`-general — it needs no `Zero (Fin K)` / `NeZero K` instance, and at `K = 0` there
is simply no coordinate to shift). Both are internal modeling devices — shared statement
vocabulary — not themselves book Definitions, so they are unregistered in the ledger
(CLAUDE.md §2.8). `addToFirst` mirrors `scaleBundle` (`Homothetic.lean`), the analogous
repackaging for the scalar multiple of a bundle.

### Mathlib reuse — the search, and why commodity 1 is written without `Function.update`

**The search and its outcome** (CLAUDE.md §2.1, §7 red line 7). Mathlib does carry the
"one coordinate differs" primitive: `Function.update f a v` is the function equal to `f`
everywhere except at `a`, where it takes the value `v`, and here it costs no instance
beyond the `DecidableEq (Fin K)` that `Fin K` already carries. **Nothing here is declared
Mathlib-absent** — red line 7 forbids declaring Mathlib missing and then defining one's own,
and this primitive is found, not missing. At an **arbitrary** commodity it
applies directly (see § "The `k`-th-coordinate shift `x + εe_k`" below); at commodity 1 it
applies at a **free** `K` too, with no `NeZero K` and no added instance of any kind, since
for `h : 0 < K` the index `⟨0, h⟩` costs nothing:

> `shiftFirst ε x = Function.update x.val ⟨0, h⟩ (x.val ⟨0, h⟩ + ε)`,

and at `K = 0` there is no coordinate to shift at all. So `shiftFirst` is **not** a notion
Mathlib lacks, and nothing here claims it is.

**Why `shiftFirst` is written out anyway — and the warrant for the definition rests on
these two reasons, not on the displayed equation:**

* *Named statement vocabulary* (CLAUDE.md §2.2). `x + εe₁` is the book's own operation,
  quantified over by the Definition below and used throughout this file; naming a composite
  worth reusing is what §2.2 asks for, exactly as `scaleBundle` (`Homothetic.lean`) names
  the scalar multiple of a bundle. `addToFirst` then adds what the ambient primitive has no
  counterpart for at all — an element of `↥(nonnegOrthant K)` carrying its membership
  proof, where `Function.update x.val …` lands in the ambient `Fin K → ℝ`.
* *Presentational, and `K`-general.* The `Nat` test `k.val = 0` needs no index term and no
  case split on `0 < K`, so a single formula serves every `K` — `K = 0` included — and
  unfolds in one step. The alternative must produce an index: either a `0 < K` proof (which
  costs no instance), or, for the **numeral** `(0 : Fin K)`, an `OfNat (Fin K) 0` instance
  that `Fin K` carries only under `NeZero K` — a hypothesis both `L04-D15` and `L04-D16`
  deliberately refuse, `K` being left a free datum with `K = 0` admitted (adding it would be
  an instance the book does not require, CLAUDE.md §7 red line 6).

Neither reason is a mathematical difference: both denote the same tuple, so the registered
Definition's content is the same read either way. **The displayed equation is a recorded
correspondence, not a declaration in this file.** The compiling artifacts behind it were
produced independently by each stage of this item's audit gate, and their provenance is the
tracked audit-log slice `ledger/audit-log/Lecture04.md`, entries `2026-08-03 —
AUDIT-FINDINGS` and `2026-08-03 — AUDIT-VERDICT` of `L04-D15` / `L04-D15-book` / `L04-D16`
on the `F1 REUSE-WARRANT-CONTRADICTED` leg.
-/

/-- The **first-coordinate shift tuple** `x + εe₁` of a bundle `x ∈ ℝ^K₊` by a real `ε`,
in the ambient space `Fin K → ℝ`: equal to `x` in every coordinate except the first
(index `0`), where `ε` is added. Coordinate `k` is `xₖ + ε` if `k = 0` and `xₖ` otherwise.

Defined for **every** real `ε`, including negative ones — which is why it lands in the
ambient tuple space and not in the orthant: for `ε < −x₁` the result has a negative first
coordinate and is no bundle. Whoever uses it as a bundle supplies the membership
(`shiftFirst ε x ∈ nonnegOrthant K`), which is exactly the domain guard the quasi-linearity
Definition below carries. Shared statement vocabulary; not itself a book Definition. -/
def shiftFirst {K : ℕ} (ε : ℝ) (x : ↥(nonnegOrthant K)) : Fin K → ℝ :=
  fun k => if k.val = 0 then x.val k + ε else x.val k

/-- The **first-coordinate shift** `x + εe₁` of a bundle `x ∈ ℝ^K₊` by a nonnegative real
`ε`, as a bundle: the tuple `shiftFirst ε x` together with its orthant membership. For a
nonnegative shift that membership is automatic (`x₁ + ε ≥ 0` when `x₁ ≥ 0`, `ε ≥ 0`; the
other coordinates are unchanged), so it is discharged here.

This is the `ε ≥ 0` special case of the shift, packaged for the many places that only ever
shift upwards; the quasi-linearity Definition itself ranges over the book's **signed** `ε`
and repackages `shiftFirst` under an explicit membership argument instead. Shared statement
vocabulary; not itself a book Definition. -/
def addToFirst {K : ℕ} (ε : ℝ) (hε : 0 ≤ ε)
    (x : ↥(nonnegOrthant K)) : ↥(nonnegOrthant K) :=
  ⟨shiftFirst ε x, fun k => by
    dsimp only [shiftFirst]
    split_ifs
    · exact add_nonneg (x.property k) hε
    · exact x.property k⟩

/-!
## Quasi-linear (in commodity 1) preferences (Lecture 4, printed p. 58, Definition)

The book (printed p. 58, PDF p. 68, § "Special Classes of Preferences" →
"Quasi-Linear Preferences") defines: a preference relation `≿` on the commodity space
`X = ℝ^K₊` is **quasi-linear in commodity 1** iff, for **all** bundles `x, y ∈ X` and
all **real** `ε` — the range clause "ε is a real number", recovered from the 2020
printing our copy descends from; our own copy — the 2025 printing — prints the
sentence with that clause missing (see § "The `ε` range") —

> if `x ≿ y` then `(x + εe₁) ≿ (y + εe₁)`,

where `e₁ = (1, 0, …, 0)`, so `x + εe₁` adds `ε` to the first coordinate only. That is
the condition the definition below renders, range and connective as printed.

This is a **property of a preference relation** (a predicate on `≿`), not a claim to be
proven. The printed connective is a **single one-way implication** — "`x ≿ y`
**implies** `(x + εe₁) ≿ (y + εe₁)`", not an iff — and the definition below renders
exactly that one-way shape. Over the signed range the converse then *follows* from the
printed implication (apply it at the shifted bundles with `−ε`), so the notion so defined
is a two-way, translation-invariance condition; that is a consequence of the book's own
sentence, not an addition to it.

### Encoding

* `≿` is the book's preference relation on `X`, modeled by `WeakPreference
  ↥(nonnegOrthant K)` (Lecture 1 Definition 2, `L01-D2`: reflexive, complete on distinct
  pairs, transitive — the standing "preference relation" assumption, borne by the *type*
  of the input, not an extra hypothesis of this definition; the definiens references only
  `≿` = `w.rel`).
* Both `x ≿ y` (antecedent) and `(x + εe₁) ≿ (y + εe₁)` (conclusion) are the **weak**
  `w.rel`, verified `≿` against the rendered page — the definition text uses the weak glyph
  in both places, **not** the strict `≻` of Figure 4.4's caption.
* The scalar range is the book's: `(ε : ℝ)`, unrestricted — "ε is a real number", the clause
  the 2020 printing our file descends from carries at printed p. 55; our own copy — the 2025
  printing — lost it (see § "The `ε` range"). The 2025 printing's damaged sentence stays registered
  verbatim and untouched as the separate record `L04-D15-book`.
* `x + εe₁` is the coordinatewise first-coordinate shift **tuple** `shiftFirst ε x`
  (see § "The first-coordinate shift"): `xₖ + ε` at index `0`, `xₖ` elsewhere, formed in the
  ambient `Fin K → ℝ`. Over a signed range that tuple need not be a bundle, so the two
  membership arguments `hx`, `hy` repackage it into the orthant subtype — the **domain
  guard** (see § "`x + εe₁` is a partial operation on `X`"). They restrict nothing of the
  book's: they are what makes the printed conclusion denote, and for `ε ≥ 0` they hold
  automatically. Classified `LEAN-ONLY` in ledger entry `L04-D15`.

`K : ℕ` is left a free datum (no `K ≥ 1`): a definition has no conclusion to weaken, so
staying `K`-general is the faithful choice, matching `L04-D1`–`L04-D14`.
-/

/-- **Quasi-linear (in commodity 1) preferences** (Lecture 4, printed p. 58, Definition).
A preference relation `w` (`≿`) on the commodity space `X = ℝ^K₊` is **quasi-linear in
commodity 1** iff, for all bundles `x, y ∈ X` and **every real** `ε` for which both shifted
bundles stay in `X`,

* `x ≿ y → (x + εe₁) ≿ (y + εe₁)`,

where `e₁ = (1, 0, …, 0)` and `x + εe₁ = shiftFirst ε x` adds `ε` to the first coordinate
only. A single one-way implication (no converse), with both relations the **weak** `≿`
(`w.rel`).

**The `ε` range is the book's, recovered.** Our own copy — the 2025 printing — ends the
sentence "… and ε." with the range clause missing; the printing it descends from (the 2020
printing, printed p. 55) prints "and ε **is a real number**" — a signed range, the shift
applied wherever it stays in `X`. The 2025 printing's damaged sentence is kept verbatim and
untouched as the separate record **`L04-D15-book`**; recovering the clause does not unprint
the damage.

**The two membership arguments are a domain guard, not a hypothesis of the book's.** Over a
signed range `x + εe₁` is a *partial* operation on `X = ℝ^K₊` (for `ε < −x₁` it leaves the
orthant, where `≿` says nothing), and the printed sentence applies `≿` to the shifted
bundles, which presupposes they lie in `X`. `hx` and `hy` carry exactly that presupposition;
for `ε ≥ 0` they hold automatically. See ledger `L04-D15` for their classification.

Over the signed range the printed one-way implication yields its own converse — apply it at
the shifted bundles with `−ε` — so this predicate is equally the translation-*iff* on
nonnegative shifts, `x ≿ y ↔ (x + εe₁) ≿ (y + εe₁)` for `ε ≥ 0`.

See the file docstring and ledger `L04-D15` for the rest of the encoding: the recovered
clause and the printing evidence for it, why `x + εe₁` is the `shiftFirst` tuple (the carrier
is a `Set`-subtype), why both relations are the weak `≿`, and why the bare definition
carries no continuity/monotonicity/strong-monotonicity (those belong to the following Claim
`L04-C9`). **Figure 4.4 is a recorded divergence, not a ground:** the definition renders the
printed sentence, whose relations are both the weak `≿`, while the figure's in-panel annotation
is the strict `x ≻ y ⇒ x' ≻ y'`; no row and no reading here rests on the figure. -/
def _root_.Rubinstein.Lecture01.WeakPreference.IsQuasiLinear {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) : Prop :=
  ∀ (x y : ↥(nonnegOrthant K)) (ε : ℝ)
    (hx : shiftFirst ε x ∈ nonnegOrthant K) (hy : shiftFirst ε y ∈ nonnegOrthant K),
    w.rel x y → w.rel ⟨shiftFirst ε x, hx⟩ ⟨shiftFirst ε y, hy⟩

/-- (Internal helper, not a book item.) The **nonnegative-shift instance** of quasi-linearity.
At `ε ≥ 0` the shifted tuple is automatically a bundle, so the Definition's two membership
guards are discharged by `addToFirst` itself and the condition reads
`x ≿ y → (x + εe₁) ≿ (y + εe₁)` on the packaged bundles.

This is an *instance* of `IsQuasiLinear` — the Definition applied at a nonnegative `ε` with the
automatic memberships — not a weaker variant of it: it assumes the Definition and concludes one
of its cases. Most proofs below only ever shift upwards, and this is the form they consume. -/
theorem aux_isQuasiLinear_addToFirst {K : ℕ} {w : WeakPreference ↥(nonnegOrthant K)}
    (hql : w.IsQuasiLinear) (x y : ↥(nonnegOrthant K)) (ε : ℝ) (hε : 0 ≤ ε)
    (hxy : w.rel x y) :
    w.rel (addToFirst ε hε x) (addToFirst ε hε y) :=
  hql x y ε (addToFirst ε hε x).property (addToFirst ε hε y).property hxy

/-!
## Two bundle helpers for the Lemma's statement (shared vocabulary)

The Lemma (printed p. 59) speaks of two special bundles:

* `(0, x₂, …, x_K)` — a bundle with the **numeraire (commodity 1) set to zero**, keeping the
  rest;
* `(v, 0, …, 0)` — a **point on the first commodity axis**, `v` units of the numeraire and
  nothing else (`v·e₁`).

We give each its own bundle-valued helper, formed in the ambient `Fin K → ℝ` and repackaged
into the orthant subtype (`L04-D1`), the orthant-membership discharged inside — mirroring
`addToFirst`. The first coordinate is index `0`, selected by the `Nat` test `k.val = 0`
(decidable and `K`-general — no `Zero (Fin K)` / `NeZero K` instance, and at `K = 0` there is
no coordinate). Both are internal modeling devices — shared statement vocabulary — not book
Definitions, so they are unregistered in the ledger (CLAUDE.md §2.8); they are reused by the
representation Claim (`L04-C9`), which also speaks of `(0, x₂, …, x_K)` and `(v, 0, …, 0)`.
-/

/-- The bundle `(0, x₂, …, x_K)`: `x` with the **first coordinate (the numeraire) set to
zero**, every other coordinate unchanged. Coordinate `k` is `0` if `k = 0` (index `0`) and
`x.val k` otherwise; membership in the orthant is immediate (`0 ≥ 0`; the other coordinates
are `x.val k ≥ 0` unchanged), needing no side condition. Shared statement vocabulary for the
Lemma `L04-L1` (and the Claim `L04-C9`); not itself a book Definition. -/
def zeroFirst {K : ℕ} (x : ↥(nonnegOrthant K)) : ↥(nonnegOrthant K) :=
  ⟨fun k => if k.val = 0 then 0 else x.val k, fun k => by
    dsimp only
    split_ifs
    · exact le_refl 0
    · exact x.property k⟩

/-- The **point `(v, 0, …, 0)` on the first commodity axis**: `v` units of the numeraire
(commodity 1) and zero of every other commodity (`v·e₁`). Coordinate `k` is `v` if `k = 0`
(index `0`) and `0` otherwise. For a nonnegative value (`0 ≤ v`) this lands in the orthant
(`v ≥ 0` at index `0`; `0 ≥ 0` elsewhere), and that membership is discharged here — the
nonnegativity `0 ≤ v` is exactly what a bundle `(v, 0, …, 0) ∈ ℝ^K₊` requires. Shared
statement vocabulary for the Lemma `L04-L1` (and the Claim `L04-C9`); not itself a book
Definition. -/
def firstAxisPoint {K : ℕ} (v : ℝ) (hv : 0 ≤ v) : ↥(nonnegOrthant K) :=
  ⟨fun k => if k.val = 0 then v else 0, fun k => by
    dsimp only
    split_ifs
    · exact hv
    · exact le_refl 0⟩

/-!
## Strong monotonicity in commodity 1 (a reader-supplied formalization of an undefined term)

The Lemma's fourth hypothesis is that `≿` is **strongly monotonic in commodity 1**. The book
**never formally defines** this term (extractor flag B): it occurs only in this Lemma, its
proof, and the Claim `L04-C9`, and is used in the proof's case (ii) exactly as *"By strong
monotonicity of commodity 1, `(x*₁ + 1, 0) ≻ (0, m)`"* from `(x*₁, 0) ≿ (0, m)` — i.e. adding
a positive amount of the numeraire to a bundle yields a **strictly** preferred bundle. We
supply the inferred reading

> for every bundle `x` and every `ε > 0`, `(x + εe₁) ≻ x`.

### Encoding

* The shift `x + εe₁` reuses `addToFirst ε hε.le x` (the same first-coordinate shift as
  `IsQuasiLinear`). The strict range is `ε > 0` (not `ε ≥ 0`): at `ε = 0` the conclusion
  would be `x ≻ x`, false by irreflexivity of `≻`, so a positive shift is essential — this
  is what makes the property *strict*.
* The conclusion `(x + εe₁) ≻ x` is the induced strict preference `w.Strict` (`L01`).

This is a **reader-supplied formalization of an undefined book term** (disclosed here, and in
ledger `L04-L1`, for the faithfulness gate — playbook A/D3), rendered as a named first-class
`def` (CLAUDE.md §2.2) because it is reused by `L04-C9`. Because the book never states it as a
*Definition*, it is **not** given its own registered `L04-Dxx` ledger entry (CLAUDE.md §2.8);
it is registered only as a hypothesis row of `L04-L1`, with this modeling note.

`K : ℕ` is left a free datum (no `K ≥ 1`), matching the sibling predicates.
-/

/-- **Strong monotonicity in commodity 1** (Lecture 4, printed p. 59 — a term the book uses
but never formally defines; this is the reader-supplied formalization inferred from the
Lemma's proof, extractor flag B). A preference relation `w` (`≿`) on `X = ℝ^K₊` is *strongly
monotonic in commodity 1* iff, for every bundle `x` and every `ε > 0`,

* `(x + εe₁) ≻ x`,

where `x + εe₁ = addToFirst ε hε.le x` adds `ε` to the first coordinate only and `x ≻ x'` is
the induced strict preference `WeakPreference.Strict`. Adding any positive amount of the
numeraire yields a strictly preferred bundle.
The strict range `ε > 0` is essential (at `ε = 0` the conclusion `x ≻ x` is false). See the
section docstring and ledger `L04-L1` for the encoding and the disclosure that this
formalizes an undefined book term. -/
def _root_.Rubinstein.Lecture01.WeakPreference.IsStronglyMonotoneComm1 {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) : Prop :=
  ∀ (x : ↥(nonnegOrthant K)) (ε : ℝ) (hε : 0 < ε), w.Strict (addToFirst ε hε.le x) x

/-!
## The Lemma supporting the quasi-linear representation (Lecture 4, printed p. 59)

The book (printed p. 59, PDF p. 69) states, immediately before proving the quasi-linear
representation Claim (`L04-C9`):

> **Lemma.** Let `≿` be a preference relation that is monotonic, continuous, quasi-linear,
> and strongly monotonic in commodity 1. Then, for every `(x₂, …, x_K)` there is a number
> `v(x₂, …, x_K)` such that `(0, x₂, …, x_K) ∼ (v(x₂, …, x_K), 0, …, 0)`.

The conclusion is pure **existence** of the numeraire value `v` (extractor flag E: **no
uniqueness** — it is derivable from strong monotonicity in commodity 1, but is *not* the
Lemma's stated conclusion, so it is not added), and the connecting relation is **indifference**
`∼` (`WeakPreference.Indiff`), verified against the rendered page (not `≻`/`≿`).

### SCOPE — general `K`, though the book proves only `K = 2` (flag A, a design call for gate (a))

The book **states** the Lemma for general `K` but its proof reads *"The proof is given for
`K = 2`. The general proof is left to the problem set."* We register the **general-`K`
statement** — the Lemma *as the book states it* — because:

* The item `L04-L1` **is** that Lemma, and the Lemma the book asserts is the general-`K` claim
  ("for every `(x₂, …, x_K)`", arbitrary `K`); narrowing to `K = 2` would silently **drop the
  generality the book claims** (§2.5) — an under-statement of the book's result. Faithfulness
  to the book's *stated* result requires general `K` (§6.1).
* The `K = 2` restriction is explicitly a **proof-scope** remark, not a statement-scope one;
  the statement-smith renders the *statement*, and the book presents general `K` as a genuine
  theorem (it is assigned as a problem, i.e. provable — not left open), so stating it is not
  stating a falsehood.

**Consequence for the prover (durable book fact, not our proof-status).** Because the
registered signature is general `K`, discharging it means proving the general case. The book's
own argument covers **only `K = 2`** and leaves the general case as its problem-set exercise —
so the book does *not* hand over a general-`K` proof; the general case must be worked out (by
generalizing the `K = 2` argument or otherwise). This is a proof-difficulty fact about the
book, recorded so the planner/prover know the general case is not spoon-fed; it is **not** a
reason to weaken the statement.

`K : ℕ` is left free (no `K ≥ 1`): the statement is true for every `K` (vacuously/degenerately
at `K = 0`, where the orthant is a single point), and dropping `K ≥ 1` is a faithful
*generalization*, matching `L04-D1`–`L04-D15`.

### Encoding

* `≿` is `WeakPreference ↥(nonnegOrthant K)` (`L01-D2` / `L04-D1`), the four hypotheses its
  properties: `IsMonotone` (**plain**, `L04-D1`), `IsContinuous`
  (`L04-D4`), `IsQuasiLinear` (`L04-D15`), and `IsStronglyMonotoneComm1` (the reader-supplied
  predicate above). All four are genuine "if …" inputs of the Lemma (the caller's free
  choice of which preference to study), none laundered.
* "for every `(x₂, …, x_K)`" is `∀ x : ↥(nonnegOrthant K)`, whose tail `(x.val 1, …)` ranges
  over all of `ℝ^{K-1}₊`; the bundle `(0, x₂, …, x_K)` is `zeroFirst x` (the numeraire zeroed),
  so `x`'s first coordinate is discarded and the `∀` ranges over exactly the book's tails
  (with `x₁` redundant). This avoids a domain side condition on `x`.
* the bundle `(v, 0, …, 0)` is `firstAxisPoint v hv`.
* `v ≥ 0` (extractor flag D) is **well-formedness**, not a strengthening: `(v, 0, …, 0)` is a
  bundle of `ℝ^K₊` only when `v ≥ 0`, and `firstAxisPoint` requires `hv : 0 ≤ v` to be
  constructed at all. It sits **inside** the existential, `∃ v : ℝ, ∃ hv : 0 ≤ v, …`, so `v`
  is exactly the book's number (no clamping) and its nonnegativity is part of the witness.
* `∼` is `WeakPreference.Indiff` (`L01`): `a ∼ b := a ≿ b ∧ b ≿ a`.

### Naming

`exists_numeraireValue_indiff` — the existence of the numeraire (commodity-1) value `v` making
`(0, tail)` indifferent to a point on the first axis; the `exists_…` convention of this file's
sibling existence results (`exists_continuous_utility_representation`, `L04-C1`).
-/

/-!
## Proof-internal scaffolding for `L04-L1` (the first-commodity-axis construction)

The following `def`s and lemmas are **proof-internal helpers** for the Lemma below. None is
a book item, so none is registered in the ledger (CLAUDE.md §2.8); each is marked
`-- (Internal helper, not a book item.)`. They mirror the main-diagonal scaffolding of
`L04-C1` (`diagPt`, `aux_exists_diag_indiff`) but along the **first commodity axis** rather
than the diagonal:

* `axisPt v` is the axis bundle `(max v 0, 0, …, 0)` (clamped to the orthant so it is total
  in the real parameter `v`); for `0 ≤ v` it is the genuine axis point `firstAxisPoint v`;
* `aux_axis_dist_eq` / `aux_axis_dist_lt` read off the Euclidean distance between two axis
  points — only coordinate `0` differs, so there is **no** `√K` factor (unlike the diagonal);
* `aux_exists_axis_upper` produces an axis point that weakly dominates
  `(0, x₂, …, x_K)` — the upper bracket;
* `aux_exists_axis_indiff` (the IVT) turns that upper bracket (plus the free lower bracket
  `(0, x₂, …, x_K) ≿ (0, …, 0)` from monotonicity) into the indifferent axis point, by the
  same one-dimensional connectedness argument as `aux_exists_diag_indiff`.
-/

/-- (Internal helper, not a book item.) The axis bundle at first-commodity value `max v 0`:
the tuple `(max v 0, 0, …, 0)`, clamped into the orthant so it is total in the real parameter
`v`. For `0 ≤ v` this is the genuine first-axis point `firstAxisPoint v`. Mirrors `diagPt`. -/
def axisPt {K : ℕ} (v : ℝ) : ↥(nonnegOrthant K) :=
  ⟨fun k => if k.val = 0 then max v 0 else 0, fun k => by
    dsimp only
    split_ifs
    · exact le_max_right v 0
    · exact le_refl 0⟩

/-- (Internal helper, not a book item.) The coordinates of `axisPt v`. -/
@[simp] theorem axisPt_val {K : ℕ} (v : ℝ) (k : Fin K) :
    (axisPt v).val k = if k.val = 0 then max v 0 else 0 := rfl

/-- (Internal helper, not a book item.) The coordinates of `zeroFirst x`. -/
@[simp] theorem zeroFirst_val {K : ℕ} (x : ↥(nonnegOrthant K)) (k : Fin K) :
    (zeroFirst x).val k = if k.val = 0 then 0 else x.val k := rfl

/-- (Internal helper, not a book item.) The coordinates of `firstAxisPoint v hv`. -/
@[simp] theorem firstAxisPoint_val {K : ℕ} (v : ℝ) (hv : 0 ≤ v) (k : Fin K) :
    (firstAxisPoint v hv).val k = if k.val = 0 then v else 0 := rfl

/-- (Internal helper, not a book item.) The coordinates of `addToFirst ε hε x`. -/
@[simp] theorem addToFirst_val {K : ℕ} (ε : ℝ) (hε : 0 ≤ ε) (x : ↥(nonnegOrthant K)) (k : Fin K) :
    (addToFirst ε hε x).val k = if k.val = 0 then x.val k + ε else x.val k := rfl

/-- (Internal helper, not a book item.) For a nonnegative value, the clamped `axisPt` is the
genuine first-axis point. -/
theorem aux_axis_eq_firstAxisPoint {K : ℕ} (v : ℝ) (hv : 0 ≤ v) :
    axisPt (K := K) v = firstAxisPoint v hv := by
  apply Subtype.ext
  funext k
  simp only [axisPt_val, firstAxisPoint_val, max_eq_left hv]

/-- (Internal helper, not a book item.) The distance between two axis points, in the explicit
Euclidean form, is `|max r 0 − max r₀ 0|` — only coordinate `0` differs, so there is no `√K`
factor. -/
theorem aux_axis_dist_eq {K : ℕ} (hK : 0 < K) (r r₀ : ℝ) :
    Real.sqrt (∑ k, ((axisPt (K := K) r).val k - (axisPt (K := K) r₀).val k) ^ 2)
      = |max r 0 - max r₀ 0| := by
  have hsum : (∑ k : Fin K, ((axisPt (K := K) r).val k - (axisPt (K := K) r₀).val k) ^ 2)
      = (max r 0 - max r₀ 0) ^ 2 := by
    rw [Finset.sum_eq_single (⟨0, hK⟩ : Fin K)]
    · simp [axisPt_val]
    · intro b _ hb
      have hb0 : b.val ≠ 0 := fun h => hb (Fin.ext h)
      simp [axisPt_val, hb0]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, Real.sqrt_sq_eq_abs]

/-- (Internal helper, not a book item.) If `|r − r₀| < ε`, the axis points `axisPt r`,
`axisPt r₀` are within Euclidean distance `ε`. -/
theorem aux_axis_dist_lt {K : ℕ} (hK : 0 < K) {r r₀ ε : ℝ} (h : |r - r₀| < ε) :
    Real.sqrt (∑ k, ((axisPt (K := K) r).val k - (axisPt (K := K) r₀).val k) ^ 2) < ε := by
  rw [aux_axis_dist_eq hK]
  exact lt_of_le_of_lt (abs_max_sub_max_le_abs r r₀ 0) h

/-- (Internal helper, not a book item.) `axisPt v` is the first-axis point at value `max v 0`
(the general form, for every real `v`). -/
theorem aux_axisPt_eq {K : ℕ} (v : ℝ) :
    axisPt (K := K) v = firstAxisPoint (max v 0) (le_max_right v 0) := by
  apply Subtype.ext
  funext k
  simp only [axisPt_val, firstAxisPoint_val]

/-- (Internal helper, not a book item.) In a preference relation, `¬ a ≻ b` is exactly
`b ≿ a` (uses reflexivity + completeness). -/
theorem aux_not_strict_iff_rel {X : Type*} (w : WeakPreference X) (a b : X) :
    ¬ w.Strict a b ↔ w.rel b a := by
  constructor
  · intro h
    by_contra hba
    apply h
    by_cases hab : a = b
    · subst hab; exact absurd (w.refl a) hba
    · exact ⟨(w.complete a b hab).resolve_right hba, hba⟩
  · intro hba hstrict; exact hstrict.2 hba

/-- (Internal helper, not a book item.) The **scaled zero-tail bundle** `(0, s·x₂, …, s·x_K)`
(coordinate `0` zeroed, the tail scaled by `max s 0`), clamped so it is total in the real
parameter `s`. At `s = 1` it is `zeroFirst x`; at `s ≤ 0` it is the zero bundle. This is the
1-D sweep parameter for the general-`K` upper-bracket argument (the book's `t` in `(0, t)`). -/
def scaledTail {K : ℕ} (s : ℝ) (x : ↥(nonnegOrthant K)) : ↥(nonnegOrthant K) :=
  ⟨fun k => if k.val = 0 then 0 else (max s 0) * x.val k, fun k => by
    dsimp only
    split_ifs
    · exact le_refl 0
    · exact mul_nonneg (le_max_right s 0) (x.property k)⟩

/-- (Internal helper, not a book item.) The coordinates of `scaledTail s x`. -/
@[simp] theorem scaledTail_val {K : ℕ} (s : ℝ) (x : ↥(nonnegOrthant K)) (k : Fin K) :
    (scaledTail s x).val k = if k.val = 0 then 0 else (max s 0) * x.val k := rfl

/-- (Internal helper, not a book item.) At scale `1`, `scaledTail` is `zeroFirst`. -/
theorem scaledTail_one {K : ℕ} (x : ↥(nonnegOrthant K)) : scaledTail 1 x = zeroFirst x := by
  apply Subtype.ext
  funext k
  simp only [scaledTail_val, zeroFirst_val]
  split_ifs
  · rfl
  · rw [max_eq_left (zero_le_one), one_mul]

/-- (Internal helper, not a book item.) Adding `ε ≥ 0` to the first coordinate of an axis point
raises its value by `ε` (staying an axis point). -/
theorem aux_addToFirst_axisPt {K : ℕ} (ε : ℝ) (hε : 0 ≤ ε) (v : ℝ) :
    addToFirst ε hε (axisPt (K := K) v) = axisPt (K := K) (max v 0 + ε) := by
  apply Subtype.ext
  funext k
  simp only [addToFirst_val, axisPt_val]
  split_ifs with h
  · rw [max_eq_left (add_nonneg (le_max_right v 0) hε)]
  · rfl

/-- (Internal helper, not a book item.) A distance computation shared by the scaled-tail
brackets: if two bundles differ from each other, coordinatewise, by `c` times the zeroed-tail
`(0, x₂, …, x_K)`, their Euclidean distance is `|c| · ‖(0, x₂, …, x_K)‖`. -/
theorem aux_dist_of_sub {K : ℕ} (p q : ↥(nonnegOrthant K)) (x : ↥(nonnegOrthant K)) (c : ℝ)
    (h : ∀ k, p.val k - q.val k = c * (zeroFirst x).val k) :
    Real.sqrt (∑ k, (p.val k - q.val k) ^ 2)
      = |c| * Real.sqrt (∑ k, ((zeroFirst x).val k) ^ 2) := by
  have hsum : (∑ k, (p.val k - q.val k) ^ 2) = c ^ 2 * ∑ k, ((zeroFirst x).val k) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [h k]; ring
  rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- (Internal helper, not a book item.) The coordinatewise difference of two scaled-tail
bundles is `(max a 0 − max b 0)` times the zeroed-tail bundle. -/
theorem aux_scaledTail_sub {K : ℕ} (a b : ℝ) (x : ↥(nonnegOrthant K)) (k : Fin K) :
    (scaledTail a x).val k - (scaledTail b x).val k
      = (max a 0 - max b 0) * (zeroFirst x).val k := by
  simp only [scaledTail_val, zeroFirst_val]
  split_ifs
  · ring
  · ring

/-- (Internal helper, not a book item.) The coordinatewise difference of two
`addToFirst`-shifted scaled-tail bundles equals that of the scaled tails themselves (the
first-coordinate shift cancels). -/
theorem aux_addToFirst_scaledTail_sub {K : ℕ} (hε hε' : (0 : ℝ) ≤ 1) (a b : ℝ)
    (x : ↥(nonnegOrthant K)) (k : Fin K) :
    (addToFirst 1 hε (scaledTail a x)).val k - (addToFirst 1 hε' (scaledTail b x)).val k
      = (max a 0 - max b 0) * (zeroFirst x).val k := by
  simp only [addToFirst_val, scaledTail_val, zeroFirst_val]
  split_ifs
  · ring
  · ring

/-- (Internal helper, not a book item.) **The crux of `L04-L1`**. For every bundle `x` there is a
first-axis point
`(V, 0, …, 0)` (with `V ≥ 0`) that weakly dominates `(0, x₂, …, x_K)`:
`(V, 0, …, 0) ≿ (0, x₂, …, x_K)`. This is the book's `T = ∅` conclusion, and quasi-linearity
is load-bearing here (the Lemma is false without it). -/
theorem aux_exists_axis_upper {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K))
    (hcont : w.IsContinuous)
    (hql : w.IsQuasiLinear) (hsm1 : w.IsStronglyMonotoneComm1)
    (x : ↥(nonnegOrthant K)) :
    ∃ V : ℝ, ∃ hV : 0 ≤ V, w.rel (firstAxisPoint V hV) (zeroFirst x) := by
  -- Tail-zero case first: `(0, x₂, …, x_K)` is the zero bundle, so `V = 0` works by reflexivity.
  by_cases htail : ∀ k : Fin K, k.val ≠ 0 → x.val k = 0
  · refine ⟨0, le_refl 0, ?_⟩
    have hz : zeroFirst x = firstAxisPoint (0 : ℝ) (le_refl 0) := by
      apply Subtype.ext; funext k
      simp only [zeroFirst_val, firstAxisPoint_val]
      split_ifs with h
      · rfl
      · exact htail k h
    rw [hz]; exact w.refl _
  -- Tail nonzero: run the book's `T = ∅` argument on the scaled-tail sweep `s ↦ (0, s·τ)`.
  push Not at htail
  obtain ⟨k₀, hk₀, hxk₀⟩ := htail
  -- The tail bundle `(0, x₂, …, x_K)` has positive Euclidean norm `Tn`.
  set Tn : ℝ := Real.sqrt (∑ k, ((zeroFirst x).val k) ^ 2) with hTn
  have hTpos : 0 < Tn := by
    rw [hTn]
    apply Real.sqrt_pos.mpr
    have hk0val : (zeroFirst x).val k₀ = x.val k₀ := by rw [zeroFirst_val, if_neg hk₀]
    have hpos : 0 < ((zeroFirst x).val k₀) ^ 2 := by
      rw [hk0val]; exact pow_pos (lt_of_le_of_ne (x.property k₀) (Ne.symm hxk₀)) 2
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (f := fun k => ((zeroFirst x).val k) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ k₀))
  have hTne : Tn ≠ 0 := ne_of_gt hTpos
  -- Suppose no axis point weakly dominates the tail bundle; derive a contradiction.
  by_contra hgoal
  have hgoal' : ∀ (V : ℝ) (hV : 0 ≤ V), ¬ w.rel (firstAxisPoint V hV) (zeroFirst x) :=
    fun V hV hrel => hgoal ⟨V, hV, hrel⟩
  -- The sweep set `S = {s | (0, s·τ) ≻ (V, 0) for all V}` (the book's `T`).
  set S : Set ℝ := {s : ℝ | ∀ V : ℝ, w.Strict (scaledTail s x) (axisPt V)} with hSdef
  have h1S : (1 : ℝ) ∈ S := by
    simp only [hSdef, Set.mem_setOf_eq]
    intro V
    rw [scaledTail_one, aux_axisPt_eq V]
    exact (aux_not_rel_iff_strict w (firstAxisPoint (max V 0) (le_max_right V 0)) (zeroFirst x)).mp
      (hgoal' (max V 0) (le_max_right V 0))
  have hne : S.Nonempty := ⟨1, h1S⟩
  -- Every element of `S` is positive (`s ≤ 0` collapses the tail to the zero bundle).
  have hSpos : ∀ s ∈ S, 0 < s := by
    intro s hs
    simp only [hSdef, Set.mem_setOf_eq] at hs
    by_contra hsle
    push Not at hsle
    have heq : scaledTail s x = axisPt 0 := by
      apply Subtype.ext; funext k
      simp only [scaledTail_val, axisPt_val, max_self, max_eq_right hsle, zero_mul]
    have hstr := hs 0
    rw [heq] at hstr
    exact WeakPreference.Strict.irrefl w (axisPt 0) hstr
  have hbdd : BddBelow S := ⟨0, fun s hs => (hSpos s hs).le⟩
  set m : ℝ := sInf S with hmdef
  have hm0 : 0 ≤ m := by rw [hmdef]; exact le_csInf hne (fun s hs => (hSpos s hs).le)
  by_cases hmS : m ∈ S
  · -- Case (i): `m ∈ S`, so `m > 0`. Strong monotonicity + continuity + quasi-linearity.
    have hmpos : 0 < m := hSpos m hmS
    simp only [hSdef, Set.mem_setOf_eq] at hmS
    -- `(1, m·τ) ≻ (0, m·τ)` by strong monotonicity in commodity 1.
    have hAB : w.Strict (addToFirst 1 (one_pos.le) (scaledTail m x)) (scaledTail m x) :=
      hsm1 (scaledTail m x) 1 one_pos
    obtain ⟨ε, hε, hball⟩ := hcont _ _ hAB
    -- Choose `0 < δ < m` with `δ·Tn < ε`.
    set δ : ℝ := min (m / 2) (ε / (2 * Tn)) with hδdef
    have hδpos : 0 < δ :=
      lt_min (by linarith) (div_pos hε (mul_pos (by norm_num : (0:ℝ) < 2) hTpos))
    have hδm : δ < m := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδT : δ * Tn < ε := by
      have h1 : δ ≤ ε / (2 * Tn) := min_le_right _ _
      have h2 : δ * Tn ≤ (ε / (2 * Tn)) * Tn := mul_le_mul_of_nonneg_right h1 hTpos.le
      have h3 : (ε / (2 * Tn)) * Tn = ε / 2 := by field_simp
      rw [h3] at h2; linarith
    -- The perturbed point `A' = (1, (m-δ)·τ) ≻ (0, m·τ)` by continuity.
    have hA'B : w.Strict (addToFirst 1 (zero_le_one) (scaledTail (m - δ) x)) (scaledTail m x) := by
      apply hball
      refine ⟨?_, ?_⟩
      · rw [aux_dist_of_sub (addToFirst 1 zero_le_one (scaledTail (m - δ) x))
            (addToFirst 1 one_pos.le (scaledTail m x)) x (max (m - δ) 0 - max m 0)
            (fun k => aux_addToFirst_scaledTail_sub zero_le_one one_pos.le (m - δ) m x k), ← hTn,
            max_eq_left (by linarith : (0:ℝ) ≤ m - δ), max_eq_left hm0,
            show m - δ - m = -δ by ring, abs_neg, abs_of_pos hδpos]
        exact hδT
      · rw [aux_self_dist]; exact hε
    -- Hence `A' ≻ (V, 0)` for all `V` (through `A' ≻ (0, m·τ) ≿ (V, 0)`).
    have hA'axis : ∀ W : ℝ,
        w.Strict (addToFirst 1 (zero_le_one) (scaledTail (m - δ) x)) (axisPt W) :=
      fun W => aux_strict_rel w hA'B (hmS W).1
    -- `m - δ < m = inf S`, so `m - δ ∉ S`.
    have hmδS : (m - δ) ∉ S := by
      intro h
      have hle := csInf_le hbdd h
      rw [← hmdef] at hle
      linarith
    simp only [hSdef, Set.mem_setOf_eq, not_forall] at hmδS
    obtain ⟨V₁, hV₁⟩ := hmδS
    have hrel₁ : w.rel (axisPt V₁) (scaledTail (m - δ) x) :=
      (aux_not_strict_iff_rel w (scaledTail (m - δ) x) (axisPt V₁)).mp hV₁
    -- Quasi-linearity: add `1` to the first coordinate of `(V₁, 0) ≿ (0, (m-δ)·τ)`.
    have hql_res : w.rel (addToFirst 1 (zero_le_one) (axisPt V₁))
        (addToFirst 1 (zero_le_one) (scaledTail (m - δ) x)) :=
      aux_isQuasiLinear_addToFirst hql (axisPt V₁) (scaledTail (m - δ) x) 1 zero_le_one hrel₁
    rw [aux_addToFirst_axisPt 1 zero_le_one V₁] at hql_res
    -- `A' ≻ axisPt (max V₁ 0 + 1)` but `axisPt (max V₁ 0 + 1) ≿ A'`: contradiction.
    exact (hA'axis (max V₁ 0 + 1)).2 hql_res
  · -- Case (ii): `m ∉ S`. Strong monotonicity + continuity.
    have hmnotin : m ∉ S := hmS
    simp only [hSdef, Set.mem_setOf_eq, not_forall] at hmS
    obtain ⟨V₀, hV₀⟩ := hmS
    have hrel₀ : w.rel (axisPt V₀) (scaledTail m x) :=
      (aux_not_strict_iff_rel w (scaledTail m x) (axisPt V₀)).mp hV₀
    -- `axisPt (max V₀ 0 + 1) ≻ axisPt V₀` by strong monotonicity, then `≻ (0, m·τ)`.
    have hstr : w.Strict (addToFirst 1 (one_pos.le) (axisPt V₀)) (axisPt V₀) :=
      hsm1 (axisPt V₀) 1 one_pos
    rw [aux_addToFirst_axisPt 1 one_pos.le V₀] at hstr
    have hchain : w.Strict (axisPt (max V₀ 0 + 1)) (scaledTail m x) := aux_strict_rel w hstr hrel₀
    obtain ⟨ε, hε, hball⟩ := hcont _ _ hchain
    -- Choose `δ' > 0` with `δ'·Tn < ε`.
    set δ' : ℝ := ε / (2 * Tn) with hδ'def
    have hδ'pos : 0 < δ' := div_pos hε (mul_pos (by norm_num : (0:ℝ) < 2) hTpos)
    have hδ'T : δ' * Tn < ε := by
      have h3 : (ε / (2 * Tn)) * Tn = ε / 2 := by field_simp
      rw [hδ'def, h3]; linarith
    -- Some `s ∈ S` with `m < s < m + δ'` (as `inf S = m ∉ S`).
    have hlt : sInf S < m + δ' := by rw [← hmdef]; linarith
    obtain ⟨s, hsS, hslt⟩ := exists_lt_of_csInf_lt hne hlt
    have hle : m ≤ s := by rw [hmdef]; exact csInf_le hbdd hsS
    have hms : m < s := lt_of_le_of_ne hle (fun h => hmnotin (by rw [h]; exact hsS))
    -- But `(0, s·τ) ≺ (max V₀ 0 + 1, 0)` by continuity, so `s ∉ S`: contradiction.
    have hys : w.Strict (axisPt (max V₀ 0 + 1)) (scaledTail s x) := by
      apply hball
      refine ⟨?_, ?_⟩
      · rw [aux_self_dist]; exact hε
      · rw [aux_dist_of_sub (scaledTail s x) (scaledTail m x) x (max s 0 - max m 0)
            (fun k => aux_scaledTail_sub s m x k), ← hTn,
            max_eq_left (by linarith : (0:ℝ) ≤ s), max_eq_left hm0,
            abs_of_pos (by linarith : (0:ℝ) < s - m)]
        have h2 : (s - m) * Tn ≤ δ' * Tn := mul_le_mul_of_nonneg_right (by linarith) hTpos.le
        linarith [hδ'T]
    simp only [hSdef, Set.mem_setOf_eq] at hsS
    exact (WeakPreference.Strict.asymm w hys) (hsS (max V₀ 0 + 1))

/-- (Internal helper, not a book item.) **The IVT step of `L04-L1`** (mirrors
`aux_exists_diag_indiff`). Given the upper bracket `(V, 0, …, 0) ≿ (0, x₂, …, x_K)`, the bundle
`(0, x₂, …, x_K)` is indifferent to some first-axis point `(v, 0, …, 0)` with `0 ≤ v`. Proof:
the axis points `axisPt V` and `axisPt 0` bracket `(0, x₂, …, x_K)` (`axisPt V ≿ zeroFirst x ≿
axisPt 0`, the lower bracket free from monotonicity), the two contour sets
`{r | axisPt r ≿ zeroFirst x}` and `{r | zeroFirst x ≿ axisPt r}` are closed (continuity) and
cover the preconnected interval `[0, V]`, so they meet at some value `s`. -/
theorem aux_exists_axis_indiff {K : ℕ} (hK : 0 < K)
    (w : WeakPreference ↥(nonnegOrthant K))
    (hmono : w.IsMonotone) (hcont : w.IsContinuous)
    (x : ↥(nonnegOrthant K)) (V : ℝ) (hV : 0 ≤ V)
    (hupper : w.rel (firstAxisPoint V hV) (zeroFirst x)) :
    ∃ v : ℝ, ∃ hv : 0 ≤ v, w.Indiff (zeroFirst x) (firstAxisPoint v hv) := by
  -- Closedness of the two axis contour sets, via continuity (complement is open).
  have hAclosed : IsClosed {r : ℝ | w.rel (axisPt r) (zeroFirst x)} := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro r₀ hr₀
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at hr₀
    have hstrict : w.Strict (zeroFirst x) (axisPt r₀) :=
      (aux_not_rel_iff_strict w (axisPt r₀) (zeroFirst x)).mp hr₀
    obtain ⟨ε, hε, hball⟩ := hcont (zeroFirst x) (axisPt r₀) hstrict
    refine ⟨ε, hε, ?_⟩
    intro r hr
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq]
    rw [aux_not_rel_iff_strict w (axisPt r) (zeroFirst x)]
    apply hball (zeroFirst x) (axisPt r)
    refine ⟨?_, ?_⟩
    · rw [aux_self_dist]; exact hε
    · apply aux_axis_dist_lt hK
      rw [Metric.mem_ball, Real.dist_eq] at hr
      exact hr
  have hBclosed : IsClosed {r : ℝ | w.rel (zeroFirst x) (axisPt r)} := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro r₀ hr₀
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at hr₀
    have hstrict : w.Strict (axisPt r₀) (zeroFirst x) :=
      (aux_not_rel_iff_strict w (zeroFirst x) (axisPt r₀)).mp hr₀
    obtain ⟨ε, hε, hball⟩ := hcont (axisPt r₀) (zeroFirst x) hstrict
    refine ⟨ε, hε, ?_⟩
    intro r hr
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq]
    rw [aux_not_rel_iff_strict w (zeroFirst x) (axisPt r)]
    apply hball (axisPt r) (zeroFirst x)
    refine ⟨?_, ?_⟩
    · apply aux_axis_dist_lt hK
      rw [Metric.mem_ball, Real.dist_eq] at hr
      exact hr
    · rw [aux_self_dist]; exact hε
  -- The two contours cover `[0, V]` (completeness / reflexivity along the axis).
  have hcover : Set.Icc (0 : ℝ) V ⊆
      {r : ℝ | w.rel (axisPt r) (zeroFirst x)} ∪ {r : ℝ | w.rel (zeroFirst x) (axisPt r)} := by
    intro r _
    simp only [Set.mem_union, Set.mem_setOf_eq]
    by_cases hxeq : axisPt r = zeroFirst x
    · left; rw [hxeq]; exact w.refl (zeroFirst x)
    · exact w.complete (axisPt r) (zeroFirst x) hxeq
  -- Upper bracket at `V`: `axisPt V = firstAxisPoint V ≿ zeroFirst x`.
  have hupperbr : (Set.Icc (0 : ℝ) V ∩ {r : ℝ | w.rel (axisPt r) (zeroFirst x)}).Nonempty :=
    ⟨V, ⟨hV, le_refl V⟩, by
      simp only [Set.mem_setOf_eq]
      rw [aux_axis_eq_firstAxisPoint V hV]; exact hupper⟩
  -- Lower bracket at `0`: `zeroFirst x ≿ axisPt 0` from monotonicity.
  have hlower : w.rel (zeroFirst x) (axisPt 0) := by
    apply hmono.1
    intro k
    simp only [zeroFirst_val, axisPt_val, max_self]
    split_ifs
    · exact le_refl 0
    · exact x.property k
  have hlowerbr : (Set.Icc (0 : ℝ) V ∩ {r : ℝ | w.rel (zeroFirst x) (axisPt r)}).Nonempty :=
    ⟨0, ⟨le_refl 0, hV⟩, hlower⟩
  -- Preconnectedness of `[0, V]` forces the two closed covers to meet.
  obtain ⟨s, hsIcc, hsA, hsB⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_Icc _ _ hAclosed hBclosed hcover hupperbr hlowerbr
  refine ⟨s, hsIcc.1, ?_⟩
  rw [← aux_axis_eq_firstAxisPoint s hsIcc.1]
  exact ⟨hsB, hsA⟩

/-- **Lemma supporting the quasi-linear representation** (Lecture 4, printed p. 59, prose
Lemma; supports Claim `L04-C9`). Let `w` (`≿`) be a preference relation on `X = ℝ^K₊` that is
monotonic (**plain** `IsMonotone`), continuous, quasi-linear, and strongly monotonic in
commodity 1. Then for every bundle `x` there is a value `v ≥ 0` with

* `(0, x₂, …, x_K) ∼ (v, 0, …, 0)`,

i.e. `w.Indiff (zeroFirst x) (firstAxisPoint v hv)` — every bundle with zero numeraire is
indifferent to some point `(v, 0, …, 0)` on the first commodity axis.

**Existence only** — the conclusion is `∃ v ≥ 0, …`, with **no** uniqueness of `v` (extractor
flag E: derivable but not the Lemma's stated conclusion), and the connecting relation is
**indifference** `∼` (not `≻`/`≿`).

Stated for **general `K`** (the Lemma *as the book states it*), although the book proves only
`K = 2` and leaves the general case to its problem set — see the section docstring and ledger
`L04-L1` for the scope decision (flag A), the reader-supplied `IsStronglyMonotoneComm1`
predicate (flag B), the `v ≥ 0` well-formedness (flag D), and the `zeroFirst` / `firstAxisPoint`
encoding of `(0, x₂, …, x_K)` and `(v, 0, …, 0)`. -/
theorem exists_numeraireValue_indiff {K : ℕ} (w : WeakPreference ↥(nonnegOrthant K))
    (hmono : w.IsMonotone) (hcont : w.IsContinuous) (hql : w.IsQuasiLinear)
    (hsm1 : w.IsStronglyMonotoneComm1) :
    ∀ x : ↥(nonnegOrthant K), ∃ v : ℝ, ∃ hv : 0 ≤ v,
      w.Indiff (zeroFirst x) (firstAxisPoint v hv) := by
  intro x
  rcases Nat.eq_zero_or_pos K with hK0 | hK
  · -- `K = 0`: the carrier is a single point (the empty tuple), so `zeroFirst x` and
    -- `firstAxisPoint 0` coincide; take `v = 0` and close by reflexivity.
    refine ⟨0, le_refl 0, ?_⟩
    have heq : zeroFirst x = firstAxisPoint (0 : ℝ) (le_refl 0) := by
      apply Subtype.ext; funext k; subst hK0; exact k.elim0
    rw [heq]
    exact ⟨w.refl _, w.refl _⟩
  · -- `K ≥ 1`: get the upper bracket (the crux), then run the IVT.
    obtain ⟨V, hV, hupper⟩ := aux_exists_axis_upper w hcont hql hsm1 x
    exact aux_exists_axis_indiff hK w hmono hcont x V hV hupper

/-!
## The numeraire (commodity-1) amount `x₁` (shared vocabulary for the Claim)

The representation Claim (`L04-C9`) speaks of the utility `u(x) = x₁ + v(x₂, …, x_K)`,
whose first summand is the **numeraire amount** `x₁` — the value of commodity 1 in the
bundle `x`. `firstCoord x` is that scalar, the companion to `zeroFirst x`
(`= (0, x₂, …, x_K)`, the bundle with the numeraire *removed*): together they split a bundle
into its numeraire amount and its tail (`x` equals `(firstCoord x, 0, …, 0)` plus
`(0, x₂, …, x_K)` coordinatewise).

We read the first coordinate by the same `Nat` test `k.val = 0` as the sibling helpers
(`addToFirst` / `zeroFirst` / `firstAxisPoint`) — decidable and `K`-general, needing no
`Zero (Fin K)` / `NeZero K` instance, and at `K = 0` there is no coordinate, so the sum is
empty and `firstCoord` is `0` there. It is written as the one-term sum
`∑ k, if k.val = 0 then x.val k else 0`, which collapses to `x.val ⟨0, _⟩` for `K ≥ 1`. An
internal modeling device — shared statement vocabulary — not itself a book Definition, so it
is unregistered in the ledger (CLAUDE.md §2.8).
-/

/-- The **numeraire (commodity-1) amount** `x₁` of a bundle `x ∈ ℝ^K₊`: the value of its
first coordinate (index `0`), read by the `Nat` test `k.val = 0` so it is `K`-general (no
`Zero (Fin K)` instance) and is `0` at `K = 0` (empty sum, no coordinate). Collapses to
`x.val ⟨0, _⟩` for `K ≥ 1`. The scalar companion to `zeroFirst` (which removes the
numeraire). Shared statement vocabulary for the representation Claim `L04-C9`
(`u(x) = x₁ + v(x₂, …, x_K)`); not itself a book Definition. -/
def firstCoord {K : ℕ} (x : ↥(nonnegOrthant K)) : ℝ :=
  ∑ k, if k.val = 0 then x.val k else 0

/-!
## Proof-internal scaffolding for the representation Claim `L04-C9`

The following `def`s and lemmas are **proof-internal helpers** for the Claim below. None is
a book item, so none is registered in the ledger (CLAUDE.md §2.8); each is marked
`-- (Internal helper, not a book item.)`.

The Claim's utility function is `u(x) = x₁ + v(x₂, …, x_K)`, with `v` the **numeraire value**
`numeraireValue` supplied by the supporting Lemma `L04-L1` (`exists_numeraireValue_indiff`):
`numeraireValue x` is a value with `(0, x₂, …, x_K) ∼ (numeraireValue x, 0, …, 0)`. The proof
runs:

* every bundle `x` is indifferent to the first-axis point at value `firstCoord x +
  numeraireValue (zeroFirst x)` (`aux_indiff_firstAxisPoint`), obtained by shifting the
  Lemma's indifference `(0, x₂, …, x_K) ∼ (nv, 0, …, 0)` along the first axis by `firstCoord x`
  (quasi-linearity in both directions);
* first-axis points are strictly ordered by their value under strong monotonicity in
  commodity 1 (`aux_firstAxisPoint_rel_iff`: `(a, 0) ≿ (b, 0) ↔ b ≤ a`);
* indifference lets one substitute a bundle by an indifferent one on both sides of `≿`
  (`aux_indiff_subst`), so `x ≿ y ↔ (u x, 0) ≿ (u y, 0) ↔ u y ≤ u x ↔ u x ≥ u y` — exactly
  `Represents w u`.

Several coordinate identities (`aux_zeroFirst_idem`, `aux_firstCoord_eq`, `aux_firstCoord_nonneg`,
`aux_addToFirst_firstAxisPoint`, `aux_addToFirst_zeroFirst`, `aux_firstAxisPoint_congr`) feed the
two axis lemmas.
-/

/-- (Internal helper, not a book item.) Zeroing the first coordinate is idempotent. -/
theorem aux_zeroFirst_idem {K : ℕ} (x : ↥(nonnegOrthant K)) :
    zeroFirst (zeroFirst x) = zeroFirst x := by
  apply Subtype.ext; funext k
  simp only [zeroFirst_val]
  split_ifs <;> rfl

/-- (Internal helper, not a book item.) At a first coordinate (`k.val = 0`), `firstCoord x`
is the value `x.val k` (the one-term sum collapses). -/
theorem aux_firstCoord_eq {K : ℕ} (x : ↥(nonnegOrthant K)) (k : Fin K) (hk : k.val = 0) :
    firstCoord x = x.val k := by
  rw [firstCoord, Finset.sum_eq_single k]
  · rw [if_pos hk]
  · intro b _ hb
    have hb0 : b.val ≠ 0 := fun h => hb (Fin.ext (h.trans hk.symm))
    rw [if_neg hb0]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- (Internal helper, not a book item.) `firstCoord x ≥ 0` (each summand is `≥ 0`). -/
theorem aux_firstCoord_nonneg {K : ℕ} (x : ↥(nonnegOrthant K)) : 0 ≤ firstCoord x := by
  rw [firstCoord]
  apply Finset.sum_nonneg
  intro k _
  split_ifs
  · exact x.property k
  · exact le_refl 0

/-- (Internal helper, not a book item.) Shifting a first-axis point along the first axis by
`ε ≥ 0` raises its value by `ε` (staying a first-axis point). Mirrors `aux_addToFirst_axisPt`. -/
theorem aux_addToFirst_firstAxisPoint {K : ℕ} (ε : ℝ) (hε : 0 ≤ ε) (v : ℝ) (hv : 0 ≤ v) :
    addToFirst ε hε (firstAxisPoint (K := K) v hv)
      = firstAxisPoint (v + ε) (add_nonneg hv hε) := by
  apply Subtype.ext; funext k
  simp only [addToFirst_val, firstAxisPoint_val]
  split_ifs <;> rfl

/-- (Internal helper, not a book item.) First-axis points at equal values are equal (a
congruence helper that dodges the dependent-rewrite of `firstAxisPoint`'s nonnegativity proof). -/
theorem aux_firstAxisPoint_congr {K : ℕ} {a b : ℝ} {ha : 0 ≤ a} {hb : 0 ≤ b} (h : a = b) :
    firstAxisPoint (K := K) a ha = firstAxisPoint b hb := by
  apply Subtype.ext; funext k
  simp only [firstAxisPoint_val, h]

/-- (Internal helper, not a book item.) Shifting `(0, x₂, …, x_K)` along the first axis by
`firstCoord x` recovers `x` (index `0`: `0 + x₁ = x₁` via `aux_firstCoord_eq`; the tail is
unchanged). -/
theorem aux_addToFirst_zeroFirst {K : ℕ} (x : ↥(nonnegOrthant K)) :
    addToFirst (firstCoord x) (aux_firstCoord_nonneg x) (zeroFirst x) = x := by
  apply Subtype.ext; funext k
  simp only [addToFirst_val, zeroFirst_val]
  split_ifs with h
  · rw [zero_add, aux_firstCoord_eq x k h]
  · rfl

/-- (Internal helper, not a book item.) **First-axis points are ordered by value** under strong
monotonicity in commodity 1: `(a, 0, …, 0) ≿ (b, 0, …, 0) ↔ b ≤ a`. The forward/back directions
use `hsm1` to produce a strict order `(a, 0) ≻ (b, 0)` (for `b < a`) via the first-axis shift. -/
theorem aux_firstAxisPoint_rel_iff {K : ℕ} (w : WeakPreference ↥(nonnegOrthant K))
    (hsm1 : w.IsStronglyMonotoneComm1) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    w.rel (firstAxisPoint a ha) (firstAxisPoint b hb) ↔ b ≤ a := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · -- `a < b`: both sides false.
    have hpos : (0 : ℝ) < b - a := by linarith
    have hstrict := hsm1 (firstAxisPoint a ha) (b - a) hpos
    have heqb : addToFirst (b - a) hpos.le (firstAxisPoint (K := K) a ha)
        = firstAxisPoint b hb := by
      rw [aux_addToFirst_firstAxisPoint]; exact aux_firstAxisPoint_congr (by ring)
    rw [heqb] at hstrict
    constructor
    · intro hrel; exact absurd hrel hstrict.2
    · intro hle; exfalso; linarith
  · -- `a = b`: both sides true.
    constructor
    · intro _; exact le_of_eq heq.symm
    · intro _
      have hfa : firstAxisPoint (K := K) a ha = firstAxisPoint b hb := aux_firstAxisPoint_congr heq
      rw [hfa]; exact w.refl _
  · -- `b < a`: both sides true.
    have hpos : (0 : ℝ) < a - b := by linarith
    have hstrict := hsm1 (firstAxisPoint b hb) (a - b) hpos
    have heqa : addToFirst (a - b) hpos.le (firstAxisPoint (K := K) b hb)
        = firstAxisPoint a ha := by
      rw [aux_addToFirst_firstAxisPoint]; exact aux_firstAxisPoint_congr (by ring)
    rw [heqa] at hstrict
    constructor
    · intro _; linarith
    · intro _; exact hstrict.1

/-- (Internal helper, not a book item.) The **numeraire value** of a bundle `x`: a real `v ≥ 0`
with `(0, x₂, …, x_K) ∼ (v, 0, …, 0)`, extracted from the supporting Lemma
`exists_numeraireValue_indiff` (`L04-L1`). Noncomputable (uses `Classical.choice`). This is the
`v` of the Claim's utility function `u(x) = x₁ + v(x₂, …, x_K)`. -/
noncomputable def numeraireValue {K : ℕ} (w : WeakPreference ↥(nonnegOrthant K))
    (hmono : w.IsMonotone) (hcont : w.IsContinuous) (hql : w.IsQuasiLinear)
    (hsm1 : w.IsStronglyMonotoneComm1) (x : ↥(nonnegOrthant K)) : ℝ :=
  (exists_numeraireValue_indiff w hmono hcont hql hsm1 x).choose

/-- (Internal helper, not a book item.) `numeraireValue x ≥ 0`. -/
theorem aux_numeraireValue_nonneg {K : ℕ} (w : WeakPreference ↥(nonnegOrthant K))
    (hmono : w.IsMonotone) (hcont : w.IsContinuous) (hql : w.IsQuasiLinear)
    (hsm1 : w.IsStronglyMonotoneComm1) (x : ↥(nonnegOrthant K)) :
    0 ≤ numeraireValue w hmono hcont hql hsm1 x :=
  (exists_numeraireValue_indiff w hmono hcont hql hsm1 x).choose_spec.choose

/-- (Internal helper, not a book item.) The defining indifference of the numeraire value:
`(0, x₂, …, x_K) ∼ (numeraireValue x, 0, …, 0)`. -/
theorem aux_numeraireValue_indiff {K : ℕ} (w : WeakPreference ↥(nonnegOrthant K))
    (hmono : w.IsMonotone) (hcont : w.IsContinuous) (hql : w.IsQuasiLinear)
    (hsm1 : w.IsStronglyMonotoneComm1) (x : ↥(nonnegOrthant K)) :
    w.Indiff (zeroFirst x)
      (firstAxisPoint (numeraireValue w hmono hcont hql hsm1 x)
        (aux_numeraireValue_nonneg w hmono hcont hql hsm1 x)) :=
  (exists_numeraireValue_indiff w hmono hcont hql hsm1 x).choose_spec.choose_spec

/-- (Internal helper, not a book item.) **Every bundle is indifferent to a first-axis point at
its utility value** `u(x) = firstCoord x + numeraireValue (zeroFirst x)`. Proof: the Lemma gives
`(0, x₂, …, x_K) ∼ (numeraireValue (zeroFirst x), 0, …, 0)` (note `zeroFirst` is idempotent);
shifting both sides along the first axis by `firstCoord x` (quasi-linearity, both directions)
turns the left side back into `x` and the right into the axis point at `numeraireValue (zeroFirst
x) + firstCoord x`. -/
theorem aux_indiff_firstAxisPoint {K : ℕ} (w : WeakPreference ↥(nonnegOrthant K))
    (hmono : w.IsMonotone) (hcont : w.IsContinuous) (hql : w.IsQuasiLinear)
    (hsm1 : w.IsStronglyMonotoneComm1) (x : ↥(nonnegOrthant K)) :
    w.Indiff x
      (firstAxisPoint (firstCoord x + numeraireValue w hmono hcont hql hsm1 (zeroFirst x))
        (add_nonneg (aux_firstCoord_nonneg x)
          (aux_numeraireValue_nonneg w hmono hcont hql hsm1 (zeroFirst x)))) := by
  have h10 := aux_numeraireValue_indiff w hmono hcont hql hsm1 (zeroFirst x)
  rw [aux_zeroFirst_idem] at h10
  have hind : w.Indiff x
      (firstAxisPoint (numeraireValue w hmono hcont hql hsm1 (zeroFirst x) + firstCoord x)
        (add_nonneg (aux_numeraireValue_nonneg w hmono hcont hql hsm1 (zeroFirst x))
          (aux_firstCoord_nonneg x))) := by
    refine ⟨?_, ?_⟩
    · have hr := aux_isQuasiLinear_addToFirst hql (zeroFirst x) _ (firstCoord x)
        (aux_firstCoord_nonneg x) h10.1
      rwa [aux_addToFirst_zeroFirst, aux_addToFirst_firstAxisPoint] at hr
    · have hr := aux_isQuasiLinear_addToFirst hql _ (zeroFirst x) (firstCoord x)
        (aux_firstCoord_nonneg x) h10.2
      rwa [aux_addToFirst_zeroFirst, aux_addToFirst_firstAxisPoint] at hr
  have hcongr :
      firstAxisPoint (K := K) (numeraireValue w hmono hcont hql hsm1 (zeroFirst x) + firstCoord x)
          (add_nonneg (aux_numeraireValue_nonneg w hmono hcont hql hsm1 (zeroFirst x))
            (aux_firstCoord_nonneg x))
        = firstAxisPoint (firstCoord x + numeraireValue w hmono hcont hql hsm1 (zeroFirst x))
          (add_nonneg (aux_firstCoord_nonneg x)
            (aux_numeraireValue_nonneg w hmono hcont hql hsm1 (zeroFirst x))) :=
    aux_firstAxisPoint_congr (add_comm _ _)
  rw [hcongr] at hind
  exact hind

/-- (Internal helper, not a book item.) **Indifference substitution**: if `x ∼ p` and `y ∼ q`
then `x ≿ y ↔ p ≿ q`. A general fact about any `WeakPreference` (uses transitivity only). -/
theorem aux_indiff_subst {X : Type*} (w : WeakPreference X) {x p y q : X}
    (hxp : w.Indiff x p) (hyq : w.Indiff y q) :
    w.rel x y ↔ w.rel p q := by
  constructor
  · intro hxy
    exact w.trans p x q hxp.2 (w.trans x y q hxy hyq.1)
  · intro hpq
    exact w.trans x p y hxp.1 (w.trans p q y hpq hyq.2)

/-!
## The quasi-linear representation Claim (Lecture 4, printed p. 58)

The book (printed p. 58, PDF p. 68, § "Special Classes of Preferences" → "Quasi-Linear
Preferences") states the **Claim**:

> Any monotonic and continuous preference relation that also satisfies strong monotonicity
> and quasi-linearity in commodity 1 can be represented by a utility function of the form
> `x₁ + v(x₂, …, x_K)`.

### The four hypotheses — strong monotonicity IN COMMODITY 1 ONLY (extractor flag ii → Reading B)

The book's phrase "… strong monotonicity **and** quasi-linearity **in commodity 1** …"
parses two ways; **Reading B — strong monotonicity in commodity 1 only**
(`IsStronglyMonotoneComm1`) is operative, as all internal book evidence shows:

1. the supporting Lemma (p. 59) is explicitly "strongly monotonic **in commodity 1**";
2. the Claim's own proof invokes "strong monotonicity in the **first commodity**" twice,
   never the global form.

So the four hypotheses are exactly those of the Lemma: `IsMonotone` (**plain**, `L04-D1`),
`IsContinuous` (`L04-D4`), `IsStronglyMonotoneComm1` (the reader-supplied commodity-1
predicate, `L04-L1`), and `IsQuasiLinear` (`L04-D15`).

### The conclusion `u(x) = x₁ + v(x₂, …, x_K)` (existence only)

`∃ v : ↥(nonnegOrthant K) → ℝ` with `Represents w (fun x => firstCoord x + v (zeroFirst x))`
(`L02-D1`: `Represents w u := ∀ x y, x ≿ y ↔ u x ≥ u y`; "represents" is the Lecture-1/2
utility-representation notion). Its two summands:

* `firstCoord x` is the numeraire amount `x₁` (the index-`0` coordinate);
* `v (zeroFirst x)` is `v` applied to `(0, x₂, …, x_K)`. Composing with `zeroFirst` (the
  numeraire-zeroing map) makes this summand depend on the **tail only**, exactly the book's
  `v(x₂, …, x_K)`. The `zeroFirst` is **load-bearing**: a bare `v x` (without `zeroFirst`)
  would let `v` see `x₁` and collapse the Claim to a triviality — every representable `u` is
  `x₁ + (u − x₁)` — so `zeroFirst` is precisely what encodes "of the tail". `v` ranges over
  the full orthant only as a domain convenience: since it is fed only zeroed-first bundles,
  only its restriction to the tail matters, and `∃ v : ℝ^K₊ → ℝ, … v (zeroFirst x) …` is
  equivalent to `∃ ṽ : (tail space) ℝ^{K−1}₊ → ℝ, … ṽ (x₂, …, x_K) …` (restrict, resp.
  extend by zeroing). This is the conclusion (to be proven), not a premise; no sign
  condition is placed on `v` (the book's `v ≥ 0` is a fact of the Lemma's construction, not
  part of the Claim — extractor flag D), and there is **no uniqueness** claim (the Claim
  asserts "a function `v`" — extractor flag E).

Stated for **general `K`** (no `K ≥ 1`), matching the file and the supporting Lemma: the
Claim is true for every `K` — vacuously at `K = 0`, where `IsStronglyMonotoneComm1` is
unsatisfiable (on the single-point orthant it demands `w.Strict x x`, false by
irreflexivity), and the book's genuine content for `K ≥ 1`. See ledger `L04-C9` for the
per-hypothesis mapping.

Named `exists_quasiLinear_utility_representation`, the `exists_…` convention of this file's
sibling existence results (`exists_continuous_utility_representation`, `L04-C1`;
`exists_numeraireValue_indiff`, `L04-L1`).
-/

/-- **Quasi-linear representation Claim** (Lecture 4, printed p. 58, boxed Claim; supported by
the Lemma `exists_numeraireValue_indiff`, `L04-L1`). A preference relation `w` (`≿`) on the
commodity space `X = ℝ^K₊` that is monotonic (**plain** `IsMonotone`), continuous, strongly
monotonic **in commodity 1** (`IsStronglyMonotoneComm1`), and quasi-linear in commodity 1
(`IsQuasiLinear`) is represented by a utility function of the form `u(x) = x₁ + v(x₂, …, x_K)`:
there exists `v : ↥(nonnegOrthant K) → ℝ` with

* `Represents w (fun x => firstCoord x + v (zeroFirst x))`,

where `firstCoord x = x₁` (the numeraire amount) and `v (zeroFirst x)` depends on the tail
`(x₂, …, x_K)` only (`zeroFirst` zeroes the numeraire). **Existence only** (no uniqueness of
`v`, no sign condition on it), and the strong-monotonicity hypothesis is the commodity-1-only
form (`IsStronglyMonotoneComm1`) — Reading B of the book's ambiguous phrase, forced by all
internal book evidence.
See the section docstring and ledger `L04-C9` for the reading choice (flag ii), the
`x₁ + v(zeroFirst x)` encoding of `u(x) = x₁ + v(x₂, …, x_K)` (why `zeroFirst` is
load-bearing, why the full orthant is a faithful domain for `v`), the existence-only /
sign-free reading (flags D/E), and the general-`K` scope. -/
theorem exists_quasiLinear_utility_representation {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K))
    (hmono : w.IsMonotone) (hcont : w.IsContinuous)
    (hsm1 : w.IsStronglyMonotoneComm1) (hql : w.IsQuasiLinear) :
    ∃ v : ↥(nonnegOrthant K) → ℝ,
      Represents w (fun x => firstCoord x + v (zeroFirst x)) := by
  -- Take `v` to be the numeraire value of the tail (`L04-L1`).
  refine ⟨numeraireValue w hmono hcont hql hsm1, ?_⟩
  intro x y
  -- Each bundle is indifferent to the first-axis point at its utility value `u`.
  have hx := aux_indiff_firstAxisPoint w hmono hcont hql hsm1 x
  have hy := aux_indiff_firstAxisPoint w hmono hcont hql hsm1 y
  -- `x ≿ y ↔ (u x, 0) ≿ (u y, 0)` (indifference substitution), and the latter
  -- `↔ u y ≤ u x = u x ≥ u y` (first-axis points ordered by value, strong monotonicity).
  rw [aux_indiff_subst w hx hy]
  exact aux_firstAxisPoint_rel_iff w hsm1 _ _ _ _

/-!
## The `k`-th-coordinate shift `x + εe_k` (shared vocabulary, generalizing `addToFirst`)

The "quasi-linearity in all commodities" Definition (printed p. 60) speaks of the shift
`x + εe_k` at an **arbitrary** commodity `k`, where `e_k` is the `k`-th standard unit vector:
the bundle equal to `x` in every coordinate except `k`, where `ε` is added. This is the
straight generalization of `addToFirst` (which fixes `k = 0`, commodity 1): `addToFirst ε hε x`
and `addToCoord ⟨0, _⟩ ε hε x` denote the same bundle for `K ≥ 1`, but `addToCoord` takes the
target coordinate as a datum, so it can add `ε` at **any** commodity.

As at commodity 1, the shift is formed in **two steps**, because over the book's signed range
it is a **partial** operation on `X`: `shiftCoord k ε x : Fin K → ℝ` is the shifted **tuple**,
defined for every real `ε`; a shifted tuple is a **bundle** only when it lies back in the
orthant, which for a signed `ε` is a genuine side condition (`xₖ + ε ≥ 0`) and for `ε ≥ 0` is
automatic. `addToCoord k ε hε x` is that automatic `ε ≥ 0` case packaged once and for all; the
Definition below ranges over the book's signed `ε` and repackages `shiftCoord` under explicit
membership arguments.

The target coordinate is selected by the decidable equality test `j = k` on `Fin K` (needing
only `Fin K`'s built-in `DecidableEq`, no order/`Zero` instance on the carrier; at `K = 0`
there is no coordinate to shift, so no `k : Fin K` exists). Both are internal modeling devices
— shared statement vocabulary — not themselves book Definitions, so they are unregistered in
the ledger (CLAUDE.md §2.8), mirroring `shiftFirst` / `addToFirst`.

### Mathlib reuse — the search, and why this shift is written out rather than as `Function.update`

**The search and its outcome** (CLAUDE.md §2.1, §7 red line 7). Mathlib's `Function.update`
— the function equal to `f` everywhere except at one point — is the primitive for a
single-coordinate change, and **nothing here is declared Mathlib-absent**. This shift is
handed its index `k : Fin K` as a datum, so — unlike at commodity 1, where an index has
first to be built from a proof of `0 < K` (see § "The first-coordinate shift `x + εe₁`") —
no index has to be produced at all, and the primitive applies directly, with no case split
and no instance binder (`Fin K`'s `DecidableEq` is already there). The two denote the
**same tuple at every `K`**, for every commodity `k`, every real `ε` and every bundle `x`:

> `shiftCoord k ε x = Function.update x.val k (x.val k + ε)`.

So this is not a notion Mathlib lacks: it is Mathlib's update primitive specialized to
"add `ε` at coordinate `k`", carrying the book's own name for `x + εe_k`.

**Why `shiftCoord` is written out anyway — and the warrant for the definition rests on these
reasons, not on the displayed equation.** The same two as at commodity 1: it is *named
statement vocabulary* for the book's own operation `x + εe_k` (CLAUDE.md §2.2, mirroring
`shiftFirst` and `scaleBundle`), with `addToCoord` adding the **orthant repackaging** — an
element of `↥(nonnegOrthant K)` carrying its membership proof — for which the ambient
`Function.update x.val … : Fin K → ℝ` has no counterpart at all; and its `if`-form unfolds
in one step at every `K`. Neither is a mathematical difference, and the registered
Definition below denotes the same predicate read either way.

**The displayed equation is a recorded correspondence, not a declaration in this file.** The
compiling artifacts behind it were produced independently by each stage of this item's audit
gate, and their provenance is the tracked audit-log slice `ledger/audit-log/Lecture04.md`,
entries `2026-08-03 — AUDIT-FINDINGS` and `2026-08-03 — AUDIT-VERDICT` of `L04-D15` /
`L04-D15-book` / `L04-D16` on the `F1 REUSE-WARRANT-CONTRADICTED` leg. Recorded here because
CLAUDE.md §2.1 (reuse before reinvention) and §7 red line 7 require the search and its
outcome to be on the record wherever the project names an operation of its own.
-/

/-- The **`k`-th-coordinate shift tuple** `x + εe_k` of a bundle `x ∈ ℝ^K₊` by a real `ε`, at
commodity `k`, in the ambient space `Fin K → ℝ`: equal to `x` in every coordinate except `k`,
where `ε` is added. Coordinate `j` is `xⱼ + ε` if `j = k` and `xⱼ` otherwise. The straight
generalization of `shiftFirst` (the commodity-1, `k = 0` case) to an arbitrary commodity
`k : Fin K`.

Defined for **every** real `ε`, including negative ones — which is why it lands in the ambient
tuple space and not in the orthant. Whoever uses it as a bundle supplies the membership
(`shiftCoord k ε x ∈ nonnegOrthant K`), which is exactly the domain guard the Definition below
carries. Shared statement vocabulary; not itself a book Definition.

**Mathlib correspondence** — at every `K`, and for every `k`, `ε` and `x`, this tuple is
Mathlib's update primitive at the incremented value,
`shiftCoord k ε x = Function.update x.val k (x.val k + ε)`: a recorded correspondence, not a
declaration in this file. The reuse search, the reasons this operation is nonetheless named
here, and the artifacts' provenance are in § "Mathlib reuse" above. -/
def shiftCoord {K : ℕ} (k : Fin K) (ε : ℝ) (x : ↥(nonnegOrthant K)) : Fin K → ℝ :=
  fun j => if j = k then x.val j + ε else x.val j

/-- The **`k`-th-coordinate shift** `x + εe_k` of a bundle `x ∈ ℝ^K₊` by a nonnegative real
`ε`, at commodity `k`, as a bundle: the tuple `shiftCoord k ε x` together with its orthant
membership. For a nonnegative shift that membership is automatic (`xₖ + ε ≥ 0` when `xₖ ≥ 0`,
`ε ≥ 0`; the other coordinates are unchanged), so it is discharged here.

This is the `ε ≥ 0` special case of the shift, packaged for the many places that only ever
shift upwards; the Definition below ranges over the book's **signed** `ε` and repackages
`shiftCoord` under explicit membership arguments instead. The straight generalization of
`addToFirst` (the commodity-1, `k = 0` case) to an arbitrary commodity `k : Fin K`. Shared
statement vocabulary; not itself a book Definition. -/
def addToCoord {K : ℕ} (k : Fin K) (ε : ℝ) (hε : 0 ≤ ε)
    (x : ↥(nonnegOrthant K)) : ↥(nonnegOrthant K) :=
  ⟨shiftCoord k ε x, fun j => by
    dsimp only [shiftCoord]
    split_ifs
    · exact add_nonneg (x.property j) hε
    · exact x.property j⟩

/-!
## Quasi-linear in all commodities (Lecture 4, printed p. 60, Definition)

The book (printed p. 60, PDF p. 70, § "Quasi-linearity in all commodities") introduces this
notion but **never formally defines** it: the section text only *characterizes* it —
"Quasi-linearity in all commodities is one way to characterize the preferences represented by a
utility function of the form `α·x = Σₖ αₖxₖ` where all coefficients are positive." — and then
uses it as a named hypothesis of the Claim `L04-C10`. Its **operational meaning** surfaces in
that Claim's proofs, which invoke "quasi-linearity in commodity 1" and "quasi-linearity in
commodity 2" as two separate facts. So the reader-supplied reading is: `≿` is **quasi-linear in
all commodities** iff it is quasi-linear in commodity `k` for **every** commodity `k` — the
conjunction over all `k` of the single-commodity condition, generalizing the commodity-1
Definition `IsQuasiLinear` (`L04-D15`, whose `e₁` becomes `e_k`).

Concretely: for **all** commodities `k`, **all** bundles `x, y ∈ X`, and **every real** `ε`
for which both shifted bundles stay in `X`,

> if `x ≿ y` then `(x + εe_k) ≿ (y + εe_k)`,

where `e_k` is the `k`-th standard unit vector, so `x + εe_k` adds `ε` to coordinate `k` only.

This is a **property of a preference relation** (a predicate on `≿`), not a claim to be proven.
Each conjunct has the exact logical shape of `IsQuasiLinear`: a **single one-way implication**
(no converse / not an iff), both relations the **weak** `≿`, the shift range the book's signed
one.

### The `ε` range — lost by our printing, recovered from the printing our file descends from

This notion inherits its shift range from the per-commodity sentence on printed p. 58, which is
the only place the book states one: printed p. 60 prints **no definitional sentence at all** for
the all-commodities term, and so prints no range either.

**Our own copy — the 2025 printing — prints no range on p. 58:** the sentence ends "… where
`e₁ = (1, 0, …, 0)` and ε." — a period, mid-clause. The clause is carried intact by the
printing our file descends from, the **2020 printing**, printed p. 55: "… `(y + εe₁)` **(where
`e₁ = (1, 0, …, 0)` and ε is a real number (see fig. 4.4).**" The evidence for that recovery —
the descent argument, the sibling homotheticity definition printed on p. 57, and the
superseded "`ε > 0`" of the 2005 first edition (sha256 `d464dd80…`) — is set out once, in §
"The `ε` range" of the file docstring, and is not restated here. So the range the book states
at this spot is **"ε is a real number"**: `ε` signed, the shift applied wherever it stays
inside `X = ℝ^K₊` — read here at every commodity, exactly as the commodity-1 Definition reads
it at `e₁`, and rendered as such below. (Nothing is lost at p. 60 itself: no definitional
sentence for the term exists in either of the two printings examined — our own copy (the
2025 printing) and the 2020 printing, each read on a page render; no other printing was
examined — and the reading formalized here is the reader-supplied one described above.)

As at commodity 1, over the signed range the printed one-way implication yields its own converse
(apply it at the shifted bundles with `−ε`), so the notion is a two-way translation invariance at
every commodity — a consequence of the book's own sentence, not an addition to it. Equivalently,
it is the translation-*iff* on nonnegative shifts, which is the shape in which the same condition
is rendered locally at `K = 2` for Problem Set 4, Problem 2.

Our own copy's damaged p. 58 sentence stays registered **verbatim and untouched** as the separate
record **`L04-D15-book`**: recovering the clause from another printing does not unprint the damage
in the edition this project formalizes.

### Encoding

* `≿` is `WeakPreference ↥(nonnegOrthant K)` (`L01-D2` / `L04-D1`), borne by the input's *type*.
* `x + εe_k` is the coordinatewise `k`-th shift **tuple** `shiftCoord k ε x` (see § "The
  `k`-th-coordinate shift"): `xⱼ + ε` at `j = k`, `xⱼ` elsewhere, formed in the ambient
  `Fin K → ℝ`. Over a signed range that tuple need not be a bundle, so the two membership
  arguments `hx`, `hy` repackage it into the orthant subtype — the **domain guard**, identical
  in role and classification to `L04-D15`'s (`LEAN-ONLY`: the shift is a partial operation on
  `X` and `≿` is a relation on `X`, so without them the conclusion does not denote; for `ε ≥ 0`
  they hold automatically).
* "in all commodities" is `∀ k : Fin K` — the commodities `1, …, K` are the indices `0, …, K−1`.
* both `x ≿ y` and `(x + εe_k) ≿ (y + εe_k)` are the **weak** `w.rel`; the implication is
  one-directional (printed on p. 58 as "implies"); `ε` ranges over the book's recovered signed
  range, `(ε : ℝ)`.

The bare property carries **no** monotonicity, continuity, or strong-monotonicity condition,
and no utility-representation: those are the separate hypotheses / conclusion of the Claim
`L04-C10` that uses this notion, not part of the Definition. `K : ℕ` is left free (no `K ≥ 1`):
a Definition has no conclusion to weaken (at `K = 0` the `∀ k : Fin 0` is vacuous, so every
preference is degenerately quasi-linear in all commodities), matching `L04-D1`–`L04-D15`.
-/

/-- **Quasi-linear in all commodities** (Lecture 4, printed p. 60, § "Quasi-linearity in all
commodities" — a term the book **uses but never formally defines**; this is the reader-supplied
formalization inferred from the section's usage, generalizing the commodity-1 Definition
`IsQuasiLinear` (`L04-D15`) from `e₁` to every `e_k`). A preference relation `w` (`≿`) on the
commodity space `X = ℝ^K₊` is **quasi-linear in all commodities** iff it is quasi-linear in
commodity `k` for **every** commodity `k`: for all `k`, all bundles `x, y`, and **every real**
`ε` for which both shifted bundles stay in `X`,

* `x ≿ y → (x + εe_k) ≿ (y + εe_k)`,

where `e_k` is the `k`-th standard unit vector and `x + εe_k = shiftCoord k ε x` adds `ε` to
coordinate `k` only. A single one-way implication per commodity (no converse), with both
relations the **weak** `≿` (`w.rel`) — the same conventions as `IsQuasiLinear` (`L04-D15`), of
which this is the conjunction over all `k` (the `k = 0` conjunct is the commodity-1 condition of
`L04-D15`, re-expressed via `shiftCoord`). Carries **no** monotonicity / continuity /
strong-monotonicity —
those are the separate hypotheses of the representation Claim `L04-C10` that uses this notion.

**The `ε` range is the book's, recovered.** The range this notion inherits is the one printed
with the commodity-1 sentence: our own copy — the 2025 printing — lost it (printed p. 58 ends
"… and ε."), and the
printing our file descends from carries it intact (the 2020 printing, printed p. 55: "… and ε is
a real number (see fig. 4.4)."), i.e. `ε` **signed**, the shift applied wherever it stays in `X`.
Printed p. 60 states no range of its own in either of the two printings examined (our own copy
— the 2025 printing — and the 2020 printing; no other printing was examined). Our own copy's
damaged sentence stays registered verbatim and untouched as **`L04-D15-book`**.

**The two membership arguments are a domain guard, not a hypothesis of the book's** — exactly as
in `L04-D15`: over a signed range `x + εe_k` is a *partial* operation on `X`, and the printed
sentence applies `≿` to the shifted bundles, which presupposes they lie in `X`. For `ε ≥ 0` they
hold automatically. See ledger `L04-D16` for their classification.

Over the signed range the printed one-way implication yields its own converse at every commodity
— apply it at the shifted bundles with `−ε` — so this predicate is equally the translation-*iff*
on nonnegative shifts.

See the section docstring and ledger `L04-D16` for the rest: the disclosure that this
formalizes an undefined book term (the section states the represented-utility
characterization `α·x = Σ αₖxₖ`, with the operational per-commodity meaning read off p. 60's
own proofs), the recovered range and the printing evidence for it, that both relations are the
weak `≿`, and that the implication is one-directional as printed. -/
def _root_.Rubinstein.Lecture01.WeakPreference.IsQuasiLinearAll {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) : Prop :=
  ∀ (k : Fin K) (x y : ↥(nonnegOrthant K)) (ε : ℝ)
    (hx : shiftCoord k ε x ∈ nonnegOrthant K) (hy : shiftCoord k ε y ∈ nonnegOrthant K),
    w.rel x y → w.rel ⟨shiftCoord k ε x, hx⟩ ⟨shiftCoord k ε y, hy⟩

/-- (Internal helper, not a book item.) The **nonnegative-shift instance** of quasi-linearity in
all commodities — the `addToCoord` counterpart of `aux_isQuasiLinear_addToFirst`. At `ε ≥ 0` the
shifted tuple is automatically a bundle, so the Definition's two membership guards are discharged
by `addToCoord` itself and the condition reads `x ≿ y → (x + εe_k) ≿ (y + εe_k)` on the packaged
bundles. An *instance* of the Definition, not a weaker variant of it. -/
theorem aux_isQuasiLinearAll_addToCoord {K : ℕ} {w : WeakPreference ↥(nonnegOrthant K)}
    (hqla : w.IsQuasiLinearAll) (k : Fin K) (x y : ↥(nonnegOrthant K)) (ε : ℝ) (hε : 0 ≤ ε)
    (hxy : w.rel x y) :
    w.rel (addToCoord k ε hε x) (addToCoord k ε hε y) :=
  hqla k x y ε (addToCoord k ε hε x).property (addToCoord k ε hε y).property hxy

/-!
## The all-commodities linear representation Claim (Lecture 4, printed p. 60, Claim `L04-C10`)

The book (printed p. 60, PDF p. 70, § "Quasi-linearity in all commodities"):

> **Claim.** Any continuous preference relation `≿` on `ℝ^K₊` satisfying strong monotonicity
> and quasi-linearity in all commodities can be represented by a utility function of the form
> `α·x = ∑ₖ αₖxₖ`.

The section's intro sentence adds the coefficient sign: this characterizes "the preferences
represented by a utility function of the form `α·x = ∑ₖ αₖxₖ` where **all coefficients are
positive**." A one-way existential ("if … then there exists such an `α`"), not an iff; no
uniqueness of `α`.

### Hypotheses — exactly the three the book lists (no more)

The Claim's stated "if …" inputs are precisely **(i) continuity**, **(ii) strong monotonicity**,
**(iii) quasi-linearity in all commodities**. Unlike its sibling Claim `L04-C9` (p. 58, quasi-
linear in commodity 1), this Claim does **not** separately list "monotonic" — and that omission
is the interpretive key below. We add no `IsMonotone` hypothesis: doing so would be a hypothesis
the book does not state (CLAUDE.md §7 red line 4).

### The strong-monotonicity reading — GLOBAL `IsStronglyMonotone` (`L04-D2`), vs `L04-C9`

The book writes bare "strong monotonicity" with **no** per-commodity qualifier, so the faithful
literal rendering is the book's **defined** term "strong monotonicity" (p. 49) — the *global*
`WeakPreference.IsStronglyMonotone` (`L04-D2`: `(∀k, xₖ ≥ yₖ) ∧ x ≠ y → x ≻ y`). This is a
deliberate, disclosed choice, and it **diverges** from the sibling `L04-C9`, whose "strong
monotonicity" we read as the commodity-1-only `IsStronglyMonotoneComm1`. The divergence
is principled, not an inconsistency:

* **`L04-C9` (commodity 1 only).** There the operative notion is genuinely per-commodity-1:
  the global reading would make `L04-C9`'s *separately listed* "monotonic" redundant (for
  `0 < K`, global strong mono ⟹ plain monotone — `aux_stronglyMonotone_monotone`).

* **`L04-C10` (all commodities).** No separate monotonicity hypothesis is needed here, unlike
  `L04-C9`: for `0 < K`, global strong monotonicity **implies** plain monotonicity
  (`IsMonotone`) — `aux_stronglyMonotone_monotone`, in this file.

Reusing the audited `L04-D2` (rather than inventing a bespoke "strong-mono-in-all-commodities"
predicate) is the right call: existing vocabulary, faithful to the book's literal term.
Surfaced for the gate-(a) faithfulness check.

### Conclusion — a positive linear utility `α·x`

`u(x) = α·x = ∑ₖ αₖxₖ` is `linearValue α` (`Rubinstein.Lecture04.AlgebraicLinearOrdering`, the
book's p. 56 inner product `v·x`, reused). The coefficient sign `∀ k, 0 < α k` is included as a
conjunct **of the conclusion** (to be *proven*, not a premise — no laundering): the book's intro
sentence states "all coefficients are positive". Existence of `α` only — no uniqueness
(extractor flag 3, Reading A).

### SCOPE — general `K` stated, matching `L04-L1`/`L04-C9`

We register the **general-`K`** statement — the Claim *as the book states it* ("`≿` on `ℝ^K₊`",
arbitrary `K`). The book's two proofs cover **only `K = 2`** ("Following are two proofs for the
case of `K = 2`. The general proof for any `K` is left for the problem set."), and the general
case rests on **Cauchy's functional equation** (Proof 2), so it is a genuinely harder,
problem-set exercise — a **durable book fact for the planner/prover** (the general case is not
spoon-fed), **not** a reason to weaken the statement. Narrowing to `K = 2` would silently drop
the generality the book claims (CLAUDE.md §2.5, §6.1); the general-`K` claim is assigned as a
problem (i.e. provable, not left open), so stating it is faithful. Same scope decision as the
sibling `L04-L1` / `L04-C9`.

`K : ℕ` is left free (no `K ≥ 1`): the Claim is true for every `K` — at `K = 0` the single-point
orthant makes all three hypotheses hold and the conclusion holds with the empty coefficient
vector (`∑ over Fin 0 = 0`, and `≿` is total on one point), so it is true (not vacuous-false)
there; the book's genuine content is at `K ≥ 1`. Matches `L04-D1`–`L04-D16`.

Named `exists_positiveLinear_utility_representation`, the `exists_…_utility_representation`
convention of this lecture's existence Claims (`exists_continuous_utility_representation`,
`L04-C1`; `exists_quasiLinear_utility_representation`, `L04-C9`); the `positiveLinear` records
the represented form (a positive-coefficient linear utility `α·x`). See ledger `L04-C10`.
-/

/-!
## Proof-internal scaffolding for the all-commodities Claim `L04-C10`

The following `def`s and lemmas are **proof-internal helpers** for the Claim below. None is a
book item, so none is registered in the ledger (CLAUDE.md §2.8); each is marked
`-- (Internal helper, not a book item.)`.

The strategy (following the book's Proof 2 via Cauchy's functional equation, generalized to any
`K`): reuse the commodity-1 representation `L04-C9`, `u(x) = firstCoord x + numeraireValue
(zeroFirst x)` (its numeraire-value construction), show `u` is **additive along each coordinate**
(`u(x + δe_k) = u x + incr k δ`), so each single-commodity increment `incr k` solves Cauchy's
equation and is monotone, hence linear (`incr k δ = (incr k 1)·δ`), and telescope over the
coordinates to `u x = ∑ₖ (incr k 1)·xₖ = linearValue α x`, with each `α k = incr k 1 > 0`.

The three C10 hypotheses feed C9 through the bridges below (`IsStronglyMonotone → IsMonotone`,
`IsQuasiLinearAll → IsQuasiLinear`, `IsStronglyMonotone → IsStronglyMonotoneComm1`), all valid for
`K ≥ 1` (the `K = 0` case is degenerate and handled separately in the main proof).
-/

/-- (Internal helper, not a book item.) The coordinates of `addToCoord k ε hε x`. -/
@[simp] theorem addToCoord_val {K : ℕ} (k : Fin K) (ε : ℝ) (hε : 0 ≤ ε)
    (x : ↥(nonnegOrthant K)) (j : Fin K) :
    (addToCoord k ε hε x).val j = if j = k then x.val j + ε else x.val j := rfl

/-- (Internal helper, not a book item.) The **zero bundle** `(0, …, 0)` of `ℝ^K₊`. -/
def zeroBundle {K : ℕ} : ↥(nonnegOrthant K) := ⟨fun _ => 0, fun _ => le_refl 0⟩

/-- (Internal helper, not a book item.) The coordinates of `zeroBundle`. -/
@[simp] theorem zeroBundle_val {K : ℕ} (j : Fin K) : (zeroBundle (K := K)).val j = 0 := rfl

/-- (Internal helper, not a book item.) The **first-coordinate shift** `addToFirst` is the
`k = 0` case of the arbitrary-commodity shift `addToCoord` (for `K ≥ 1`). -/
theorem aux_addToFirst_eq_addToCoord {K : ℕ} (hK : 0 < K) (ε : ℝ) (hε : 0 ≤ ε)
    (x : ↥(nonnegOrthant K)) :
    addToFirst ε hε x = addToCoord ⟨0, hK⟩ ε hε x := by
  apply Subtype.ext; funext j
  simp only [addToFirst_val, addToCoord_val]
  by_cases h : j = (⟨0, hK⟩ : Fin K)
  · rw [if_pos (show j.val = 0 by rw [h]), if_pos h]
  · rw [if_neg (fun hv => h (Fin.ext hv)), if_neg h]

/-- (Internal helper, not a book item.) The **first-coordinate shift tuple** `shiftFirst` is the
`k = 0` case of the arbitrary-commodity shift tuple `shiftCoord` (for `K ≥ 1`) — the signed-`ε`,
tuple-level form of `aux_addToFirst_eq_addToCoord`. -/
theorem aux_shiftFirst_eq_shiftCoord {K : ℕ} (hK : 0 < K) (ε : ℝ) (x : ↥(nonnegOrthant K)) :
    shiftFirst ε x = shiftCoord ⟨0, hK⟩ ε x := by
  funext j
  simp only [shiftFirst, shiftCoord]
  by_cases h : j = (⟨0, hK⟩ : Fin K)
  · rw [if_pos (show j.val = 0 by rw [h]), if_pos h]
  · rw [if_neg (fun hv => h (Fin.ext hv)), if_neg h]

/-- (Internal helper, not a book item.) **Bridge C10 → C9 (monotonicity).** Global strong
monotonicity implies plain monotonicity (for `K ≥ 1`, so a strict-in-every-coordinate antecedent
gives distinctness). -/
theorem aux_stronglyMonotone_monotone {K : ℕ} (hK : 0 < K)
    (w : WeakPreference ↥(nonnegOrthant K)) (hsm : w.IsStronglyMonotone) : w.IsMonotone := by
  constructor
  · intro x y hdom
    by_cases hxy : x = y
    · rw [hxy]; exact w.refl y
    · exact (hsm x y hdom hxy).1
  · intro x y hdom
    apply hsm x y (fun k => (hdom k).le)
    intro hxy
    have h0 := hdom ⟨0, hK⟩
    rw [hxy] at h0
    exact lt_irrefl _ h0

/-- (Internal helper, not a book item.) **Bridge C10 → C9 (quasi-linearity).** Quasi-linearity in
all commodities implies quasi-linearity in commodity 1 (for `K ≥ 1`). -/
theorem aux_quasiLinearAll_quasiLinear {K : ℕ} (hK : 0 < K)
    (w : WeakPreference ↥(nonnegOrthant K)) (hqla : w.IsQuasiLinearAll) : w.IsQuasiLinear := by
  intro x y ε hx hy hxy
  have hx' : shiftCoord (⟨0, hK⟩ : Fin K) ε x ∈ nonnegOrthant K := by
    rw [← aux_shiftFirst_eq_shiftCoord hK ε x]; exact hx
  have hy' : shiftCoord (⟨0, hK⟩ : Fin K) ε y ∈ nonnegOrthant K := by
    rw [← aux_shiftFirst_eq_shiftCoord hK ε y]; exact hy
  have ex : (⟨shiftFirst ε x, hx⟩ : ↥(nonnegOrthant K))
      = ⟨shiftCoord (⟨0, hK⟩ : Fin K) ε x, hx'⟩ :=
    Subtype.ext (aux_shiftFirst_eq_shiftCoord hK ε x)
  have ey : (⟨shiftFirst ε y, hy⟩ : ↥(nonnegOrthant K))
      = ⟨shiftCoord (⟨0, hK⟩ : Fin K) ε y, hy'⟩ :=
    Subtype.ext (aux_shiftFirst_eq_shiftCoord hK ε y)
  rw [ex, ey]
  exact hqla ⟨0, hK⟩ x y ε hx' hy' hxy

/-- (Internal helper, not a book item.) **Bridge C10 → C9 (strong monotonicity in commodity 1).**
Global strong monotonicity implies strong monotonicity in commodity 1 (for `K ≥ 1`: adding `ε > 0`
to commodity 1 weakly dominates and differs). -/
theorem aux_stronglyMonotone_comm1 {K : ℕ} (hK : 0 < K)
    (w : WeakPreference ↥(nonnegOrthant K)) (hsm : w.IsStronglyMonotone) :
    w.IsStronglyMonotoneComm1 := by
  intro x ε hε
  apply hsm (addToFirst ε hε.le x) x
  · intro k
    simp only [addToFirst_val]
    split_ifs
    · linarith [hε.le]
    · exact le_refl _
  · intro hcontra
    have h0 := congrArg (fun b => b.val ⟨0, hK⟩) hcontra
    rw [addToFirst_val, if_pos (rfl : (⟨0, hK⟩ : Fin K).val = 0)] at h0
    linarith

/-!
### The Cauchy-kernel: a monotone, additive-on-the-half-line map is linear

The analytic core (the book's Proof 2). A standalone, reusable fact about `ℝ → ℝ`: a function that
vanishes at `0`, is additive on the nonnegative half-line, and is monotone there, is linear on it
(`h δ = h 1 · δ` for `δ ≥ 0`). Route (scout-confirmed): additivity + `h 0 = 0` are exactly the
fields of an `AddMonoidHom ℝ≥0 → ℝ`, whose `ℚ≥0`-linearity is free (`map_nnratCast_smul`), and the
monotone squeeze between rational brackets (`le_of_forall_rat_lt_imp_le` /
`le_of_forall_lt_rat_imp_le`) pins the real value. -/

/-- (Internal helper, not a book item.) **Cauchy kernel.** A function `h : ℝ → ℝ` that vanishes at
`0`, is additive on `[0, ∞)` (`h (s + t) = h s + h t` for `s, t ≥ 0`), and is monotone on `[0, ∞)`,
satisfies `h δ = h 1 · δ` for every `δ ≥ 0`. Standalone and reusable. -/
theorem monotone_additive_halfline_linear (h : ℝ → ℝ) (h0 : h 0 = 0)
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → h (s + t) = h s + h t)
    (hmon : ∀ s t : ℝ, 0 ≤ s → s ≤ t → h s ≤ h t) :
    ∀ δ : ℝ, 0 ≤ δ → h δ = h 1 * δ := by
  -- Build the additive monoid hom `H : ℝ≥0 →+ ℝ`, `H t = h t`.
  set H : NNReal →+ ℝ :=
    { toFun := fun t => h (t : ℝ)
      map_zero' := by simpa using h0
      map_add' := fun s t => by
        change h ((s + t : NNReal) : ℝ) = h (s : ℝ) + h (t : ℝ)
        rw [NNReal.coe_add]
        exact hadd (s : ℝ) (t : ℝ) s.coe_nonneg t.coe_nonneg } with hHdef
  have hH : ∀ t : NNReal, H t = h (t : ℝ) := fun _ => rfl
  -- ℚ≥0-linearity of `H` gives linearity of `h` on nonnegative rationals.
  have hrat : ∀ q : ℚ, 0 ≤ q → h (q : ℝ) = h 1 * (q : ℝ) := by
    intro q hq
    have key := map_nnratCast_smul H NNReal ℝ q.toNNRat (1 : NNReal)
    simp only [smul_eq_mul, mul_one] at key
    rw [hH, hH] at key
    have eA : ((q.toNNRat : NNReal) : ℝ) = (q : ℝ) := by
      have : ((q.toNNRat : NNReal) : ℝ) = ((q.toNNRat : ℚ) : ℝ) := by norm_cast
      rw [this, Rat.coe_toNNRat q hq]
    have eC : ((q.toNNRat : ℝ)) = (q : ℝ) := by
      have : ((q.toNNRat : ℝ)) = ((q.toNNRat : ℚ) : ℝ) := by norm_cast
      rw [this, Rat.coe_toNNRat q hq]
    rw [eA, eC, NNReal.coe_one, mul_comm] at key
    exact key
  -- `h 1 ≥ 0` and `h δ ≥ 0`.
  have hc0 : 0 ≤ h 1 := by have := hmon 0 1 (le_refl 0) (by norm_num); rwa [h0] at this
  intro δ hδ
  have hδ0 : 0 ≤ h δ := by have := hmon 0 δ (le_refl 0) hδ; rwa [h0] at this
  rcases eq_or_lt_of_le hc0 with hc | hc
  · -- `h 1 = 0`: show `h δ = 0`.
    rw [← hc, zero_mul]
    refine le_antisymm ?_ hδ0
    obtain ⟨q, hq⟩ := exists_rat_gt δ
    have hqnn : (0 : ℝ) ≤ (q : ℝ) := le_of_lt (lt_of_le_of_lt hδ hq)
    have hqrat : (0 : ℚ) ≤ q := by exact_mod_cast hqnn
    have := hmon δ (q : ℝ) hδ (le_of_lt hq)
    rw [hrat q hqrat, ← hc, zero_mul] at this
    exact this
  · -- `h 1 > 0`: squeeze `h δ = h 1 · δ`.
    set c : ℝ := h 1 with hcdef
    set y : ℝ := h δ / c with hydef
    have hyδ : y = δ := by
      apply le_antisymm
      · -- `y ≤ δ`
        apply le_of_forall_lt_rat_imp_le
        intro q hqδ
        have hqnn : (0 : ℝ) ≤ (q : ℝ) := le_of_lt (lt_of_le_of_lt hδ hqδ)
        have hqrat : (0 : ℚ) ≤ q := by exact_mod_cast hqnn
        have hle : h δ ≤ h (q : ℝ) := hmon δ (q : ℝ) hδ (le_of_lt hqδ)
        rw [hrat q hqrat] at hle
        rw [hydef, div_le_iff₀ hc]
        rw [mul_comm] at hle
        exact hle
      · -- `δ ≤ y`
        apply le_of_forall_rat_lt_imp_le
        intro q hqδ
        rcases lt_or_ge q (0 : ℚ) with hq0 | hq0
        · have hqneg : (q : ℝ) < 0 := by exact_mod_cast hq0
          rw [hydef]
          have : (0 : ℝ) ≤ h δ / c := div_nonneg hδ0 (le_of_lt hc)
          linarith
        · have hqnn : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
          have hle : h (q : ℝ) ≤ h δ := hmon (q : ℝ) δ hqnn (le_of_lt hqδ)
          rw [hrat q hq0] at hle
          rw [hydef, le_div_iff₀ hc]
          rw [mul_comm] at hle
          exact hle
    have hdiv : h δ / c = δ := by rw [← hydef]; exact hyδ
    rw [div_eq_iff (ne_of_gt hc)] at hdiv
    rw [hdiv]; ring

/-!
### The `restrictTo` partial-bundle (telescoping scaffold)

For the coordinate-by-coordinate telescoping `u x = ∑ₖ incr k xₖ`, we sum over a growing finset of
coordinates. `restrictTo S x` is the bundle agreeing with `x` on `S` and `0` off `S`; adding one
coordinate `k ∉ S` is `addToCoord k xₖ`, so a `Finset.induction_on` over `S` (base `∅ = zeroBundle`,
full `univ = x`) drives the telescoping. Proof-internal data scaffolding (a `def`, not a
`lemma`). -/

/-- (Internal helper, not a book item.) The **restriction** of a bundle `x` to a finset `S` of
coordinates: equal to `x` on `S`, `0` off `S`. -/
def restrictTo {K : ℕ} (S : Finset (Fin K)) (x : ↥(nonnegOrthant K)) : ↥(nonnegOrthant K) :=
  ⟨fun j => if j ∈ S then x.val j else 0, fun j => by
    dsimp only
    split_ifs
    · exact x.property j
    · exact le_refl 0⟩

/-- (Internal helper, not a book item.) The coordinates of `restrictTo S x`. -/
@[simp] theorem restrictTo_val {K : ℕ} (S : Finset (Fin K)) (x : ↥(nonnegOrthant K)) (j : Fin K) :
    (restrictTo S x).val j = if j ∈ S then x.val j else 0 := rfl

/-- (Internal helper, not a book item.) `restrictTo ∅` is the zero bundle. -/
theorem restrictTo_empty {K : ℕ} (x : ↥(nonnegOrthant K)) : restrictTo ∅ x = zeroBundle := by
  apply Subtype.ext; funext j
  simp [restrictTo_val, zeroBundle_val]

/-- (Internal helper, not a book item.) `restrictTo univ` is the bundle itself. -/
theorem restrictTo_univ {K : ℕ} (x : ↥(nonnegOrthant K)) : restrictTo Finset.univ x = x := by
  apply Subtype.ext; funext j
  simp only [restrictTo_val, Finset.mem_univ, if_true]

/-- (Internal helper, not a book item.) Adding a fresh coordinate `k ∉ S` to `restrictTo S x` is
`addToCoord k xₖ`. -/
theorem restrictTo_insert {K : ℕ} (S : Finset (Fin K)) (x : ↥(nonnegOrthant K)) (k : Fin K)
    (hk : k ∉ S) :
    restrictTo (insert k S) x = addToCoord k (x.val k) (x.property k) (restrictTo S x) := by
  apply Subtype.ext; funext j
  simp only [restrictTo_val, addToCoord_val]
  by_cases hjk : j = k
  · subst hjk; simp [hk]
  · simp [hjk, Finset.mem_insert]

/-- **All-commodities linear representation Claim** (Lecture 4, printed p. 60, PDF p. 70, boxed
Claim). A preference relation `w` (`≿`) on the commodity space `X = ℝ^K₊` that is continuous,
strongly monotonic, and quasi-linear in all commodities is represented by a **positive linear**
utility `u(x) = α·x = ∑ₖ αₖxₖ`: there exists a value vector `α : Fin K → ℝ` with **every
`αₖ > 0`** such that `linearValue α` (`= ∑ₖ αₖ·xₖ`, the book's p. 56 inner product `α·x`)
represents `w`.

Hypotheses are exactly the three the book lists — **continuity** (`IsContinuous`, `L04-D4`),
**strong monotonicity** (`IsStronglyMonotone`, `L04-D2`, the **global** notion — see below),
and **quasi-linearity in all commodities** (`IsQuasiLinearAll`, `L04-D16`); no separate
`IsMonotone` (the book's Claim does not list it; for `0 < K` global strong monotonicity implies
it — `aux_stronglyMonotone_monotone`). Positivity of `α` and existence of `α` sit in the
**conclusion** (proven, not premises); existence only, no uniqueness.

**The strong-monotonicity reading is the GLOBAL `IsStronglyMonotone` (`L04-D2`)** — the literal
book term "strong monotonicity" (no per-commodity qualifier). This deliberately **differs from
the sibling `L04-C9`**, which uses the commodity-1-only `IsStronglyMonotoneComm1`. See
the section docstring and ledger `L04-C10` for this reading (the `L04-C9`/`L04-C10` divergence),
the positivity-in-conclusion / existence-only reading, the general-`K` scope (the book proves
only `K = 2`, general via Cauchy left to the problem set), and the reuse of `linearValue` for
`α·x`. -/
theorem exists_positiveLinear_utility_representation {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K))
    (hcont : w.IsContinuous) (hsm : w.IsStronglyMonotone)
    (hqla : w.IsQuasiLinearAll) :
    ∃ α : Fin K → ℝ, (∀ k, 0 < α k) ∧ Represents w (linearValue α) := by
  rcases Nat.eq_zero_or_pos K with hK0 | hK
  · -- `K = 0`: the orthant is a single point; the empty coefficient vector works.
    subst hK0
    refine ⟨fun k => k.elim0, fun k => k.elim0, ?_⟩
    intro x y
    have hxy : x = y := Subtype.ext (funext fun k => k.elim0)
    subst hxy
    exact ⟨fun _ => le_refl _, fun _ => w.refl x⟩
  · -- `K ≥ 1`: the main argument via the `L04-C9` utility and the Cauchy kernel.
    -- Feed the C9 hypotheses through the bridges.
    have hmono := aux_stronglyMonotone_monotone hK w hsm
    have hql := aux_quasiLinearAll_quasiLinear hK w hqla
    have hsm1 := aux_stronglyMonotone_comm1 hK w hsm
    -- The C9 utility `u(x) = x₁ + numeraireValue(zeroFirst x)`.
    set u : ↥(nonnegOrthant K) → ℝ :=
      fun x => firstCoord x + numeraireValue w hmono hcont hql hsm1 (zeroFirst x) with hu_def
    have hu_val : ∀ b, u b = firstCoord b + numeraireValue w hmono hcont hql hsm1 (zeroFirst b) :=
      fun _ => rfl
    -- `u` represents `w` (the C9 Claim body).
    have hu : Represents w u := by
      intro x y
      have hx := aux_indiff_firstAxisPoint w hmono hcont hql hsm1 x
      have hy := aux_indiff_firstAxisPoint w hmono hcont hql hsm1 y
      rw [aux_indiff_subst w hx hy]
      exact aux_firstAxisPoint_rel_iff w hsm1 _ _ _ _
    -- Indifference ⟹ equal utility.
    have hu_indiff : ∀ a b, w.Indiff a b → u a = u b := fun a b hab =>
      le_antisymm ((hu b a).mp hab.2) ((hu a b).mp hab.1)
    -- `numeraireValue(zeroBundle) = 0`, hence `u(zeroBundle) = 0`.
    have hnv0 : numeraireValue w hmono hcont hql hsm1 (zeroBundle (K := K)) = 0 := by
      have hz1 : zeroFirst (zeroBundle (K := K)) = zeroBundle := by
        apply Subtype.ext; funext j; simp [zeroFirst_val, zeroBundle_val]
      have hzf0 : (zeroBundle (K := K)) = firstAxisPoint (0 : ℝ) (le_refl 0) := by
        apply Subtype.ext; funext j; simp [zeroBundle_val, firstAxisPoint_val]
      have hnn := aux_numeraireValue_nonneg w hmono hcont hql hsm1 (zeroBundle (K := K))
      have hind := aux_numeraireValue_indiff w hmono hcont hql hsm1 (zeroBundle (K := K))
      rw [hz1] at hind
      have hrel : w.rel (firstAxisPoint (0 : ℝ) (le_refl 0))
          (firstAxisPoint (numeraireValue w hmono hcont hql hsm1 zeroBundle) hnn) := by
        rw [← hzf0]; exact hind.1
      have hle := (aux_firstAxisPoint_rel_iff w hsm1 0 _ (le_refl 0) hnn).mp hrel
      linarith
    have huzero : u (zeroBundle (K := K)) = 0 := by
      rw [hu_val]
      have hz1 : zeroFirst (zeroBundle (K := K)) = zeroBundle := by
        apply Subtype.ext; funext j; simp [zeroFirst_val, zeroBundle_val]
      rw [hz1, hnv0, add_zero]
      simp [firstCoord, zeroBundle_val]
    -- `u(firstAxisPoint c) = c`.
    have hu_axis : ∀ (c : ℝ) (hc : 0 ≤ c), u (firstAxisPoint c hc) = c := by
      intro c hc
      rw [hu_val]
      have hfc : firstCoord (firstAxisPoint (K := K) c hc) = c := by
        rw [aux_firstCoord_eq _ ⟨0, hK⟩ rfl, firstAxisPoint_val, if_pos rfl]
      have hzf : zeroFirst (firstAxisPoint (K := K) c hc) = zeroBundle := by
        apply Subtype.ext; funext j
        simp only [zeroFirst_val, firstAxisPoint_val, zeroBundle_val]
        split_ifs <;> rfl
      rw [hfc, hzf, hnv0, add_zero]
    -- Shifting a first-axis point along commodity `k` raises `u` by `u(addToCoord k δ zeroBundle)`.
    have hu_shift : ∀ (k : Fin K) (a : ℝ) (ha : 0 ≤ a) (δ : ℝ) (hδ : 0 ≤ δ),
        u (addToCoord k δ hδ (firstAxisPoint a ha)) = a + u (addToCoord k δ hδ zeroBundle) := by
      intro k a ha δ hδ
      by_cases hk0 : k.val = 0
      · have e1 : addToCoord k δ hδ (firstAxisPoint a ha)
            = firstAxisPoint (a + δ) (by linarith) := by
          apply Subtype.ext; funext j
          simp only [addToCoord_val, firstAxisPoint_val]
          by_cases hj0 : j.val = 0
          · have hjk : j = k := Fin.ext (hj0.trans hk0.symm)
            rw [if_pos hjk, if_pos hj0, if_pos hj0]
          · have hjk : j ≠ k := fun hh => hj0 (by rw [hh]; exact hk0)
            rw [if_neg hjk, if_neg hj0, if_neg hj0]
        have e2 : addToCoord k δ hδ (zeroBundle (K := K)) = firstAxisPoint δ hδ := by
          apply Subtype.ext; funext j
          simp only [addToCoord_val, zeroBundle_val, firstAxisPoint_val]
          by_cases hj0 : j.val = 0
          · have hjk : j = k := Fin.ext (hj0.trans hk0.symm)
            rw [if_pos hjk, if_pos hj0, zero_add]
          · have hjk : j ≠ k := fun hh => hj0 (by rw [hh]; exact hk0)
            rw [if_neg hjk, if_neg hj0]
        have hL : u (addToCoord k δ hδ (firstAxisPoint a ha)) = a + δ := by
          rw [e1]; exact hu_axis (a + δ) (by linarith)
        have hR : u (addToCoord k δ hδ (zeroBundle (K := K))) = δ := by
          rw [e2]; exact hu_axis δ hδ
        rw [hL, hR]
      · have hk0' : (⟨0, hK⟩ : Fin K) ≠ k := fun hh => hk0 (by rw [← hh])
        have hfc1 : firstCoord (addToCoord k δ hδ (firstAxisPoint a ha)) = a := by
          rw [aux_firstCoord_eq _ ⟨0, hK⟩ rfl, addToCoord_val, if_neg hk0', firstAxisPoint_val,
              if_pos rfl]
        have hfc2 : firstCoord (addToCoord k δ hδ (zeroBundle (K := K))) = 0 := by
          rw [aux_firstCoord_eq _ ⟨0, hK⟩ rfl, addToCoord_val, if_neg hk0', zeroBundle_val]
        have hzf : zeroFirst (addToCoord k δ hδ (firstAxisPoint a ha))
                 = zeroFirst (addToCoord k δ hδ (zeroBundle (K := K))) := by
          apply Subtype.ext; funext j
          simp only [zeroFirst_val, addToCoord_val, firstAxisPoint_val, zeroBundle_val]
          split_ifs <;> ring
        rw [hu_val, hu_val, hfc1, hfc2, hzf]
        ring
    -- Additivity of `u` along commodity `k` for a general bundle (the crux).
    have hu_add : ∀ (k : Fin K) (y : ↥(nonnegOrthant K)) (δ : ℝ) (hδ : 0 ≤ δ),
        u (addToCoord k δ hδ y) = u y + u (addToCoord k δ hδ zeroBundle) := by
      intro k y δ hδ
      have hyi := aux_indiff_firstAxisPoint w hmono hcont hql hsm1 y
      have hshift : w.Indiff (addToCoord k δ hδ y) (addToCoord k δ hδ _) :=
        ⟨aux_isQuasiLinearAll_addToCoord hqla k _ _ δ hδ hyi.1,
          aux_isQuasiLinearAll_addToCoord hqla k _ _ δ hδ hyi.2⟩
      have heq := hu_indiff _ _ hshift
      rw [heq, hu_shift k _ _ δ hδ, hu_val y]
    -- The single-commodity increment `incr k` (clamped to `[0,∞)` so it is total).
    set incr : Fin K → ℝ → ℝ :=
      fun k δ => u (addToCoord k (max δ 0) (le_max_right δ 0) zeroBundle) with hincr_def
    have hincr_eq : ∀ (k : Fin K) (δ : ℝ) (hδ : 0 ≤ δ),
        incr k δ = u (addToCoord k δ hδ zeroBundle) := by
      intro k δ hδ
      have hbeq : addToCoord k (max δ 0) (le_max_right δ 0) (zeroBundle (K := K))
          = addToCoord k δ hδ zeroBundle := by
        apply Subtype.ext; funext j
        simp only [addToCoord_val, zeroBundle_val, max_eq_left hδ]
      simp only [hincr_def]
      rw [hbeq]
    -- Each `incr k` solves Cauchy's equation and is monotone, hence linear.
    have hincr_lin : ∀ (k : Fin K) (δ : ℝ), 0 ≤ δ → incr k δ = incr k 1 * δ := by
      intro k
      refine monotone_additive_halfline_linear (incr k) ?_ ?_ ?_
      · rw [hincr_eq k 0 (le_refl 0)]
        have h0b : addToCoord k (0 : ℝ) (le_refl 0) (zeroBundle (K := K)) = zeroBundle := by
          apply Subtype.ext; funext j; simp [addToCoord_val, zeroBundle_val]
        rw [h0b, huzero]
      · intro s t hs ht
        rw [hincr_eq k s hs, hincr_eq k t ht, hincr_eq k (s + t) (add_nonneg hs ht)]
        have hcompose : addToCoord k (s + t) (add_nonneg hs ht) (zeroBundle (K := K))
            = addToCoord k t ht (addToCoord k s hs zeroBundle) := by
          apply Subtype.ext; funext j
          simp only [addToCoord_val, zeroBundle_val]
          split_ifs <;> ring
        rw [hcompose]
        exact hu_add k (addToCoord k s hs zeroBundle) t ht
      · intro s t hs hst
        rw [hincr_eq k s hs, hincr_eq k t (le_trans hs hst)]
        apply (hu (addToCoord k t (le_trans hs hst) zeroBundle) (addToCoord k s hs zeroBundle)).mp
        apply hmono.1
        intro j
        simp only [addToCoord_val, zeroBundle_val]
        split_ifs <;> linarith
    -- Assemble: `α k = incr k 1`.
    refine ⟨fun k => incr k 1, ?_, ?_⟩
    · -- Positivity: `incr k 1 > 0` from strong monotonicity.
      intro k
      change 0 < incr k 1
      rw [hincr_eq k 1 zero_le_one, ← huzero]
      have hstr : w.Strict (addToCoord k 1 zero_le_one (zeroBundle (K := K))) zeroBundle := by
        apply hsm
        · intro j
          simp only [addToCoord_val, zeroBundle_val]
          split_ifs <;> linarith
        · intro hcontra
          have hval : (addToCoord k 1 zero_le_one (zeroBundle (K := K))).val k
              = (zeroBundle (K := K)).val k := by rw [hcontra]
          rw [addToCoord_val, if_pos rfl] at hval
          simp only [zeroBundle_val] at hval
          linarith
      have h2 : ¬ (u (addToCoord k 1 zero_le_one (zeroBundle (K := K))) ≤ u zeroBundle) :=
        fun hge => hstr.2 ((hu zeroBundle (addToCoord k 1 zero_le_one zeroBundle)).mpr hge)
      exact not_le.mp h2
    · -- Representation: `u x = ∑ₖ incr k xₖ = linearValue α x`.
      have htel : ∀ x, u x = ∑ k, incr k (x.val k) := by
        intro x
        have key : ∀ S : Finset (Fin K),
            u (restrictTo S x) = ∑ k ∈ S, incr k (x.val k) := by
          intro S
          induction S using Finset.induction_on with
          | empty => rw [restrictTo_empty, huzero, Finset.sum_empty]
          | @insert a s ha ih =>
            rw [restrictTo_insert s x a ha, hu_add a (restrictTo s x) (x.val a) (x.property a),
                ih, Finset.sum_insert ha, hincr_eq a (x.val a) (x.property a)]
            ring
        have hu_univ := key Finset.univ
        rw [restrictTo_univ] at hu_univ
        exact hu_univ
      have hUeq : linearValue (fun k => incr k 1) = u := by
        funext x
        rw [linearValue, htel x]
        apply Finset.sum_congr rfl
        intro k _
        exact (hincr_lin k (x.val k) (x.property k)).symm
      rw [hUeq]
      exact hu

end Rubinstein.Lecture04
