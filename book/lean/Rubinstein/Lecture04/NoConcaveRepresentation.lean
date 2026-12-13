/-
Lecture 4 — Consumer Preferences: continuous + convex preferences need not have a
concave utility representation.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition).

This file formalizes the **Claim** on printed p. 54 (PDF p. 64), in the paragraph
closing the "Concavity and Quasi-Concavity" discussion of Lecture 4:

> "Furthermore, continuous and convex preferences might not have a utility
> representation by any concave function. For example, consider the relation on the
> set `ℝ` defined by `x ≿ y` if `x ≥ y` or `y < 0`."

(Both relation glyphs read off a 1200-dpi render of that page: the `≥` carries its bar and
the `<` does not. `pdftotext` prints `≿` as `%`.)

The Claim — the passage's **first** sentence: there is a preference relation on `X = ℝ`
that is continuous and convex yet is represented by **no** concave utility function. It is
an existence (counterexample) claim — the negation of "every continuous convex preference
has a concave representation". The passage's **second** sentence offers a specific relation
as the witness; that example sentence lacks, as printed, the continuity claimed
for it and is registered separately, verbatim and untouched, as the book-literal record
`L04-C4-book` (see below).

### Carrier — the WHOLE real line `ℝ`, not the nonnegative orthant

The book states this example on `X = ℝ` (the *entire* real line), a **different**
carrier from the commodity space `ℝ^K₊ = ↥(nonnegOrthant K)` on which the rest of
Lecture 4 works. So the Lecture-4 orthant predicates `WeakPreference.IsContinuous`
(`L04-D4`) and `WeakPreference.IsConvex1` (`L04-D5`) — hard-wired to the orthant carrier
and the Euclidean distance — do **not** apply here. We render the book's own continuity
and convexity notions for the `ℝ` carrier directly: continuity in the metric ε-form with
`d(x, y) = |x − y|` (the standard distance on `ℝ`), and convexity 1 with the plain real
convex combination `α·x + (1 − α)·y` (on `ℝ`, a module, no orthant-membership side
condition arises). These are the two internal statement-vocabulary predicates
`IsContinuousReal` / `IsConvex1Real` below (not book Definitions in their own right — the
book gives no separate continuity or convexity definition for `ℝ`, it applies the same
p. 49 / p. 52 notions to this example — so they are unregistered modeling devices,
CLAUDE.md §2.8, mirroring `IsContinuousOnOrthant` for `L04-C1`).

The orthant-boundness of `L04-D4` / `L04-D5` is **not** the whole warrant, and the
difference between the two predicates matters downstream: the **Lecture-2** continuity
predicates `WeakPreference.Continuous` (`L02-D3`) and `WeakPreference.ContinuousGraph`
(`L02-D4`) are generic over `[MetricSpace X]` and **do** apply at `X = ℝ`, and
`IsContinuousReal` is propositionally equivalent to the first of them — it is kept only
because it renders printed p. 49's own single-`ε` sentence literally. `IsConvex1Real`, by
contrast, is filed as an **unregistered** file-local device; the candidate enumeration
behind that filing — the search actually run, the closed list it returned, each candidate's
`#check`ed type, and the criterion each fails — is recorded once, in ledger `L04-C4-book`'s
STEP 3, term 1, and is not restated here. See the "statement vocabulary" section docstring
below for the continuity fact and what turns on it. The witness is
deliberately **non-monotone** on
the full line (`−1 ≿ −2` and `−2 ≿ −1`, so `−1 ∼ −2` though `−1 > −2`): monotonicity and
the `ℝ^K₊` carrier are intentionally absent and must not be introduced.

### The printed example is a BOOK-ISSUE; this file states our corrected target

The book **prints** its example relation with a *strict* lower clause: `x ≿ y :⟺ (x ≥ y) ∨
(y < 0)`. That printed relation is a **genuine** preference relation on `ℝ` — reflexive,
complete on distinct pairs, transitive — so it is not "inconsistent"; and it **is** convex
(Convexity 1 read on `ℝ`) and it **has** no concave utility representation. What is false
is the page's ascription of **continuity** to it. At `(a, b) = (0, −1)` we have `0 ≻ −1`,
yet for every `ε > 0` the point `−ε/2` lies within `ε` of `0` while `−1 ≿ −ε/2` (the right
disjunct, since `−ε/2 < 0`), so no `ε` separates a neighbourhood of `0` from one of `−1`.
The failure is not an artifact of one rendering: it holds under printed p. 49's continuity
sentence transcribed directly in the ambient metric, under `IsContinuousReal` below, and
under the registered Lecture-2 continuity `WeakPreference.Continuous` (`L02-D3`).
**Continuity is the sole failing conjunct.**

Our witness carries the weak `≤` instead: `x ≿ y :⟺ (x ≥ y) ∨ (y ≤ 0)`. That is **a
different relation, not a glyph fix.** The two differ exactly on `{(x, 0) : x < 0}`:
`−1 ≿ 0` holds for ours and fails for the printed one, and `0 ≻ −1` holds for the printed
one and fails for ours — which is the very pair at which the printed relation's continuity
breaks. The indifference classes change, not one symbol.

So this is the **two-entry disposition** (CLAUDE.md §2.8), never a typo correction:

* the book's printed example sentence stays registered **verbatim and untouched** as the
  book-literal record **`L04-C4-book`**, recorded `BOOK-ISSUE` and **never `DONE`** — the
  owner rules on the printed claim, not this file;
* **this file states our corrected self-set target.** The substituted witness is disclosed
  openly here, in the ledger entry `L04-C4` (rowed **BOOK-ISSUE**, with the compiling
  counterexample that earns it and the paired record's ID), and in `STATUS.md`.

The passage's *Claim* — "continuous and convex preferences might not have a utility
representation by any concave function" — is **true**, and it is exactly what the theorem
below asserts; only the printed *example* offered for it lacks continuity. The witness is
bundled inside the existential (playbook A5), so the substitution is a choice of witness
and never a change to what the Claim says. Provenance of every artifact named here: the
tracked audit-log slice `ledger/audit-log/Lecture04.md`.

### Concavity — reuse of Mathlib `ConcaveOn`

"`u` is concave" is the book's p. 53 reminder: "for all `x, y`, and `λ ∈ [0, 1]`,
`u(λx + (1 − λ)y) ≥ λu(x) + (1 − λ)u(y)`". This is exactly Mathlib's
`ConcaveOn ℝ Set.univ u` (for `u : ℝ → ℝ`, on all of `ℝ`): its inequality
`a·u(x) + b·u(y) ≤ u(a·x + b·y)` for `a, b ≥ 0` with `a + b = 1` is the book's with
`a = λ`, `b = 1 − λ`. The bundled `Convex ℝ Set.univ` conjunct is trivially true
(`convex_univ`), so it imposes **no** extra condition on `u` — a faithful reuse
(CLAUDE.md §2.1), not a smuggled hypothesis.

Import narrowly (CLAUDE.md §3.4): `Rubinstein.Lecture01.Indifference` supplies
`WeakPreference` and its induced strict `WeakPreference.Strict`;
`Rubinstein.Lecture02.Utility` supplies the representation predicate `Represents`
(`L02-D1`); `Mathlib.Analysis.Convex.Function` supplies `ConcaveOn` (and, transitively,
the real absolute value and `Set.univ` convexity). No Lecture-4 orthant file is imported:
this counterexample lives on `ℝ`, not the commodity space, and the import graph stays
acyclic (CLAUDE.md §3.3).
-/

import Rubinstein.Lecture01.Indifference
import Rubinstein.Lecture02.Utility
import Mathlib.Analysis.Convex.Function

namespace Rubinstein.Lecture04

open Rubinstein.Lecture01
open Rubinstein.Lecture02

/-!
## Continuity and convexity of a preference on `X = ℝ` (statement vocabulary)

The Claim needs the book's continuity and convexity notions on the carrier `X = ℝ`.
Lecture 4's registered predicates `WeakPreference.IsContinuous` (`L04-D4`) and
`WeakPreference.IsConvex1` (`L04-D5`) are fixed to the commodity space
`↥(nonnegOrthant K)` and the Euclidean distance, so they do not apply to the whole line.
`IsContinuousReal` / `IsConvex1Real` render the *same* book notions for the `ℝ` carrier;
they are internal modeling devices for stating this one counterexample (not book
Definitions — the book gives no separate `ℝ` definitions, it reuses the p. 49 / p. 52
notions — so they are unregistered, CLAUDE.md §2.8), exactly as `IsContinuousOnOrthant`
is for `L04-C1`.

**Relation to the registered Lecture-2 continuity — recorded because the warrant above,
on its own, is incomplete.** The orthant predicates `L04-D4` / `L04-D5` are inapplicable
here, but other registered candidates do apply: the **Lecture-2** predicates
`WeakPreference.Continuous` (`L02-D3`) and `WeakPreference.ContinuousGraph` (`L02-D4`) are
generic over `[MetricSpace X]` and therefore **do** apply at `X = ℝ`. `IsContinuousReal` is
**propositionally equivalent** to `L02-D3` at every `w : WeakPreference ℝ`: the antecedents
agree because `¬ (y ≿ x)` is exactly the strict `x ≻ y` for a `WeakPreference` (reflexivity
plus completeness on distinct pairs), and a single radius and two independent radii
interconvert by `min`. It is kept rather than replaced because it renders **this page's own
sentence** literally — printed p. 49's single `ε` and its two strict `≻`s, with
`d(x, y) = |x − y|` — and nothing hangs on the choice, the two predicates defining the same
class of continuous preferences on `ℝ`. `IsConvex1Real`, by contrast, is filed as an
**unregistered** file-local device. The candidate enumeration behind that filing is
recorded once, in ledger `L04-C4-book`'s STEP 3, term 1 — the search actually run, the
closed list of declarations it returned, each with its `#check`ed type and the criterion it
fails — and it is not restated here. Two facts from that enumeration are repeated because
this file's own reader needs them: `WeakPreference.IsLambdaConvex` (`L04-D10`) and
`WeakPreference.IsLambdaStrictlyConvex` (`L04-D11`), which the book introduces on printed
p. 54 as another definition of convex preferences, are carrier-generic
(`{X} → WeakPreference X → Set (X → X → Prop) → Prop`) and **do** elaborate at
`WeakPreference ℝ`; and what disqualifies that pair as a counterpart of `IsConvex1Real` is
the free parameter `Λ`, not the carrier — at `ℝ` its type is
`WeakPreference ℝ → Set (ℝ → ℝ → Prop) → Prop`, not `WeakPreference ℝ → Prop`, so neither
is a predicate of `w` alone, and both absolutizations of `Λ` are degenerate
(`∃ Λ, w.IsLambdaConvex Λ` holds for any `w : WeakPreference ℝ`, taking `Λ = {⊤}`;
`∀ Λ, w.IsLambdaConvex Λ` fails as soon as `w` has a single strict pair, taking
`Λ = {⊥}`). Artifact provenance for both: the tracked audit-log slice
`ledger/audit-log/Lecture04.md`.
-/

/-- **Continuity of a preference on `X = ℝ`** (Lecture 4, printed p. 49 continuity notion,
applied on the whole line, `d(x, y) = |x − y|`). A preference `w` (`≿`) on `ℝ` is
*continuous* iff

* `∀ a b, a ≻ b → ∃ ε > 0, ∀ x y, (|x − a| < ε ∧ |y − b| < ε) → x ≻ y`,

where `≻` is the induced strict preference `WeakPreference.Strict` (`L01`) and the
distance on `ℝ` is the absolute value `|·|`. This is the book's single-`ε` open-ball
continuity (the Lecture-4 form, `L04-D4`) specialized to the carrier `X = ℝ` with the
standard real distance `d(x, y) = |x − y|` (the metric-specialization the extractor
flagged; on `ℝ` the standard distance is the absolute value). Internal
statement-vocabulary for the counterexample Claim `L04-C4` (not a book Definition, so
unregistered). **Propositionally equivalent to the registered `WeakPreference.Continuous`
(`L02-D3`) at every `w : WeakPreference ℝ`** — see the section docstring above for why the
literal p. 49 form is kept and what the equivalence rests on. See the module docstring and
ledger `L04-C4` for the encoding. -/
def IsContinuousReal (w : WeakPreference ℝ) : Prop :=
  ∀ a b : ℝ, w.Strict a b →
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y : ℝ, (|x - a| < ε ∧ |y - b| < ε) → w.Strict x y

/-- **Convexity 1 of a preference on `X = ℝ`** (Lecture 4, printed p. 52, Convexity 1,
applied on the whole line). A preference `w` (`≿`) on `ℝ` *satisfies convexity 1* iff,
for all `x, y` and all `α ∈ (0, 1)`,

* `x ≿ y → α·x + (1 − α)·y ≿ y`,

both relations the **weak** `≿` (`w.rel`). This is the book's Convexity 1 (`L04-D5`)
specialized to the carrier `X = ℝ`; on `ℝ` (a module) the convex combination is the plain
real `α·x + (1 − α)·y`, with no orthant-membership side condition (unlike the orthant
`convexCombination` of `L04-D5`). Internal statement-vocabulary for the counterexample
Claim `L04-C4` (not a book Definition, so unregistered). Unlike `IsContinuousReal`, it is
not equated here with any registered declaration: the candidate enumeration behind that
filing — the search actually run, the closed list it returned, each candidate's `#check`ed
type, and the criterion each fails — is recorded once, in ledger `L04-C4-book`'s STEP 3,
term 1. See the module and section docstrings and ledger `L04-C4` for the encoding. -/
def IsConvex1Real (w : WeakPreference ℝ) : Prop :=
  ∀ (x y : ℝ) (α : ℝ), 0 < α → α < 1 → w.rel x y → w.rel (α * x + (1 - α) * y) y

/-!
## The printed p. 54 example sentence — the book-literal record `L04-C4-book`

The passage's **second** sentence, printed p. 54 (PDF p. 64), is:

> "For example, consider the relation on the set `ℝ` defined by `x ≿ y` if `x ≥ y` or
> `y < 0`."

RECORD-SHAPE: NO DECLARATION — the book defines no "convex" at this object type; nothing is registered under this ID.

The object type this sentence applies its terms to is a preference relation on the whole
real line, `WeakPreference ℝ`. Of its terms, "continuous" **is** registered at that object
type — `WeakPreference.Continuous` (`L02-D3`) is generic over `[MetricSpace X]` and so
applies at `X = ℝ` unchanged — and so are "utility representation" (`Represents`, `L02-D1`)
and "preferences" (`WeakPreference`, `L01-D2`). **"Convex" and "concave function" are not —
not in a form this sentence can use.** For each of those two terms, ledger `L04-C4-book`'s
STEP 3 records the search actually run, the closed list that search returned, each
candidate's `#check`ed type, and the criterion each candidate fails; the enumeration lives
there and is not restated here. What this file's reader needs from it is two points.
First, the p. 52 geometric renderings `L04-D5` / `L04-D6` / `L04-D7` are typed at
`↥(nonnegOrthant K)` and so do not elaborate at `WeakPreference ℝ`, while the Λ-convexity
pair `L04-D10` / `L04-D11` — printed on this very page and registered carrier-generically —
**does** elaborate there but is a predicate of `w` **and** a family `Λ` that the sentence
supplies nowhere (absolutizing `Λ` gives a property true of any `w`, at `Λ = {⊤}`, or false
of any `w` with a strict pair, at `Λ = {⊥}`); `IsConvex1Real` above is an unparameterized
rendering at this object type and is a file-local modeling device, filed unregistered.
Second, "concave function" is rendered here by Mathlib's `ConcaveOn ℝ Set.univ`, which
carries neither a `book-reference/` Definition item nor, on the search STEP 3 records, a
gate-passed `— (definiens) —` row. Under the record shape's own asymmetry — doubt resolves
to the no-declaration form, never to a declaration — **nothing is registered under
`L04-C4-book`** and the record stays in the ledger.

Read that for exactly what it says: it is a gap in **registration**, not in meaning. The
meaning of "convex" is *not* open at `ℝ`. Read on the line, the book's three p. 52 notions
coincide for every `WeakPreference ℝ` — reflexivity, completeness and transitivity are all
it takes — so no declaration here would have to elect among them, and the Convexity-1
reading is definitionally what `IsConvex1Real` above already is. The further notion the
book prints in this stretch, *Strict Convexity* (printed p. 53), it itself sets apart as a
stronger one — "Convexity also has a stronger version:" — and, read on the line, it
separates nothing here: it fails for the printed relation and for `noConcaveWitness` alike.

Stated plainly so the record is not misread: this silence is **not** what makes the printed
sentence false. What fails is the sentence's ascription of **continuity** to the named
relation — a conjunct whose vocabulary *is* registered — and it fails under three named
renderings: `IsContinuousReal` above, the registered `WeakPreference.Continuous`
(`L02-D3`), and printed p. 49's own sentence transcribed directly in the ambient metric.
Under all three of the p. 52 readings the printed relation **is** convex. The full record,
its four-box table and the compiling counterexample that earns its
`BOOK-ISSUE` are in `ledger/book-reference/Lecture04.md` under `L04-C4-book`; artifact
provenance is the tracked audit-log slice `ledger/audit-log/Lecture04.md`.
-/

/-!
## Continuous + convex preferences need not have a concave representation (p. 54, Claim)

The book (printed p. 54, PDF p. 64), closing the "Concavity and Quasi-Concavity"
discussion:

> "Furthermore, continuous and convex preferences might not have a utility
> representation by any concave function. For example, consider the relation on the set
> `ℝ` defined by `x ≿ y` if `x ≥ y` or `y < 0`."

The **first** sentence is the Claim formalized here, and it is true. The **second** — the
example offered for it — lacks, as printed, the continuity claimed for it and is registered
separately, untouched, as `L04-C4-book` (section above).

### Logical shape and encoding

A **closed existence claim**: there **exists** a preference `≿` on `X = ℝ` that is
continuous **and** convex yet is represented by **no** concave utility function. Rendered
as a single closed `∃` whose witness carries every datum inside it (playbook A5), so no
typeclass instance ever lands on the signature:

* `∃ w : WeakPreference ℝ, …` — the witness is a `WeakPreference ℝ`, so being a genuine
  preference relation (**reflexive**, **complete** on distinct pairs, **transitive** —
  the book's completeness + transitivity, `L01-D2`) is borne by the witness's *type* and
  proven in the construction, **not** laundered as a hypothesis;
* `IsContinuousReal w` — continuity on `ℝ` (`d = |·|`, single-`ε`, strict `≻`), above;
* `IsConvex1Real w` — convexity 1 on `ℝ` (both weak `≿`), above;
* `∀ u : ℝ → ℝ, ConcaveOn ℝ Set.univ u → ¬ Represents w u` — the negated existential
  "no concave `u` represents `≿`": for every concave `u` (`ConcaveOn ℝ Set.univ`, the
  book's p. 53 reminder), `u` fails to represent `≿` (`Represents w u = ∀ x y, x ≿ y ↔
  u x ≥ u y`, `L02-D1`).

The whole conjunction is the **conclusion** to be proven; nothing is assumed. In
particular there is **no** monotonicity hypothesis and **no** `ℝ^K₊` carrier — the
witness is deliberately non-monotone on the full line (see the module docstring).

### The substituted witness — a disclosed departure from the printed example

The book's printed example `x ≿ y :⟺ (x ≥ y) ∨ (y < 0)` is a genuine preference relation
on `ℝ`, is convex, and has no concave representation, but it is **not continuous** under
printed p. 49's own definition (at `(a, b) = (0, −1)`), so the page's ascription of
continuity to it is false. Our witness is the **different** relation `x ≿ y :⟺ (x ≥ y) ∨
(y ≤ 0)`; the two differ exactly on `{(x, 0) : x < 0}`, so this is a substitution and not a
glyph fix. It is a **disclosed departure from the printed text**, rowed **BOOK-ISSUE** in
ledger `L04-C4`, paired with the untouched book-literal record `L04-C4-book`, and stated in
`STATUS.md` — not a typo correction and not a silent fix. Because the witness lives inside
the existential, the substitution is a choice of witness; the statement asserts only the
book's Claim ("*some* continuous convex preference on `ℝ` has no concave representation"),
which is true. Full rationale in the module docstring.
-/

/-- Our substituted witness relation for the `L04-C4` counterexample: the preference `≿` on
`ℝ` defined by `x ≿ y :⟺ (x ≥ y) ∨ (y ≤ 0)`. It is reflexive, complete on distinct pairs,
and transitive, hence a genuine `WeakPreference ℝ`. **It is not the relation printed on
p. 54** — the book prints `y < 0`, a different relation, recorded untouched as
`L04-C4-book`. (Internal helper — the proof-internal witness of the counterexample, not a
book item; CLAUDE.md §2.8.) -/
def noConcaveWitness : WeakPreference ℝ where
  rel := fun x y => x ≥ y ∨ y ≤ 0
  refl := fun x => Or.inl (le_refl x)
  complete := fun x y _ =>
    (le_total x y).elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inl (Or.inl h))
  trans := fun _ _ _ hxy hyz => by
    rcases hxy with hxy | hxy
    · rcases hyz with hyz | hyz
      · exact Or.inl (le_trans hyz hxy)
      · exact Or.inr hyz
    · rcases hyz with hyz | hyz
      · exact Or.inr (le_trans hyz hxy)
      · exact Or.inr hyz

/-- Strictness of the `L04-C4` witness: `a ≻ b ↔ (0 < a ∧ b < a)`. The load-bearing
characterization behind continuity. (Internal helper, not a book item.) -/
theorem noConcaveWitness_strict_iff (a b : ℝ) :
    noConcaveWitness.Strict a b ↔ (0 < a ∧ b < a) := by
  change (b ≤ a ∨ b ≤ 0) ∧ ¬ (a ≤ b ∨ a ≤ 0) ↔ (0 < a ∧ b < a)
  constructor
  · rintro ⟨-, h2⟩
    simp only [not_or, not_le] at h2
    exact ⟨h2.2, h2.1⟩
  · rintro ⟨ha, hba⟩
    refine ⟨Or.inl (le_of_lt hba), ?_⟩
    simp only [not_or, not_le]
    exact ⟨hba, ha⟩

/-- Continuity of the `L04-C4` witness (`IsContinuousReal`, `d = |·|`). From
`noConcaveWitness_strict_iff`, `a ≻ b` gives `0 < a` and `b < a`; the radius
`ε = min a ((a − b) / 2)` separates a neighbourhood of `a` (all positive) from one of `b`
(all below it). (Internal helper, not a book item.) -/
theorem noConcaveWitness_continuous : IsContinuousReal noConcaveWitness := by
  intro a b hab
  rw [noConcaveWitness_strict_iff] at hab
  obtain ⟨ha, hba⟩ := hab
  refine ⟨min a ((a - b) / 2), lt_min ha (by linarith), ?_⟩
  rintro x y ⟨hx, hy⟩
  rw [noConcaveWitness_strict_iff]
  rw [abs_lt] at hx hy
  have hεa : min a ((a - b) / 2) ≤ a := min_le_left _ _
  have hεb : min a ((a - b) / 2) ≤ (a - b) / 2 := min_le_right _ _
  exact ⟨by linarith [hx.1], by linarith [hx.1, hy.2]⟩

/-- Convexity 1 of the `L04-C4` witness (`IsConvex1Real`). If `x ≿ y` via `x ≥ y` then
`α·x + (1 − α)·y − y = α·(x − y) ≥ 0`; if via `y ≤ 0` the right disjunct carries over.
(Internal helper, not a book item.) -/
theorem noConcaveWitness_convex : IsConvex1Real noConcaveWitness := by
  intro x y α hα _ hxy
  rcases hxy with hxy | hxy
  · refine Or.inl ?_
    have hle : y ≤ x := hxy
    nlinarith [mul_nonneg hα.le (sub_nonneg.mpr hle)]
  · exact Or.inr hxy

/-- Any representing `u` is constant on the bottom class `{y ≤ 0}` of the `L04-C4`
witness: for `p, q ≤ 0` both `p ≿ q` and `q ≿ p` hold (right disjunct), so
`u p = u q`. (Internal helper, not a book item.) -/
theorem noConcaveWitness_bottom_const (u : ℝ → ℝ)
    (hrep : Represents noConcaveWitness u) (p q : ℝ) (hp : p ≤ 0) (hq : q ≤ 0) :
    u p = u q := by
  have hpq : u p ≥ u q := (hrep p q).mp (Or.inr hq)
  have hqp : u q ≥ u p := (hrep q p).mp (Or.inr hp)
  exact le_antisymm hqp hpq

/-- The `L04-C4` witness has **no concave representation**: any concave `u` fails to
represent it. Since `1 ≿ 0` but not `0 ≿ 1`, a representation forces `u 0 < u 1`; and
`u (−1) = u 0` (both in the bottom class). Concavity at `0 = ½·(−1) + ½·1` then gives
`½·u(−1) + ½·u 1 ≤ u 0`, i.e. `u 1 ≤ u 0` — a contradiction. (Internal helper, not a book
item.) -/
theorem noConcaveWitness_no_concave (u : ℝ → ℝ) (hcon : ConcaveOn ℝ Set.univ u) :
    ¬ Represents noConcaveWitness u := by
  intro hrep
  have hnot01 : ¬ noConcaveWitness.rel 0 1 := by
    rintro (h | h)
    · norm_num at h
    · norm_num at h
  have hlt : u 0 < u 1 := by
    rcases lt_or_ge (u 0) (u 1) with h | h
    · exact h
    · exact absurd ((hrep 0 1).mpr h) hnot01
  have hm1 : u (-1) = u 0 :=
    noConcaveWitness_bottom_const u hrep (-1) 0 (by norm_num) (le_refl 0)
  have hcc := hcon.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hcc
  have harg : (1 / 2 : ℝ) * (-1) + 1 / 2 * 1 = 0 := by norm_num
  rw [harg] at hcc
  linarith [hcc, hm1, hlt]

/-- **Claim** (Lecture 4, printed p. 54). There exists a preference relation `w` (`≿`) on
`X = ℝ` that is **continuous** (`IsContinuousReal`, `d = |·|`) and **convex**
(`IsConvex1Real`, Convexity 1) yet is represented by **no concave** utility function: for
every `u : ℝ → ℝ` with `ConcaveOn ℝ Set.univ u`, `u` does not represent `w`
(`¬ Represents w u`, `L02-D1`).

A closed existence claim (playbook A5): completeness and transitivity of `≿` are carried
by the `WeakPreference ℝ` type (`L01-D2`) and proven in the witness's construction — **not**
assumed as hypotheses — and there is **no** monotonicity and **no** `ℝ^K₊` carrier (the
witness is non-monotone on the full line). This is **our corrected self-set target**: the
witness `x ≿ y :⟺ (x ≥ y) ∨ (y ≤ 0)` is a **different relation** from the book's printed
`y < 0` example, which is not continuous as printed and stays registered untouched as
`L04-C4-book` (see the module and section docstrings; `L04-C4` in the ledger, where the
substitution is rowed **BOOK-ISSUE**). The sentence this theorem states — the passage's
Claim — is the book's own and is unchanged.
Named for the *absence* of a concave representation, distinct from `L04-C1`'s
`exists_continuous_utility_representation` (which *builds* a representation on the orthant
under monotonicity). See the section docstring and ledger `L04-C4` for the encoding. -/
theorem exists_continuous_convex_no_concave_representation :
    ∃ w : WeakPreference ℝ,
      IsContinuousReal w ∧ IsConvex1Real w ∧
        ∀ u : ℝ → ℝ, ConcaveOn ℝ Set.univ u → ¬ Represents w u :=
  ⟨noConcaveWitness, noConcaveWitness_continuous, noConcaveWitness_convex,
    noConcaveWitness_no_concave⟩

end Rubinstein.Lecture04
