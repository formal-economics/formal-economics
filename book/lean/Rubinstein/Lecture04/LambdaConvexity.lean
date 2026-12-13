/-
Lecture 4 — Consumer Preferences: Λ-convexity of a preference relation.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition).

This file formalizes the subsection *Another Perspective on the Convexity of
Preferences* → **Λ-Convexity** and its stronger sibling **Strict Λ-convexity** of
Lecture 4 (printed p. 54, PDF p. 64). The book offers an alternative viewpoint on
convex preferences: fix a family `Λ` of "orderings" over the alternative set —
thought of as basic criteria the agent uses to evaluate alternatives — and call a
preference *Λ-convex* when, for every reference point `y`, at least one criterion in
`Λ` has "advancing" it as a **necessary** condition for being strictly preferred to
`y`. **Λ-strict convexity** strengthens that requirement: advancing a critical
ordering must be necessary for moving beneficially from `y` to *any distinct
alternative at least as good as* `y` — i.e. the same inclusion with the larger
left-hand set `{x | x ≿ y ∧ x ≠ y}` in place of `{x | x ≻ y}`.

This is a **distinct** perspective from the geometric convexity of `Convexity.lean`
(the three equivalent definitions on the commodity space `ℝ^K₊`): its carrier is a
**general** set `X`, not the commodity space, and it speaks of an externally given
family of criteria rather than convex combinations of bundles. It is its own book
subsection and its own concept, so it lives in its own file (CLAUDE.md §2.3, §3.1 —
grow on demand). It reuses Lecture 1's preference world unchanged.

Import narrowly (CLAUDE.md §3.4): `Rubinstein.Lecture01.Indifference` supplies the
preference relation `WeakPreference` (`≽`, `L01-D2`) together with its induced
**strict** relation `WeakPreference.Strict` (`≻`, the asymmetric part of `≽`);
`Rubinstein.Lecture01.OrderExtension` supplies `IsCompleteOrdering` (a strict total
order — the book's *"complete, asymmetric, transitive"* — reused to render both a
member of `Λ` as a **strict ordering** and the placement order of the finite-case
Claim below) and the `[Finite X]` instance path (`Mathlib.Data.Fintype.Basic`);
`Rubinstein.Lecture02.Utility` supplies `WeakPreference.exists_isMinimalIn_and_isMaximalIn`
and `Rubinstein.Lecture02.aux_exists_bottom` (existence of extremal alternatives),
used in the finite-case Claim's proof. The dependency runs one way (CLAUDE.md §3.3 —
Lecture 4 on Lecture 1 and Lecture 2, both earlier, acyclic, book-honest).
`Mathlib.Data.Set.Basic` supplies the set-builder `{x | …}` and `⊆` used to render
the book's inclusion `{x | x ≻ y} ⊆ {x | x ▷ y}` literally.
-/

import Rubinstein.Lecture01.Indifference
import Rubinstein.Lecture01.OrderExtension
import Rubinstein.Lecture02.Utility
import Mathlib.Data.Set.Basic

namespace Rubinstein.Lecture04

open Rubinstein.Lecture01

variable {X : Type*}

/-!
## Λ-Convexity and the critical ordering at `y` (Lecture 4, printed p. 54, PDF p. 64)

The book (printed p. 54, subsection *Another Perspective on the Convexity of
Preferences* → **Λ-Convexity**):

> Let `Λ` be a set of orderings over `X`. […] A preference relation `≿` on `X` is
> **Λ-convex** if for every `y ∈ X` there is a (perhaps not unique) criterion in `Λ`
> such that advancing this criterion is a necessary (and not necessarily sufficient)
> condition for having a preferred alternative. That is, for every `y ∈ X` there is
> `⊵ ∈ Λ` such that `{x | x ≻ y} ⊆ {x | x ▷ y}`. We refer to such an ordering
> `⊵ ∈ Λ` as a **critical ordering at `y`**.

Here `≿` (`≻`) is the preference relation (its induced strict part), and each member
of `Λ` is an ordering `⊵` with **strict** part `▷` — only `▷` enters the condition.

### Encoding

* `≿` is Lecture 1's preference relation `WeakPreference X` (`L01-D2`: reflexive,
  complete on distinct pairs, transitive — the standing "preference relation"
  assumption, borne by the *type* of the input, not an extra hypothesis). The
  definition references only the induced strict `≻`, so `≽`'s completeness /
  transitivity are carried-but-unused.
* `x ≻ y` is `w.Strict x y` (`L01`, `WeakPreference.Strict`: `x ≽ y ∧ ¬ y ≽ x`),
  the induced strict part.
* **`Λ` is a `Set (X → X → Prop)`, each member interpreted as the strict part `▷`
  of an ordering.** The book writes each criterion as a weak ordering `⊵` with a
  strict part `▷`, but the Λ-convexity condition references **only** `▷`, so a
  member is rendered directly as its strict relation `▷ : X → X → Prop` — a bare
  binary relation. **No** condition (completeness, transitivity, reflexivity,
  asymmetry, or strictness) is imposed on `Λ`'s members: the general definition
  leaves "ordering" deliberately unqualified (the following finite-case Claim
  specializes `Λ` to *strict* orderings, showing the general definition does not).
  Identifying an ordering with its strict part loses nothing the definition sees,
  since the definition only ever consults `▷`.
* The book's inclusion `{x | x ≻ y} ⊆ {x | x ▷ y}` is rendered literally as a `Set`
  subset `{x | w.Strict x y} ⊆ {x | r x y}` (`r` = the criterion `▷`).

### Carrier

`X` is a **general** type — the definition is stated generically in `X`, **not**
committed to the commodity space `ℝ^K₊` (the following Claim specializes `X` to a
finite set). The carrier bears **no** typeclass instance — no finiteness, order,
decidability, or nonemptiness (CLAUDE.md §7 red lines 4–6); the book imposes none on
`X` in this definition.
-/

/-- **Critical ordering at `y`** (Lecture 4, printed p. 54, PDF p. 64). Given a
preference relation `w` (`≿`) on `X` and a family `Λ` of criteria (each a strict
relation `▷ : X → X → Prop`), a criterion `r ∈ Λ` is a **critical ordering at `y`**
iff advancing `r` is a *necessary* condition for being strictly preferred to `y` —
that is, `r ∈ Λ` and `{x | x ≻ y} ⊆ {x | x ▷ y}`, where `x ≻ y` is `w.Strict x y`
and `x ▷ y` is `r x y`.

The book notes such a witness is **not necessarily unique**. See the section
docstring for the encoding — in particular why each member of `Λ` is rendered
directly as its strict part `▷` with no condition imposed on it. -/
def _root_.Rubinstein.Lecture01.WeakPreference.IsCriticalOrderingAt
    (w : WeakPreference X) (Λ : Set (X → X → Prop)) (r : X → X → Prop) (y : X) : Prop :=
  r ∈ Λ ∧ {x | w.Strict x y} ⊆ {x | r x y}

/-- **Λ-convexity** (Lecture 4, printed p. 54, PDF p. 64). Given a family `Λ` of
criteria (each a strict relation `▷ : X → X → Prop`, § docstring), a preference
relation `w` (`≿`) on `X` is **Λ-convex** iff for every `y ∈ X` there is a
(perhaps not unique) critical ordering at `y` in `Λ` — i.e. some `r ∈ Λ` with
`{x | x ≻ y} ⊆ {x | x ▷ y}`.

Equivalently (the book's own restatement): every `y ∈ X` has at least one critical
ordering, so this is phrased directly over `WeakPreference.IsCriticalOrderingAt`.
See the section docstring for the encoding — `X` general (no typeclass), each `Λ`
member its strict part `▷` with no condition imposed. -/
def _root_.Rubinstein.Lecture01.WeakPreference.IsLambdaConvex
    (w : WeakPreference X) (Λ : Set (X → X → Prop)) : Prop :=
  ∀ y : X, ∃ r : X → X → Prop, w.IsCriticalOrderingAt Λ r y

/-!
## Strict Λ-convexity and the strict critical ordering at `y` (Lecture 4, printed p. 54, PDF p. 64)

The book, immediately after the Λ-convexity definition (printed p. 54):

> Strict Λ-convexity requires that advancing a critical ordering for `y ∈ X` in order
> to improve on `y` is also necessary in order to beneficially move from `y` to any
> other alternative at least as good as `y`. A preference relation `≿` on `X` is
> **Λ-strictly convex** if for every `y ∈ X` there is `⊵ ∈ Λ` such that
> `{x | x ≿ y and x ≠ y} ⊆ {x | x ▷ y}`.

The **only** change from Λ-convexity is the **left-hand set** of the inclusion: the
weak-and-distinct upper set `{x | x ≿ y ∧ x ≠ y}` (weak `≿` = `w.rel`, conjoined with
distinctness `x ≠ y`) replaces the strict upper set `{x | x ≻ y}`. The right-hand set
`{x | x ▷ y}` and the whole `Λ`/`▷` encoding are **identical** to Λ-convexity (see that
section's docstring): each member of `Λ` is rendered directly as its strict part
`▷ : X → X → Prop`, a bare binary relation with **no** condition (completeness,
transitivity, asymmetry, or strictness) imposed on it, and `X` is a **general** type
carrying **no** typeclass. Since `{x | x ≻ y} ⊆ {x | x ≿ y ∧ x ≠ y}` (a strict
preference is weak and distinct), the strict inclusion is a *stronger* demand on the
witnessing `⊵`, which is why Λ-strict convexity is stronger than Λ-convexity.
-/

/-- **Strict critical ordering at `y`** (Lecture 4, printed p. 54, PDF p. 64). The
strict-convexity variant of `IsCriticalOrderingAt`: given a preference relation `w`
(`≿`) on `X` and a family `Λ` of criteria (each a strict relation `▷ : X → X → Prop`),
a criterion `r ∈ Λ` is a **strict critical ordering at `y`** iff advancing `r` is a
*necessary* condition for moving beneficially from `y` to any *distinct* alternative at
least as good as `y` — that is, `r ∈ Λ` and `{x | x ≿ y ∧ x ≠ y} ⊆ {x | x ▷ y}`, where
`x ≿ y` is `w.rel x y` and `x ▷ y` is `r x y`.

The **only** difference from `IsCriticalOrderingAt` is the left-hand set: the
weak-and-distinct upper set `{x | x ≿ y ∧ x ≠ y}` replaces the strict upper set
`{x | x ≻ y}`. Here "strict" names this **strict-convexity** variant of the
critical-ordering condition (the larger left-hand set), **not** a strictness property of
the ordering `r` itself — no condition is imposed on `Λ`'s members (see the section
docstring for the shared `Λ`/`▷` encoding). -/
def _root_.Rubinstein.Lecture01.WeakPreference.IsStrictCriticalOrderingAt
    (w : WeakPreference X) (Λ : Set (X → X → Prop)) (r : X → X → Prop) (y : X) : Prop :=
  r ∈ Λ ∧ {x | w.rel x y ∧ x ≠ y} ⊆ {x | r x y}

/-- **Λ-strict convexity** (Lecture 4, printed p. 54, PDF p. 64). Given a family `Λ`
of criteria (each a strict relation `▷ : X → X → Prop`, § docstring), a preference
relation `w` (`≿`) on `X` is **Λ-strictly convex** iff for every `y ∈ X` there is a
(perhaps not unique) strict critical ordering at `y` in `Λ` — i.e. some `r ∈ Λ` with
`{x | x ≿ y ∧ x ≠ y} ⊆ {x | x ▷ y}`.

This is the book's *stronger* companion of `IsLambdaConvex` (`L04-D10`): the sole
change is the left-hand set of the inclusion — the weak-and-distinct upper set
`{x | x ≿ y ∧ x ≠ y}` in place of the strict upper set `{x | x ≻ y}`. See the section
docstring for the shared `Λ`/`▷` encoding — `X` general (no typeclass), each `Λ` member
its strict part `▷` with no condition imposed. -/
def _root_.Rubinstein.Lecture01.WeakPreference.IsLambdaStrictlyConvex
    (w : WeakPreference X) (Λ : Set (X → X → Prop)) : Prop :=
  ∀ y : X, ∃ r : X → X → Prop, w.IsStrictCriticalOrderingAt Λ r y

/-!
## The finite bottom-up characterization of Λ-convexity (Lecture 4, printed p. 54–55, PDF p. 64–65)

The book, the first of the three Λ-convex examples following the definitions
(printed p. 54–55):

> **Claim:** Let `X` be a finite set and `Λ` a set of strict orderings on `X`.
> Preferences are Λ-convex if and only if they can be constructed from the bottom
> up using the following procedure: at each step, choose one of the alternatives
> that is minimal, according to one of the orderings in `Λ`, from among the
> alternatives that were not ranked previously and place the alternative (weakly or
> strictly) above the previous ones.

This specializes `Λ` — left deliberately unqualified in `IsLambdaConvex` (`L04-D10`)
— to a family of **strict orderings**, and characterizes Λ-convexity of a preference
on a **finite** carrier by a constructive bottom-up placement procedure.

### Encoding the "bottom-up construction" (the central design call)

An **execution** of the procedure is a **placement order** on `X` — the order in
which the alternatives are ranked, bottom first. We render it as a relation
`p : X → X → Prop`, reading `p a b` as "`a` is placed (ranked) strictly *before* `b`"
(so `a` ends up weakly *below* `b`). The procedure ranks the elements one at a time
until all are placed, so a full execution's placement order is a **strict total
order** — exactly `IsCompleteOrdering p` (complete-on-distinct, asymmetric,
transitive; `Rubinstein.Lecture01`, the same notion that renders a *strict ordering*
here — see below). Its two governing conditions:

* **"place the alternative (weakly or strictly) above the previous ones"** — the
  element placed later is at least as good as every element placed earlier:
  `∀ a b, p a b → w.rel b a` (i.e. `b ≿ a` whenever `a` precedes `b`). This is the
  produced preference read off the placement.
* **"choose … that is minimal, according to one of the orderings in `Λ`, from among
  the alternatives that were not ranked previously"** — when `a` is placed it is
  `▷`-minimal (for some `▷ = r ∈ Λ`) among the not-yet-placed alternatives, which are
  `a` itself and everything placed after it (`{z | p a z}`). Minimality for a strict
  *total* order `r` is being the unique `r`-least, i.e. `r`-below every other member:
  `∀ a, ∃ r ∈ Λ, ∀ z, p a z → r z a`.

A preference `w` **is bottom-up constructible** iff *some* such execution exists —
`WeakPreference.IsBottomUpConstructible` below.

### Two resolved ambiguities (extractor flags, resolved at the faithfulness gate)

* **The weak/strict placement choice (indifference semantics).** The book leaves
  which previous alternatives a *weak* placement ties with unstated; the only reading
  consistent with `w` being a preference is: a **strict** placement makes the new
  element `≻` *all* previous ones (a new higher tier), a **weak** placement makes it
  `∼` the current top tier and `≻` everything below. This encoding records that choice
  **implicitly in `w` itself**: condition (i) `p a b → w.rel b a` demands only
  "weakly-or-strictly above", and whether the step was strict or weak is exactly
  whether the produced `w` makes the new element `≻` or `∼` the immediately-previous
  one. Under a placement order consistent with `w` (condition (i)), a step with
  `p (prev) a ∧ a ≻ prev` forces `a ≻` *all* previous (transitivity of `≻` over `≿`),
  and a step with `a ∼ prev` gives `a ∼` the current top tier and `a ≻` below —
  precisely the book's two cases. Tracking a separate strict/weak *bit* is therefore
  redundant: given the placement order, the bits are determined by `w`, so the
  procedure's freedom is faithfully captured by existentially quantifying the
  placement order `p` alone.
* **"minimal" vs. "minimum", and completeness of a "strict ordering".** Per
  Rubinstein's own gloss (printed p. 11), a *strict ordering* is "a complete,
  asymmetric, and transitive binary relation" — a strict **total** (linear) order,
  rendered `IsCompleteOrdering r` (the audited `PS1-P4` notion; completeness is
  load-bearing). Under a strict total order "minimal in `S`" coincides with "the
  unique `S`-minimum", which is why condition (ii) is stated as `a` being `r`-below
  every later-placed element.

### Carrier and finiteness

`[Finite X]` renders the book's **"finite set `X`"** — a genuine, load-bearing
premise of the *Claim* (the bottom-up induction in the "only if" direction consumes
it). It is attached to the **theorem**, not to `IsBottomUpConstructible`: the
definition and the "if" (constructible ⇒ Λ-convex) direction never consume finiteness
(CLAUDE.md §2.5; playbook A3 — attach finiteness only where the proof uses it), so
the definition is left finiteness-free. No other typeclass sits on `X` — the members
of `Λ` and the placement order are bare relations `X → X → Prop`, their strict-total-
order structure carried as `IsCompleteOrdering` hypotheses, not as carrier instances
(§7 red lines 4–6).
-/

/-- **Bottom-up constructibility** (Lecture 4, printed p. 54–55, PDF p. 64–65). A
preference relation `w` (`≿`) is *bottom-up constructible* from a family `Λ` of
criteria iff some execution of the book's bottom-up placement procedure yields it:
there is a **placement order** `p : X → X → Prop` (`p a b` = "`a` is ranked before
`b`") that is a strict total order (`IsCompleteOrdering p`), such that

* **(placed weakly-or-strictly above the previous ones)** every later-placed element
  is at least as good, `∀ a b, p a b → w.rel b a`; and
* **(each placed element is `Λ`-minimal among the not-yet-placed)** for every `a`
  there is `r ∈ Λ` with `a` `r`-below every element placed after it,
  `∀ a, ∃ r ∈ Λ, ∀ z, p a z → r z a`.

See the section docstring for the encoding — in particular why the strict/weak
placement choice is captured implicitly by `w` (so no separate bit is tracked), why
"`r`-minimal" is rendered as "`r`-below every later element" (a *strict total order*),
and why finiteness lives on the characterization theorem, not here. -/
def _root_.Rubinstein.Lecture01.WeakPreference.IsBottomUpConstructible
    (w : WeakPreference X) (Λ : Set (X → X → Prop)) : Prop :=
  ∃ p : X → X → Prop,
    IsCompleteOrdering p ∧
    (∀ a b : X, p a b → w.rel b a) ∧
    (∀ a : X, ∃ r ∈ Λ, ∀ z : X, p a z → r z a)

/-- (Internal helper, not a book item — a reusable peeling step for the Claim below;
not registered in `book-reference.md`, per CLAUDE.md §2.8.) Under Λ-convexity with
every member of `Λ` a strict total order (`IsCompleteOrdering`), any nonempty finite
`S ⊆ X` has a *removable bottom* `m' ∈ S`: it is `≿`-least in `S` (`∀ x ∈ S, x ≿ m'`)
and is the `r`-minimum of `S` for some critical ordering `r ∈ Λ` (every other element
of `S` is `r`-above `m'`). This is the single bottom-up placement step, peeled off the
front of `S`; the finite induction of `exists_placement_on` iterates it.

Proof: take a `≿`-minimal `m` of `S` (`exists_isMinimalIn_and_isMaximalIn`) and a
critical ordering `r ∈ Λ` at `m` (Λ-convexity: `x ≻ m → r x m`); let `m'` be the
`r`-minimum of `S` (`aux_exists_bottom` on the reflexive closure of `r`). Then `m'` is
also `≿`-least: were `m' ≻ m`, criticality gives `r m' m`, contradicting `r`'s
asymmetry against `r m m'` (which holds as `m ≠ m'`, `m ∈ S`). -/
theorem exists_removable (w : WeakPreference X) (Λ : Set (X → X → Prop))
    (hΛ : ∀ r ∈ Λ, IsCompleteOrdering r) (hconv : w.IsLambdaConvex Λ)
    (S : Finset X) (hS : S.Nonempty) :
    ∃ m' ∈ S, (∀ x ∈ S, w.rel x m') ∧ (∃ r ∈ Λ, ∀ z ∈ S, z ≠ m' → r z m') := by
  obtain ⟨⟨m, hmS, hm_min⟩, -⟩ := w.exists_isMinimalIn_and_isMaximalIn S hS
  obtain ⟨r_m, hr_mΛ, hr_msub⟩ := hconv m
  have hr_mord : IsCompleteOrdering r_m := hΛ r_m hr_mΛ
  -- `m'` = the `r_m`-minimum of `S`, via the reflexive closure of `r_m`.
  obtain ⟨m', hm'S, hm'bot⟩ :=
    Rubinstein.Lecture02.aux_exists_bottom (fun a b => a = b ∨ r_m a b)
      (fun _ => Or.inl rfl)
      (fun x y hxy => (hr_mord.complete x y hxy).imp Or.inr Or.inr)
      (fun x y z hxy hyz => by
        rcases hxy with rfl | hxy
        · exact hyz
        · rcases hyz with rfl | hyz
          · exact Or.inr hxy
          · exact Or.inr (hr_mord.trans _ _ _ hxy hyz))
      S hS
  -- `m'` is `≿`-below `m`, hence `≿`-least in `S`.
  have hmm' : w.rel m m' := by
    rcases hm'bot m hmS with heq | hlt
    · rw [← heq]; exact w.refl m
    · by_contra hcon
      have hstr : w.Strict m' m := ⟨hm_min m' hm'S, hcon⟩
      have hrm : r_m m' m := hr_msub hstr
      exact hr_mord.asymm m m' hlt hrm
  refine ⟨m', hm'S, fun x hx => w.trans x m m' (hm_min x hx) hmm', r_m, hr_mΛ, ?_⟩
  intro z hz hzne
  rcases hm'bot z hz with heq | hlt
  · exact absurd heq hzne
  · exact hlt

/-- (Internal helper, not a book item — the finite induction behind the Claim's "only
if" direction; not registered in `book-reference.md`, per CLAUDE.md §2.8.) For every
finite `S ⊆ X`, a Λ-convex preference admits a *placement order* `p` confined to `S`:
a strict partial order on `S`'s elements (asymmetric, transitive, complete on distinct
members of `S`) that is consistent with `≿` (`p a b → b ≿ a`) and `Λ`-minimal at each
element (`∀ a ∈ S, ∃ r ∈ Λ, ∀ z, p a z → r z a`). Built by strong induction on `S`:
peel the removable bottom `m'` (`exists_removable`), place it strictly below everyone
else of `S`, and glue the inductive placement of `S.erase m'` above it. Instantiated at
`Finset.univ` this yields the bottom-up construction on all of `X`.

`[DecidableEq X]` for `Finset.erase` is obtained **classically** inside the proof
(`classical`); it is not a hypothesis of the statement (CLAUDE.md §7 red line 6). -/
theorem exists_placement_on (w : WeakPreference X) (Λ : Set (X → X → Prop))
    (hΛ : ∀ r ∈ Λ, IsCompleteOrdering r) (hconv : w.IsLambdaConvex Λ) (S : Finset X) :
    ∃ p : X → X → Prop,
      (∀ a b, p a b → a ∈ S ∧ b ∈ S) ∧
      (∀ a b, p a b → ¬ p b a) ∧
      (∀ a b c, p a b → p b c → p a c) ∧
      (∀ a b, a ∈ S → b ∈ S → a ≠ b → p a b ∨ p b a) ∧
      (∀ a b, p a b → w.rel b a) ∧
      (∀ a, a ∈ S → ∃ r ∈ Λ, ∀ z, p a z → r z a) := by
  classical
  induction S using Finset.strongInduction with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · -- `S = ∅`: the empty placement order works vacuously.
      exact ⟨fun _ _ => False,
        fun _ _ h => False.elim h,
        fun _ _ h => False.elim h,
        fun _ _ _ h _ => False.elim h,
        fun a _ ha => absurd ha (Finset.notMem_empty a),
        fun _ _ h => False.elim h,
        fun a ha => absurd ha (Finset.notMem_empty a)⟩
    · -- `S` nonempty: peel the removable bottom `m'` and glue.
      obtain ⟨m', hm'S, hm'le, r_m, hr_mΛ, hr_mwit⟩ :=
        exists_removable w Λ hΛ hconv S hSne
      obtain ⟨p', ha', hb', hc', hd', he', hf'⟩ :=
        ih (S.erase m') (Finset.erase_ssubset hm'S)
      -- `m'` placed strictly below every other element of `S`; otherwise use `p'`.
      refine ⟨fun a b => (a = m' ∧ b ∈ S ∧ b ≠ m') ∨ p' a b,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- confined to `S`
        intro a b hab
        rcases hab with ⟨hae, hbS, _⟩ | hp'
        · rw [hae]; exact ⟨hm'S, hbS⟩
        · exact ⟨Finset.mem_of_mem_erase (ha' a b hp').1,
            Finset.mem_of_mem_erase (ha' a b hp').2⟩
      · -- asymmetric
        intro a b hab hba
        rcases hab with ⟨hae, _, hbne⟩ | hp'ab
        · rcases hba with ⟨hbe, _, _⟩ | hp'ba
          · exact hbne hbe
          · exact (Finset.mem_erase.mp (ha' b a hp'ba).2).1 hae
        · rcases hba with ⟨hbe, _, _⟩ | hp'ba
          · exact (Finset.mem_erase.mp (ha' a b hp'ab).2).1 hbe
          · exact hb' a b hp'ab hp'ba
      · -- transitive
        intro a b c hab hbc
        rcases hab with ⟨hae, _, hbne⟩ | hp'ab
        · rcases hbc with ⟨hbe, _, _⟩ | hp'bc
          · exact absurd hbe hbne
          · exact Or.inl ⟨hae, Finset.mem_of_mem_erase (ha' b c hp'bc).2,
              (Finset.mem_erase.mp (ha' b c hp'bc).2).1⟩
        · rcases hbc with ⟨hbe, _, _⟩ | hp'bc
          · exact absurd hbe (Finset.mem_erase.mp (ha' a b hp'ab).2).1
          · exact Or.inr (hc' a b c hp'ab hp'bc)
      · -- complete on distinct members of `S`
        intro a b haS hbS hne
        by_cases ham : a = m'
        · exact Or.inl (Or.inl ⟨ham, hbS, fun h => hne (ham.trans h.symm)⟩)
        · by_cases hbm : b = m'
          · exact Or.inr (Or.inl ⟨hbm, haS, ham⟩)
          · exact (hd' a b (Finset.mem_erase.mpr ⟨ham, haS⟩)
              (Finset.mem_erase.mpr ⟨hbm, hbS⟩) hne).imp Or.inr Or.inr
      · -- consistent with `≿`
        intro a b hab
        rcases hab with ⟨hae, hbS, _⟩ | hp'ab
        · rw [hae]; exact hm'le b hbS
        · exact he' a b hp'ab
      · -- `Λ`-minimal at each element
        intro a haS
        by_cases ham : a = m'
        · refine ⟨r_m, hr_mΛ, ?_⟩
          intro z haz
          rcases haz with ⟨_, hzS, hzne⟩ | hp'az
          · rw [ham]; exact hr_mwit z hzS hzne
          · exact absurd ham (Finset.mem_erase.mp (ha' a z hp'az).1).1
        · obtain ⟨r, hrΛ, hr⟩ := hf' a (Finset.mem_erase.mpr ⟨ham, haS⟩)
          refine ⟨r, hrΛ, ?_⟩
          intro z haz
          rcases haz with ⟨hae, _, _⟩ | hp'az
          · exact absurd hae ham
          · exact hr z hp'az

/-- **Claim** (Lecture 4, printed p. 54–55, PDF p. 64–65). Let `X` be a **finite**
set and `Λ` a set of **strict orderings** on `X` (each `r ∈ Λ` a strict total order,
`IsCompleteOrdering r`). A preference relation `w` (`≿`) is **Λ-convex** if and only
if it is **bottom-up constructible** from `Λ` — i.e. arises from some execution of the
book's bottom-up placement procedure.

Both sides of the biconditional are the conclusion; `[Finite X]` (the book's "finite
set `X`") and `hΛ` (the book's "`Λ` a set of strict orderings") are the genuine
premises. See the section docstring for the encoding of the construction and the
resolution of the two extractor-flagged ambiguities (weak/strict placement semantics;
"minimal" = unique minimum of a strict total order). -/
theorem _root_.Rubinstein.Lecture01.WeakPreference.isLambdaConvex_iff_isBottomUpConstructible
    [Finite X] (w : WeakPreference X) (Λ : Set (X → X → Prop))
    (hΛ : ∀ r ∈ Λ, IsCompleteOrdering r) :
    w.IsLambdaConvex Λ ↔ w.IsBottomUpConstructible Λ := by
  constructor
  · -- (⟹) Λ-convex ⇒ bottom-up constructible: run the finite placement induction on
    -- all of `X` (`Finset.univ`, via the `Fintype` derived classically from `Finite`).
    intro hconv
    letI := Fintype.ofFinite X
    obtain ⟨p, ha, hb, hc, hd, he, hf⟩ := exists_placement_on w Λ hΛ hconv Finset.univ
    exact ⟨p,
      ⟨fun x y hxy => hd x y (Finset.mem_univ x) (Finset.mem_univ y) hxy, hb, hc⟩,
      he, fun a => hf a (Finset.mem_univ a)⟩
  · -- (⟸) bottom-up constructible ⇒ Λ-convex: at each `y` the `Λ`-minimal ordering of
    -- the placed element `y` is critical at `y`.
    rintro ⟨p, hp_ord, hi, hii⟩ y
    obtain ⟨r, hrΛ, hr⟩ := hii y
    refine ⟨r, hrΛ, ?_⟩
    intro x hx
    have hxs : w.Strict x y := hx
    have hxy : x ≠ y := by rintro rfl; exact WeakPreference.Strict.irrefl w _ hxs
    rcases hp_ord.complete y x (Ne.symm hxy) with hpyx | hpxy
    · exact hr x hpyx
    · exact absurd (hi x y hpxy) hxs.2

end Rubinstein.Lecture04
