/-
Lecture 4 — Consumer Preferences: single-peaked preferences on `[0, 1]`.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition).

This file formalizes the subsection **Single-Peak Orderings** of Lecture 4 (printed
p. 55, PDF p. 65). There the book fixes the alternative set to the unit interval
`X = [0, 1]` with its usual order and calls a preference relation *single-peaked*
when it has a unique `≿`-maximum (the *peak*) and is strictly increasing below the
peak and strictly decreasing above it.

This file contains two items: the **Definition** of single-peakedness (`L04-D12`,
`WeakPreference.IsSinglePeaked`), and the book's accompanying **Claim** (`L04-C6`,
`isLambdaStrictlyConvex_iff_isSinglePeaked`) that on `[0, 1]` a *continuous* preference
is `Λ`-strictly convex — for the two-criteria family `Λ = {⊵_L, ⊵_R}` — iff it is
single-peaked. Single-peakedness itself speaks only of `X`'s own order `<` and the
relation `≿`, never of `Λ`, continuity, or convexity (those enter only through the
Claim); keeping them out of the definition avoids over-specifying it. The Claim's
continuity hypothesis is rendered by the local predicate `IsContinuousOnUnitInterval`
(the book's metric continuity, `L04-D4`, re-instantiated for the `[0, 1]` carrier).

Carrier — Mathlib's `unitInterval`. The book's `X = [0, 1]` is Mathlib's
`unitInterval = Set.Icc (0 : ℝ) 1`, used through its subtype `↥unitInterval`.
Its inherited `LinearOrder` (from
`ℝ`) supplies the book's "usual order" on `[0, 1]` — the "below/above the peak" and
"increasing/decreasing" that the definition needs — and this order *is* a structure
the book itself puts on `X`, so it is faithful, not an added carrier hypothesis.

Import narrowly (CLAUDE.md §3.4): `Rubinstein.Lecture01.Indifference` supplies the
preference relation `WeakPreference` (`≿`, `L01-D2`: reflexive, complete on distinct
pairs, transitive) together with its induced **strict** relation
`WeakPreference.Strict` (`≻`, the asymmetric part of `≿`); `Rubinstein.Lecture04.LambdaConvexity`
supplies `WeakPreference.IsLambdaStrictlyConvex` (`L04-D11`) used by the Claim;
`Mathlib.Topology.UnitInterval` supplies `unitInterval`, the order on its subtype, and
the ambient real arithmetic (`|·|`) for the metric. The dependency runs one way
(CLAUDE.md §3.3 — Lecture 4's `SinglePeaked` on `LambdaConvexity` and on Lecture 1,
all earlier or sibling, acyclic — `LambdaConvexity` does not import `SinglePeaked`).
-/

import Rubinstein.Lecture01.Indifference
import Rubinstein.Lecture04.LambdaConvexity
import Mathlib.Topology.UnitInterval

namespace Rubinstein.Lecture04

open Rubinstein.Lecture01

/-!
## Single-peaked preferences on `[0, 1]` (Lecture 4, printed p. 55)

The book (printed p. 55, subsection *Single-Peak Orderings*) fixes `X = [0, 1]` and
defines:

> *A preference relation on `X` is single-peaked if:*
> *(i) it has a unique maximum point (peak) in `X`; and*
> *(ii) it is strictly increasing below peak and strictly decreasing above peak.*

This is a **property of a preference relation `≿`** on the unit interval (a predicate
on `≿`), not a claim to prove. `IsSinglePeaked w` unfolds the two book clauses,
bound by a single existential over the peak `p` (both clauses of (ii) refer to the
same `p`):

* **(i) unique peak.** There is a `p` that is a `≿`-maximum — `p ≿ x` for every `x`
  (`∀ x, w.rel p x`) — and it is the *only* `≿`-maximum (`∀ q, (∀ x, w.rel q x) →
  q = p`). Both halves are transcribed as the book lists them; the uniqueness half is
  already forced by (ii) but the book states it, so we state it.
* **(ii) strict monotonicity around the peak**, in terms of `X`'s own order and the
  induced strict preference `≻` (`WeakPreference.Strict`):
  * **strictly increasing below the peak:** for `a < b ≤ p`, `b ≻ a` — of two points
    below (up to) the peak, the one closer to the peak is strictly preferred;
  * **strictly decreasing above the peak:** for `p ≤ a < b`, `a ≻ b` — of two points
    above (from) the peak, the one closer to the peak is strictly preferred.

### Encoding notes

* `≿` is the book's preference relation on `X = [0, 1]`, modeled by
  `WeakPreference ↥unitInterval` (`L01-D2`: reflexive, complete on distinct pairs,
  transitive — the standing "preference relation" assumption, carried by the *type*
  of the input, not an extra hypothesis of this definition). `x ≿ y` is `w.rel x y`;
  `x ≻ y` is the induced strict preference `w.Strict x y` (`w.rel x y ∧ ¬ w.rel y x`).
* The peak is a `≿`-**maximum**: `p ≿ x` for all `x`. This is the same "at least as
  preferred as every point" notion the project uses elsewhere
  (`WeakPreference.IsBestIn` over a set), here over all of `X`, written inline as
  `∀ x, w.rel p x` — no set argument. Under completeness,
  a maximum is a maximal element; the book's "maximum point" is transcribed literally
  as a `≿`-greatest element.
* **Endpoint inclusion in (ii)** (`a < b ≤ p`, `p ≤ a < b`, with `≤` at the peak): the
  book writes "below/above" informally, and its proof works with the strict form
  `y < x < M`. Both readings pick out the *same* preference: the unique-peak clause (i)
  already forces the peak to strictly dominate every other point (a second maximum
  would, by transitivity, be a maximum too, contradicting uniqueness), so allowing
  `b = p` / `a = p` in (ii) adds nothing not already implied. The endpoint-inclusive
  reading is the natural one and is used here; the strict reading would define the
  identical predicate.
* **The peak may be an endpoint.** No interior-point requirement is imposed: a
  monotone (strictly decreasing or increasing) preference on `[0, 1]` is single-peaked
  with its peak at `0` or `1`, and the definition admits it.
* **Not part of this definition** (would be over-specification, see the file
  docstring): continuity, convexity / `Λ`-strict convexity, and any reference to the
  criteria family `Λ = {▷_L, ▷_R}`. Those belong to the accompanying Claim `L04-C6`,
  not to single-peakedness itself.
-/

/-- **Single-peaked preference** (Lecture 4, printed p. 55, Definition — *Single-Peak
Orderings*). A preference relation `w` (`≿`) on the unit interval `X = [0, 1]`
(`↥unitInterval`, with its usual order) is **single-peaked** iff there is a point `p`
such that:

* **(i) unique peak.** `p` is a `≿`-maximum (`∀ x, p ≿ x`) and the only one
  (`∀ q, (∀ x, q ≿ x) → q = p`);
* **(ii) strict monotonicity around the peak**, where `≻` is the induced strict
  preference `WeakPreference.Strict`:
  * strictly increasing below the peak: `∀ a b, a < b → b ≤ p → b ≻ a`;
  * strictly decreasing above the peak: `∀ a b, p ≤ a → a < b → a ≻ b`.

The two clauses of (ii) share the peak `p`, so the whole definition is a single
existential over `p`. See the section docstring and ledger `L04-D12` for the encoding
(the carrier `↥unitInterval`, the `≿`-maximum reading of "peak", the endpoint
inclusion in (ii), and why `Λ` / continuity / convexity are absent). -/
def _root_.Rubinstein.Lecture01.WeakPreference.IsSinglePeaked
    (w : WeakPreference ↥unitInterval) : Prop :=
  ∃ p : ↥unitInterval,
    -- (i) `p` is a `≿`-maximum (the peak) …
    (∀ x : ↥unitInterval, w.rel p x) ∧
    -- … and the *unique* `≿`-maximum.
    (∀ q : ↥unitInterval, (∀ x : ↥unitInterval, w.rel q x) → q = p) ∧
    -- (ii) strictly increasing below the peak: for `a < b ≤ p`, `b ≻ a`.
    (∀ a b : ↥unitInterval, a < b → b ≤ p → w.Strict b a) ∧
    -- (ii) strictly decreasing above the peak: for `p ≤ a < b`, `a ≻ b`.
    (∀ a b : ↥unitInterval, p ≤ a → a < b → w.Strict a b)

/-!
## Continuity on `[0, 1]` and the `Λ = {⊵_L, ⊵_R}` characterization (Lecture 4, printed p. 55)

The *Single-Peak Orderings* subsection closes with a **Claim** (`L04-C6`): on `X = [0, 1]`,
a **continuous** preference `≿` is **`Λ`-strictly convex** — for the two-element criteria
family `Λ = {⊵_L, ⊵_R}` — iff it is **single-peaked**.

### Continuity on `[0, 1]`

The book's continuity of a preference (Lecture 4, printed p. 49; formalized for the
commodity space `ℝ^K₊` as `WeakPreference.IsContinuous`, `L04-D4`) is a **metric** notion:
`a ≻ b` implies a common radius `ε > 0` within which the strict ordering is preserved.
Here the metric space is `X = [0, 1]` with its standard distance `d(x, y) = |x − y|`, so
continuity re-renders `L04-D4`'s single-`ε` open-ball form with `d(x, a) = |↑x − ↑a|` in
place of the Euclidean formula. `IsContinuousOnUnitInterval` is that re-rendering — the
**same** book continuity concept for the `[0, 1]` carrier, not a new definition (mirroring
`L04-C1`'s internal `IsContinuousOnOrthant`, which re-renders continuity of a utility
function). The distance is written as the explicit `|↑x − ↑a|` on `ℝ` (= `dist x a` on
`↥unitInterval`, the book's `d`), keeping the predicate transparent and off any
metric-instance reasoning.

### `Λ = {⊵_L, ⊵_R}`

The two criteria of the Claim, rendered as strict relations `▷ : X → X → Prop`. The
`Λ`-strict-convexity encoding (`WeakPreference.IsLambdaStrictlyConvex`, `L04-D11`) uses each
member of `Λ` **directly** as the strict part `▷` in the inclusion
`{x | x ≿ y ∧ x ≠ y} ⊆ {x | x ▷ y}`, so:

* `⊵_R` — "farther right ranked higher": strict part `x ▷_R y ⟺ x > y`, i.e. `(· > ·)` on
  `↥unitInterval`;
* `⊵_L` — "farther left ranked higher": strict part `x ▷_L y ⟺ x < y`, i.e. `(· < ·)` on
  `↥unitInterval`.

Hence `Λ = {(· > ·), (· < ·)} : Set (↥unitInterval → ↥unitInterval → Prop)`. The book
writes the members as the *weak* orders `⊵_R = ≥`, `⊵_L = ≤`, but the inclusion consults
**only** their strict parts `▷` (extractor flag F2, weak-vs-strict): per `L04-D11`'s
members-are-strict-parts encoding they are rendered directly as `>` and `<`. On the
inclusion the strict/weak choice is immaterial — the left-hand set carries `x ≠ y`, and off
the diagonal `x ≥ y ⟺ x > y`, `x ≤ y ⟺ x < y` — so the rendering is robust; the set
`{(· > ·), (· < ·)}` is unordered, so the `⊵_R`/`⊵_L` labelling carries no orientation risk.

### The Claim carries continuity globally

`hcont` is a hypothesis of the **whole** biconditional. It is used only in the (⟹)
direction (`Λ`-strictly convex ⇒ single-peaked, where a `≿`-maximum exists because `[0, 1]`
is compact and `≿` continuous); the (⟸) direction needs none. But the book states the
biconditional under continuity, so continuity stays a hypothesis of the whole statement
(extractor flag F1).
-/

/-- **Continuity of a preference on `[0, 1]`** (Lecture 4, printed p. 55; the metric
continuity of `L04-D4` re-instantiated for the carrier `X = [0, 1]`). A preference `w`
(`≿`) on `↥unitInterval` is **continuous** iff, for all `a, b`, `a ≻ b` implies a common
radius `ε > 0` such that every `x, y` with `|↑x − ↑a| < ε` and `|↑y − ↑b| < ε` satisfy
`x ≻ y` — strict preference survives small enough perturbations. `≻` is the induced strict
preference `WeakPreference.Strict`; the distance is the book's `d(x, y) = |x − y|` on
`[0, 1]`, written explicitly as `|↑x − ↑a|` on `ℝ` (equal to `dist x a` on `↥unitInterval`).

This is the single-`ε` open-ball form of `WeakPreference.IsContinuous` (`L04-D4`) with the
Euclidean `d` replaced by the `[0, 1]` distance `|·|`; see the section docstring for the
encoding. -/
def _root_.Rubinstein.Lecture01.WeakPreference.IsContinuousOnUnitInterval
    (w : WeakPreference ↥unitInterval) : Prop :=
  ∀ a b : ↥unitInterval, w.Strict a b →
    ∃ ε : ℝ, 0 < ε ∧
      ∀ x y : ↥unitInterval,
        (|(x : ℝ) - (a : ℝ)| < ε ∧ |(y : ℝ) - (b : ℝ)| < ε) →
        w.Strict x y

/-- (Internal helper, not a book item — the analytic kernel behind the Claim's (⟹)
direction; not registered in `book-reference.md`, per CLAUDE.md §2.8.) On `X = [0, 1]`
a **continuous** preference `w` (`≿`) has a `≿`-**maximum**: some `M` with `M ≿ x` for
every `x`. This is the *only* place continuity (and compactness of `[0, 1]`) enters the
Claim.

Proof (classical open cover). If no `≿`-maximum existed, every `z` would be strictly
dominated by some `a` (`a ≻ z`, via completeness), so the sets `V a := {z | a ≻ z}` —
open by continuity (`hcont` yields, around any `z ∈ V a`, an `ε`-ball still inside
`V a`) — cover `[0, 1]`. Compactness extracts a finite subcover indexed by a finset `t`;
the `≿`-maximal element `aⱼ` of the finite `t`
(`WeakPreference.exists_isMinimalIn_and_isMaximalIn`) itself lies in some `V aᵢ` with
`aᵢ ∈ t`, so `aᵢ ≻ aⱼ` contradicts `aⱼ ≿ aᵢ`. -/
theorem exists_maximum_of_continuous (w : WeakPreference ↥unitInterval)
    (hcont : w.IsContinuousOnUnitInterval) :
    ∃ M : ↥unitInterval, ∀ x : ↥unitInterval, w.rel M x := by
  by_contra hno
  -- No `≿`-maximum ⇒ every point is strictly dominated.
  have hstrict : ∀ z : ↥unitInterval, ∃ a : ↥unitInterval, w.Strict a z := by
    intro z
    have hnz : ¬ ∀ x, w.rel z x := fun h => hno ⟨z, h⟩
    obtain ⟨a, ha⟩ := not_forall.mp hnz
    have hza : z ≠ a := fun h => ha (h ▸ w.refl z)
    exact ⟨a, (w.complete z a hza).resolve_left ha, ha⟩
  -- Each dominance set `{z | a ≻ z}` is open, by continuity of `≿`.
  have hVopen : ∀ a : ↥unitInterval, IsOpen {z : ↥unitInterval | w.Strict a z} := by
    intro a
    rw [Metric.isOpen_iff]
    intro z hz
    obtain ⟨ε, hε, hball⟩ := hcont a z hz
    refine ⟨ε, hε, ?_⟩
    intro y hy
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hy
    have haa : |(a : ℝ) - (a : ℝ)| < ε := by simpa using hε
    exact hball a y ⟨haa, hy⟩
  -- These open sets cover `[0, 1]`.
  have hcover : (Set.univ : Set ↥unitInterval) ⊆
      ⋃ a, {z : ↥unitInterval | w.Strict a z} := by
    intro z _
    obtain ⟨a, ha⟩ := hstrict z
    exact Set.mem_iUnion.mpr ⟨a, ha⟩
  -- Compactness of `[0, 1]` gives a finite subcover indexed by `t`.
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun a => {z : ↥unitInterval | w.Strict a z}) hVopen hcover
  have htne : t.Nonempty := by
    have z₀ : ↥unitInterval := Classical.arbitrary _
    obtain ⟨a, haT, -⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ z₀))
    exact ⟨a, haT⟩
  -- The `≿`-maximal element of the finite `t` is dominated by another member of `t`.
  obtain ⟨-, ⟨aj, hajT, hajmax⟩⟩ := w.exists_isMinimalIn_and_isMaximalIn t htne
  obtain ⟨ai, haiT, hstr⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ aj))
  exact hstr.2 (hajmax ai haiT)

/-- **Claim** (Lecture 4, printed p. 55, PDF p. 65 — *Single-Peak Orderings*). On
`X = [0, 1]`, a **continuous** preference relation `w` (`≿`) is **`Λ`-strictly convex** for
the criteria family `Λ = {⊵_L, ⊵_R} = {(· > ·), (· < ·)}` if and only if it is
**single-peaked**.

The biconditional relates `WeakPreference.IsLambdaStrictlyConvex` (`L04-D11`, with the
two-element `Λ` whose members are the strict criteria `▷_R = (· > ·)` and `▷_L = (· < ·)`)
to `WeakPreference.IsSinglePeaked` (`L04-D12`). Continuity (`hcont`) is a hypothesis of the
whole statement, used only in the (⟹) direction (a `≿`-maximum exists by compactness of
`[0, 1]` plus continuity); the (⟸) direction uses none, but the book states the
biconditional under continuity. See the section docstring for the encoding of continuity on
`[0, 1]` and of `Λ = {⊵_L, ⊵_R}`, and ledger `L04-C6`. -/
theorem isLambdaStrictlyConvex_iff_isSinglePeaked
    (w : WeakPreference ↥unitInterval) (hcont : w.IsContinuousOnUnitInterval) :
    w.IsLambdaStrictlyConvex {(· > ·), (· < ·)} ↔ w.IsSinglePeaked := by
  constructor
  · -- (⟹) Λ-strictly convex ⇒ single-peaked.
    intro hconv
    obtain ⟨M, hmax⟩ := exists_maximum_of_continuous w hcont
    -- The two-criteria family `Λ = {(· > ·), (· < ·)}` gives, at each `y`, a
    -- right-critical (`x ≿ y, x ≠ y ⇒ x > y`) or left-critical dichotomy.
    have hdich : ∀ y : ↥unitInterval,
        (∀ x, w.rel x y → x ≠ y → x > y) ∨ (∀ x, w.rel x y → x ≠ y → x < y) := by
      intro y
      obtain ⟨r, hrmem, hsub⟩ := hconv y
      rcases Set.mem_insert_iff.mp hrmem with hr | hr
      · subst hr
        exact Or.inl (fun x hx hne => hsub ⟨hx, hne⟩)
      · rw [Set.mem_singleton_iff] at hr
        subst hr
        exact Or.inr (fun x hx hne => hsub ⟨hx, hne⟩)
    -- A right-critical `y` strictly beats everything to its left …
    have hRconv : ∀ y : ↥unitInterval, (∀ x, w.rel x y → x ≠ y → x > y) →
        ∀ x, x < y → w.Strict y x := by
      intro y hcr x hx
      refine ⟨?_, ?_⟩
      · rcases w.complete y x hx.ne' with h | h
        · exact h
        · exact absurd (hcr x h hx.ne) (lt_asymm hx)
      · intro h
        exact absurd (hcr x h hx.ne) (lt_asymm hx)
    -- … and a left-critical `y` strictly beats everything to its right.
    have hLconv : ∀ y : ↥unitInterval, (∀ x, w.rel x y → x ≠ y → x < y) →
        ∀ x, y < x → w.Strict y x := by
      intro y hcl x hx
      refine ⟨?_, ?_⟩
      · rcases w.complete y x hx.ne with h | h
        · exact h
        · exact absurd (hcl x h hx.ne') (lt_asymm hx)
      · intro h
        exact absurd (hcl x h hx.ne') (lt_asymm hx)
    -- Below the maximum `M` the critical ordering must be the right one; above it,
    -- the left one (the other branch contradicts `M` being a `≿`-maximum).
    have hCritR : ∀ y : ↥unitInterval, y < M → (∀ x, w.rel x y → x ≠ y → x > y) := by
      intro y hyM
      rcases hdich y with hr | hl
      · exact hr
      · exact absurd (hl M (hmax y) hyM.ne') (lt_asymm hyM)
    have hCritL : ∀ y : ↥unitInterval, M < y → (∀ x, w.rel x y → x ≠ y → x < y) := by
      intro y hMy
      rcases hdich y with hr | hl
      · exact absurd (hr M (hmax y) hMy.ne) (lt_asymm hMy)
      · exact hl
    have hLeft : ∀ y : ↥unitInterval, y < M → ∀ x, x < y → w.Strict y x :=
      fun y h => hRconv y (hCritR y h)
    have hRight : ∀ y : ↥unitInterval, M < y → ∀ x, y < x → w.Strict y x :=
      fun y h => hLconv y (hCritL y h)
    -- `M` strictly dominates every other point (density is used here only).
    have hSM : ∀ a : ↥unitInterval, a ≠ M → w.Strict M a := by
      intro a hane
      refine ⟨hmax a, ?_⟩
      intro hcon
      have hamax : ∀ x, w.rel a x := fun x => w.trans a M x hcon (hmax x)
      rcases lt_or_gt_of_ne hane with haM | haM
      · obtain ⟨c, hac, hcM⟩ := exists_between haM
        rcases hdich c with hr | hl
        · exact absurd (hr a (hamax c) hac.ne) (lt_asymm hac)
        · exact absurd (hl M (hmax c) hcM.ne') (lt_asymm hcM)
      · obtain ⟨c, hMc, hca⟩ := exists_between haM
        rcases hdich c with hr | hl
        · exact absurd (hr M (hmax c) hMc.ne) (lt_asymm hMc)
        · exact absurd (hl a (hamax c) hca.ne') (lt_asymm hca)
    refine ⟨M, hmax, ?_, ?_, ?_⟩
    · -- (i) uniqueness of the peak: a second `≿`-maximum equals `M`.
      intro q hq
      by_contra hne
      exact (hSM q hne).2 (hq M)
    · -- (ii) strictly increasing below the peak.
      intro a b hab hbM
      rcases lt_or_eq_of_le hbM with hbltM | hbeqM
      · exact hLeft b hbltM a hab
      · rw [hbeqM] at hab ⊢
        exact hSM a hab.ne
    · -- (ii) strictly decreasing above the peak.
      intro a b hMa hab
      rcases lt_or_eq_of_le hMa with hMlta | hMeqa
      · exact hRight a hMlta b hab
      · rw [← hMeqa] at hab ⊢
        exact hSM b hab.ne'
  · -- (⟸) single-peaked ⇒ Λ-strictly convex (no continuity needed).
    rintro ⟨p, _hpmax, _huniq, hinc, hdec⟩ y
    rcases le_total y p with hyp | hpy
    · -- `y ≤ p`: `(· > ·)` is a strict critical ordering at `y`.
      refine ⟨(· > ·), Set.mem_insert _ _, ?_⟩
      intro x hx
      obtain ⟨hxy, hxne⟩ := hx
      rcases lt_or_gt_of_ne hxne with hlt | hgt
      · exact absurd hxy (hinc x y hlt hyp).2
      · exact hgt
    · -- `p ≤ y`: `(· < ·)` is a strict critical ordering at `y`.
      refine ⟨(· < ·), Set.mem_insert_of_mem _ rfl, ?_⟩
      intro x hx
      obtain ⟨hxy, hxne⟩ := hx
      rcases lt_or_gt_of_ne hxne with hlt | hgt
      · exact hlt
      · exact absurd hxy (hdec y x hpy hgt).2

end Rubinstein.Lecture04
