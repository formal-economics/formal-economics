/-
Lecture 2 — Lexicographic preferences on the unit square, and their
non-representability.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition).

This file formalizes the *Lexicographic Preferences* section of Lecture 2
(printed pp. 15–16, PDF pp. 25–26):

* **printed p. 15** — the specific lexicographic preference relation `≿_L` on the
  unit square `X = [0,1] × [0,1]`, induced from the two coordinate relations
  `≿₁, ≿₂` (`x ≿_k y` iff `xₖ ≥ yₖ`);
* **printed pp. 15–16** — the (unnumbered) **Claim** that this `≿_L` does **not**
  have a utility representation (`lexUnitSquare_not_hasUtilityRepresentation`), the
  classical example excluding lexicographic preferences from standard utility
  theory.

The preference `≿_L` reuses Lecture 1's `WeakPreference X` and the *utility
representation* notions (`HasUtilityRepresentation`) live in
`Rubinstein.Lecture02.Utility`, so this file imports both directly (CLAUDE.md §2.1
reuse; §3.3 one-way dependency: Lecture 2's `Lexicographic` on Lecture 2's
`Utility` and Lecture 1's `Preferences`). It is a *separate concept file* from
`Utility.lean` (a specific relation on a fixed domain + a non-existence result, a
distinct concept from the general utility-representation machinery, and `Utility.lean`
is already past the ≈300-line guideline — CLAUDE.md §§2.3, 3.1).

Import narrowly (CLAUDE.md §3.4): `Mathlib.Order.Interval.Set.Defs` supplies
`Set.Icc` (the closed unit interval `[0,1] ⊆ ℝ`, whose subtype is each coordinate
of the square); `Mathlib.Data.Real.Basic` supplies `ℝ` with its order `≥`/`>`/`=`
used to write the coordinate comparisons of `≿_L`; the Lecture-2 `Utility` import
supplies `HasUtilityRepresentation`; the Lecture-1 `Preferences` import (transitively,
via `Utility`) supplies `WeakPreference`. `Mathlib.Analysis.Real.Cardinality`,
`Mathlib.Data.Set.Countable`, `Mathlib.Data.Countable.Defs`,
`Mathlib.Algebra.Order.Archimedean.Basic`, and `Mathlib.Data.Rat.Encodable` are used
only inside the proof of `lexUnitSquare_not_hasUtilityRepresentation` (the countability
contradiction from an injection `UnitInterval → ℚ`:
`Mathlib.Algebra.Order.Archimedean.Basic` supplies `exists_rat_btwn`, picking a rational
in each open interval `(u (a,0), u (a,1))`; `Mathlib.Data.Countable.Defs` supplies the
`Countable` typeclass and `Function.Injective.countable`, turning that injection into
countability of `UnitInterval`; `Mathlib.Data.Rat.Encodable` supplies the `Countable ℚ`
instance that injection lands in; `Mathlib.Data.Set.Countable` supplies
`Set.countable_coe_iff`, converting subtype-countability to countability of the set
`[0,1]`; and `Mathlib.Analysis.Real.Cardinality` supplies `Cardinal.Real.Icc_countable_iff`,
the uncountability of `[0,1] ⊆ ℝ` that closes the contradiction) — they add nothing to
any signature.
-/

import Mathlib.Order.Interval.Set.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Set.Countable
import Mathlib.Data.Countable.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Encodable
import Rubinstein.Lecture02.Utility

namespace Rubinstein.Lecture02

open Rubinstein.Lecture01

/-!
## The unit square `[0,1] × [0,1]` (Lecture 2, p. 15)

The book's Example fixes `X = [0,1] × [0,1]`, the unit square: each coordinate
ranges over the **closed** real interval `[0,1]` (extractor flag [D] — the endpoints
`0` and `1` are included; the proof uses the points `(a,0)` and `(a,1)` at every
abscissa `a`, and the uncountability of `[0,1]`). We render the closed unit interval
as the subtype `↥(Set.Icc (0:ℝ) 1)` of the reals lying in `[0,1]`, and the square as
its product with itself.

### Modeling decisions

**`[0,1]` = `↥(Set.Icc (0:ℝ) 1)`.** A point of `[0,1]` is a real `r` together with a
proof `r ∈ Set.Icc 0 1` (i.e. `0 ≤ r ∧ r ≤ 1`). This is the faithful closed interval
— **not** `Set.Ico`/`Set.Ioc`/`Set.Ioo` (which would drop an endpoint) and not a
finite/discrete stand-in. The subtype carries no order typeclass we impose; its
comparisons are performed on the underlying real `.val` via `ℝ`'s own `≥`/`>`/`=`,
exactly as the book compares coordinates by `xₖ ≥ yₖ`.

**`[0,1]²` = the product subtype.** `UnitSquare := ↥(Set.Icc (0:ℝ) 1) ×
↥(Set.Icc (0:ℝ) 1)`. The first component is the primary criterion, the second the
tie-breaker, matching the book's `(a₁, a₂)`.

**No order typeclass on the carrier.** `UnitSquare` is used only as a bare carrier
`X` for a `WeakPreference`; we do **not** equip it with Mathlib's `Prod.Lex` order
instance (`α ×ₗ β`).
-/

/-- The **closed unit interval** `[0,1] ⊆ ℝ` as a subtype (Lecture 2, p. 15): the
reals `r` with `0 ≤ r ≤ 1`. Each coordinate of the unit square ranges over this
closed interval (endpoints included). -/
abbrev UnitInterval : Type := ↥(Set.Icc (0 : ℝ) 1)

/-- The **unit square** `X = [0,1] × [0,1]` (Lecture 2, p. 15): pairs of points of
the closed unit interval, the first coordinate the primary criterion and the second
the tie-breaker. The carrier on which the lexicographic preference `≿_L` lives. -/
abbrev UnitSquare : Type := UnitInterval × UnitInterval

/-!
## The lexicographic preference `≿_L` on the unit square (Lecture 2, p. 15)

The book induces `≿_L` from the two coordinate relations `≿₁, ≿₂` (`x ≿_k y` iff
`xₖ ≥ yₖ`) by the general lexicographic procedure, and then computes it explicitly
into a **closed form**:

> `(a₁, a₂) ≿_L (b₁, b₂)` iff `a₁ > b₁`, **or** both `a₁ = b₁` and `a₂ ≥ b₂`.

### Modeling decisions

**Closed form as the definition (extractor flag [B]).** The book gives `≿_L` in two
equivalent presentations — the abstract two-clause general form (there is `k*` with
`x ∼_k y` for `k < k*` and `x ≻_{k*} y`, or `x ∼_k y` for all `k`) and the closed
form above — and asserts they coincide for this `[0,1]²` instance. We take the
**closed form** as the Lean definition of `lexPref`: it is exactly what the book
writes for this Example, it is the form the non-representation proof uses, and on a
two-criteria product it is the literal unfolding of the general procedure (`k* = 1`
gives the `a₁ > b₁` disjunct; `k* = 2` or "indifferent on both" gives the `a₁ = b₁ ∧
a₂ ≥ b₂` disjunct). The equivalence with the general two-clause form is the book's
own assertion for this instance; either presentation denotes the same relation.

**Coordinate comparison on `.val`.** `x.1.val`, `x.2.val` are the underlying reals of
the two coordinates; `>`, `=`, `≥` are `ℝ`'s own strict/eq/weak order — the book's
`a₁ > b₁`, `a₁ = b₁`, `a₂ ≥ b₂`. Orientation is the book's: `≿_L` is *weak* "at least
as good as" (the primary criterion strictly decides, else the secondary compares
weakly).
-/

/-- The **lexicographic preference relation** `≿_L` on the unit square (Lecture 2,
p. 15), in the book's closed form: `(a₁, a₂) ≿_L (b₁, b₂)` iff `a₁ > b₁`, or both
`a₁ = b₁` and `a₂ ≥ b₂` — the first coordinate the primary criterion, the second the
tie-breaker. Comparisons are on the underlying reals of the coordinates via `ℝ`'s
`>`, `=`, `≥`. This is the specific relation the book's non-representation Claim is
about; the general two-clause lexicographic form denotes the same relation for this
`[0,1]²` instance (extractor flag [B]). -/
def lexPref (x y : UnitSquare) : Prop :=
  x.1.val > y.1.val ∨ (x.1.val = y.1.val ∧ x.2.val ≥ y.2.val)

/-- **Reflexivity of `≿_L`**: `x ≿_L x` for every `x` in the unit square. From the closed form,
`x.1.val = x.1.val` and `x.2.val ≥ x.2.val`, so the second disjunct holds. -/
theorem lexPref_refl (x : UnitSquare) : lexPref x x := by
  right
  exact ⟨rfl, le_refl _⟩

/-- **Completeness of `≿_L` on distinct pairs**: for `x ≠ y` in the unit square,
`x ≿_L y` or `y ≿_L x`. From the closed form, `ℝ`'s totality of `>`/`=`/`<` on the
first coordinates, and — when they tie — `≥`'s totality on the second, settles the
comparison in one direction. -/
theorem lexPref_complete (x y : UnitSquare) (h : x ≠ y) :
    lexPref x y ∨ lexPref y x := by
  -- Completeness holds on all pairs here; `h : x ≠ y` is unused (it is a faithful
  -- part of the `WeakPreference.complete` field shape).
  unfold lexPref
  rcases lt_trichotomy x.1.val y.1.val with h1 | h1 | h1
  · exact Or.inr (Or.inl h1)
  · rcases le_total x.2.val y.2.val with h2 | h2
    · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
  · exact Or.inl (Or.inl h1)

/-- **Transitivity of `≿_L`**: if `x ≿_L y` and `y ≿_L z` then `x ≿_L z`. The primary criterion
is transitive under `>` and, on ties, the secondary under `≥`; the closed form's two
disjuncts combine (`>` composes with `>` and with `=`; `=` composes with `=` while the
second coordinates chain under `≥`). -/
theorem lexPref_trans (x y z : UnitSquare)
    (hxy : lexPref x y) (hyz : lexPref y z) : lexPref x z := by
  unfold lexPref at hxy hyz ⊢
  rcases hxy with h1 | ⟨h1e, h1g⟩ <;> rcases hyz with h2 | ⟨h2e, h2g⟩
  · exact Or.inl (lt_trans h2 h1)
  · exact Or.inl (h2e ▸ h1)
  · exact Or.inl (h1e ▸ h2)
  · exact Or.inr ⟨h1e.trans h2e, le_trans h2g h1g⟩

/-- **`≿_L` is a preference relation** (Lecture 2, p. 15): the lexicographic relation `lexPref`
on the unit square, bundled as a Lecture-1 `WeakPreference` (Definition 2, `L01-D2`) — reflexive,
complete on distinct pairs, transitive. This is the `WeakPreference` the
non-representation Claim below is stated about; its three laws are discharged by the
named obligations `lexPref_refl` / `lexPref_complete` / `lexPref_trans` (not assumed). -/
def lexUnitSquarePref : WeakPreference UnitSquare where
  rel := lexPref
  refl := lexPref_refl
  complete := lexPref_complete
  trans := lexPref_trans

/-- Internal auxiliary (not a book item; not registered in the ledger): the bottom
endpoint `0 ∈ [0,1]`, used as the second coordinate of the point `(a, 0)` in the
non-representation proof. -/
def uZero : UnitInterval := ⟨0, by constructor <;> norm_num⟩

/-- Internal auxiliary (not a book item; not registered in the ledger): the top
endpoint `1 ∈ [0,1]`, used as the second coordinate of the point `(a, 1)` in the
non-representation proof. -/
def uOne : UnitInterval := ⟨1, by constructor <;> norm_num⟩

/-!
## Claim — `≿_L` has no utility representation (Lecture 2, pp. 15–16)

> **Claim.** The lexicographic preference relation `≿_L` on `[0,1] × [0,1]`, induced
> from `{≿_k}_{k=1,2}` with `x ≿_k y` iff `xₖ ≥ yₖ`, does **not** have a utility
> representation.

This is the classical counterexample: `≿_L` is a perfectly well-defined preference
relation (verified above) that nonetheless admits no `u : X → ℝ` with
`x ≿_L y ⟺ u(x) ≥ u(y)`, excluding lexicographic preferences from standard
utility-based economic models.

### Modeling decisions

**Non-existence conclusion — never a laundered hypothesis (CLAUDE.md §2.5).** The
content is `¬ HasUtilityRepresentation lexUnitSquarePref` — the *negation* of the
existence of a representing `u`. This is a closed statement with **no** hypotheses: the
relation, the domain, and the coordinate relations are all fixed data (the specific
`lexUnitSquarePref` built above), not free inputs. There is nothing to launder.

**No finiteness / countability / continuity / monotonicity hypothesis (extractor flag
[E]; CLAUDE.md §7 red lines 4, 6).** The book imposes **none** of these on this Claim —
they appear only in the *neighbouring* results (finite ⇒ ℕ-valued representation,
countable ⇒ `(0,1)`-valued representation, continuous ⇒ representable); this Claim is
precisely the counterexample showing representation can fail *without* them. No
`[Fintype _]` / `[Countable _]` / `[Finite _]` / continuity / order typeclass appears in
the signature. Any such instance creeping in would be DRIFT (a silent strengthening).

**Reuses `HasUtilityRepresentation` (`L02-D1`; CLAUDE.md §2.1).** "Has a utility
representation" is the Lecture-2 existential property (`∃ U : X → ℝ, Represents ≿ U`),
applied to `lexUnitSquarePref`; its negation is the Claim's conclusion, in the book's
orientation `x ≿_L y ⟺ u(x) ≥ u(y)`.

**One-directional.** A pure non-existence statement, not a biconditional; the book
claims no converse.
-/

/-- **Claim** (Lecture 2, pp. 15–16). The lexicographic preference `≿_L` on the unit
square `[0,1] × [0,1]` (`lexUnitSquarePref`) does **not** have a utility
representation: there is **no** `u : [0,1]² → ℝ` with `x ≿_L y ⟺ u(x) ≥ u(y)` for all
`x, y`. This excludes lexicographic preferences from standard utility-based models,
even though `≿_L` is a bona fide preference relation (verified as `lexUnitSquarePref`).

The book's proof is a disjoint-intervals cardinality argument: were `u` to represent
`≿_L`, then for each abscissa `a ∈ [0,1]` the open interval `(u(a,0), u(a,1))` would be
nonempty (since `(a,1) ≻_L (a,0)`), and these intervals would be pairwise disjoint
across distinct abscissae (since `a < b ⇒ (b,0) ≻_L (a,1)`); picking a rational in each
would inject the continuum `[0,1]` into the countable rationals — impossible.

There are **no** hypotheses: `≿_L`, its domain `[0,1]²`, and the coordinate relations
are all fixed data. No finiteness/countability/continuity/monotonicity is assumed
(extractor flag [E]) — this Claim is the counterexample witnessing that representation
can fail without them (CLAUDE.md §2.5). -/
theorem lexUnitSquare_not_hasUtilityRepresentation :
    ¬ HasUtilityRepresentation lexUnitSquarePref := by
  rintro ⟨u, hu⟩
  -- `hu : Represents lexUnitSquarePref u`, i.e. `∀ x y, lexPref x y ↔ u x ≥ u y`.
  -- Step 1: at each abscissa `a`, `(a,1) ≻_L (a,0)` forces `u (a,0) < u (a,1)`.
  have hstrict : ∀ a : UnitInterval, u (a, uZero) < u (a, uOne) := by
    intro a
    have hge : lexPref (a, uOne) (a, uZero) := by
      refine Or.inr ⟨rfl, ?_⟩
      change (uOne : UnitInterval).val ≥ (uZero : UnitInterval).val
      simp [uOne, uZero]
    have h1 : u (a, uOne) ≥ u (a, uZero) := (hu (a, uOne) (a, uZero)).mp hge
    have hnot : ¬ lexPref (a, uZero) (a, uOne) := by
      rintro (hlt | ⟨-, hge2⟩)
      · exact absurd hlt (by simp)
      · simp only [uZero, uOne] at hge2
        norm_num at hge2
    have h2 : ¬ (u (a, uZero) ≥ u (a, uOne)) :=
      fun hle => hnot ((hu (a, uZero) (a, uOne)).mpr hle)
    exact lt_of_le_of_ne h1 (fun he => h2 (ge_of_eq he))
  -- Step 2: pick a rational in each open interval `(u (a,0), u (a,1))`.
  have hpick : ∀ a : UnitInterval, ∃ q : ℚ,
      u (a, uZero) < (q : ℝ) ∧ (q : ℝ) < u (a, uOne) :=
    fun a => exists_rat_btwn (hstrict a)
  choose q hq using hpick
  -- Step 3: for `a.val < b.val`, `(b,0) ≻_L (a,1)` forces `u (a,1) ≤ u (b,0)`,
  -- so the intervals are disjoint and `q` is injective.
  have hmono : ∀ a b : UnitInterval, a.val < b.val →
      u (a, uOne) ≤ u (b, uZero) := by
    intro a b hab
    exact (hu (b, uZero) (a, uOne)).mp (Or.inl hab)
  have hinj : Function.Injective q := by
    intro a b hqab
    by_contra hne
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    · have h1 : (q a : ℝ) < u (a, uOne) := (hq a).2
      have h2 : u (a, uOne) ≤ u (b, uZero) := hmono a b hlt
      have h3 : u (b, uZero) < (q b : ℝ) := (hq b).1
      have hcontra : (q a : ℝ) < (q b : ℝ) :=
        lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (le_of_lt h3)
      rw [hqab] at hcontra
      exact lt_irrefl _ hcontra
    · exact hne (Subtype.ext heq)
    · have h1 : (q b : ℝ) < u (b, uOne) := (hq b).2
      have h2 : u (b, uOne) ≤ u (a, uZero) := hmono b a hgt
      have h3 : u (a, uZero) < (q a : ℝ) := (hq a).1
      have hcontra : (q b : ℝ) < (q a : ℝ) :=
        lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (le_of_lt h3)
      rw [hqab] at hcontra
      exact lt_irrefl _ hcontra
  -- Step 4: an injection `UnitInterval → ℚ` makes `UnitInterval` countable, but
  -- `[0,1]` is uncountable — contradiction.
  have hcount : Countable UnitInterval := hinj.countable
  have hnotcount : ¬ Countable UnitInterval := by
    rw [Set.countable_coe_iff, Cardinal.Real.Icc_countable_iff]
    norm_num
  exact hnotcount hcount

end Rubinstein.Lecture02
