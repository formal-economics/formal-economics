/-
Lecture 4 — Consumer Preferences: homothetic preferences.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition).

This file formalizes the **Homothetic Preferences** subsection of Lecture 4's
"Special Classes of Preferences" (printed p. 57, PDF p. 67) — both the
**definition** of homothetic preferences and the **Claim** that a homothetic,
continuous, and monotonic preference has a continuous, degree-one homogeneous
utility representation. The definition:

> The preferences `≿` are homothetic if `x ≿ y` implies that `tx ≿ ty` for all
> `t ≥ 0` (see fig. 4.3).

Both occurrences of the relation are the **weak** `≿` (verified against the
rendered page — not the strict `≻`, not indifference `∼`). The implication is
**one-directional** (a single `x ≿ y ⇒ tx ≿ ty`, *not* an iff), universally
quantified over the bundles `x, y` and the scalar `t`, and the scalar range is
exactly `t ≥ 0` (`t = 0` included). Figure 4.3's caption states the same idea in
the indifference form `x ∼ y ⇒ tx ∼ ty`; the **definition text** (encoded here)
is the `≿`-form.

The same subsection then states a **Claim** (`L04-C8`, below): *any homothetic,
continuous, and monotonic preference on the commodity space can be represented by
a continuous utility function that is homogeneous of degree one* (`u(tx) = t·u(x)`).
It strengthens the earlier representation Claim (`L04-C1`,
`exists_continuous_utility_representation`: a continuous representation exists for
any monotonic + continuous preference) by adding degree-one homogeneity of the
witness under the extra homotheticity hypothesis. The degree-one homogeneity — like
the existence and continuity of the witness — is stated in the **conclusion**
(bundled with the existential), never a premise.

This is a Lecture-4 concept file distinct from monotonicity, convexity, and
continuity (its own book subsection, "Special Classes of Preferences"), so it
lives in its own file, gathering the homotheticity definition together with the
Claim about it (CLAUDE.md §2.3 — one file per concept), reusing the commodity
space `nonnegOrthant` and the preference world (`WeakPreference`) defined earlier
(§3.1 — grow on demand). It imports `Rubinstein.Lecture04.Monotonicity` for the
commodity space `nonnegOrthant` (and transitively Lecture 1's `WeakPreference`) and
`Rubinstein.Lecture04.UtilityRepresentation` for the Claim's hypothesis/conclusion
vocabulary — the continuity/monotonicity predicates
`WeakPreference.IsContinuous`/`IsMonotone`, Lecture 2's representation predicate
`Represents`, and the continuity-of-`u` predicate `IsContinuousOnOrthant` (`L04-C1`).
All dependencies run one way (CLAUDE.md §3.3): `UtilityRepresentation` (book p. 50)
does not import this file (book p. 57), so the import graph is acyclic.

Import narrowly (CLAUDE.md §3.4): `Rubinstein.Lecture04.Monotonicity` supplies
`nonnegOrthant` and `WeakPreference` together with the real-arithmetic lemma
(`mul_nonneg`) used to keep the scaled bundle in the orthant;
`Rubinstein.Lecture04.UtilityRepresentation` supplies `IsContinuousOnOrthant` and
(transitively) `IsContinuous`, `IsMonotone`, and Lecture 2's `Represents` — the
Claim's hypothesis and conclusion vocabulary — never a bare `import Mathlib`.
-/

import Rubinstein.Lecture04.Monotonicity
import Rubinstein.Lecture04.UtilityRepresentation

namespace Rubinstein.Lecture04

open Rubinstein.Lecture01
open Rubinstein.Lecture02

/-!
## The scalar multiple of a bundle (shared vocabulary)

The homotheticity definition speaks of the **scalar multiple** `tx` of a bundle
`x ∈ X = ℝ^K₊` by a nonnegative real `t`: the bundle `tx = (t·x₁, …, t·x_K)` scaled
coordinatewise. Its coordinate `k` is `t · xₖ`.

### Why a bespoke operation, and not a Mathlib `•`

The commodity space is modeled as the **`Set`-subtype** `↥(nonnegOrthant K)` of
`Fin K → ℝ` (`L04-D1`). That subtype is **not** a module — it is not closed under
scalar multiplication by *negative* reals — so Mathlib's module-level `t • x` does
not act on the carrier directly (it operates on the ambient module `Fin K → ℝ`).
We therefore form the scaled tuple in the ambient space `Fin K → ℝ` and repackage
it as a bundle, carrying the membership proof. That proof is exactly the book's
standing fact that for `t ≥ 0` and `x` with nonnegative coordinates, `t · xₖ ≥ 0`,
so `tx` stays in the orthant. This is a *consequence of the domain* (that `t ≥ 0`
and `x ∈ ℝ^K₊`), so it is discharged inside the operation, never surfaced as a
premise of the homotheticity definition.

`scaleBundle` takes the coefficient bound `0 ≤ t` as an argument (exactly what
orthant-membership needs); the homotheticity definition below quantifies `t` over
`t ≥ 0` (the book's range) and feeds that bound. It is an internal modeling device
— shared statement vocabulary — not itself a book Definition, so it is unregistered
in the ledger (CLAUDE.md §2.8). It mirrors `convexCombination` (`Convexity.lean`),
the analogous repackaging for convex combinations of bundles.
-/

/-- The **scalar multiple** `t·x` of a bundle `x ∈ ℝ^K₊` by a nonnegative real `t`,
as a bundle. Coordinate `k` is `t · xₖ`. For a nonnegative coefficient (`0 ≤ t`)
this lands back in the nonnegative orthant (`t · xₖ ≥ 0` when `t ≥ 0` and
`xₖ ≥ 0`), and that membership is discharged here — it is a consequence of the
domain, not a hypothesis of the homotheticity definition that uses this operation.
Shared statement vocabulary; not itself a book Definition. -/
def scaleBundle {K : ℕ} (t : ℝ) (ht : 0 ≤ t)
    (x : ↥(nonnegOrthant K)) : ↥(nonnegOrthant K) :=
  ⟨fun k => t * x.val k, fun k => mul_nonneg ht (x.property k)⟩

/-!
## Homothetic preferences (Lecture 4, printed p. 57, Definition)

The book (printed p. 57, PDF p. 67, § "Special Classes of Preferences" →
"Homothetic Preferences") defines: a preference relation `≿` on the commodity space
`X = ℝ^K₊` is **homothetic** iff, for **all** bundles `x, y ∈ X` and **all**
`t ≥ 0`,

> if `x ≿ y` then `tx ≿ ty`.

This is a **property of a preference relation** (a predicate on `≿`), not a claim to
be proven. Its logical shape is a **single one-way implication**: `x ≿ y` implies
`tx ≿ ty`; there is **no** converse claim (it is *not* an iff between `x ≿ y` and
`tx ≿ ty`).

### Encoding

* `≿` is the book's preference relation on `X`, modeled by `WeakPreference
  ↥(nonnegOrthant K)` (Lecture 1 Definition 2, `L01-D2`: reflexive, complete on
  distinct pairs, transitive — the standing "preference relation" assumption, borne
  by the *type* of the input, not an extra hypothesis of this definition; the
  definiens references only `≿` = `w.rel`).
* Both `x ≿ y` (antecedent) and `tx ≿ ty` (conclusion) are the **weak** `w.rel`,
  verified `≿` against the rendered page — **not** the strict `≻` and **not** the
  indifference `∼` of Figure 4.3's caption. The definition text is the `≿`-form.
* `tx = (t·x₁, …, t·x_K)` is the coordinatewise scalar multiple `scaleBundle t ht x`
  (see § "The scalar multiple of a bundle"): the tuple `k ↦ t · xₖ` formed in the
  ambient `Fin K → ℝ` and repackaged into the orthant subtype (which is **not** a
  module, so Mathlib's `•` does not act on the carrier), the orthant-membership
  (`t ≥ 0` ⇒ `t·xₖ ≥ 0`) discharged **inside** the helper.
* The scalar range "`t ≥ 0`" (`t = 0` included) is `(t : ℝ) (ht : 0 ≤ t)`; the same
  `ht` feeds `scaleBundle` for both `tx` and `ty`. Exactly `t ≥ 0` — not `t > 0`,
  not all reals.

`K : ℕ` is left a free datum (no `K ≥ 1`): a definition has no conclusion to weaken,
so staying `K`-general is the faithful choice, matching `L04-D1`–`L04-D13`.

### Not part of this definition (the following Claim's hypotheses, not these)

The bare homotheticity property carries **no** continuity, monotonicity, convexity,
or utility-representation condition. The book's very next Claim ("Any homothetic,
**continuous**, and **monotonic** preferences … can be represented by a continuous
utility function homogeneous of degree one") re-adds continuity and monotonicity as
*its* hypotheses — confirming the bare definition here carries neither.
-/

/-- **Homothetic preferences** (Lecture 4, printed p. 57, Definition). A preference
relation `w` (`≿`) on the commodity space `X = ℝ^K₊` is **homothetic** iff, for all
bundles `x, y ∈ X` and all `t ≥ 0`,

* `x ≿ y → tx ≿ ty`,

where `tx = (t·x₁, …, t·x_K)` is the coordinatewise scalar multiple `scaleBundle`.
A single one-way implication (no converse), with both relations the **weak** `≿`
(`w.rel`) and the scalar range exactly `t ≥ 0` (`t = 0` included). See the section
docstrings and ledger `L04-D14` for the encoding — in particular why `tx` is the
`scaleBundle` helper (the carrier is not a module), why both relations are the weak
`≿` (not `≻`, not the figure's `∼`), and why the bare definition carries no
continuity/monotonicity (those belong to the following Claim). -/
def _root_.Rubinstein.Lecture01.WeakPreference.IsHomothetic {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K)) : Prop :=
  ∀ (x y : ↥(nonnegOrthant K)) (t : ℝ) (ht : 0 ≤ t),
    w.rel x y → w.rel (scaleBundle t ht x) (scaleBundle t ht y)

/-!
## Proof-internal scaffolding for `L04-C8` (reconstructing `L04-C1`'s diagonal witness)

The Claim below strengthens `L04-C1` by adding degree-one homogeneity of the witness.
Homogeneity `u(tx) = t·u(x)` is **not** invariant under strictly-monotone
re-representations, so `L04-C1`'s `∃ u` cannot be black-boxed: its existential hides
`u`'s identity. We instead **reconstruct** `L04-C1`'s explicit witness — the
main-diagonal height `tval x` with `x ∼ diagPt (tval x)` (`aux_exists_diag_indiff`) —
and re-establish its representation and continuity here, then prove homogeneity of the
*same* `tval` from homotheticity. These three lemmas are proof-internal helpers (no book
item, so unregistered — CLAUDE.md §2.8), all in `Homothetic.lean`, touching no finished
file. `aux_diag_represents` / `aux_diag_continuous` mirror `L04-C1`'s two conjuncts on
an abstract diagonal-height function `tval`; `scaleBundle_diagPt` is the one new
arithmetic step that homogeneity needs.
-/

/-- (Internal helper, not a book item.) Scaling a diagonal point commutes with scaling
its height: for `0 ≤ a` and `0 ≤ s`, `a · (diagPt s) = diagPt (a·s)`. The one new
arithmetic fact behind degree-one homogeneity (`u(tx) = t·u(x)`), via
`t · diagPt (tval x) = diagPt (t · tval x)`. -/
theorem scaleBundle_diagPt {K : ℕ} {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    scaleBundle a ha (diagPt (K := K) s) = diagPt (K := K) (a * s) := by
  apply Subtype.ext
  funext k
  simp only [scaleBundle, diagPt_val]
  rw [max_eq_left hs, max_eq_left (mul_nonneg ha hs)]

/-- (Internal helper, not a book item.) A main-diagonal height function `tval` — every
bundle `x` indifferent to `diagPt (tval x)` at nonnegative height — **represents** `w`.
Reconstructs the `Represents` conjunct of `L04-C1`'s main-diagonal argument (chain each
`x ∼ diagPt (tval x)` and read the diagonal order off `aux_diag_rel_iff`) on an abstract
`tval`, so `L04-C8` can pin the homogeneous witness to the same function. -/
theorem aux_diag_represents {K : ℕ} (w : WeakPreference ↥(nonnegOrthant K))
    (hmono : w.IsMonotone) (tval : ↥(nonnegOrthant K) → ℝ)
    (htval : ∀ x, 0 ≤ tval x ∧ w.Indiff x (diagPt (tval x))) :
    Represents w tval := by
  intro x y
  obtain ⟨hx0, hxi⟩ := htval x
  obtain ⟨hy0, hyi⟩ := htval y
  constructor
  · intro hxy
    have hrel : w.rel (diagPt (tval x)) (diagPt (tval y)) :=
      w.trans (diagPt (tval x)) x (diagPt (tval y)) hxi.2
        (w.trans x y (diagPt (tval y)) hxy hyi.1)
    exact (aux_diag_rel_iff w hmono hx0 hy0).mp hrel
  · intro hge
    have hrel : w.rel (diagPt (tval x)) (diagPt (tval y)) :=
      (aux_diag_rel_iff w hmono hx0 hy0).mpr hge
    exact w.trans x (diagPt (tval x)) y hxi.1
      (w.trans (diagPt (tval x)) (diagPt (tval y)) y hrel hyi.2)

/-- (Internal helper, not a book item.) A main-diagonal height function `tval` is
**continuous** (ε-δ w.r.t. the explicit Euclidean `d`). Reconstructs the
`IsContinuousOnOrthant` conjunct of `L04-C1`'s main-diagonal argument (bracket `x`
between `diagPt (t₀ ± ε)`, push those strict comparisons through continuity of `≿` to
trap `tval y` inside `(t₀ − ε, t₀ + ε)`) on an abstract `tval`. -/
theorem aux_diag_continuous {K : ℕ} (w : WeakPreference ↥(nonnegOrthant K))
    (hmono : w.IsMonotone) (hcont : w.IsContinuous)
    (tval : ↥(nonnegOrthant K) → ℝ)
    (htval : ∀ x, 0 ≤ tval x ∧ w.Indiff x (diagPt (tval x))) :
    IsContinuousOnOrthant tval := by
  intro x ε hε
  obtain ⟨ht0, hti⟩ := htval x
  set t₀ := tval x
  have hUpperStrict : w.Strict (diagPt (t₀ + ε)) x :=
    aux_strict_rel w (aux_diag_strict w hmono ht0 (show t₀ < t₀ + ε by linarith)) hti.2
  obtain ⟨ρ, hρ, hballU⟩ := hcont (diagPt (t₀ + ε)) x hUpperStrict
  by_cases hlow : 0 ≤ t₀ - ε
  · have hLowerStrict : w.Strict x (diagPt (t₀ - ε)) :=
      aux_rel_strict w hti.1 (aux_diag_strict w hmono hlow (show t₀ - ε < t₀ by linarith))
    obtain ⟨ρ', hρ', hballL⟩ := hcont x (diagPt (t₀ - ε)) hLowerStrict
    refine ⟨min ρ ρ', lt_min hρ hρ', ?_⟩
    intro y hy
    obtain ⟨hy0, hyi⟩ := htval y
    have hyU : w.Strict (diagPt (t₀ + ε)) y := by
      apply hballU (diagPt (t₀ + ε)) y
      exact ⟨by rw [aux_self_dist]; exact hρ, lt_of_lt_of_le hy (min_le_left _ _)⟩
    have hstrU : w.Strict (diagPt (t₀ + ε)) (diagPt (tval y)) := aux_strict_rel w hyU hyi.1
    have hub : tval y < t₀ + ε := by
      by_contra hcon
      rw [not_lt] at hcon
      exact hstrU.2
        ((aux_diag_rel_iff w hmono hy0 (show (0 : ℝ) ≤ t₀ + ε by linarith)).mpr hcon)
    have hyL : w.Strict y (diagPt (t₀ - ε)) := by
      apply hballL y (diagPt (t₀ - ε))
      exact ⟨lt_of_lt_of_le hy (min_le_right _ _), by rw [aux_self_dist]; exact hρ'⟩
    have hstrL : w.Strict (diagPt (tval y)) (diagPt (t₀ - ε)) := aux_rel_strict w hyi.2 hyL
    have hlb : t₀ - ε < tval y := by
      by_contra hcon
      rw [not_lt] at hcon
      exact hstrL.2 ((aux_diag_rel_iff w hmono hlow hy0).mpr hcon)
    rw [abs_sub_lt_iff]
    constructor <;> linarith
  · rw [not_le] at hlow
    refine ⟨ρ, hρ, ?_⟩
    intro y hy
    obtain ⟨hy0, hyi⟩ := htval y
    have hyU : w.Strict (diagPt (t₀ + ε)) y := by
      apply hballU (diagPt (t₀ + ε)) y
      exact ⟨by rw [aux_self_dist]; exact hρ, hy⟩
    have hstrU : w.Strict (diagPt (t₀ + ε)) (diagPt (tval y)) := aux_strict_rel w hyU hyi.1
    have hub : tval y < t₀ + ε := by
      by_contra hcon
      rw [not_lt] at hcon
      exact hstrU.2
        ((aux_diag_rel_iff w hmono hy0 (show (0 : ℝ) ≤ t₀ + ε by linarith)).mpr hcon)
    have hlb : t₀ - ε < tval y := lt_of_lt_of_le hlow hy0
    rw [abs_sub_lt_iff]
    constructor <;> linarith

/-!
## Continuous, degree-one homogeneous representation (Lecture 4, printed p. 57, Claim)

The book (printed p. 57, PDF p. 67, in the "Homothetic Preferences" subsection)
states, immediately after the definition above:

> **Claim.** Any homothetic, continuous, and monotonic preferences on the commodity
> bundle space can be represented by a continuous utility function that is
> homogeneous of degree one.

Logical shape: universally quantified over every preference `≿` on the commodity
space `X = ℝ^K₊` that is *homothetic*, *continuous*, and *monotonic*, there
**exists** a utility function `u : X → ℝ` that (1) represents `≿`, (2) is
continuous, and (3) is homogeneous of degree one. One-directional (an "if … then
∃ …"), an **existential** conclusion — existence only, no uniqueness.

### Relation to `L04-C1`

This Claim **strengthens** `L04-C1` (`exists_continuous_utility_representation`: a
monotonic + continuous preference has *some* continuous representation) by adding a
third property of the witness — degree-one homogeneity — under the extra
homotheticity hypothesis. The book's proof reuses `L04-C1`'s witness verbatim
(`u(x) = t(x)`, the main-diagonal height with `x ∼ (t(x), …, t(x))`) and adds one
homotheticity step: `αx ∼ (α·t(x), …, α·t(x))`, hence `u(αx) = α·t(x) = α·u(x)`.

### Encoding

* `≿` is the book's preference relation on `X`, modeled by `WeakPreference
  ↥(nonnegOrthant K)` (Lecture 1 Definition 2, `L01-D2`: reflexive, complete on
  distinct pairs, transitive — the standing "preference relation" meaning, borne by
  the input's *type*, not extra premises). The commodity space `X = ℝ^K₊` is
  `↥(nonnegOrthant K)` (`L04-D1`).
* **Homotheticity** is `w.IsHomothetic` (`L04-D14`); **continuity** is
  `w.IsContinuous` (`L04-D4`); **monotonicity** is `w.IsMonotone` (`L04-D1`) — the
  **plain** form, *not* strong monotonicity (`L04-D2`): the book writes "monotonic",
  and plain monotonicity is genuinely sufficient (existence of the indifferent
  diagonal point uses the weak clause, its uniqueness the strict clause). All three
  are genuine external inputs (the "if …" of the Claim), not laundered content.
* The conclusion `∃ u, Represents w u ∧ IsContinuousOnOrthant u ∧ (∀ x t (ht : 0 ≤
  t), u (scaleBundle t ht x) = t * u x)` bundles the three requirements the book
  states of the utility function: `Represents w u` (`L02-D1`: `∀ x y, x ≿ y ↔ u x ≥
  u y`) is "`u` represents `≿`"; `IsContinuousOnOrthant u` (reused from `L04-C1`,
  ε-δ continuity w.r.t. the same explicit Euclidean `d`) is "`u` is continuous"; and
  the last conjunct is "`u` is homogeneous of degree one".
* **Homogeneous of degree one** is `u(tx) = t·u(x)` — the book's own formula
  `u(tx) = tᵏ·u(x)` at degree `λ = 1`. It is quantified over exactly the book's
  scalar range `t ≥ 0` (`(t : ℝ) (ht : 0 ≤ t)`, matching the homotheticity
  quantifier, keeping `tx ∈ X`), with `tx` the coordinatewise scalar multiple
  `scaleBundle t ht x` (the same helper as the homotheticity definition; the carrier
  is not a module, so Mathlib's `•` does not act on it). The existence, continuity,
  and homogeneity are all in the **conclusion**, never premises (CLAUDE.md §2.5).
* `K : ℕ` is left a **free datum** — no `K ≥ 1`. The book's "commodity bundle space"
  intends `K ≥ 1`, but the Claim is **true for every `K`**: at `K = 0` the carrier is
  a single point where `IsMonotone` is *unsatisfiable* (its strict clause fires on
  the vacuous `∀ k : Fin 0` antecedent yet demands the impossible `w.Strict p p`), so
  the theorem is vacuously true there; for `K ≥ 1` it is the book's genuine content.
  Leaving `K` free is a faithful *generalization* (matches `L04-D1`–`L04-D4`,
  `L04-D14`, `L04-C1`); adding `K ≥ 1` would be an unnecessary hypothesis.

### Naming

Named `exists_continuous_homogeneous_utility_representation` — an existential result
concluding a *continuous, homogeneous* representation, parallel to `L04-C1`'s
`exists_continuous_utility_representation` with `homogeneous` inserted for the added
degree-one-homogeneity content. See the ledger `L04-C8` for the per-hypothesis
faithfulness mapping.
-/

/-- **Claim** (Lecture 4, printed p. 57). Any preference relation `w` (`≿`) on the
commodity space `X = ℝ^K₊` that is **homothetic** (`w.IsHomothetic`, `L04-D14`),
**continuous** (`w.IsContinuous`, `L04-D4`), and **monotonic** (`w.IsMonotone`,
`L04-D1`) can be represented by a **continuous, degree-one homogeneous** utility
function: there exists `u : X → ℝ` with `Represents w u` (`L02-D1`) that is continuous
(`IsContinuousOnOrthant u`, reused from `L04-C1`) and homogeneous of degree one
(`u(tx) = t·u(x)` for every bundle `x` and every `t ≥ 0`, with `tx = scaleBundle t ht x`).

Existence only (no uniqueness), one-directional; it strengthens `L04-C1` by adding
degree-one homogeneity of the witness under the extra homotheticity hypothesis.
Monotonicity is the **plain** form (not strong). See the section docstring and ledger
`L04-C8` for the encoding — in particular why monotonicity is plain, why `K` is left
free (the Claim is true, vacuously, even at `K = 0`), and why degree-one homogeneity
(`u(tx) = t·u(x)`) is stated over exactly `t ≥ 0` with the `scaleBundle` helper. -/
theorem exists_continuous_homogeneous_utility_representation {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K))
    (hhom : w.IsHomothetic) (hcont : w.IsContinuous) (hmono : w.IsMonotone) :
    ∃ u : ↥(nonnegOrthant K) → ℝ,
      Represents w u ∧ IsContinuousOnOrthant u ∧
        ∀ (x : ↥(nonnegOrthant K)) (t : ℝ) (ht : 0 ≤ t),
          u (scaleBundle t ht x) = t * u x := by
  rcases Nat.eq_zero_or_pos K with hK0 | hK
  · -- `K = 0`: the carrier is a single point, where monotonicity's strict clause is
    -- unsatisfiable — `diagPt 1 ≻ diagPt 0` with `diagPt 1 = diagPt 0` — so we derive
    -- `False` and the goal is vacuously true (mirrors `L04-C1`).
    exfalso
    subst hK0
    have hstr : w.Strict (diagPt (1 : ℝ)) (diagPt (0 : ℝ)) :=
      hmono.2 (diagPt 1) (diagPt 0) (fun k => k.elim0)
    have heq : (diagPt (1 : ℝ) : ↥(nonnegOrthant 0)) = diagPt 0 := by
      apply Subtype.ext; funext k; exact k.elim0
    rw [heq] at hstr
    exact absurd hstr (WeakPreference.Strict.irrefl w (diagPt 0))
  · -- `K ≥ 1`: reconstruct `L04-C1`'s main-diagonal witness `tval` (every `x` indifferent
    -- to `diagPt (tval x)`). Its representation and continuity come from the reconstructed
    -- helpers; homogeneity of the *same* `tval` is the new content, from homotheticity.
    classical
    choose tval htval using aux_exists_diag_indiff hK w hmono hcont
    refine ⟨tval, aux_diag_represents w hmono tval htval,
      aux_diag_continuous w hmono hcont tval htval, ?_⟩
    -- Homogeneity `tval (t·x) = t · tval x`. Homotheticity applied to both directions of
    -- `x ∼ diagPt (tval x)` gives `t·x ∼ t·diagPt (tval x) = diagPt (t·tval x)`; combined
    -- with `t·x ∼ diagPt (tval (t·x))`, diagonal-height uniqueness pins the two heights.
    intro x t ht
    obtain ⟨hx0, hxi⟩ := htval x
    obtain ⟨hsb0, hsbi⟩ := htval (scaleBundle t ht x)
    have h1 : w.rel (scaleBundle t ht x) (scaleBundle t ht (diagPt (tval x))) :=
      hhom x (diagPt (tval x)) t ht hxi.1
    have h2 : w.rel (scaleBundle t ht (diagPt (tval x))) (scaleBundle t ht x) :=
      hhom (diagPt (tval x)) x t ht hxi.2
    rw [scaleBundle_diagPt (K := K) ht hx0] at h1 h2
    have hmul0 : 0 ≤ t * tval x := mul_nonneg ht hx0
    -- `diagPt (tval (t·x)) ≿ diagPt (t·tval x)` and the reverse, via `t·x`.
    have hA : w.rel (diagPt (tval (scaleBundle t ht x))) (diagPt (t * tval x)) :=
      w.trans _ (scaleBundle t ht x) _ hsbi.2 h1
    have hB : w.rel (diagPt (t * tval x)) (diagPt (tval (scaleBundle t ht x))) :=
      w.trans _ (scaleBundle t ht x) _ h2 hsbi.1
    have hle1 : t * tval x ≤ tval (scaleBundle t ht x) :=
      (aux_diag_rel_iff w hmono hsb0 hmul0).mp hA
    have hle2 : tval (scaleBundle t ht x) ≤ t * tval x :=
      (aux_diag_rel_iff w hmono hmul0 hsb0).mp hB
    exact le_antisymm hle2 hle1

end Rubinstein.Lecture04
