/-
Lecture 4 — Consumer Preferences: existence of a continuous utility representation.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition).

This file formalizes the **Claim** of the "Existence of a Utility Representation"
subsection of Lecture 4 (printed p. 50, PDF p. 60):

> "Any consumer preference relation satisfying monotonicity and continuity can be
> represented by a continuous utility function."

The book cites Debreu's theorem (any continuous preference is represented by some
continuous utility function) and notes that, *adding monotonicity*, there is a simple
elegant proof (the main-diagonal `t(x)` construction, using Problem 3 of Problem Set 2).
That proof is proof-internal; this file states the Claim's signature only.

This is the third Lecture-4 concept file. Utility representation on the commodity space
is a distinct concept from monotonicity and from continuity of a preference (its own
book subsection, "Existence of a Utility Representation"), so it lives in its own file
(CLAUDE.md §2.3, §3.1 — grow on demand), reusing the commodity space `nonnegOrthant`,
the monotonicity/continuity predicates (`WeakPreference.IsMonotone`,
`WeakPreference.IsContinuous`) defined earlier, and Lecture 2's representation predicate
`Represents`. The dependency runs one way (CLAUDE.md §3.3): this file imports
`Rubinstein.Lecture04.Continuity` (→ Monotonicity → Lecture 1) and
`Rubinstein.Lecture02.Utility`; neither imports Lecture 4, so the import graph is acyclic.

Import narrowly (CLAUDE.md §3.4): `Rubinstein.Lecture04.Continuity` supplies
`nonnegOrthant`, `WeakPreference.IsMonotone`, `WeakPreference.IsContinuous` (and
transitively `WeakPreference` / `WeakPreference.Strict`); `Rubinstein.Lecture02.Utility`
supplies the representation predicate `Represents`; `Mathlib.Analysis.Real.Sqrt` supplies
`Real.sqrt` and `Mathlib.Algebra.BigOperators.Group.Finset.Basic` the finite sum `∑ k, …`
— the two pieces of the explicit Euclidean distance used to state continuity of `u`.
-/

import Rubinstein.Lecture04.Continuity
import Rubinstein.Lecture02.Utility
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Rubinstein.Lecture04

open Rubinstein.Lecture01
open Rubinstein.Lecture02

/-!
## Continuity of a real function on the commodity space (conclusion vocabulary)

The Claim concludes that `≿` is represented by a **continuous** utility function
`u : X = ℝ^K₊ → ℝ`. To express "`u` is continuous w.r.t. the standard distance `d`"
we use the standard **ε-δ metric continuity** of `u`, written with the **same explicit
Euclidean distance** `d(y, x) = √(∑ₖ (yₖ - xₖ)²)` that Lecture 4 uses throughout
(`IsContinuous`, `L04-D4`; `IsNonsatiatedAt`, `L04-D3`):

> `u` is continuous iff for every `x` and every `ε > 0` there is a `δ > 0` such that
> `d(y, x) < δ` implies `|u y − u x| < ε`.

This is `IsContinuousOnOrthant` below — a `Prop` predicate on `u` alone (independent of
any preference), an internal modeling device for the Claim's conclusion (not itself a
book Definition, so unregistered; noted here as an inline component per CLAUDE.md §2.8).

### Encoding decisions

* **Explicit Euclidean `d`, not Mathlib's `Continuous`.** Mathlib's `Continuous u` would
  read continuity against the *inferred* topology on `↥(nonnegOrthant K)` (the subspace
  of the product topology on `Fin K → ℝ`). That topology is provably the Euclidean one
  (finite-dimensional `ℝ^K`: the product/sup/L2 topologies all coincide), so `Continuous u`
  is mathematically equivalent to the ε-δ form here. We nonetheless write ε-δ with the
  explicit `d` for three reasons: (i) **consistency** — the *same* `d` is the book's "the
  standard distance function `d`" used by this theorem's own hypothesis `IsContinuous`
  (`L04-D4`) and by `IsNonsatiatedAt` (`L04-D3`); one `d` throughout the section, exactly
  as the book uses one `d`; (ii) **transparency** — the reader sees "continuous w.r.t.
  `d`" directly, with no appeal to a product-topology = Euclidean-topology bridge. ε-δ
  continuity w.r.t. a metric *is* topological continuity on a metric space, so this
  predicate is neither stronger nor weaker than genuine continuity — it is the standard
  notion, written out.
* **`d(y, x) = √(∑ₖ (yₖ − xₖ)²)`** is the standard Euclidean (L2) distance written out,
  the same encoding as `L04-D3`/`L04-D4` (= Mathlib `EuclideanSpace.dist`,
  `EuclideanSpace.dist_eq`). The choice of standard norm is immaterial (all norms on
  finite-dim `ℝ^K` are equivalent, and continuity is topological), so this predicate is
  the same under the L1, L2, or L∞ metric; we use L2 to match the book's stated `d`.
-/

/-- **Continuity of a real function on the commodity space** (conclusion vocabulary for
`L04-C1`). A function `u : X = ℝ^K₊ → ℝ` is **continuous** (w.r.t. the standard Euclidean
distance `d`) iff

* `∀ x, ∀ ε > 0, ∃ δ > 0, ∀ y, d(y, x) < δ → |u y − u x| < ε`,

where `d(y, x) = √(∑ₖ (yₖ − xₖ)²)`. This is the standard ε-δ metric continuity of `u`,
written with the same explicit Euclidean `d` used elsewhere in Lecture 4 (`L04-D3`,
`L04-D4`); on the metric space `ℝ^K₊` it is exactly topological continuity. See the
section docstring for why the explicit `d` is used rather than Mathlib's `Continuous`
(consistency with the section's single `d`, transparency). -/
def IsContinuousOnOrthant {K : ℕ} (u : ↥(nonnegOrthant K) → ℝ) : Prop :=
  ∀ (x : ↥(nonnegOrthant K)) (ε : ℝ), 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ↥(nonnegOrthant K),
      Real.sqrt (∑ k, (y.val k - x.val k) ^ 2) < δ → |u y - u x| < ε

/-!
## Proof-internal scaffolding for `L04-C1` (the main-diagonal construction)

The following `def` and lemmas are **proof-internal helpers** for the Claim below
(the main-diagonal `t(x)` construction). None is a book item, so none is registered
in the ledger (CLAUDE.md §2.8); each is marked `-- (Internal helper, not a book
item.)`. They implement the elementary, self-contained argument the book gives once
monotonicity is assumed:

* `diagPt t` is the diagonal bundle `(max t 0, …, max t 0)` (clamped to the orthant);
* `aux_diag_strict` / `aux_diag_rel_iff` read off the order along the diagonal from the
  strict / weak clauses of monotonicity;
* `aux_exists_diag_indiff` (the crux) shows every bundle is indifferent to a unique
  diagonal point, by a one-dimensional connectedness argument on the height parameter
  `t ∈ [0, M] ⊆ ℝ` (the two diagonal contour sets are closed by continuity and cover
  the interval, which is preconnected);
* the utility is then `u(x) := t(x)`, its representation property from `aux_diag_rel_iff`
  and its continuity by a direct ε-δ argument, both below in the Claim's proof.

This route stays entirely on the carrier `↥(nonnegOrthant K)` and the explicit Euclidean
distance `√(∑ (·)²)`, using no `EuclideanSpace`/`WithLp` retyping and no `[MetricSpace]`
instance on the carrier.
-/

/-- (Internal helper, not a book item.) The diagonal bundle at height `max t 0`: the
constant tuple `(max t 0, …, max t 0)`, clamped into the orthant so it is total in the
real parameter `t`. For `0 ≤ t` this is the genuine diagonal point at height `t`. -/
def diagPt {K : ℕ} (t : ℝ) : ↥(nonnegOrthant K) :=
  ⟨fun _ => max t 0, fun _ => le_max_right t 0⟩

/-- (Internal helper, not a book item.) The coordinates of `diagPt t` are all `max t 0`. -/
@[simp] theorem diagPt_val {K : ℕ} (t : ℝ) (k : Fin K) : (diagPt t).val k = max t 0 := rfl

/-- (Internal helper, not a book item.) In a preference relation, `¬ a ≿ b` is exactly
`b ≻ a` (uses reflexivity + completeness). -/
theorem aux_not_rel_iff_strict {X : Type*} (w : WeakPreference X) (a b : X) :
    ¬ w.rel a b ↔ w.Strict b a := by
  constructor
  · intro hnab
    have hab : a ≠ b := by intro h; subst h; exact hnab (w.refl a)
    rcases w.complete a b hab with h | h
    · exact absurd h hnab
    · exact ⟨h, hnab⟩
  · intro h; exact h.2

/-- (Internal helper, not a book item.) Strict-then-weak composition: `a ≻ b` and
`b ≿ c` give `a ≻ c`. -/
theorem aux_strict_rel {X : Type*} (w : WeakPreference X) {a b c : X}
    (h1 : w.Strict a b) (h2 : w.rel b c) : w.Strict a c :=
  ⟨w.trans a b c h1.1 h2, fun hca => h1.2 (w.trans b c a h2 hca)⟩

/-- (Internal helper, not a book item.) Weak-then-strict composition: `a ≿ b` and
`b ≻ c` give `a ≻ c`. -/
theorem aux_rel_strict {X : Type*} (w : WeakPreference X) {a b c : X}
    (h1 : w.rel a b) (h2 : w.Strict b c) : w.Strict a c :=
  ⟨w.trans a b c h1 h2.1, fun hca => h2.2 (w.trans c a b hca h1)⟩

/-- (Internal helper, not a book item.) Strict order along the diagonal, from the strict
clause of monotonicity: for `0 ≤ s < t`, `diagPt t ≻ diagPt s`. -/
theorem aux_diag_strict {K : ℕ} (w : WeakPreference ↥(nonnegOrthant K))
    (hmono : w.IsMonotone) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    w.Strict (diagPt t) (diagPt s) := by
  apply hmono.2
  intro k
  simp only [diagPt_val]
  have ht : 0 ≤ t := le_of_lt (lt_of_le_of_lt hs hst)
  rw [max_eq_left hs, max_eq_left ht]
  exact hst

/-- (Internal helper, not a book item.) Weak order along the diagonal, from monotonicity:
for `0 ≤ s` and `0 ≤ t`, `diagPt s ≿ diagPt t ↔ t ≤ s`. -/
theorem aux_diag_rel_iff {K : ℕ} (w : WeakPreference ↥(nonnegOrthant K))
    (hmono : w.IsMonotone) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    w.rel (diagPt s) (diagPt t) ↔ t ≤ s := by
  constructor
  · intro hrel
    by_contra hcon
    rw [not_le] at hcon
    exact (aux_diag_strict w hmono hs hcon).2 hrel
  · intro hts
    apply hmono.1
    intro k
    simp only [diagPt_val]
    rw [max_eq_left hs, max_eq_left ht]
    exact hts

/-- (Internal helper, not a book item.) The self-distance `√(∑ (pₖ - pₖ)²) = 0`. -/
theorem aux_self_dist {K : ℕ} (p : ↥(nonnegOrthant K)) :
    Real.sqrt (∑ k, (p.val k - p.val k) ^ 2) = 0 := by
  simp

/-- (Internal helper, not a book item.) The distance between two diagonal points, in the
explicit Euclidean form, is `√K · |max r 0 − max r₀ 0|`. -/
theorem aux_diag_dist_eq {K : ℕ} (r r₀ : ℝ) :
    Real.sqrt (∑ k, ((diagPt (K := K) r).val k - (diagPt (K := K) r₀).val k) ^ 2)
      = Real.sqrt K * |max r 0 - max r₀ 0| := by
  have hsum : (∑ k : Fin K, ((diagPt (K := K) r).val k - (diagPt (K := K) r₀).val k) ^ 2)
      = (K : ℝ) * (max r 0 - max r₀ 0) ^ 2 := by
    simp only [diagPt_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum, Real.sqrt_mul (Nat.cast_nonneg K), Real.sqrt_sq_eq_abs]

/-- (Internal helper, not a book item.) If `|r − r₀| < ε / √K` (with `K ≥ 1`), then the
diagonal points `diagPt r`, `diagPt r₀` are within Euclidean distance `ε`. -/
theorem aux_diag_dist_lt {K : ℕ} (hK : 0 < K) {r r₀ ε : ℝ} (hε : 0 < ε)
    (h : |r - r₀| < ε / Real.sqrt K) :
    Real.sqrt (∑ k, ((diagPt (K := K) r).val k - (diagPt (K := K) r₀).val k) ^ 2) < ε := by
  rw [aux_diag_dist_eq]
  have hsqrt : 0 < Real.sqrt K := Real.sqrt_pos.mpr (by exact_mod_cast hK)
  have hne : Real.sqrt K ≠ 0 := ne_of_gt hsqrt
  have hlip : |max r 0 - max r₀ 0| ≤ |r - r₀| := abs_max_sub_max_le_abs r r₀ 0
  calc Real.sqrt K * |max r 0 - max r₀ 0|
        ≤ Real.sqrt K * |r - r₀| := mul_le_mul_of_nonneg_left hlip (le_of_lt hsqrt)
      _ < Real.sqrt K * (ε / Real.sqrt K) := mul_lt_mul_of_pos_left h hsqrt
      _ = ε := by field_simp

/-- (Internal helper, not a book item.) **The crux of `L04-C1`.** Every bundle `x` is
indifferent to a nonnegative-height diagonal point `diagPt s`. Proof: the diagonal points
`diagPt M` (with `M = maxₖ xₖ`) and `diagPt 0` bracket `x` (`diagPt M ≿ x ≿ diagPt 0`), the
two contour sets `{r | diagPt r ≿ x}` and `{r | x ≿ diagPt r}` are closed (continuity of
`≿`) and cover the preconnected interval `[0, M]`, so they meet at some height `s`. -/
theorem aux_exists_diag_indiff {K : ℕ} (hK : 0 < K)
    (w : WeakPreference ↥(nonnegOrthant K))
    (hmono : w.IsMonotone) (hcont : w.IsContinuous)
    (x : ↥(nonnegOrthant K)) :
    ∃ s : ℝ, 0 ≤ s ∧ w.Indiff x (diagPt s) := by
  -- `M` is the largest coordinate of `x` (`K ≥ 1` gives the nonempty index set).
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  set M : ℝ := Finset.univ.sup' hne x.val
  have hxleM : ∀ k, x.val k ≤ M := fun k => Finset.le_sup' x.val (Finset.mem_univ k)
  have hM0 : 0 ≤ M := le_trans (x.2 ⟨0, hK⟩) (hxleM ⟨0, hK⟩)
  -- Bracket: `diagPt M ≿ x ≿ diagPt 0`.
  have hMx : w.rel (diagPt M) x := by
    apply hmono.1
    intro k
    simp only [diagPt_val]
    rw [max_eq_left hM0]
    exact hxleM k
  have hx0 : w.rel x (diagPt 0) := by
    apply hmono.1
    intro k
    simp only [diagPt_val, max_self]
    exact x.2 k
  -- Closedness of the two diagonal contour sets, via continuity (complement is open).
  have hAclosed : IsClosed {r : ℝ | w.rel (diagPt r) x} := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro r₀ hr₀
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at hr₀
    have hstrict : w.Strict x (diagPt r₀) := (aux_not_rel_iff_strict w (diagPt r₀) x).mp hr₀
    obtain ⟨ε, hε, hball⟩ := hcont x (diagPt r₀) hstrict
    refine ⟨ε / Real.sqrt K, by positivity, ?_⟩
    intro r hr
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq]
    rw [aux_not_rel_iff_strict w (diagPt r) x]
    apply hball x (diagPt r)
    refine ⟨?_, ?_⟩
    · rw [aux_self_dist]; exact hε
    · apply aux_diag_dist_lt hK hε
      rw [Metric.mem_ball, Real.dist_eq] at hr
      exact hr
  have hBclosed : IsClosed {r : ℝ | w.rel x (diagPt r)} := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro r₀ hr₀
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at hr₀
    have hstrict : w.Strict (diagPt r₀) x := (aux_not_rel_iff_strict w x (diagPt r₀)).mp hr₀
    obtain ⟨ε, hε, hball⟩ := hcont (diagPt r₀) x hstrict
    refine ⟨ε / Real.sqrt K, by positivity, ?_⟩
    intro r hr
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq]
    rw [aux_not_rel_iff_strict w x (diagPt r)]
    apply hball (diagPt r) x
    refine ⟨?_, ?_⟩
    · apply aux_diag_dist_lt hK hε
      rw [Metric.mem_ball, Real.dist_eq] at hr
      exact hr
    · rw [aux_self_dist]; exact hε
  -- The two contours cover `[0, M]` (completeness / reflexivity along the diagonal).
  have hcover : Set.Icc (0 : ℝ) M ⊆
      {r : ℝ | w.rel (diagPt r) x} ∪ {r : ℝ | w.rel x (diagPt r)} := by
    intro r _
    simp only [Set.mem_union, Set.mem_setOf_eq]
    by_cases hxeq : diagPt r = x
    · left; rw [hxeq]; exact w.refl x
    · exact w.complete (diagPt r) x hxeq
  -- Each contour meets `[0, M]`: `M` on the upper side, `0` on the lower side.
  have hMA : (Set.Icc (0 : ℝ) M ∩ {r : ℝ | w.rel (diagPt r) x}).Nonempty :=
    ⟨M, ⟨hM0, le_refl M⟩, hMx⟩
  have h0B : (Set.Icc (0 : ℝ) M ∩ {r : ℝ | w.rel x (diagPt r)}).Nonempty :=
    ⟨0, ⟨le_refl 0, hM0⟩, hx0⟩
  -- Preconnectedness of `[0, M]` forces the two closed covers to meet.
  obtain ⟨s, hsIcc, hsA, hsB⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_Icc _ _ hAclosed hBclosed hcover hMA h0B
  exact ⟨s, hsIcc.1, hsB, hsA⟩

/-!
## Existence of a continuous utility representation (Lecture 4, printed p. 50, Claim)

The book (printed p. 50, the boxed "Claim" of the "Existence of a Utility Representation"
subsection) states:

> "Any consumer preference relation satisfying **monotonicity** and **continuity** can be
> represented by a **continuous** utility function."

Logical shape: universally quantified over every preference `≿` on the commodity space
`X = ℝ^K₊` that satisfies *both* monotonicity and continuity, there **exists** a utility
function `u : X → ℝ` that (1) represents `≿` and (2) is continuous. One-directional
(a specialization of Debreu's theorem, given a simple direct proof under monotonicity),
an **existential** conclusion — existence only, no uniqueness.

### Encoding

* `≿` is the book's preference relation on `X`, modeled by `WeakPreference
  ↥(nonnegOrthant K)` (Lecture 1 Definition 2, `L01-D2`: reflexive, complete on distinct
  pairs, transitive — the standing "preference relation" meaning, borne by the input's
  *type*, not extra premises). The commodity space `X = ℝ^K₊` is `↥(nonnegOrthant K)`,
  reused from `L04-D1`.
* **Monotonicity** is the hypothesis `w.IsMonotone` (`L04-D1`) — **plain** monotonicity,
  not strong (do not strengthen). **Continuity** is `w.IsContinuous` (`L04-D4`), the
  Lecture-4 single-`ε` ε-ball form textually attached to this Claim. Both are genuine
  external inputs (the "if …" of the Claim), not laundered content.
* The conclusion `∃ u : X → ℝ, Represents w u ∧ IsContinuousOnOrthant u` bundles the two
  requirements the book states of the utility function: `Represents w u` (`L02-D1`:
  `∀ x y, x ≿ y ↔ u x ≥ u y`) is "`u` represents `≿`", and `IsContinuousOnOrthant u` is
  "`u` is continuous" (ε-δ w.r.t. the standard Euclidean `d` — see the predicate's
  docstring). The existence is in the **conclusion**, never a premise (CLAUDE.md §2.5).
* `K : ℕ` is left a **free datum** — no `K ≥ 1` is imposed. The book's "a commodity
  space" intends `K ≥ 1`, but the Claim is **true for every `K`**: at `K = 0` the carrier
  is a single point, where the monotonicity hypothesis `IsMonotone` is *unsatisfiable*
  (its strict clause fires on the vacuous `∀ k : Fin 0` antecedent yet demands the
  impossible `w.Strict p p`), so the theorem is vacuously true there; for `K ≥ 1` it is
  the book's genuine content. Leaving `K` free is therefore a faithful *generalization*
  (it contains the book's claim), matching `L04-D1`–`L04-D4`; adding `K ≥ 1` would be an
  unnecessary hypothesis the book does not literally state.

### Naming

Named `exists_continuous_utility_representation` — an existential result concluding a
continuous representation. Distinct from Lecture 2's `HasUtilityRepresentation` (the
bare existence of *some* representation) and `Represents`; here the witness is required
to be *continuous* (`IsContinuousOnOrthant`), the added content of this Lecture-4 Claim.

The proof (main-diagonal construction `t(x)`, uniqueness by monotonicity, continuity by a
compactness/subsequence argument, using Problem 3 of Problem Set 2) is a later stage;
see the ledger `L04-C1` for the per-hypothesis faithfulness mapping.
-/

/-- **Claim** (Lecture 4, printed p. 50). Any consumer preference relation `w` (`≿`) on
the commodity space `X = ℝ^K₊` that satisfies **monotonicity** (`w.IsMonotone`, `L04-D1`)
and **continuity** (`w.IsContinuous`, `L04-D4`) can be represented by a **continuous**
utility function: there exists `u : X → ℝ` with `Represents w u` (`L02-D1`) that is
continuous (`IsContinuousOnOrthant u`, ε-δ w.r.t. the standard Euclidean distance `d`).

Existence only (no uniqueness), one-directional — a specialization of Debreu's theorem
given a simple direct proof once monotonicity is assumed. Monotonicity is the **plain**
form (not strong), and continuity is the Lecture-4 single-`ε` form. See the section
docstring and ledger `L04-C1` for the encoding — in particular why `K` is left free (the
Claim is true, vacuously, even at `K = 0`) and why continuity of `u` is the explicit ε-δ
predicate `IsContinuousOnOrthant`. -/
theorem exists_continuous_utility_representation {K : ℕ}
    (w : WeakPreference ↥(nonnegOrthant K))
    (hmono : w.IsMonotone) (hcont : w.IsContinuous) :
    ∃ u : ↥(nonnegOrthant K) → ℝ, Represents w u ∧ IsContinuousOnOrthant u := by
  rcases Nat.eq_zero_or_pos K with hK0 | hK
  · -- `K = 0`: the carrier is a single point, where monotonicity's strict clause is
    -- unsatisfiable — `diagPt 1 ≻ diagPt 0` with `diagPt 1 = diagPt 0` — so we derive
    -- `False` and the goal is vacuously true.
    exfalso
    subst hK0
    have hstr : w.Strict (diagPt (1 : ℝ)) (diagPt (0 : ℝ)) :=
      hmono.2 (diagPt 1) (diagPt 0) (fun k => k.elim0)
    have heq : (diagPt (1 : ℝ) : ↥(nonnegOrthant 0)) = diagPt 0 := by
      apply Subtype.ext; funext k; exact k.elim0
    rw [heq] at hstr
    exact absurd hstr (WeakPreference.Strict.irrefl w (diagPt 0))
  · -- `K ≥ 1`: the main-diagonal construction. `t(x)` is the height of the diagonal
    -- point indifferent to `x` (`aux_exists_diag_indiff`); the utility is `u(x) := t(x)`.
    classical
    choose tval htval using aux_exists_diag_indiff hK w hmono hcont
    -- `htval x : 0 ≤ tval x ∧ w.Indiff x (diagPt (tval x))`.
    refine ⟨tval, ?_, ?_⟩
    · -- `Represents`: `x ≿ y ↔ tval x ≥ tval y`, by chaining through the indifferent
      -- diagonal points and reading the diagonal order off `aux_diag_rel_iff`.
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
    · -- `IsContinuousOnOrthant`: a direct ε-δ argument. Bracketing `x` between
      -- `diagPt (t₀ ± ε)` and pushing those strict comparisons through continuity bounds
      -- `tval y` inside `(t₀ - ε, t₀ + ε)` for all `y` close to `x`.
      intro x ε hε
      obtain ⟨ht0, hti⟩ := htval x
      set t₀ := tval x
      -- Upper: `diagPt (t₀ + ε) ≻ x`.
      have hUpperStrict : w.Strict (diagPt (t₀ + ε)) x :=
        aux_strict_rel w (aux_diag_strict w hmono ht0 (show t₀ < t₀ + ε by linarith)) hti.2
      obtain ⟨ρ, hρ, hballU⟩ := hcont (diagPt (t₀ + ε)) x hUpperStrict
      by_cases hlow : 0 ≤ t₀ - ε
      · -- Lower bound needs a radius too: `x ≻ diagPt (t₀ − ε)`.
        have hLowerStrict : w.Strict x (diagPt (t₀ - ε)) :=
          aux_rel_strict w hti.1 (aux_diag_strict w hmono hlow (show t₀ - ε < t₀ by linarith))
        obtain ⟨ρ', hρ', hballL⟩ := hcont x (diagPt (t₀ - ε)) hLowerStrict
        refine ⟨min ρ ρ', lt_min hρ hρ', ?_⟩
        intro y hy
        obtain ⟨hy0, hyi⟩ := htval y
        -- `diagPt (t₀ + ε) ≻ y`, hence `tval y < t₀ + ε`.
        have hyU : w.Strict (diagPt (t₀ + ε)) y := by
          apply hballU (diagPt (t₀ + ε)) y
          exact ⟨by rw [aux_self_dist]; exact hρ, lt_of_lt_of_le hy (min_le_left _ _)⟩
        have hstrU : w.Strict (diagPt (t₀ + ε)) (diagPt (tval y)) := aux_strict_rel w hyU hyi.1
        have hub : tval y < t₀ + ε := by
          by_contra hcon
          rw [not_lt] at hcon
          exact hstrU.2
            ((aux_diag_rel_iff w hmono hy0 (show (0 : ℝ) ≤ t₀ + ε by linarith)).mpr hcon)
        -- `y ≻ diagPt (t₀ − ε)`, hence `t₀ − ε < tval y`.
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
      · -- `t₀ − ε < 0`: the lower bound is free since `tval y ≥ 0`.
        rw [not_le] at hlow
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

end Rubinstein.Lecture04
