/-
Lecture 5 — Demand: Consumer Choice — the budget set and the consumer problem.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 5, printed pp. 66–68 (PDF pp. 76–78).

Lecture 5 studies the consumer: a preference relation `≿` on the commodity space
`X = ℝ^K₊` — "we continue to have X = ℝ^K₊" (printed p. 66) — choosing a bundle
from *budget sets*. This file formalizes:

* the **budget set** `B(p, w)` (printed p. 66, inline definition): the bundles
  affordable at the price vector `p` and wealth `w`,
  `B(p, w) = { x ∈ X | p·x ≤ w }` (`budgetSet`, this file);
* the **consumer problem** for `(p, w)` (printed p. 67, inline): "the problem of
  finding the `≿`-best bundle in `B(p, w)`" — a *solution* is a bundle
  `x* ∈ B(p, w)` with `x* ≿ y` for every `y ∈ B(p, w)`, which is exactly the
  project's `WeakPreference.IsBestIn` (Lecture 3) applied to `B(p, w)`, so no new
  predicate is defined;
* the section's **Claim** (printed p. 67): "If `≿` is a continuous relation, then
  any consumer problem has a solution"
  (`exists_isBestIn_budgetSet_of_isContinuous`, this file);
* the section's second, two-part **Claim** (printed pp. 67–68): "1. If `≿` is
  convex, then the set of solutions to the consumer problem `B(p, w)` (or any
  other convex set) is convex. 2. If `≿` is strictly convex, then every consumer
  problem has at most one solution"
  (`isConvexSet_setOf_isBestIn_of_isConvex1`,
  `isConvexSet_setOf_isBestIn_budgetSet_of_isConvex1`,
  `eq_of_isBestIn_budgetSet_of_isStrictlyConvex`, this file), stated with the
  book's recalled convex-set notion as shared vocabulary (`IsConvexSet`, this
  file).

The standing setting is Lecture 4's, continued by Lecture 5's opening sentence:
the commodity space is `nonnegOrthant K` (`L04-D1`), the preference relation is
Lecture 1's `WeakPreference` (`L01-D2`), continuity is
`WeakPreference.IsContinuous` (`L04-D4`) — the book's own specialization of
Lecture 2's continuity definition to `X = ℝ^K₊` with the standard Euclidean
distance — and convexity / strict convexity of the preference are Lecture 4's
`WeakPreference.IsConvex1` (`L04-D5`, interchangeable with `IsConvex2`/`IsConvex3`
by `L04-C2`) and `WeakPreference.IsStrictlyConvex` (`L04-D8`). Dependencies run
one way: Lecture 5 imports Lectures 2, 3, and 4 (CLAUDE.md §3.3).

Binder naming: in this lecture the book reserves `w` for *wealth*, so the
preference binder in this file is `pref` (its `rel` is the book's `≿`) rather
than the `w : WeakPreference X` of earlier lectures' files.

Import narrowly (CLAUDE.md §3.4): `Rubinstein.Lecture04.Continuity` supplies
`nonnegOrthant` and `WeakPreference.IsContinuous` (and, transitively,
`WeakPreference` / `WeakPreference.Strict`); `Rubinstein.Lecture04.Convexity`
supplies the convexity vocabulary — `WeakPreference.IsConvex1`,
`WeakPreference.IsStrictlyConvex`, and the coordinatewise `convexCombination`;
`Rubinstein.Lecture03.Choice` supplies `WeakPreference.IsBestIn` (the `≿`-best
element of a `Set`); `Mathlib.Algebra.BigOperators.Group.Finset.Basic` supplies
the finite sum `∑ k, …` used by the inner product `p·x = ∑ₖ pₖ xₖ`.
`Rubinstein.Lecture02.Debreu` supplies Lecture 2's continuity / utility-
representation results on `EuclideanSpace` subtypes (`Represents`, the
continuous-representation theorems, the open-strict-section lemmas,
`WeakPreference.exists_isMinimalIn_and_isMaximalIn` via `Lecture02.Utility`)
and, transitively, `Mathlib.Analysis.InnerProductSpace.PiL2` (the
`EuclideanSpace` / `WithLp` vocabulary) and `Mathlib.Analysis.Convex.Topology`;
`Mathlib.Analysis.Normed.Module.FiniteDimension` and
`Mathlib.Topology.MetricSpace.Bounded` supply the finite-dimensional
properness / Heine–Borel compactness vocabulary
(`Metric.isCompact_iff_isClosed_bounded`). These serve this lecture's claims
about `X = ℝ^K₊` as a metric space (existence on compact budget sets); the
import direction Lecture 5 → Lecture 2 is one-way (CLAUDE.md §3.3).
-/

import Rubinstein.Lecture02.Debreu
import Rubinstein.Lecture03.Choice
import Rubinstein.Lecture04.Continuity
import Rubinstein.Lecture04.Convexity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded

namespace Rubinstein.Lecture05

open Rubinstein.Lecture01 Rubinstein.Lecture04

/-!
## The budget set `B(p, w)` (Lecture 5, printed p. 66, inline definition)

The book (printed p. 66, § "The consumer's choice function"):

> "A budget set is a set of bundles that can be represented as
> `B(p, w) = {x ∈ X | p·x ≤ w}`, where `p` is a vector of positive numbers
> (interpreted as prices in terms of the wealth unit) and `w` is a positive
> number (interpreted as the consumer's wealth)."

### Modeling decisions

* **Carrier.** `B(p, w)` is a set of *bundles*, i.e. a `Set ↥(nonnegOrthant K)`
  — the membership condition `x ∈ X` of the book's set-builder is carried by the
  carrier subtype itself (`L04-D1`), and `p·x ≤ w` is the set-builder predicate.
* **Inner product.** `p·x` is written out as `∑ k, p k * x.val k` — the standard
  inner product `∑ₖ pₖ xₖ` of `ℝ^K`.
* **Total over all `(p, w)`; positivity is the standing setting, not a def
  premise.** The book introduces `B(p, w)` with `p` a vector of positive numbers
  and `w` a positive number. The set-builder formula itself never uses that
  positivity, and a definition has no conclusion to weaken, so `budgetSet` is
  defined for every `p : Fin K → ℝ` and `w : ℝ` (playbook A5 totalization); the
  standing positivity (`∀ k, 0 < p k` and `0 < w`) enters each *claim* about
  budget sets as explicit hypotheses, exactly where the book's setting makes it a
  premise — see `exists_isBestIn_budgetSet_of_isContinuous` below. Off the
  positive domain the set is unreferenced junk that changes no mathematics.
* `K : ℕ` is left a free datum (no `K ≥ 1`), matching `L04-D1`–`L04-D4`.
-/

/-- The **budget set** `B(p, w)` (Lecture 5, printed p. 66, inline definition):
the set of bundles the consumer can afford at the price vector `p` and wealth
`w`, i.e. `B(p, w) = { x ∈ X | p·x ≤ w }` with `X = ℝ^K₊` the commodity space
(`nonnegOrthant K`, `L04-D1`) and `p·x = ∑ₖ pₖ xₖ` the standard inner product
written out.

Defined for every `p : Fin K → ℝ` and `w : ℝ`; the book's standing setting —
prices and wealth strictly positive — is carried as explicit hypotheses by the
claims about budget sets, not by this definition (see the section docstring for
the rationale). -/
def budgetSet {K : ℕ} (p : Fin K → ℝ) (w : ℝ) : Set ↥(nonnegOrthant K) :=
  { x | ∑ k, p k * x.val k ≤ w }

/-!
## The Claim — a continuous relation solves every consumer problem
   (Lecture 5, printed p. 67)

The book (printed p. 67, § "The consumer's problem"):

> "We will refer to the problem of finding the `≿`-best bundle in `B(p, w)` as
> the consumer problem.
>
> **Claim:** If `≿` is a continuous relation, then any consumer problem has a
> solution."

One-way "if … then" (continuity ⇒ existence); universal over all admissible
`(p, w)` — every price vector with all components strictly positive and every
strictly positive wealth (the book's standing setting for `B(p, w)`, printed
p. 66); existential in the conclusion. Existence only — nothing is asserted
about uniqueness or the structure of the solution set (that is the next Claim,
`L05-C2`). No monotonicity, convexity, or differentiability is assumed: the
Claim deliberately uses continuity alone.

### Modeling decisions

* **"Solution" = `≿`-best bundle = `WeakPreference.IsBestIn`.** The book defines
  the consumer problem as finding "the `≿`-best bundle in `B(p, w)`", so a
  solution is a bundle weakly preferred to *every* bundle of the budget set — a
  `≿`-maximum, not merely a maximal element. This is literally the project's
  `pref.IsBestIn (budgetSet p w) x` (Lecture 3, `x ∈ A ∧ ∀ y ∈ A, x ≿ y`, on a
  `Set` carrier with no finiteness), reused unchanged (CLAUDE.md §2.1).
* **"Continuous relation" = `WeakPreference.IsContinuous` (`L04-D4`).** The
  hypothesis is the standing continuity notion of the consumer setting: Lecture
  4's specialization — the book's own — of Lecture 2's continuity definition
  (C1, equivalently C2) to `X = ℝ^K₊` with the standard Euclidean distance,
  which Lecture 5 continues ("we continue to have X = ℝ^K₊", p. 66). `L04-D4`
  records that its single-`ε` form is the book's Lecture-4 transcription of the
  Lecture-2 definition.
* **"Relation" = the standing preference relation.** The Claim's sentence says
  only "a continuous relation"; per the standing consumer setting (Lecture 4's
  opening, continued by Lecture 5) the object is the consumer's *preference
  relation* on `X`, modeled by `WeakPreference ↥(nonnegOrthant K)` (`L01-D2`:
  reflexive, complete on distinct pairs, transitive — borne by the *type* of
  the input, not an extra hypothesis). This is the extractor's flagged reading:
  completeness/transitivity are carried from the standing setting, not written
  in the Claim's sentence.
* **Admissibility as explicit hypotheses.** "Any consumer problem" quantifies
  over the pairs `(p, w)` for which `B(p, w)` is a budget set: `p` a vector of
  *positive* numbers and `w` a *positive* number (printed p. 66 — strictly
  positive, not widened to `p ≥ 0` or `w ≥ 0`). Rendered as the universally
  quantified data `p`, `w` with the explicit hypotheses `∀ k, 0 < p k` and
  `0 < w`.
* `K : ℕ` is left a free datum (no `K ≥ 1`, the extractor's mild inferred
  flag): at `K = 0` the carrier is a single point that lies in `B(p, w)` (the
  empty sum is `0 ≤ w`) and is `≿`-best by reflexivity, so the Claim is true —
  leaving `K` free is a faithful generalization containing the book's claim,
  matching `L04-D1`–`L04-D4` and `L04-C1`.
-/

/-!
### Internal transport scaffolding for the existence proof (`L05-C1`)

The `def`s and lemmas in this block are **proof-internal machinery** for
`exists_isBestIn_budgetSet_of_isContinuous` below — none is a book item and none
is registered in the ledger (CLAUDE.md §2.8; prover lane, §2.10). The existence
proof follows the book's *first* proof (printed p. 67): a continuous utility
representation (Lecture 2's Debreu Proposition) plus the extreme-value theorem
on the compact budget set. Debreu's theorem is stated for a preference on an
`EuclideanSpace`-subtype `X : Set (EuclideanSpace ℝ (Fin n))`, whereas the
consumer setting lives on the `Fin K → ℝ`-subtype `↥(nonnegOrthant K)`. So this
block transports the setting to the `EuclideanSpace` side (`orthantE`, `toE`,
`ofE`, `prefE`), applies Debreu there to get a continuous utility, pulls the
utility back to `↥(nonnegOrthant K)`, and maximizes it over the (Pi-side)
compact budget set. The two carriers differ only by the `WithLp` wrapper, so all
value/coordinate correspondences are definitional.
-/

/-- *Internal helper, not a book item.* The commodity orthant realized on the
`EuclideanSpace` side: `{ x : ℝ^K | ∀ k, 0 ≤ xₖ }` with `ℝ^K = EuclideanSpace ℝ
(Fin K)`. Carries the Euclidean metric, so Lecture 2's Debreu theorem applies to
a preference on `↥(orthantE K)`. -/
def orthantE (K : ℕ) : Set (EuclideanSpace ℝ (Fin K)) := { x | ∀ k, 0 ≤ x k }

/-- *Internal helper, not a book item.* The identity-on-values map
`↥(nonnegOrthant K) → ↥(orthantE K)` (through the `WithLp` wrapper
`WithLp.toLp 2`). -/
def toE {K : ℕ} (a : ↥(nonnegOrthant K)) : ↥(orthantE K) :=
  ⟨WithLp.toLp 2 a.val, fun k => a.2 k⟩

/-- *Internal helper, not a book item.* The identity-on-values inverse
`↥(orthantE K) → ↥(nonnegOrthant K)` (through `WithLp.ofLp`). -/
def ofE {K : ℕ} (b : ↥(orthantE K)) : ↥(nonnegOrthant K) :=
  ⟨WithLp.ofLp b.val, fun k => b.2 k⟩

/-- *Internal helper, not a book item.* `ofE ∘ toE = id` (definitional). -/
lemma ofE_toE {K : ℕ} (a : ↥(nonnegOrthant K)) : ofE (toE a) = a := rfl

/-- *Internal helper, not a book item.* `toE ∘ ofE = id` (definitional). -/
lemma toE_ofE {K : ℕ} (b : ↥(orthantE K)) : toE (ofE b) = b := rfl

/-- *Internal helper, not a book item.* The preference `pref` on
`↥(nonnegOrthant K)` transported along `ofE` to a `WeakPreference` on the
`EuclideanSpace`-subtype `↥(orthantE K)`. Reflexivity / completeness /
transitivity are inherited from `pref` (`ofE` is injective, via `toE_ofE`). -/
def prefE {K : ℕ} (pref : WeakPreference ↥(nonnegOrthant K)) :
    WeakPreference ↥(orthantE K) where
  rel a b := pref.rel (ofE a) (ofE b)
  refl a := pref.refl (ofE a)
  complete a b hab := pref.complete (ofE a) (ofE b) (by
    intro heq; apply hab; rw [← toE_ofE a, ← toE_ofE b, heq])
  trans a b c := pref.trans (ofE a) (ofE b) (ofE c)

/-- *Internal helper, not a book item.* On `↥(orthantE K)` the ambient subtype
distance is the explicit Euclidean distance `√(∑ₖ (xₖ - aₖ)²)`. -/
lemma dist_orthantE {K : ℕ} (x a : ↥(orthantE K)) :
    dist x a = Real.sqrt (∑ k, (x.val k - a.val k) ^ 2) := by
  rw [Subtype.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Real.dist_eq, sq_abs]

/-- *Internal helper, not a book item.* The continuity bridge: `pref.IsContinuous`
(Lecture 4's single-`ε`, explicit-Euclidean-distance form, `L04-D4`) implies
Lecture 2's C1 continuity `WeakPreference.Continuous` (`L02-D3`) of the
transported preference `prefE pref`. On `↥(orthantE K)` the metric balls are the
Euclidean balls, so the two forms match (take both C1 radii equal to `ε`), using
`strict_iff_not_rel` to move between the strict relation and `¬ rel`. -/
lemma prefE_continuous {K : ℕ} (pref : WeakPreference ↥(nonnegOrthant K))
    (hcont : pref.IsContinuous) : (prefE pref).Continuous := by
  intro a b hba
  have hstrict : pref.Strict (ofE a) (ofE b) :=
    (Rubinstein.Lecture02.strict_iff_not_rel pref (ofE a) (ofE b)).mpr hba
  obtain ⟨ε, hε, hball⟩ := hcont (ofE a) (ofE b) hstrict
  refine ⟨ε, hε, ε, hε, ?_⟩
  intro x hx y hy
  rw [Metric.mem_ball] at hx hy
  have hxa : Real.sqrt (∑ k, ((ofE x).val k - (ofE a).val k) ^ 2) < ε := by
    change Real.sqrt (∑ k, (x.val k - a.val k) ^ 2) < ε
    rw [← dist_orthantE x a]; exact hx
  have hyb : Real.sqrt (∑ k, ((ofE y).val k - (ofE b).val k) ^ 2) < ε := by
    change Real.sqrt (∑ k, (y.val k - b.val k) ^ 2) < ε
    rw [← dist_orthantE y b]; exact hy
  exact (Rubinstein.Lecture02.strict_iff_not_rel pref (ofE x) (ofE y)).mp
    (hball (ofE x) (ofE y) ⟨hxa, hyb⟩)

/-- *Internal helper, not a book item.* The `EuclideanSpace`-side orthant is
convex. -/
lemma convex_orthantE {K : ℕ} : Convex ℝ (orthantE K) := by
  intro x hx y hy a b ha hb _ k
  exact add_nonneg (mul_nonneg ha (hx k)) (mul_nonneg hb (hy k))

/-- *Internal helper, not a book item.* The transport map `toE` is continuous
(the `WithLp.toLp 2` wrapper is a homeomorphism onto `EuclideanSpace`). -/
lemma toE_continuous {K : ℕ} :
    Continuous (toE : ↥(nonnegOrthant K) → ↥(orthantE K)) := by
  have h : Continuous
      (fun a : ↥(nonnegOrthant K) => (WithLp.toLp 2 a.val : EuclideanSpace ℝ (Fin K))) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin K => ℝ)).comp continuous_subtype_val
  exact h.subtype_mk (fun a => (toE a).2)

/-- *Internal helper, not a book item.* Compactness of the budget set, following
the book's inline p. 66 derivation: the `val`-image `{ v | (∀ k, 0 ≤ vₖ) ∧ p·v ≤
w }` is closed (an intersection of closed half-spaces) and, by `hp`, contained in
the compact box `∏ₖ [0, w/pₖ]` (each `pₖ·vₖ ≤ ∑ⱼ pⱼvⱼ ≤ w`), hence compact; the
subtype `budgetSet p w` is then compact via `Subtype.isCompact_iff`. -/
lemma isCompact_budgetSet {K : ℕ} (p : Fin K → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) :
    IsCompact (budgetSet p w) := by
  rw [Subtype.isCompact_iff]
  have himg : (Subtype.val '' (budgetSet p w)) =
      {v : Fin K → ℝ | (∀ k, 0 ≤ v k) ∧ ∑ k, p k * v k ≤ w} := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
    · rintro ⟨hv1, hv2⟩; exact ⟨⟨v, hv1⟩, hv2, rfl⟩
  rw [himg]
  have hclosed : IsClosed {v : Fin K → ℝ | (∀ k, 0 ≤ v k) ∧ ∑ k, p k * v k ≤ w} := by
    have h1 : IsClosed {v : Fin K → ℝ | ∀ k, 0 ≤ v k} := by
      rw [Set.setOf_forall]
      exact isClosed_iInter (fun k => isClosed_le continuous_const (continuous_apply k))
    have h2 : IsClosed {v : Fin K → ℝ | ∑ k, p k * v k ≤ w} :=
      isClosed_le (continuous_finsetSum Finset.univ
        (fun k _ => continuous_const.mul (continuous_apply k))) continuous_const
    exact h1.inter h2
  have hbox : IsCompact (Set.univ.pi (fun k : Fin K => Set.Icc (0:ℝ) (w / p k))) :=
    isCompact_univ_pi (fun k => isCompact_Icc)
  apply hbox.of_isClosed_subset hclosed
  intro v hv
  rw [Set.mem_univ_pi]
  intro k
  obtain ⟨hv1, hv2⟩ := hv
  refine ⟨hv1 k, ?_⟩
  rw [le_div_iff₀ (hp k)]
  calc v k * p k = p k * v k := by rw [mul_comm]
    _ ≤ ∑ j, p j * v j :=
        Finset.single_le_sum (fun j _ => mul_nonneg (hp j).le (hv1 j)) (Finset.mem_univ k)
    _ ≤ w := hv2

/-- *Internal helper, not a book item.* The budget set is nonempty for `0 < w`
(the zero bundle is affordable). -/
lemma nonempty_budgetSet {K : ℕ} (p : Fin K → ℝ) (w : ℝ) (hw : 0 < w) :
    (budgetSet p w).Nonempty :=
  ⟨⟨fun _ => 0, fun k => le_refl 0⟩, by
    change ∑ k, p k * (0:ℝ) ≤ w
    simp only [mul_zero, Finset.sum_const_zero]; exact hw.le⟩

/-- **Claim** (Lecture 5, printed p. 67): *"If `≿` is a continuous relation,
then any consumer problem has a solution."*

If the consumer's preference relation `pref` (`pref.rel` is the book's `≿`) on
the commodity space `X = ℝ^K₊` is continuous (`WeakPreference.IsContinuous`,
`L04-D4` — Lecture 2's continuity specialized to `ℝ^K₊` with the standard
Euclidean distance), then for every price vector `p` with all components
strictly positive and every wealth `w > 0` there exists a solution to the
consumer problem for `(p, w)`: a bundle `x* ∈ B(p, w)` with `x* ≿ y` for every
`y ∈ B(p, w)` — i.e. a `≿`-best bundle of the budget set,
`pref.IsBestIn (budgetSet p w) x*`.

Existence only (no uniqueness — that is `L05-C2`), one-directional, and under
continuity alone (no monotonicity, convexity, or differentiability). See the
section docstring and ledger `L05-C1` for the modeling decisions — in
particular why "solution" is the reused `IsBestIn` (a `≿`-maximum, the book's
"`≿`-best bundle"), why continuity is `IsContinuous`, and why price/wealth
positivity are explicit hypotheses. -/
theorem exists_isBestIn_budgetSet_of_isContinuous {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K)) (hcont : pref.IsContinuous)
    (p : Fin K → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w) :
    ∃ x : ↥(nonnegOrthant K), pref.IsBestIn (budgetSet p w) x := by
  -- Book proof 1 (printed p. 67): a continuous utility representation (Lecture 2's
  -- Debreu Proposition, applicable since `ℝ^K₊` is convex) plus the extreme-value
  -- theorem on the compact budget set.
  -- Debreu on the `EuclideanSpace` side gives a continuous utility for `prefE pref`.
  obtain ⟨U, hUrep, hUcont⟩ :=
    Rubinstein.Lecture02.exists_continuous_representation_of_continuous_of_convex
      (prefE pref) convex_orthantE (prefE_continuous pref hcont)
  -- Pull it back to a continuous utility `V` on the `↥(nonnegOrthant K)` carrier.
  set V : ↥(nonnegOrthant K) → ℝ := fun a => U (toE a)
  have hVcont : Continuous V := hUcont.comp toE_continuous
  have hVrep : Rubinstein.Lecture02.Represents pref V := by
    intro x y
    exact hUrep (toE x) (toE y)
  -- Weierstrass: `V` attains a maximum on the compact, nonempty budget set.
  obtain ⟨x, hxmem, hmax⟩ :=
    (isCompact_budgetSet p hp w).exists_isMaxOn (nonempty_budgetSet p w hw)
      hVcont.continuousOn
  -- The maximizer is `≿`-best: `V y ≤ V x` reads back as `x ≿ y` through `hVrep`.
  refine ⟨x, hxmem, fun y hy => ?_⟩
  exact (hVrep x y).mpr (hmax hy)

/-!
## Convex sets of bundles — shared vocabulary for the solution-set Claim

The two-part Claim below speaks of sets of bundles being **convex**, in the
ambient convex-set sense the book recalled in Lecture 4 (printed p. 52).

### Why a named predicate here, when Lecture 4 unfolded it in place

Mathlib's set-convexity (`Convex`, `segment`) needs the domain to be a module,
but the commodity space is the `Set`-subtype `↥(nonnegOrthant K)`, which is
**not** a module (not closed under negative scaling) — the same reason Lecture
4's `convexCombination` exists. Lecture 4 could go further and skip even a
bespoke predicate: there "…is convex" was only ever applied to sets whose
membership unfolds to a preference / utility atom (`AsGoodAs(y)`,
`{x | u x ≥ u y}`), so the convex-set notion was unfolded against that
membership on the spot (`IsConvex3`, `IsQuasiconcaveOnOrthant`). In the Claim
below the notion instead applies to **abstract** sets of bundles — an arbitrary
convex choice set `A` on the hypothesis side (the book's "(or any other convex
set)") and the solution set `{x | x solves the consumer problem}` on the
conclusion side — whose membership does not simplify, so the same unfolding
would just be repeated verbatim in every position. Hence a named predicate:
`IsConvexSet` transcribes the book's recalled definition once, with the shared
`convexCombination` and the book's `λ ∈ (0, 1)` as the two strict bounds
`0 < α`, `α < 1` (`λ` is a Lean keyword; renamed `α`, matching
`L04-D5`–`L04-D8`). Internal statement-vocabulary (like
`IsQuasiconcaveOnOrthant` for `L04-C3`), not itself a book Definition, so it is
unregistered in the ledger (CLAUDE.md §2.8).
-/

/-- A **convex set of bundles** (the ambient convex-set notion the book recalls
in Lecture 4, printed p. 52): `A ⊆ ℝ^K₊` is convex iff `λa + (1 − λ)b ∈ A` for
all `a, b ∈ A` and all `λ ∈ (0, 1)` — here with `λa + (1 − λ)b` the
coordinatewise convex combination `convexCombination` (the carrier subtype is
not a module, so Mathlib's `Convex` does not apply) and `λ ∈ (0, 1)` the two
strict bounds (the book's `λ` renamed `α`, a Lean keyword; matching
`L04-D5`–`L04-D8`). Shared statement vocabulary for the solution-set Claim
(`L05-C2`); not itself a book Definition. See the section docstring for why
this is a named predicate here while Lecture 4 unfolded the same notion in
place. -/
def IsConvexSet {K : ℕ} (A : Set ↥(nonnegOrthant K)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1),
    convexCombination α hα0.le hα1.le a b ∈ A

/-- *Internal helper, not a book item.* The **budget set is convex** — the book's
inline p. 66 fact, cited by the p. 68 proof of `L05-C2`. Convexity of
`{x | ∑ₖ pₖxₖ ≤ w}` is pure convex-combination algebra and needs neither price nor
wealth positivity: for `a, b ∈ B(p, w)` and `α ∈ (0, 1)`,
`∑ₖ pₖ(αaₖ + (1−α)bₖ) = α(∑ₖ pₖaₖ) + (1−α)(∑ₖ pₖbₖ) ≤ αw + (1−α)w = w`. -/
lemma isConvexSet_budgetSet {K : ℕ} (p : Fin K → ℝ) (w : ℝ) :
    IsConvexSet (budgetSet p w) := by
  intro a ha b hb α hα0 hα1
  have ha' : ∑ k, p k * a.val k ≤ w := ha
  have hb' : ∑ k, p k * b.val k ≤ w := hb
  change ∑ k, p k * (convexCombination α hα0.le hα1.le a b).val k ≤ w
  have key : ∑ k, p k * (convexCombination α hα0.le hα1.le a b).val k
      = α * (∑ k, p k * a.val k) + (1 - α) * (∑ k, p k * b.val k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hval : (convexCombination α hα0.le hα1.le a b).val k
        = α * a.val k + (1 - α) * b.val k := rfl
    rw [hval]; ring
  rw [key]
  have h1 : α * (∑ k, p k * a.val k) ≤ α * w :=
    mul_le_mul_of_nonneg_left ha' hα0.le
  have h2 : (1 - α) * (∑ k, p k * b.val k) ≤ (1 - α) * w :=
    mul_le_mul_of_nonneg_left hb' (by linarith)
  calc α * (∑ k, p k * a.val k) + (1 - α) * (∑ k, p k * b.val k)
      ≤ α * w + (1 - α) * w := add_le_add h1 h2
    _ = w := by ring

/-!
## The two-part Claim — convex solution sets, unique solutions
   (Lecture 5, printed pp. 67–68)

The book (printed p. 67, § "The consumer's problem", immediately after the
existence Claim; proof on p. 68):

> "**Claim:**
> 1. If `≿` is convex, then the set of solutions to the consumer problem
>    `B(p, w)` (or any other convex set) is convex.
> 2. If `≿` is strictly convex, then every consumer problem has at most one
>    solution."

Two one-way implications, each universal over all consumer problems — every
price vector `p` with all components strictly positive and every wealth
`w > 0`, the book's standing setting for `B(p, w)` (printed p. 66). Neither
part assumes continuity, monotonicity, or the existence of a solution
(existence was the separate, preceding continuity Claim, `L05-C1`): part 1 is
about the solution set *as a set* (empty allowed — `IsConvexSet` holds
vacuously of `∅`), and part 2 asserts **at most one** solution, not exactly
one.

### Modeling decisions

* **"`≿` is convex" = `IsConvex1` (`L04-D5`).** After proving its three
  convexity definitions equivalent (`L04-C2`), the book says "convex" without
  qualification; the hypothesis is rendered by the headline definition
  `IsConvex1`, unconditionally interchangeable with `IsConvex2`/`IsConvex3` via
  `isConvex_tfae` (`L04-C2`), so the choice of representative is immaterial to
  faithfulness — the same treatment as `L04-C3`/`L04-C7`.
* **"`≿` is strictly convex" = `IsStrictlyConvex` (`L04-D8`)**, Lecture 4's
  exact definition (`a ≿ y`, `b ≿ y`, `a ≠ b`, `λ ∈ (0, 1)` imply
  `λa + (1 − λ)b ≻ y`).
* **"Solution" = `WeakPreference.IsBestIn`**, exactly as in `L05-C1`: a
  solution to the consumer problem for `(p, w)` is a bundle
  `x* ∈ B(p, w)` with `x* ≿ z` for every `z ∈ B(p, w)`; for the parenthetical's
  arbitrary choice set `A`, a `≿`-best element of `A`. The **set of solutions**
  is the literal `{x | pref.IsBestIn … x}`.
* **"…is convex" = `IsConvexSet`** (§ above), the book's recalled convex-set
  notion with `α ∈ (0, 1)`; closure under the endpoint coefficients
  `α ∈ {0, 1}` is automatic (the combination is then the given solution `a` or
  `b` itself), so the open-interval form carries the full "closed under all
  convex combinations" content.
* **Part 1 renders both the headline and the parenthetical.** The book's
  sentence carries two readings of scope — the consumer problem `B(p, w)`, and
  "(or any other convex set)" in its place. Both are stated:
  `isConvexSet_setOf_isBestIn_of_isConvex1` takes an arbitrary convex choice
  set `A` (the parenthetical, exactly the extractor's reading: any convex
  `A ⊆ X` substituted for `B(p, w)`, with no nonemptiness / compactness /
  boundedness demanded — the book gives none), and
  `isConvexSet_setOf_isBestIn_budgetSet_of_isConvex1` is the book's headline
  about budget sets. The headline is **not** a hypothesis-instance of the
  general form: that `B(p, w)` is itself convex is the book's inline p. 66
  fact, *derived* content (the p. 68 proof cites it), never an added premise
  here.
* **Part 2 is stated for budget sets only** — the parenthetical appears only in
  part 1 and is not extended. "At most one solution" is rendered as: any two
  solutions `x`, `y` of the same consumer problem are equal. No existence is
  asserted.
* **Admissibility as explicit hypotheses**, exactly as `L05-C1`: "the consumer
  problem" / "every consumer problem" ranges over the pairs `(p, w)` with `p` a
  vector of *positive* numbers and `w` a *positive* number (printed p. 66),
  rendered as the quantified data `p`, `w` with `∀ k, 0 < p k` and `0 < w`.
* `K : ℕ` is left a free datum (no `K ≥ 1`), matching `L04-D1`–`L04-D8` and
  `L05-C1`: at `K = 0` the carrier is a single point, both parts hold, and
  leaving `K` free is a faithful generalization containing the book's claim.
-/

/-- **Claim, part 1 — the parenthetical form** (Lecture 5, printed p. 67): *"If
`≿` is convex, then the set of solutions to the consumer problem `B(p, w)` (or
any other convex set) is convex"* — here for **any other convex set**: if the
consumer's preference relation `pref` (`pref.rel` is the book's `≿`) on the
commodity space `X = ℝ^K₊` is convex (`IsConvex1`, `L04-D5` — the book's
unqualified "convex", interchangeable with `IsConvex2`/`IsConvex3` via
`L04-C2`), and `A` is any convex set of bundles, then the set of `≿`-best
elements of `A` — the solutions to the choice problem on `A` — is itself a
convex set.

One-way; no nonemptiness, compactness, or boundedness of `A` is assumed (the
book gives none), no continuity or monotonicity of `≿`, and no solution is
asserted to exist (the empty solution set is vacuously convex). The book's
headline about budget sets is stated separately
(`isConvexSet_setOf_isBestIn_budgetSet_of_isConvex1`). See the section
docstring and ledger `L05-C2` for the modeling decisions. -/
theorem isConvexSet_setOf_isBestIn_of_isConvex1 {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K)) (hconv : pref.IsConvex1)
    (A : Set ↥(nonnegOrthant K)) (hA : IsConvexSet A) :
    IsConvexSet { x | pref.IsBestIn A x } := by
  intro a ha b hb α hα0 hα1
  obtain ⟨haA, haBest⟩ := ha
  obtain ⟨hbA, hbBest⟩ := hb
  refine ⟨hA a haA b hbA α hα0 hα1, fun z hz => ?_⟩
  -- `c := αa + (1−α)b` is `≿`-best: it is in `A` (convexity of `A`), and for any
  -- `z ∈ A` we have `c ≿ b` (convexity of `≿`, since `a ≿ b`) and `b ≿ z` (`b` best),
  -- hence `c ≿ z` by transitivity.
  have hcb : pref.rel (convexCombination α hα0.le hα1.le a b) b :=
    hconv a b α hα0 hα1 (haBest b hbA)
  exact pref.trans _ b z hcb (hbBest z hz)

/-- **Claim, part 1** (Lecture 5, printed p. 67): *"If `≿` is convex, then the
set of solutions to the consumer problem `B(p, w)` (or any other convex set) is
convex"* — the headline form, for the consumer problem itself: if the
consumer's preference relation `pref` (`pref.rel` is the book's `≿`) on the
commodity space `X = ℝ^K₊` is convex (`IsConvex1`, `L04-D5` — the book's
unqualified "convex", interchangeable with `IsConvex2`/`IsConvex3` via
`L04-C2`), then for every price vector `p` with all components strictly
positive and every wealth `w > 0`, the set of solutions to the consumer problem
for `(p, w)` — the `≿`-best bundles of `B(p, w)` — is a convex set.

One-way; no continuity or monotonicity of `≿` is assumed, and no solution is
asserted to exist (the empty solution set is vacuously convex; existence under
continuity is `L05-C1`, uniqueness under strict convexity is part 2,
`eq_of_isBestIn_budgetSet_of_isStrictlyConvex`). That `B(p, w)` is itself
convex is the book's inline p. 66 fact — derived content cited by the p. 68
proof, never a premise. The parenthetical's arbitrary-convex-set form is
`isConvexSet_setOf_isBestIn_of_isConvex1`. See the section docstring and ledger
`L05-C2` for the modeling decisions. -/
theorem isConvexSet_setOf_isBestIn_budgetSet_of_isConvex1 {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K)) (hconv : pref.IsConvex1)
    (p : Fin K → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w) :
    IsConvexSet { x | pref.IsBestIn (budgetSet p w) x } :=
  -- The general parenthetical form applied to `B(p, w)`, which is itself convex
  -- (the book's inline p. 66 fact, `isConvexSet_budgetSet`); `hp`, `hw` are the
  -- standing admissibility hypotheses, carried but not needed for convexity.
  isConvexSet_setOf_isBestIn_of_isConvex1 pref hconv (budgetSet p w)
    (isConvexSet_budgetSet p w)

/-- **Claim, part 2** (Lecture 5, printed p. 67): *"If `≿` is strictly convex,
then every consumer problem has at most one solution."*

If the consumer's preference relation `pref` (`pref.rel` is the book's `≿`) on
the commodity space `X = ℝ^K₊` is strictly convex (`IsStrictlyConvex`,
`L04-D8`), then for every price vector `p` with all components strictly
positive and every wealth `w > 0`, any two solutions `x`, `y` to the consumer
problem for `(p, w)` — `≿`-best bundles of `B(p, w)` — are equal.

"At most one": existence is **not** asserted (that was the separate continuity
Claim, `L05-C1` — continuity is not a hypothesis here), and no continuity or
monotonicity of `≿` is assumed. Stated for budget sets only — the "(or any
other convex set)" parenthetical belongs to part 1 alone and is not extended.
See the section docstring and ledger `L05-C2` for the modeling decisions. -/
theorem eq_of_isBestIn_budgetSet_of_isStrictlyConvex {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K)) (hstrict : pref.IsStrictlyConvex)
    (p : Fin K → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w)
    (x y : ↥(nonnegOrthant K))
    (hx : pref.IsBestIn (budgetSet p w) x)
    (hy : pref.IsBestIn (budgetSet p w) y) :
    x = y := by
  by_contra hne
  -- Suppose `x ≠ y`. The midpoint `c := ½x + ½y` lies in `B(p, w)` (budget set
  -- convex). Strict convexity, from `x ≿ x`, `y ≿ x`, `x ≠ y`, gives `c ≻ x`; but
  -- `x` is `≿`-best, so `x ≿ c`, contradicting the strict part `¬ x ≿ c`.
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 : ℝ) / 2 < 1 := by norm_num
  have hcmem : convexCombination (1 / 2) h0.le h1.le x y ∈ budgetSet p w :=
    isConvexSet_budgetSet p w x hx.1 y hy.1 (1 / 2) h0 h1
  have hcx : pref.Strict (convexCombination (1 / 2) h0.le h1.le x y) x :=
    hstrict x y x (1 / 2) h0 h1 (pref.refl x) (hy.2 x hx.1) hne
  have hxc : pref.rel x (convexCombination (1 / 2) h0.le h1.le x y) :=
    hx.2 _ hcmem
  exact hcx.2 hxc

end Rubinstein.Lecture05
