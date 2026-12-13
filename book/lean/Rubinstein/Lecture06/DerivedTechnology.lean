/-
Lecture 6 — A Producer: the derived technology `Z(f)` satisfies the five
technology assumptions (Part III, § "Technology").

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 6, printed p. 89 (PDF p. 99), the section's
closing sentence: "If the function `f` is increasing, continuous and concave
and satisfies the assumption of `f(0) = 0`, then `Z(f)` satisfies the above
assumptions." An unlabelled Claim in running text, asserted by the book without
proof; ledger item `L06-C7`.

This file states that Claim about `derivedTechnology` (`L06-D7`,
`book/lean/Rubinstein/Lecture06/Technology.lean`); it is split out of `Technology.lean`
(already past the ≈300-line threshold, CLAUDE.md §3.1) and imports it one-way
(§3.3 — no cycle). The topology needed by assumption 4 / continuity enters only
here, keeping `Technology.lean` topology-free.

## Modeling

**Shape: one theorem per assumption.** The book's conclusion — "`Z(f)` satisfies
the above assumptions" — resolves anaphorically to the numbered menu 1–5 of
printed p. 89 (`L06-D6`). Since that menu was deliberately registered as five
*separately-imposable* conditions (never a bundle), the Claim is rendered as
five theorems, one per numbered assumption, each under the book's full
four-hypothesis set (the book asserts every conclusion under the joint
hypotheses, so no theorem drops one, whether or not its own proof will consume
it). No sixth "conjunction" theorem is added — it would only re-bundle the menu.
The conclusions reuse the registered `L06-D6` renderings one-for-one:
`(0 : Fin (n+1) → ℝ) ∈ Z` / `NoFreeLunch Z` / `FreeDisposal Z` / `IsClosed Z` /
`Convex ℝ Z`. Note assumption 2 is the book's literal "there is no
`z ∈ Z ∩ ℝ^K₊` besides the vector `0`" (`⊆ {0}`); the equality
`Z(f) ∩ ℝ^K₊ = {0}` is recovered from assumptions 1 and 2 jointly, exactly as
in the `L06-D6` menu.

**Hypotheses on the totalized `f`, in domain-restricted ("On the orthant")
form.** `f` enters as the total `(Fin n → ℝ) → ℝ` (the `derivedTechnology`
totalization, playbook A5): its book domain is `ℝ^{K−1}₊` (`nonnegOrthant n`,
the `L06-D7` nonnegative reading), and only orthant values are book-meaningful.
The book's three properties are therefore `MonotoneOn` / `ContinuousOn` /
`ConcaveOn … (nonnegOrthant n)` — the global forms (`Monotone`, `Continuous`,
whole-space concavity) would constrain `f` off the orthant, values the book's
production function does not even possess: a silent strengthening of the
hypotheses.

**"Increasing" read as *nondecreasing* (`MonotoneOn`) — the extractor's
Ambiguity A-1, resolved here and flagged for gate (a).** The book does not
define "increasing" at this passage; candidate readings were (a) nondecreasing
(`v ≤ v′ ⟹ f(v) ≤ f(v′)`), (b) strictly increasing (`StrictMonoOn`), (c)
strictly increasing along full coordinatewise dominance. Resolved to (a) on
these grounds: (i) the book marks strictness explicitly whenever it means it —
"any *strictly* increasing function `f : R → R`" (Lecture 2), "`M` and `m` are
*(weakly) increasing* functions and are *strictly increasing* whenever …"
(Problem Set 2), "`M` is *strictly increasing*" (this lecture's turtle
problem) — so a bare "increasing" reads weak; (ii) its own multivariate
calibration (Lecture 4, printed p. 49) pairs bare "increasing" utility with
(weak) "monotonicity", reserving "strongly increasing" for strong
monotonicity — so bare "increasing" is at any rate not the strict reading (b);
(iii) "increasing" sits in the *hypothesis* of a one-way implication, so the
weakest reading yields the logically strongest claim, and silently picking a
stricter one would strengthen a hypothesis (CLAUDE.md §7 red line 4 names
"strict" as exactly such a suspect extra) — whereas if the book intended a
stricter reading, the claim stated under (a) still contains it (same
conclusion, weaker premise). Readings (b) (`StrictMonoOn`, via `Pi.lt_def`) and
(c) (`∀ v w`, `StrongLT v w → f v < f w`) remain expressible should gate (a)
resolve A-1 differently.

**`ConcaveOn` bundles the domain's convexity (disclosed).** Mathlib's
`ConcaveOn ℝ s f` is the conjunction `Convex ℝ s ∧ (two-point inequality)`; the
second conjunct is the book's concavity verbatim
(`λf(v₁) + (1−λ)f(v₂) ≤ f(λv₁ + (1−λ)v₂)`, weights `a = λ, b = 1−λ ≥ 0`,
`a + b = 1`), while the first is extra relative to the book's letter. Here
`s = nonnegOrthant n` is concrete and its convexity is a provable fact about
the orthant — a constraint on nothing the caller chooses, in particular not on
`f` — so the premise `ConcaveOn ℝ (nonnegOrthant n) f` is logically equivalent
to the bare book inequality, and the standard Mathlib vocabulary is reused
(§2.1; the `L08-C2` disclosed-`ConcaveOn` precedent). LEAN-ONLY on the bundled
conjunct; ledger `L06-C7`.

**Dimension `{n : ℕ}` inherited from `derivedTechnology` (book `K = n + 1`).**
The `L06-D7` parameterization by the number of inputs `n` is reused; it admits
the degenerate `n = 0` (book `K = 1`, no inputs — extractor flag I-2 reads
`K ≥ 2` as implicit in the narrative), where `f(0) = 0` pins `f` on the
one-point orthant and `Z(f) = {z | z 0 ≤ 0}` satisfies all five assumptions —
a true degenerate instance, so no `K ≥ 2` bound is imposed (the playbook-D2
discipline: never add a guard the book omits when the boundary case is
genuinely fine). LEAN-ONLY, as registered for `L06-D7`.

**Inherited literalness of `Z(f)` (extractor flag I-6, live for gate (a)).**
The five conclusions are asserted of the *literal* `derivedTechnology f`
(`L06-D7`): no lower bound on the output coordinate, `w` constrained only by
`w ≥ v`. The Claim is stated of that set exactly as the book defines it —
nothing repaired here.

The one-way direction is preserved: the book asserts no converse, and none is
stated. No property beyond the book's four is imposed on `f` — no `f ≥ 0`, no
strict concavity, no differentiability — and `Z(f)` is not asserted to satisfy
`SingleOutput` (the book's "the above assumptions" is the numbered menu only).

Import narrowly (CLAUDE.md §3.4): `Rubinstein.Lecture06.Technology` supplies
`derivedTechnology`, `NoFreeLunch`, `FreeDisposal` (and, transitively,
`nonnegOrthant` and `Convex`); `Mathlib.Topology.ContinuousOn` supplies
`ContinuousOn` and `IsClosed` (with the product topology on `Fin (n+1) → ℝ` —
= the Euclidean topology, all norms on a finite-dimensional real space being
equivalent: the registered `L06-D6` reading of assumption 4);
`Mathlib.Analysis.Convex.Function` supplies `ConcaveOn`.
-/

import Rubinstein.Lecture06.Technology
import Mathlib.Topology.ContinuousOn
import Mathlib.Analysis.Convex.Function

namespace Rubinstein.Lecture06

open Rubinstein.Lecture04

-- (Internal helper, not a book item.) Characterization of membership in
-- `derivedTechnology f`: a plan `z` is feasible iff its input block `Fin.init z`
-- is nonpositive (so `-Fin.init z` lies in the orthant) and its output
-- `z (Fin.last n)` does not exceed `f` at the top corner `-Fin.init z`. The
-- forward direction uses monotonicity of `f` (feasibility from `v` propagates to
-- the larger `-Fin.init z`); the reverse direction uses none of the hypotheses.
private lemma mem_derivedTechnology_iff {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hmono : MonotoneOn f (nonnegOrthant n)) {z : Fin (n + 1) → ℝ} :
    z ∈ derivedTechnology f ↔
      Fin.init z ≤ 0 ∧ z (Fin.last n) ≤ f (-Fin.init z) := by
  constructor
  · rintro ⟨w, x, hze, v, hv, hxfv, hvw⟩
    have hinitz : Fin.init z = -w := by rw [hze, Fin.init_snoc]
    have hlastz : z (Fin.last n) = x := by rw [hze, Fin.snoc_last]
    have hw : w ∈ nonnegOrthant n := fun k => le_trans (hv k) (hvw k)
    refine ⟨?_, ?_⟩
    · rw [hinitz]
      intro k
      simp only [Pi.neg_apply, Pi.zero_apply]
      exact neg_nonpos.mpr (hw k)
    · rw [hlastz, hinitz, neg_neg]
      exact le_trans hxfv (hmono hv hw hvw)
  · rintro ⟨hinit, hlast⟩
    refine ⟨-Fin.init z, z (Fin.last n), ?_, -Fin.init z, ?_, hlast, le_refl _⟩
    · rw [neg_neg]; exact (Fin.snoc_init_self z).symm
    · intro k
      simp only [Pi.neg_apply]
      exact neg_nonneg.mpr (hinit k)

/-- **Assumption 1 for `Z(f)` — idleness** (Rubinstein, printed p. 89, closing
sentence, `L06-C7`): if the production function `f` is increasing
(nondecreasing on the orthant — the A-1 resolution, see the file docstring),
continuous and concave on the orthant, and `f(0) = 0`, then the derived
technology `Z(f)` contains the idle plan `0`. -/
theorem zero_mem_derivedTechnology {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hmono : MonotoneOn f (nonnegOrthant n))
    (hcont : ContinuousOn f (nonnegOrthant n))
    (hconc : ConcaveOn ℝ (nonnegOrthant n) f)
    (hzero : f 0 = 0) :
    (0 : Fin (n + 1) → ℝ) ∈ derivedTechnology f := by
  have h0 : Fin.init (0 : Fin (n + 1) → ℝ) = 0 := by funext k; simp [Fin.init]
  rw [mem_derivedTechnology_iff f hmono, h0, neg_zero, hzero]
  refine ⟨le_refl 0, ?_⟩
  simp

/-- **Assumption 2 for `Z(f)` — no production with no resources** (Rubinstein,
printed p. 89, closing sentence, `L06-C7`): under the same four hypotheses on
`f`, the derived technology `Z(f)` contains no nonzero nonnegative plan —
`Z(f) ∩ ℝ^K₊ ⊆ {0}` (`NoFreeLunch`, the book's literal "there is no
`z ∈ Z ∩ ℝ^K₊` besides the vector `0`"; the equality `Z(f) ∩ ℝ^K₊ = {0}`
follows jointly with assumption 1, `zero_mem_derivedTechnology`). -/
theorem noFreeLunch_derivedTechnology {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hmono : MonotoneOn f (nonnegOrthant n))
    (hcont : ContinuousOn f (nonnegOrthant n))
    (hconc : ConcaveOn ℝ (nonnegOrthant n) f)
    (hzero : f 0 = 0) :
    NoFreeLunch (derivedTechnology f) := by
  intro z hz
  obtain ⟨hzZ, hzO⟩ := hz
  obtain ⟨w, x, hze, v, hv, hxfv, hvw⟩ := hzZ
  have hzcast : ∀ j, z (Fin.castSucc j) = (-w) j := fun j => by
    rw [hze, Fin.snoc_castSucc]
  have hzlast : z (Fin.last n) = x := by rw [hze, Fin.snoc_last]
  have hwle : ∀ j, w j ≤ 0 := fun j => by
    have h := hzO (Fin.castSucc j)
    rw [hzcast j] at h
    exact neg_nonneg.mp h
  have hwge : ∀ j, 0 ≤ w j := fun j => le_trans (hv j) (hvw j)
  have hw : w = 0 := by funext j; exact le_antisymm (hwle j) (hwge j)
  have hv0 : v = 0 := by
    funext j; exact le_antisymm (le_trans (hvw j) (hwle j)) (hv j)
  have hx : x = 0 := by
    have hfv : f v = 0 := by rw [hv0]; exact hzero
    have hxge : 0 ≤ x := by have h := hzO (Fin.last n); rwa [hzlast] at h
    exact le_antisymm (hfv ▸ hxfv) hxge
  rw [Set.mem_singleton_iff, hze, hw, hx]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp

/-- **Assumption 3 for `Z(f)` — free disposal** (Rubinstein, printed p. 89,
closing sentence, `L06-C7`): under the same four hypotheses on `f`, the derived
technology `Z(f)` is downward-closed in the componentwise order
(`FreeDisposal` = `IsLowerSet`, the registered `L06-D6` rendering). -/
theorem freeDisposal_derivedTechnology {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hmono : MonotoneOn f (nonnegOrthant n))
    (hcont : ContinuousOn f (nonnegOrthant n))
    (hconc : ConcaveOn ℝ (nonnegOrthant n) f)
    (hzero : f 0 = 0) :
    FreeDisposal (derivedTechnology f) := by
  intro a b hba haZ
  rw [mem_derivedTechnology_iff f hmono] at haZ ⊢
  obtain ⟨ha1, ha2⟩ := haZ
  have hbinit : Fin.init b ≤ 0 := by
    intro k
    exact le_trans (hba (Fin.castSucc k)) (ha1 k)
  refine ⟨hbinit, ?_⟩
  have hoa : (-Fin.init a) ∈ nonnegOrthant n := by
    intro k; simp only [Pi.neg_apply]; exact neg_nonneg.mpr (ha1 k)
  have hob : (-Fin.init b) ∈ nonnegOrthant n := by
    intro k; simp only [Pi.neg_apply]; exact neg_nonneg.mpr (hbinit k)
  have hle : (-Fin.init a) ≤ (-Fin.init b) := by
    intro k
    simp only [Pi.neg_apply]
    exact neg_le_neg_iff.mpr (hba (Fin.castSucc k))
  calc b (Fin.last n) ≤ a (Fin.last n) := hba (Fin.last n)
    _ ≤ f (-Fin.init a) := ha2
    _ ≤ f (-Fin.init b) := hmono hoa hob hle

/-- **Assumption 4 for `Z(f)` — closedness** (Rubinstein, printed p. 89,
closing sentence, `L06-C7`): under the same four hypotheses on `f`, the derived
technology `Z(f)` is a closed subset of `ℝ^K` (product = Euclidean topology on
`Fin (n+1) → ℝ`, the registered `L06-D6` reading of assumption 4). -/
theorem isClosed_derivedTechnology {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hmono : MonotoneOn f (nonnegOrthant n))
    (hcont : ContinuousOn f (nonnegOrthant n))
    (hconc : ConcaveOn ℝ (nonnegOrthant n) f)
    (hzero : f 0 = 0) :
    IsClosed (derivedTechnology f) := by
  have hset : derivedTechnology f =
      {z : Fin (n + 1) → ℝ | Fin.init z ≤ 0} ∩
        (fun z => z (Fin.last n) - f (-Fin.init z)) ⁻¹' Set.Iic 0 := by
    ext z
    rw [mem_derivedTechnology_iff f hmono]
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Iic,
      sub_nonpos]
  rw [hset]
  refine ContinuousOn.preimage_isClosed_of_isClosed ?_ ?_ isClosed_Iic
  · apply ContinuousOn.sub
    · exact (continuous_apply (Fin.last n)).continuousOn
    · have hΦ : Continuous (fun z : Fin (n + 1) → ℝ => -Fin.init z) := by fun_prop
      have hmaps : Set.MapsTo (fun z : Fin (n + 1) → ℝ => -Fin.init z)
          {z | Fin.init z ≤ 0} (nonnegOrthant n) := by
        intro z hz k
        simp only [Pi.neg_apply]
        exact neg_nonneg.mpr (hz k)
      exact hcont.comp hΦ.continuousOn hmaps
  · have hinit_cont : Continuous (fun z : Fin (n + 1) → ℝ => Fin.init z) := by fun_prop
    have hA : {z : Fin (n + 1) → ℝ | Fin.init z ≤ 0}
        = (fun z => Fin.init z) ⁻¹' Set.Iic 0 := rfl
    rw [hA]
    exact isClosed_Iic.preimage hinit_cont

/-- **Assumption 5 for `Z(f)` — convexity** (Rubinstein, printed p. 89, closing
sentence, `L06-C7`): under the same four hypotheses on `f`, the derived
technology `Z(f)` is a convex subset of `ℝ^K`. -/
theorem convex_derivedTechnology {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hmono : MonotoneOn f (nonnegOrthant n))
    (hcont : ContinuousOn f (nonnegOrthant n))
    (hconc : ConcaveOn ℝ (nonnegOrthant n) f)
    (hzero : f 0 = 0) :
    Convex ℝ (derivedTechnology f) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_derivedTechnology_iff f hmono] at hz₁ hz₂ ⊢
  obtain ⟨h1i, h1l⟩ := hz₁
  obtain ⟨h2i, h2l⟩ := hz₂
  have hcomb_nonpos : ∀ s t : ℝ, s ≤ 0 → t ≤ 0 → a * s + b * t ≤ 0 := by
    intro s t hs ht
    have h1 : a * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hs
    have h2 : b * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb ht
    linarith
  refine ⟨?_, ?_⟩
  · intro k
    have e : Fin.init (a • z₁ + b • z₂) k = a * Fin.init z₁ k + b * Fin.init z₂ k := by
      simp only [Fin.init, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [e]
    exact hcomb_nonpos _ _ (h1i k) (h2i k)
  · have hp1 : (-Fin.init z₁) ∈ nonnegOrthant n := by
      intro k; simp only [Pi.neg_apply]; exact neg_nonneg.mpr (h1i k)
    have hp2 : (-Fin.init z₂) ∈ nonnegOrthant n := by
      intro k; simp only [Pi.neg_apply]; exact neg_nonneg.mpr (h2i k)
    have elast : (a • z₁ + b • z₂) (Fin.last n)
        = a * z₁ (Fin.last n) + b * z₂ (Fin.last n) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have eneg : -Fin.init (a • z₁ + b • z₂)
        = a • (-Fin.init z₁) + b • (-Fin.init z₂) := by
      funext k
      simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.init]
      ring
    rw [elast, eneg]
    have hstep : a * z₁ (Fin.last n) + b * z₂ (Fin.last n)
        ≤ a * f (-Fin.init z₁) + b * f (-Fin.init z₂) := by
      have t1 := mul_le_mul_of_nonneg_left h1l ha
      have t2 := mul_le_mul_of_nonneg_left h2l hb
      linarith
    have hconc2 := hconc.2 hp1 hp2 ha hb hab
    calc a * z₁ (Fin.last n) + b * z₂ (Fin.last n)
        ≤ a * f (-Fin.init z₁) + b * f (-Fin.init z₂) := hstep
      _ = a • f (-Fin.init z₁) + b • f (-Fin.init z₂) := by rw [smul_eq_mul, smul_eq_mul]
      _ ≤ f (a • (-Fin.init z₁) + b • (-Fin.init z₂)) := hconc2

end Rubinstein.Lecture06
