/-
Lecture 5 — Demand: Consumer Choice — the demand function and its continuity.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 5, printed pp. 70–71 (PDF pp. 80–81), § "The
Demand Function of a Rational Consumer"; budget-set setting printed p. 66;
continuity of preferences from Lecture 4 (printed p. 49).

This file is the concept file for the **demand function** (printed p. 70,
inline definition under the section's standing assumption):

> "Assume that the consumer's preferences are such that for any `B(p, w)`, the
> consumer's problem has a unique solution. Then, we identify the demand
> function `x(p, w)` with the maximizer of the consumer's preferences over
> `B(p, w)`. The domain of the demand function is `ℝ^{K+1}₊₊` and its range is
> `ℝ^K₊`."

and formalizes the section's continuity **Claim** (printed p. 71):

> "**Claim:** If `≿` is a continuous preference relation, then the induced
> demand function is continuous in prices and in wealth."

(`demand_continuous_of_isContinuous`, this file), together with the **Comment**
attached to that Claim (printed p. 71, the page's last paragraph): the **demand
correspondence** of a continuous preference relation — `x(p, w)` re-read as the
*set* of the consumer's `≿`-maximizers over `B(p, w)`, the Comment's own
parenthetical definition (`demandCorrespondence`, this file) — has a **closed
graph**, in the book's own operative sequential form
(`demandCorrespondence_closedGraph_of_isContinuous`, this file).

The standing setting is the consumer setting of `ConsumerProblem.lean`,
continued: the commodity space is `nonnegOrthant K` (`L04-D1`), the preference
relation is Lecture 1's `WeakPreference` (`L01-D2`), continuity of `≿` is
`WeakPreference.IsContinuous` (`L04-D4` — the book's own specialization of
Lecture 2's continuity to `X = ℝ^K₊` with the standard Euclidean distance `d`),
the budget set is `budgetSet` (`L05-C1`, printed p. 66), and a *solution* of
the consumer problem is a `≿`-best bundle of `B(p, w)` — the reused
`WeakPreference.IsBestIn` (Lecture 3), exactly as `L05-C1`–`L05-C6`.

Why its own file (CLAUDE.md §2.3, §3.1): the demand function is a new concept —
a *function of the price–wealth pair*, introduced at p. 70 and carrying its own
apparatus (the unique-solution standing assumption, continuity of a function on
`ℝ^{K+1}₊₊`) — distinct from the single-budget-set claims of
`ConsumerProblem.lean` (already past the ≈300-line split threshold) and from
`WalrasLaw.lean`, whose claim (`L05-C6`) is deliberately stated about *any
solution* of one consumer problem, with no demand function at all. Dependencies
run one way: this file imports Lecture 4 and earlier Lecture 5 material only
(CLAUDE.md §3.3).

Binder naming: as in the sibling Lecture-5 files, the book reserves `w` for
*wealth*, so the preference binder is `pref` (its `rel` is the book's `≿`); the
demand function binder is `demand` (the book's `x(·,·)` — the letter `x` is
kept for bundles).

Import narrowly (CLAUDE.md §3.4): `Rubinstein.Lecture04.Continuity` supplies
`WeakPreference.IsContinuous` (and, transitively, `nonnegOrthant` and
`WeakPreference` / `WeakPreference.Strict`); `Rubinstein.Lecture05.ConsumerProblem`
supplies `budgetSet` (and, transitively, `WeakPreference.IsBestIn`);
`Mathlib.Analysis.Real.Sqrt` supplies `Real.sqrt` and
`Mathlib.Algebra.BigOperators.Group.Finset.Basic` the finite sum `∑ k, …` — the
two pieces of the explicit Euclidean distance.
-/

import Rubinstein.Lecture04.Continuity
import Rubinstein.Lecture05.ConsumerProblem
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Rubinstein.Lecture05

open Rubinstein.Lecture01 Rubinstein.Lecture04
open Filter Topology

/-!
## The continuity of demand Claim (Lecture 5, printed pp. 70–71)

The book (printed p. 70, § "The Demand Function of a Rational Consumer")
introduces the demand function under a standing assumption:

> "Assume that the consumer's preferences are such that for any `B(p, w)`, the
> consumer's problem has a unique solution. Then, we identify the demand
> function `x(p, w)` with the maximizer of the consumer's preferences over
> `B(p, w)`. The domain of the demand function is `ℝ^{K+1}₊₊` and its range is
> `ℝ^K₊`."

and then states (printed p. 71):

> "**Claim:** If `≿` is a continuous preference relation, then the induced
> demand function is continuous in prices and in wealth."

One-way "if … then". Hypotheses: `≿` is a (standing) preference relation on
`X = ℝ^K₊`; `≿` is continuous; and — carried by the phrase "the *induced
demand function*" — the p. 70 standing assumption that every consumer problem
has a unique solution, the demand function being *defined* as that unique
maximizer. Conclusion: the map `(p, w) ↦ x(p, w)` is continuous on its whole
domain `ℝ^{K+1}₊₊`. The book does **not** assume monotonicity, convexity,
strict convexity, or differentiability here: uniqueness is assumed directly
(strict convexity would merely be one sufficient condition for it, per
`L05-C2`, and is not substituted).

### Modeling decisions

* **The demand function is a quantified datum with its two defining clauses as
  hypotheses** — the witness-datum pattern of `L05-C3`–`L05-C5`'s value
  function `(v, hv)`. `demand : (Fin K → ℝ) → ℝ → ↥(nonnegOrthant K)` is the
  book's `x(·,·)`; `hdemand` says `demand p w` is a solution of the consumer
  problem for every admissible `(p, w)` (the book's "we identify the demand
  function `x(p, w)` with the maximizer … over `B(p, w)`"), and `huniq` says
  any solution equals `demand p w` (the book's "has a **unique** solution").
  Together they say exactly: every consumer problem has a unique solution, and
  `demand` is the function picking it — so any two functions satisfying them
  agree on the whole admissible domain, and the conclusion asserted "for any
  witnessing `demand`" is asserted of *the* demand function. (A `def` of the
  demand function via choice-extraction is not needed to state the Claim and
  would carry the standing assumption inside a definition; the witness-datum
  form keeps every book hypothesis visible in the signature.)
* **Existence half carried by `hdemand`, exactly as the book assumes it.** The
  book's standing assumption is existence-and-uniqueness ("has a unique
  solution"); under `hcont` the existence half is *derivable* (that is
  `L05-C1`'s content — the extractor's flag), so `hdemand` adds nothing beyond
  identification plus that redundant half; it is stated as the book states it,
  not trimmed to bare uniqueness.
* **Totalization.** `demand` is total over all `(p, w)`, but `hdemand`/`huniq`
  constrain it — and the conclusion quantifies — **only** on the book's domain
  `ℝ^{K+1}₊₊` (every price `pₖ > 0` and wealth `w > 0`, the p. 66 standing
  setting, rendered as explicit hypotheses exactly as `L05-C1`–`L05-C6`); off
  that domain the values are unreferenced junk that changes no mathematics
  (playbook A5, the `budgetSet` precedent).
* **"Continuous in prices and in wealth" = joint continuity on
  `ℝ^{K+1}₊₊`** — the extractor's resolution of the wording: the book's own
  direct proof takes an arbitrary sequence of *pairs* `(pⁿ, wⁿ) → (p*, w*)`,
  i.e. establishes joint continuity, and the book gives the domain as
  `ℝ^{K+1}₊₊` (one Euclidean space of price–wealth vectors). Rendered as the
  standard ε–δ form at every point of the domain, with the approximating pairs
  `(p', w')` ranging over the domain `ℝ^{K+1}₊₊` itself (subspace continuity —
  off-domain pairs are outside the book's function).
* **`d` is the explicit Euclidean distance.** Distances
  are written out — `√((∑ₖ (p'ₖ - pₖ)²) + (w' - w)²)` on the domain
  `ℝ^{K+1}` and `√(∑ₖ (xₖ - yₖ)²)` on the range — the book's "standard
  distance function `d`" (used verbatim in its p. 71 proof:
  "`d(x(pⁿ, wⁿ), x*) > ε`"), in the same encoding as `L04-D3`/`L04-D4`. On finite-dimensional `ℝⁿ` all standard norms give the same topology,
  so the choice of the literal `d` loses nothing.
* `K : ℕ` is left a free datum (no `K ≥ 1`, the extractor's mild inferred
  flag): at `K = 0` the carrier is a single point, the hypotheses are jointly
  satisfiable (the point is the unique solution of every consumer problem) and
  the conclusion is non-vacuously true (the range distance is `√0 = 0 < ε`),
  so leaving `K` free is a faithful generalization containing the book's
  claim, matching `L05-C1`–`L05-C6`.
-/

/-!
### Internal analytic scaffolding for the continuity proof (`L05-C7`)

The lemmas in this block are **proof-internal machinery** for
`demand_continuous_of_isContinuous` below — none is a book item and none is
registered in the ledger (CLAUDE.md §2.8; prover lane, §2.10). They implement
the book's *second* (printed p. 71) proof: the direct sequential/compactness
argument. Suppose demand is discontinuous at `(p, w)`; then some `ε > 0` and a
sequence `(pⁿ, wⁿ) → (p, w)` keep the demands `xⁿ := x(pⁿ, wⁿ)` a distance `≥ ε`
from `x(p, w)`. A fixed compact box eventually holds the `xⁿ`, so a subsequence
converges to some `x̂`; `x̂` is a solution of the limit problem `B(p, w)`
(feasibility passes to the limit, and any affordable `z ∈ B(p, w)` is
approximated by affordable `zⁿ ∈ B(pⁿ, wⁿ)` — the scale-to-affordable
construction — so `x̂ ≿ z` by continuity of `≿`); uniqueness (`huniq`) forces
`x̂ = x(p, w)`, contradicting the `≥ ε` gap. All convergence is coordinatewise on
the `Fin K → ℝ`-subtype carrier, matching the explicit Euclidean distance the
statement is written in.
-/

/-- *Internal helper, not a book item.* A real sequence converges to `L` once it
is squeezed by a `→ 0` bound on `|uₙ - L|`. -/
lemma aux_tendsto_of_le (u : ℕ → ℝ) (L : ℝ) (D : ℕ → ℝ)
    (hD : Tendsto D atTop (𝓝 0)) (hle : ∀ n, |u n - L| ≤ D n) :
    Tendsto u atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  rw [Metric.tendsto_atTop] at hD
  obtain ⟨N, hN⟩ := hD η hη
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  calc |u n - L| ≤ D n := hle n
    _ ≤ |D n| := le_abs_self _
    _ = dist (D n) 0 := by rw [Real.dist_eq, sub_zero]
    _ < η := hN n hn

/-- *Internal helper, not a book item.* Coordinatewise convergence of a bundle
sequence forces the explicit Euclidean distance to the limit to `0`. -/
lemma aux_bdist_tendsto_zero {K : ℕ} (a : ℕ → ↥(nonnegOrthant K))
    (aStar : ↥(nonnegOrthant K))
    (ha : ∀ k, Tendsto (fun n => (a n).val k) atTop (𝓝 (aStar.val k))) :
    Tendsto (fun n => Real.sqrt (∑ k, ((a n).val k - aStar.val k) ^ 2)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n => ∑ k, ((a n).val k - aStar.val k) ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => ∑ k : Fin K, ((a n).val k - aStar.val k) ^ 2) atTop
        (𝓝 (∑ _k : Fin K, (0:ℝ))) := by
      apply tendsto_finsetSum
      intro k _
      have hk : Tendsto (fun n => (a n).val k - aStar.val k) atTop (𝓝 0) := by
        have := (ha k).sub (tendsto_const_nhds (x := aStar.val k))
        simpa using this
      simpa using hk.pow 2
    simpa using h0
  have hcomp := (Real.continuous_sqrt.tendsto 0).comp hsum
  simpa only [Function.comp_def, Real.sqrt_zero] using hcomp

/-- *Internal helper, not a book item.* The weak relation `≿` is closed under
coordinatewise limits: this is the single point where continuity of `≿` is used.
If `aⁿ → aStar`, `bⁿ → bStar` coordinatewise and `aⁿ ≿ bⁿ` for all `n`, then
`aStar ≿ bStar` (else `bStar ≻ aStar`, and continuity would give `bⁿ ≻ aⁿ`). -/
lemma aux_rel_closed {K : ℕ} (pref : WeakPreference ↥(nonnegOrthant K))
    (hcont : pref.IsContinuous)
    (a b : ℕ → ↥(nonnegOrthant K)) (aStar bStar : ↥(nonnegOrthant K))
    (ha : ∀ k, Tendsto (fun n => (a n).val k) atTop (𝓝 (aStar.val k)))
    (hb : ∀ k, Tendsto (fun n => (b n).val k) atTop (𝓝 (bStar.val k)))
    (hrel : ∀ n, pref.rel (a n) (b n)) :
    pref.rel aStar bStar := by
  by_contra hab
  have hne : aStar ≠ bStar := by rintro rfl; exact hab (pref.refl aStar)
  have hstrict : pref.Strict bStar aStar := by
    rcases pref.complete aStar bStar hne with h | h
    · exact absurd h hab
    · exact ⟨h, hab⟩
  obtain ⟨ε, hε, hball⟩ := hcont bStar aStar hstrict
  have hda := aux_bdist_tendsto_zero b bStar hb
  have hdb := aux_bdist_tendsto_zero a aStar ha
  have h1 : ∀ᶠ n in atTop, Real.sqrt (∑ k, ((b n).val k - bStar.val k) ^ 2) < ε :=
    hda.eventually (isOpen_Iio.mem_nhds hε)
  have h2 : ∀ᶠ n in atTop, Real.sqrt (∑ k, ((a n).val k - aStar.val k) ^ 2) < ε :=
    hdb.eventually (isOpen_Iio.mem_nhds hε)
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  exact (hball (b n) (a n) ⟨hn1, hn2⟩).2 (hrel n)

/-- *Internal helper, not a book item.* The scale-to-affordable construction: a
bundle `z` affordable in the limit problem `B(p, w)` is the coordinatewise limit
of bundles `zⁿ := tⁿ · z` affordable in `B(pⁿ, wⁿ)`, where `tⁿ := min 1 (wⁿ /
(pⁿ·z)) ∈ [0, 1]` scales `z` down to the `n`-th budget. When `z ≠ 0` the limit
cost `p·z > 0`, so `tⁿ → min 1 (w / (p·z)) = 1` (as `p·z ≤ w`); when a coordinate
`zₖ = 0` its scaled value is constantly `0`. -/
lemma aux_affordable_approx {K : ℕ} (p : Fin K → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ)
    (pS : ℕ → Fin K → ℝ) (hpS : ∀ n k, 0 < pS n k) (wS : ℕ → ℝ) (hwS : ∀ n, 0 < wS n)
    (hpconv : ∀ k, Tendsto (fun n => pS n k) atTop (𝓝 (p k)))
    (hwconv : Tendsto wS atTop (𝓝 w))
    (z : ↥(nonnegOrthant K)) (hz : z ∈ budgetSet p w) :
    ∃ zS : ℕ → ↥(nonnegOrthant K),
      (∀ n, zS n ∈ budgetSet (pS n) (wS n)) ∧
      (∀ k, Tendsto (fun n => (zS n).val k) atTop (𝓝 (z.val k))) := by
  have hs_nonneg : ∀ n, 0 ≤ ∑ k, pS n k * z.val k :=
    fun n => Finset.sum_nonneg (fun k _ => mul_nonneg (hpS n k).le (z.2 k))
  set t : ℕ → ℝ := fun n => min 1 (wS n / (∑ k, pS n k * z.val k)) with ht_def
  have ht_nonneg : ∀ n, 0 ≤ t n :=
    fun n => le_min zero_le_one (div_nonneg (hwS n).le (hs_nonneg n))
  refine ⟨fun n => ⟨fun k => t n * z.val k, fun k => mul_nonneg (ht_nonneg n) (z.2 k)⟩, ?_, ?_⟩
  · intro n
    change ∑ k, pS n k * (t n * z.val k) ≤ wS n
    have hsn : ∑ k, pS n k * (t n * z.val k) = t n * (∑ k, pS n k * z.val k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _; ring
    rw [hsn]
    by_cases hsn0 : (∑ k, pS n k * z.val k) = 0
    · rw [hsn0, mul_zero]; exact (hwS n).le
    · have hpos : 0 < ∑ k, pS n k * z.val k := lt_of_le_of_ne (hs_nonneg n) (Ne.symm hsn0)
      calc t n * (∑ k, pS n k * z.val k)
          ≤ (wS n / (∑ k, pS n k * z.val k)) * (∑ k, pS n k * z.val k) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
        _ = wS n := div_mul_cancel₀ (wS n) hsn0
  · intro k
    change Tendsto (fun n => t n * z.val k) atTop (𝓝 (z.val k))
    by_cases hzk : z.val k = 0
    · simp only [hzk, mul_zero]; exact tendsto_const_nhds
    · have hzkpos : 0 < z.val k := lt_of_le_of_ne (z.2 k) (Ne.symm hzk)
      have hstend : Tendsto (fun n => ∑ j, pS n j * z.val j) atTop
          (𝓝 (∑ j, p j * z.val j)) := by
        apply tendsto_finsetSum
        intro j _
        exact (hpconv j).mul_const (z.val j)
      have hpz : 0 < ∑ j, p j * z.val j := by
        have hle : p k * z.val k ≤ ∑ j, p j * z.val j :=
          Finset.single_le_sum (fun j _ => mul_nonneg (hp j).le (z.2 j)) (Finset.mem_univ k)
        exact lt_of_lt_of_le (mul_pos (hp k) hzkpos) hle
      have hpzw : ∑ j, p j * z.val j ≤ w := hz
      have hge1 : (1:ℝ) ≤ w / (∑ j, p j * z.val j) := (one_le_div hpz).mpr hpzw
      have httend : Tendsto t atTop (𝓝 1) := by
        have hdiv : Tendsto (fun n => wS n / (∑ j, pS n j * z.val j)) atTop
            (𝓝 (w / (∑ j, p j * z.val j))) := hwconv.div hstend hpz.ne'
        have hmin := (tendsto_const_nhds (x := (1:ℝ))).min hdiv
        rw [min_eq_left hge1] at hmin
        exact hmin
      have := httend.mul_const (z.val k)
      simpa using this

/-- *Internal helper, not a book item.* Limit-of-best-is-best: if each `aⁿ` is a
`≿`-best bundle of `B(qⁿ, vⁿ)`, the prices/wealth converge to `(p, w)` and the
`aⁿ` converge coordinatewise to `aStar`, then `aStar` is a `≿`-best bundle of
`B(p, w)`. Feasibility passes to the limit (`aux_bdist`-free, via `le_of_tendsto`)
and optimality combines `aux_affordable_approx` with `aux_rel_closed`. -/
lemma aux_lim_best {K : ℕ} (pref : WeakPreference ↥(nonnegOrthant K))
    (hcont : pref.IsContinuous)
    (p : Fin K → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ)
    (qS : ℕ → Fin K → ℝ) (hqS : ∀ n k, 0 < qS n k) (vS : ℕ → ℝ) (hvS : ∀ n, 0 < vS n)
    (hqconv : ∀ k, Tendsto (fun n => qS n k) atTop (𝓝 (p k)))
    (hvconv : Tendsto vS atTop (𝓝 w))
    (aS : ℕ → ↥(nonnegOrthant K)) (aStar : ↥(nonnegOrthant K))
    (haBest : ∀ n, pref.IsBestIn (budgetSet (qS n) (vS n)) (aS n))
    (haconv : ∀ k, Tendsto (fun n => (aS n).val k) atTop (𝓝 (aStar.val k))) :
    pref.IsBestIn (budgetSet p w) aStar := by
  refine ⟨?_, ?_⟩
  · change ∑ k, p k * aStar.val k ≤ w
    have hfeas : ∀ n, ∑ k, qS n k * (aS n).val k ≤ vS n := fun n => (haBest n).1
    have h1 : Tendsto (fun n => ∑ k, qS n k * (aS n).val k) atTop
        (𝓝 (∑ k, p k * aStar.val k)) := by
      apply tendsto_finsetSum
      intro k _
      exact (hqconv k).mul (haconv k)
    exact le_of_tendsto_of_tendsto' h1 hvconv hfeas
  · intro z hz
    obtain ⟨zS, hzfeas, hzconv⟩ :=
      aux_affordable_approx p hp w qS hqS vS hvS hqconv hvconv z hz
    have hrel : ∀ n, pref.rel (aS n) (zS n) := fun n => (haBest n).2 (zS n) (hzfeas n)
    exact aux_rel_closed pref hcont aS zS aStar z haconv hzconv hrel

/-- **Claim** (Lecture 5, printed p. 71): *"If `≿` is a continuous preference
relation, then the induced demand function is continuous in prices and in
wealth."*

If the consumer's preference relation `pref` (`pref.rel` is the book's `≿`) on
the commodity space `X = ℝ^K₊` is continuous (`WeakPreference.IsContinuous`,
`L04-D4`), and `demand` is the induced demand function — per the p. 70 standing
assumption, for every price vector `p` with all components strictly positive
and every wealth `w > 0`, `demand p w` is a solution of the consumer problem
for `(p, w)` (`hdemand`) and is the **unique** one (`huniq`) — then `demand` is
(jointly) continuous at every point of its domain `ℝ^{K+1}₊₊`: for every
admissible `(p, w)` and every `ε > 0` there is a `δ > 0` such that every
admissible `(p', w')` with `d((p', w'), (p, w)) < δ` has
`d(demand p' w', demand p w) < ε`, where `d` is the standard Euclidean
distance written out.

One-way; no monotonicity, convexity, strict convexity, or differentiability of
`≿` is assumed — uniqueness of the solution is the book's directly-assumed
standing hypothesis, not derived from strict convexity. See the section
docstring and ledger `L05-C7` for the modeling decisions — in particular the
witness-datum rendering `(demand, hdemand, huniq)` of the book's "induced
demand function", joint continuity as the reading of "continuous in prices and
in wealth", and the explicit Euclidean `d`. -/
theorem demand_continuous_of_isContinuous {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K)) (hcont : pref.IsContinuous)
    (demand : (Fin K → ℝ) → ℝ → ↥(nonnegOrthant K))
    (hdemand : ∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
      pref.IsBestIn (budgetSet p w) (demand p w))
    (huniq : ∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
      ∀ z : ↥(nonnegOrthant K), pref.IsBestIn (budgetSet p w) z → z = demand p w) :
    ∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
      ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ p' : Fin K → ℝ, (∀ k, 0 < p' k) → ∀ w' : ℝ, 0 < w' →
            Real.sqrt ((∑ k, (p' k - p k) ^ 2) + (w' - w) ^ 2) < δ →
            Real.sqrt (∑ k, ((demand p' w').val k - (demand p w).val k) ^ 2) < ε := by
  intro p hp w hw ε hε
  by_contra hcon
  push Not at hcon
  -- Build sequences realizing the failure, at radii `1/(n+1)`.
  have hchoice : ∀ n : ℕ, ∃ p' : Fin K → ℝ, (∀ k, 0 < p' k) ∧ ∃ w' : ℝ, 0 < w' ∧
      Real.sqrt ((∑ k, (p' k - p k) ^ 2) + (w' - w) ^ 2) < 1 / ((n : ℝ) + 1) ∧
      ε ≤ Real.sqrt (∑ k, ((demand p' w').val k - (demand p w).val k) ^ 2) :=
    fun n => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  choose pS hpS wS hwS hDS hεS using hchoice
  -- Price/wealth convergence to `(p, w)`.
  have hDto0 : Tendsto
      (fun n => Real.sqrt ((∑ k, (pS n k - p k) ^ 2) + (wS n - w) ^ 2)) atTop (𝓝 0) :=
    squeeze_zero (fun n => Real.sqrt_nonneg _) (fun n => (hDS n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hpconv : ∀ k, Tendsto (fun n => pS n k) atTop (𝓝 (p k)) := by
    intro k
    refine aux_tendsto_of_le _ _ _ hDto0 (fun n => ?_)
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    calc (pS n k - p k) ^ 2
        ≤ ∑ j, (pS n j - p j) ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (pS n j - p j)) (Finset.mem_univ k)
      _ ≤ (∑ j, (pS n j - p j) ^ 2) + (wS n - w) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have hwconv : Tendsto wS atTop (𝓝 w) := by
    refine aux_tendsto_of_le _ _ _ hDto0 (fun n => ?_)
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    exact le_add_of_nonneg_left (Finset.sum_nonneg (fun j _ => sq_nonneg _))
  -- A fixed compact box eventually holding the demand sequence.
  set C : ℝ := ∑ j, (w + 1) / (p j / 2) with hC_def
  set S : Set ↥(nonnegOrthant K) := {x | ∀ k, x.val k ≤ C} with hS_def
  have hScompact : IsCompact S := by
    rw [Subtype.isCompact_iff]
    have himg : Subtype.val '' S = Set.univ.pi (fun _ : Fin K => Set.Icc (0 : ℝ) C) := by
      ext v
      simp only [hS_def, Set.mem_image, Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_Icc]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact fun k => ⟨x.2 k, hx k⟩
      · intro hv; exact ⟨⟨v, fun k => (hv k).1⟩, fun k => (hv k).2, rfl⟩
    rw [himg]
    exact isCompact_univ_pi (fun _ => isCompact_Icc)
  have hxtail : ∀ᶠ n in atTop, demand (pS n) (wS n) ∈ S := by
    have hcoord : ∀ k, ∀ᶠ n in atTop, (demand (pS n) (wS n)).val k ≤ C := by
      intro k
      have hw1 : ∀ᶠ n in atTop, wS n < w + 1 :=
        hwconv.eventually (isOpen_Iio.mem_nhds (by linarith : w < w + 1))
      have hp2 : ∀ᶠ n in atTop, p k / 2 < pS n k :=
        (hpconv k).eventually (isOpen_Ioi.mem_nhds (by linarith [hp k] : p k / 2 < p k))
      filter_upwards [hw1, hp2] with n hn1 hn2
      have hbudget : ∑ j, pS n j * (demand (pS n) (wS n)).val j ≤ wS n :=
        (hdemand (pS n) (fun k => hpS n k) (wS n) (hwS n)).1
      have hnn : 0 ≤ (demand (pS n) (wS n)).val k := (demand (pS n) (wS n)).2 k
      have hterm : pS n k * (demand (pS n) (wS n)).val k ≤ wS n :=
        le_trans (Finset.single_le_sum
          (fun j _ => mul_nonneg (hpS n j).le ((demand (pS n) (wS n)).2 j))
          (Finset.mem_univ k)) hbudget
      have hp2pos : 0 < p k / 2 := by linarith [hp k]
      have hchain : (p k / 2) * (demand (pS n) (wS n)).val k < w + 1 := by
        calc (p k / 2) * (demand (pS n) (wS n)).val k
            ≤ pS n k * (demand (pS n) (wS n)).val k :=
              mul_le_mul_of_nonneg_right hn2.le hnn
          _ ≤ wS n := hterm
          _ < w + 1 := hn1
      have hval_lt : (demand (pS n) (wS n)).val k < (w + 1) / (p k / 2) := by
        rw [lt_div_iff₀ hp2pos]; linarith [hchain]
      have hle_C : (w + 1) / (p k / 2) ≤ C := by
        rw [hC_def]
        exact Finset.single_le_sum
          (fun j _ => div_nonneg (by linarith : (0:ℝ) ≤ w + 1)
            (by linarith [hp j] : (0:ℝ) ≤ p j / 2))
          (Finset.mem_univ k)
      exact le_of_lt (lt_of_lt_of_le hval_lt hle_C)
    have hall : ∀ᶠ n in atTop, ∀ k ∈ (Finset.univ : Finset (Fin K)),
        (demand (pS n) (wS n)).val k ≤ C :=
      (Finset.eventually_all Finset.univ).mpr (fun k _ => hcoord k)
    filter_upwards [hall] with n hn
    change ∀ k, (demand (pS n) (wS n)).val k ≤ C
    exact fun k => hn k (Finset.mem_univ k)
  -- Extract a convergent subsequence `x^{φ j} → xhat`.
  obtain ⟨xhat, -, φ, hφmono, hsub⟩ := hScompact.tendsto_subseq' hxtail.frequently
  have hxsub : ∀ k, Tendsto (fun j => (demand (pS (φ j)) (wS (φ j))).val k) atTop
      (𝓝 (xhat.val k)) := by
    have hval : Tendsto (fun j => (demand (pS (φ j)) (wS (φ j))).val) atTop (𝓝 xhat.val) :=
      (continuous_subtype_val.tendsto xhat).comp hsub
    exact fun k => tendsto_pi_nhds.mp hval k
  -- The limit is a solution of `B(p, w)`, hence — by uniqueness — equals `x(p, w)`.
  have hbest : pref.IsBestIn (budgetSet p w) xhat :=
    aux_lim_best pref hcont p hp w
      (fun j => pS (φ j)) (fun j k => hpS (φ j) k)
      (fun j => wS (φ j)) (fun j => hwS (φ j))
      (fun k => (hpconv k).comp hφmono.tendsto_atTop)
      (hwconv.comp hφmono.tendsto_atTop)
      (fun j => demand (pS (φ j)) (wS (φ j))) xhat
      (fun j => hdemand (pS (φ j)) (fun k => hpS (φ j) k) (wS (φ j)) (hwS (φ j)))
      hxsub
  have hxhat_eq : xhat = demand p w := huniq p hp w hw xhat hbest
  -- But the subsequence stays `≥ ε` from `x(p, w)`: contradiction with `xhat = x(p, w)`.
  have hbd : Tendsto (fun j => Real.sqrt (∑ k, ((demand (pS (φ j)) (wS (φ j))).val k
      - (demand p w).val k) ^ 2)) atTop (𝓝 0) := by
    apply aux_bdist_tendsto_zero (fun j => demand (pS (φ j)) (wS (φ j))) (demand p w)
    intro k
    rw [← hxhat_eq]
    exact hxsub k
  obtain ⟨j, hj⟩ := (hbd.eventually (isOpen_Iio.mem_nhds hε)).exists
  exact absurd (hεS (φ j)) (not_le.mpr hj)

/-!
## The demand correspondence and the closed-graph Comment
   (Lecture 5, printed p. 71)

The book (printed p. 71, immediately after the continuity Claim's two proofs —
the page's last paragraph):

> "**Comment:** The above is also a proof that if the preferences are
> continuous and `x(p, w)` is a demand correspondence (`x(p, w)` is the set of
> the consumer's maximizers over `B(p, w)`) then the graph of the demand
> correspondence is closed, that is, if `(pⁿ, wⁿ) → (p*, w*)` and a sequence
> `xⁿ ∈ x(pⁿ, wⁿ)` converges to `x*` then `x* ∈ x(p*, w*)`."

(The book's final clause literally prints `x(pⁿ, yⁿ)` / `x(p*, y*)`; no `y` is
defined anywhere in the passage and the clause's own antecedent is
`(pⁿ, wⁿ) → (p*, w*)`, so `yⁿ`/`y*` are read as `wⁿ`/`w*` — the extractor's
verified reading.)

One-way "if … then" — a closed-graph property, universally quantified over the
sequences and the limit pair, with the book's own "that is" clause as the
operative sequential form. The Comment generalizes the section's demand
*function* to the set-valued demand *correspondence*: the p. 70 standing
unique-solution assumption does **not** apply here (the Comment itself replaces
the function by the correspondence), and no existence/nonemptiness of any
`x(p, w)` is assumed — the conclusion delivers membership.

### Modeling decisions

* **The demand correspondence is the Comment's own parenthetical definition**,
  rendered as the def `demandCorrespondence`: `x(p, w)` = the set of the
  consumer's `≿`-maximizers over `B(p, w)` =
  `{x | pref.IsBestIn (budgetSet p w) x}` ("solution"/"maximizer" =
  `WeakPreference.IsBestIn`, exactly as `L05-C1`–`L05-C7`). Totalized over all
  `(p, w)` (the `budgetSet` precedent; playbook A5) — the book's domain
  `ℝ^{K+1}₊₊` enters each *claim* about the correspondence as explicit
  positivity hypotheses. No nonemptiness is built into the definition
  (nonemptiness under continuity is `L05-C1`'s *content*, not a definitional
  clause), and no uniqueness — the value is a set.
* **Headline "the graph … is closed" = the book's "that is" sequential form.**
  The correspondence's domain `ℝ^{K+1}₊₊` is not closed in `ℝ^{K+1}`, so
  headline closedness can only mean closedness *relative to* the domain
  crossed with `ℝ^K₊` — and the book resolves this itself by spelling the
  property out ("that is, …"); that sequential statement, with the limit pair
  in the domain, is the operative form and is rendered verbatim.
* **Domain conditions as explicit hypotheses.** Every price–wealth pair
  appearing — each `(pⁿ, wⁿ)` and the limit `(p*, w*)` — carries the standing
  positivity (every price coordinate `> 0` and wealth `> 0`, the domain
  `ℝ^{K+1}₊₊` fixed at printed pp. 66, 70), exactly as `L05-C1`–`L05-C7`. For
  the **limit pair** this is the extractor's inferred flag: the Comment does
  not restate it, it is implicit in `x(p*, w*)` being defined at all, and it is
  load-bearing (the direct proof the Comment points to uses a positive lower
  bound `p_min` on the prices and an interior bundle `z*` with `p*·z* < w*`,
  both of which can fail on the boundary of the orthant).
* **Convergence is ordinary Euclidean convergence**, written with the explicit
  distance of `L04-D3`/`L04-D4`/`L05-C7` — pairs in `ℝ^{K+1}`
  (`√((∑ₖ (pⁿₖ − p*ₖ)²) + (wⁿ − w*)²)`), bundles in `ℝ^K` — in the sequential
  `∀ ε > 0, ∃ N, ∀ n ≥ N` form (the book's own form here: sequences, not the
  ε–δ map continuity of `L05-C7`).
* **`x*` is a raw point of `ℝ^K`, not a bundle-typed input.** The extractor
  explicitly excludes `x* ∈ ℝ^K₊` from the hypotheses (it is automatic as a
  limit of non-negative vectors), so the statement takes `xstar : Fin K → ℝ` —
  the book's "converges to `x*`", a point — and its non-negativity is
  *delivered inside the conclusion* (`∃ hstar : xstar ∈ nonnegOrthant K, …`),
  never assumed. The `xⁿ`, by contrast, are bundles: the book's hypothesis
  places them in `x(pⁿ, wⁿ) ⊆ X`, so the carrier subtype carries exactly what
  membership already gives.
* `K : ℕ` is left a free datum (no `K ≥ 1`), matching `L05-C1`–`L05-C7`: at
  `K = 0` the carrier is a single point which is `≿`-best in every budget set,
  so the hypotheses are jointly satisfiable and the conclusion non-vacuously
  true there — a faithful generalization containing the book's claim.
-/

/-- The **demand correspondence** `x(p, w)` (Lecture 5, printed p. 71 — the
Comment's own parenthetical definition; the correspondence notion announced at
printed p. 66): the set of the consumer's `≿`-maximizers over the budget set
`B(p, w)`, i.e. `{x* ∈ B(p, w) | x* ≿ y for every y ∈ B(p, w)}`, rendered as
`{x | pref.IsBestIn (budgetSet p w) x}` (`IsBestIn` as `L05-C1`–`L05-C7`). In
contrast to the demand *function* (printed p. 70), no unique-solution standing
assumption is involved: the value is a set — possibly empty (no nonemptiness is
built in; nonemptiness under continuity is `L05-C1`'s content, not a
definitional clause), possibly multi-valued.

Defined for every `p : Fin K → ℝ` and `w : ℝ`; the book's domain `ℝ^{K+1}₊₊` —
prices and wealth strictly positive — is carried as explicit hypotheses by the
claims about the correspondence, not by this definition (the `budgetSet`
precedent; see the section docstring). -/
def demandCorrespondence {K : ℕ} (pref : WeakPreference ↥(nonnegOrthant K))
    (p : Fin K → ℝ) (w : ℝ) : Set ↥(nonnegOrthant K) :=
  { x | pref.IsBestIn (budgetSet p w) x }

/-- **Comment** (Lecture 5, printed p. 71): *"The above is also a proof that if
the preferences are continuous and `x(p, w)` is a demand correspondence
(`x(p, w)` is the set of the consumer's maximizers over `B(p, w)`) then the
graph of the demand correspondence is closed, that is, if
`(pⁿ, wⁿ) → (p*, w*)` and a sequence `xⁿ ∈ x(pⁿ, wⁿ)` converges to `x*` then
`x* ∈ x(p*, w*)`."* (The book's `yⁿ`/`y*` in the final clause read as
`wⁿ`/`w*` — the extractor's verified reading.)

If the consumer's preference relation `pref` (`pref.rel` is the book's `≿`) on
the commodity space `X = ℝ^K₊` is continuous (`WeakPreference.IsContinuous`,
`L04-D4`), then the graph of the demand correspondence `demandCorrespondence`
is closed, in the book's own operative sequential form: for every sequence of
price–wealth pairs `(pⁿ, wⁿ)` and every pair `(p*, w*)` — all with strictly
positive prices and strictly positive wealth, the correspondence's domain
`ℝ^{K+1}₊₊` — every sequence of bundles `xⁿ` and every point `x*` of `ℝ^K`: if
(i) `(pⁿ, wⁿ) → (p*, w*)`, (ii) `xⁿ ∈ x(pⁿ, wⁿ)` for every `n`, and (iii)
`xⁿ → x*` (ordinary Euclidean convergence, the explicit distance of `L05-C7`),
then `x* ∈ x(p*, w*)` — `x*` is a non-negative bundle (delivered by the
conclusion, not assumed) and a `≿`-maximizer over `B(p*, w*)`.

One-way; no monotonicity, convexity, or differentiability of `≿` is assumed,
and — the Comment's own generalization from the demand function to the
correspondence — **no** unique-solution standing assumption and **no**
nonemptiness of any `x(p, w)`. See the section docstring and ledger `L05-C8`
for the modeling decisions — in particular the reading of `yⁿ`/`y*`, the sequential
reading of headline closedness, the inferred limit-pair domain condition, and
`x*` as a raw point with non-negativity in the conclusion. -/
theorem demandCorrespondence_closedGraph_of_isContinuous {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K)) (hcont : pref.IsContinuous)
    (pSeq : ℕ → Fin K → ℝ) (wSeq : ℕ → ℝ)
    (hpSeq : ∀ n k, 0 < pSeq n k) (hwSeq : ∀ n, 0 < wSeq n)
    (pstar : Fin K → ℝ) (wstar : ℝ)
    (hpstar : ∀ k, 0 < pstar k) (hwstar : 0 < wstar)
    (xSeq : ℕ → ↥(nonnegOrthant K)) (xstar : Fin K → ℝ)
    (hpw : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n →
      Real.sqrt ((∑ k, (pSeq n k - pstar k) ^ 2) + (wSeq n - wstar) ^ 2) < ε)
    (hmem : ∀ n, xSeq n ∈ demandCorrespondence pref (pSeq n) (wSeq n))
    (hlim : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n →
      Real.sqrt (∑ k, ((xSeq n).val k - xstar k) ^ 2) < ε) :
    ∃ hstar : xstar ∈ nonnegOrthant K,
      (⟨xstar, hstar⟩ : ↥(nonnegOrthant K)) ∈ demandCorrespondence pref pstar wstar := by
  -- Step A. The book-form ε–N convergence hypotheses become `Tendsto _ (𝓝 0)`
  -- limits (the sequences are `Real.sqrt _ ≥ 0`, so `dist (√…) 0 = √…`).
  have hDpw0 : Tendsto
      (fun n => Real.sqrt ((∑ k, (pSeq n k - pstar k) ^ 2) + (wSeq n - wstar) ^ 2))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hpw ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hN n hn
  have hDx0 : Tendsto
      (fun n => Real.sqrt (∑ k, ((xSeq n).val k - xstar k) ^ 2)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hlim ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hN n hn
  -- Step B. Coordinatewise convergence, via the squeeze `aux_tendsto_of_le`.
  have hqconv : ∀ k, Tendsto (fun n => pSeq n k) atTop (𝓝 (pstar k)) := by
    intro k
    refine aux_tendsto_of_le _ _ _ hDpw0 (fun n => ?_)
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    calc (pSeq n k - pstar k) ^ 2
        ≤ ∑ j, (pSeq n j - pstar j) ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (pSeq n j - pstar j)) (Finset.mem_univ k)
      _ ≤ (∑ j, (pSeq n j - pstar j) ^ 2) + (wSeq n - wstar) ^ 2 :=
          le_add_of_nonneg_right (sq_nonneg _)
  have hwconv : Tendsto wSeq atTop (𝓝 wstar) := by
    refine aux_tendsto_of_le _ _ _ hDpw0 (fun n => ?_)
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    exact le_add_of_nonneg_left (Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hxconv : ∀ k, Tendsto (fun n => (xSeq n).val k) atTop (𝓝 (xstar k)) := by
    intro k
    refine aux_tendsto_of_le _ _ _ hDx0 (fun n => ?_)
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    exact Finset.single_le_sum
      (fun j _ => sq_nonneg ((xSeq n).val j - xstar j)) (Finset.mem_univ k)
  -- Step C. `x*` is non-negative (limit of the non-negative bundle sequence).
  have hstar : xstar ∈ nonnegOrthant K :=
    fun k => ge_of_tendsto' (hxconv k) (fun n => (xSeq n).2 k)
  -- Steps D–E. Feed `aux_lim_best`; the membership goal is defeq its conclusion.
  refine ⟨hstar, ?_⟩
  exact aux_lim_best pref hcont pstar hpstar wstar pSeq hpSeq wSeq hwSeq
    hqconv hwconv xSeq ⟨xstar, hstar⟩ (fun n => hmem n) hxconv

end Rubinstein.Lecture05
