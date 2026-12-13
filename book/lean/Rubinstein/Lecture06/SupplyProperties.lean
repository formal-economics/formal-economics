/-
Lecture 6 — Properties of the supply function `z(p)` of the profit-maximizing
producer (the "law of supply").

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 6 "More Economic Agents", Part III "A Producer",
§ "The Supply Function of the Profit-Maximizing Producer", printed p. 92
(PDF p. 102) — the unlabelled numbered list "Following are some properties of the
supply function which are analogous to those of the consumer's dual problem",
properties 1–3.

The supply function `z(p)` is the registered object of `L06-D9`
(`supplyFunction`, `SupplyFunction.lean`), the *unique* solution of the
profit-maximizing producer's problem `max_{z∈Z} p∙z`, defined where that solution
is unique (carried by the per-price well-definedness datum
`hwd : ∃! z, IsProducerSolution Z p z`). The three properties are stated about
exactly that object. This is their concept file — split from `SupplyFunction.lean`
(the definition seat, already near the split threshold) per CLAUDE.md §3.1, exactly
as `HicksianProperties.lean` was split from `PrimeDualConsumer.lean` — the dual
consumer's properties the book itself names as the analogue.

## The three properties (Rubinstein, printed p. 92)

> "Following are some properties of the supply function which are analogous to
> those of the consumer's dual problem:
> 1. `z(λp) = z(p)`. (The producer's preference relation is identical for the price
>    vectors `p` and `λp`.)
> 2. `z` is continuous.
> 3. If `z(p) ≠ z(p′)`, we have: `(p − p′)∙[z(p) − z(p′)] = p∙[z(p) − z(p′)] +
>    p′∙[z(p′) − z(p)] > 0`. In particular, if (only) the `k`'th price increases,
>    then `zₖ` increases; that is, if `k` is an output (`zₖ > 0`), then the supply
>    of `k` increases and if `k` is an input (`zₖ < 0`), then the demand for `k`
>    decreases. This result, called the law of supply, applies to the standard
>    supply function (unlike the law of demand, which was applied to the
>    compensated demand function)."

## Modeling decisions

**The properties are about the registered `supplyFunction` (`L06-D9`), with the
book's standing "when the producer's problem has a unique solution" carried as an
`∃!` datum per price (the choice-extracted idiom).** Each property carries
`hwd : ∃! z, IsProducerSolution Z p z` for exactly the prices its statement names —
per-price `hwd`s for the finitely many prices of properties 1 and 3, and, for
property 2's continuity, a per-`p'` `hwd'` attached to the neighborhood quantifier
so that `z` is compared only at prices where it is defined (see the continuity note
below). This follows the choice-extracted in-file idiom of the dual consumer's
Hicksian properties (`hicksianDemand_scale_invariant`, `hicksianDemand_law_of_demand`,
`hicksianDemand_continuous_of_isContinuous`, `L06-C6`), the analogue the book names.
It is the book's own domain condition
"when … has a unique solution" instantiated, never a result disguised as a premise:
every conclusion below is an equation / inequality / continuity assertion about `z`,
not a well-definedness claim. The alternative witness-datum idiom (a total
`supply : (Fin K → ℝ) → Fin K → ℝ` with quantified solution clauses, as in `L05-C7`)
would state the same content; the choice-extracted form is chosen for direct reuse
of the registered `supplyFunction` and consistency with the in-lecture Hicksian
analogue.

**Prices unrestricted over `Fin K → ℝ` (extractor flag 5).** The passage places no
positivity on `p, p′` (contrast the dual consumer's standing `ℝ^K₊₊`); `z(p)` is
`L06-D9`'s function on the full price space. No `p ≫ 0` is added — the strict-positive
restriction appears only later (input prices in the cost function), not here.

**Technology structure — imposed on continuity (property 2) only.** For the
*algebraic* properties 1 and 3, `Z` is `L06-D6`'s / `L06-D9`'s bare `Set (Fin K → ℝ)`:
none of p. 89's five menu assumptions (`0 ∈ Z`, `NoFreeLunch`, `FreeDisposal`,
`IsClosed`, `Convex`) is imposed — the equation `z(λp) = z(p)` and the law of supply
hold for an arbitrary technology, so imposing structure there would silently
strengthen (extractor flag 6). Property **2 (continuity) is different**: it genuinely
rests on the regularity the book imposes on the profit-maximizing producer's choice
set *in this very section* — p. 91, *"the existence of a unique solution … requires …
that Z be bounded from above … and that Z be strictly convex"*, and p. 92,
*"Structure (i.e., continuity and convexity) is imposed on the … choice set"*. So
`supplyFunction_continuous` alone carries `IsClosed Z` + `Convex ℝ Z` (the L06-D6
renderings of the book's assumptions 4/5) + bounded-above (`∃ B, ∀ z ∈ Z, ∀ k, z k ≤ B`,
the p. 91 clause verbatim). This is the analogue of the book-named dual — the
consumer's Hicksian continuity (`hicksianDemand_continuous_of_isContinuous`, L06-C6)
imposes structure on the *preference* (monotone + continuous); here the analogous
structure lives on the choice set `Z`. Bounded **above only** (plans carry negative
input components — `Z` unbounded below) and plain `Convex` not `StrictConvex` (strict
convexity's uniqueness role is carried by the `∃!` data): no compactness and no strict
convexity is added past the book. See the property-2 note below and the theorem
docstring.

**Dot products written out as finite `∑` (playbook A2).** `p∙z = ∑ₖ pₖ zₖ`,
`(p − p′)∙[z(p) − z(p′)] = ∑ₖ (pₖ − p′ₖ)(zₖ(p) − zₖ(p′))`, etc. — the `IsProducerSolution`
/ `budgetSet` convention; no `Matrix`/`EuclideanSpace`/inner-product object, no
typeclass on the plan carrier `Fin K → ℝ`. The supply codomain is the **raw**
`Fin K → ℝ` (negative input components allowed), so coordinates are `(z(p)) k` with
**no** `.val` (contrast the Hicksian/demand precedents on `↥(nonnegOrthant K)`).

**Property 1 — the inferred `λ > 0` (extractor flag 1).** The book writes `z(λp) =
z(p)` with `λ` unrestricted, but homogeneity of degree zero holds only for positive
scaling — its own justification ("the producer's preference relation is identical for
`p` and `λp`", i.e. the profit ranking is unchanged) is valid exactly when `λ > 0`
(`λ = 0` makes every plan a maximizer; `λ < 0` turns max into min). `hlam : 0 < lam`
surfaces that inferred positive-scaling domain; the exactly-parallel Part-II property 1
carries the same (`hicksianDemand_scale_invariant`). The equation names two dual
problems, so two `∃!` data — `hwd` at `p`, `hwdlam` at `λp` — are carried; `hwdlam`
is the domain condition "`z(λp)` is defined" (without it the term `z(λp)` cannot even
be written), the `hicksianDemand_scale_invariant` precedent, not laundering.

**Property 3 — the law of supply, rendered as two theorems.** The main inequality and
the "in particular" single-coordinate specialization are stated separately (as the
dual `hicksianDemand_law_of_demand` / `hicksianDemand_coord_le_of_price_increase` are),
so each hypothesis footprint stays visible:

* `supplyFunction_law_of_supply` — the main strict inequality `(p − p′)∙[z(p) −
  z(p′)] > 0`, under the book's own hypothesis `z(p) ≠ z(p′)` (`hne`). The strictness
  is genuine: `z(p)` *uniquely* maximizes `p∙z` and `z(p′)` *uniquely* maximizes
  `p′∙z`, so each summand of the displayed split
  `p∙[z(p) − z(p′)] + p′∙[z(p′) − z(p)]` is strictly positive once the two plans
  differ. (That algebraic split is a proof step, not a separate proposition, so it is
  not surfaced as its own theorem.) Contrast the dual `hicksianDemand_law_of_demand`,
  which is *weak* (`≤ 0`) with no distinctness premise — the strict form here is what
  the book's "law of supply" (applied to the standard, uniqueness-carrying supply
  function) states, unlike the compensated law of demand.

* `supplyFunction_coord_lt_of_price_increase` — the specialization: if `p` and `p′`
  differ only in coordinate `k` with `pₖ > p′ₖ` (only the `k`'th price rises) and the
  chosen plans differ (`hne`, the standing hypothesis of property 3), then `zₖ(p) >
  zₖ(p′)` — the strict `zₖ`-increase. Per extractor flag 3, the strictness rides on
  `z(p) ≠ z(p′)`: with only coordinate `k` differing, that distinctness forces
  `zₖ(p) ≠ zₖ(p′)` and the main inequality pins the sign to `zₖ(p) > zₖ(p′)`; without
  it (`z(p) = z(p′)`) `zₖ` is unchanged. So this is rendered conditionally on `hne`,
  not as an unconditional strict-increase claim. The economic reading (output `k`:
  supply `zₖ` rises; input `k`, `zₖ < 0`: demand `−zₖ` falls) is interpretive, carried
  by the single strict inequality on `zₖ`.

**Property 2 — continuity, explicit Euclidean ε–δ (extractor flag 4: asserted, no
proof in the book).** "`z` is continuous" is read as continuity of `z` as a function
of the price vector `p`, **relative to its domain of definition** — the prices at
which the producer's problem has a unique solution (`z` is a partial function, so
continuity can only mean continuity relative to that domain). It is the explicit
ε–δ statement with distances written out as Euclidean `Real.sqrt (∑ (·)²)` — over
prices, over supply vectors — with **no** topology/metric typeclass on any carrier
(playbook A2/A3).

*Technology structure (`hZclosed`, `hZconvex`, `_hZbdd`).* Continuity — unlike the
algebraic properties 1 and 3 — genuinely rests on the regularity the book imposes on
the producer's choice set in this section (p. 91 "bounded from above … strictly
convex"; p. 92 "structure … is imposed on the … choice set"). These enter *only on
this theorem* as `IsClosed Z` (p. 92 "continuity" of the set = closedness, the L06-D6
assumption-4 rendering), `Convex ℝ Z` (p. 92 "convexity", the L06-D6 assumption-5
rendering; plain `Convex`, since the uniqueness that the book's *strict* convexity
would give is already carried by the `∃!` data — so `Convex` is the weaker faithful
hypothesis), and bounded-above `∃ B, ∀ z ∈ Z, ∀ k, z k ≤ B` (p. 91 verbatim, "some
bound B with B ≥ zₖ"). Bounded **above only** (plans have negative input components,
so `Z` is unbounded below) and no compactness / strict convexity is imposed past the
book. This is the structural analogue of the book-named dual: the consumer's Hicksian
continuity (`hicksianDemand_continuous_of_isContinuous`, L06-C6) imposes structure on
the *preference* (monotone + continuous) to make the argmax continuous; here the
analogous structure lives on the technology `Z`.

The well-definedness is carried *per point compared*: a `hwd` at the base price `p`,
and — crucially — a **per-`p'` `hwd'` on the neighborhood quantifier**, so the ε–δ
compares `z(p')` to `z(p)` only for `p'` where `z(p')` is itself defined. This
deviates deliberately from the dual `hicksianDemand_continuous_of_isContinuous` /
`L05-C7` idiom, which carries a single well-definedness datum quantified over the
*whole* (strictly-positive) price domain: that ambient form is non-degenerate for the
consumer only because strict positivity excludes the price `p = 0`, whereas here
prices are unrestricted (extractor flag 5) and at `p = 0` the profit `∑ 0·z = 0` is
constant over `Z`, so *every* feasible plan ties and a unique solution can exist only
when `Z` is a singleton. An ambient `∀ p, ∃! z, …` would therefore hold only for
constant `z`, collapsing the property to a near-vacuous claim. The per-`p'` form
avoids this: it requires uniqueness only at the prices actually compared, so it is
satisfied by the book's paradigmatic bounded-and-strictly-convex `Z` (unique
maximizer at every nonzero price), on which `z` is a genuine non-constant continuous
function. The book gives no proof of continuity — a bare assertion in the source.

Import narrowly (CLAUDE.md §3.4): `Rubinstein.Lecture06.SupplyFunction` supplies
`supplyFunction` / `IsProducerSolution` (and, transitively, the finite sum `∑ k, …`);
`Mathlib.Analysis.Real.Sqrt` supplies `Real.sqrt` for property 2's explicit Euclidean
distance (and, transitively, the product topology on `Fin K → ℝ` for `IsClosed Z`);
`Mathlib.Analysis.Convex.Basic` supplies `Convex ℝ Z` (with the `ℝ`-module structure
on `Fin K → ℝ`), the L06-D6 rendering of the book's convexity assumption reused for
property 2's technology structure. This file is a sink (nothing imports it);
dependencies run one way (CLAUDE.md §3.3).
-/
import Rubinstein.Lecture06.SupplyFunction
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Convex.Basic

namespace Rubinstein.Lecture06

open Filter Topology

/-- **Property 1 — homogeneity of degree zero in prices** (Rubinstein, printed
p. 92): *"z(λp) = z(p)"* — for every technology `Z`, price vector `p`, and scalar
`λ > 0` (the inferred positive-scaling range; see the section docstring and
extractor flag 1), the supply at prices `λp` equals the supply at prices `p`.

`z` is the registered `supplyFunction` (`L06-D9`). The two `hwd` data are the book's
"when the producer's problem has a unique solution" at the two dual problems the
equation names — the one at `λp` (`hwdlam`) is the domain condition "`z(λp)` is
defined", carried so the statement can name `z(λp)` (the
`hicksianDemand_scale_invariant` precedent). The book's parenthetical justification —
the profit ranking of plans is unchanged under positive rescaling of `p`, so the
maximizer is identical — is valid exactly for `λ > 0`. -/
theorem supplyFunction_scale_invariant {K : ℕ} (Z : Set (Fin K → ℝ))
    (p : Fin K → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hwd : ∃! z, IsProducerSolution Z p z)
    (hwdlam : ∃! z, IsProducerSolution Z (fun k => lam * p k) z) :
    supplyFunction Z (fun k => lam * p k) hwdlam = supplyFunction Z p hwd := by
  -- The `p`-supply plan is *also* a producer solution at the scaled price `λp`
  -- (feasibility unchanged; profit-maximality scaled by `λ > 0`), then uniqueness at `λp`.
  have hmax : ∀ z' ∈ Z,
      (∑ k, lam * p k * z' k) ≤ (∑ k, lam * p k * supplyFunction Z p hwd k) := by
    intro z' hz'
    have hle := (supplyFunction_isProducerSolution Z p hwd).2 z' hz'
    have e1 : ∑ k, lam * p k * supplyFunction Z p hwd k
        = lam * ∑ k, p k * supplyFunction Z p hwd k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
    have e2 : ∑ k, lam * p k * z' k = lam * ∑ k, p k * z' k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hle hlam.le
  have hsol : IsProducerSolution Z (fun k => lam * p k) (supplyFunction Z p hwd) :=
    ⟨(supplyFunction_isProducerSolution Z p hwd).1, hmax⟩
  exact (supplyFunction_unique Z (fun k => lam * p k) hwdlam hsol).symm

/-!
### Internal analytic scaffolding for the continuity proof (Property 2)

The lemmas in this block are **proof-internal machinery** for
`supplyFunction_continuous` below — none is a book item and none is registered in
the ledger (CLAUDE.md §2.8; prover lane, §2.10). They implement the standard
sequential/compactness proof that the argmax of a linear objective over a closed
convex technology is continuous (the analogue of the demand-continuity scaffolding
of `L05-C7`, re-proved here on the raw carrier `Fin K → ℝ` with a linear objective):
a squeeze lemma, a Euclidean-distance-to-zero lemma, a compact-box subsequence
extractor, a limit-of-solutions-is-a-solution lemma, and — the crux —
`aux_s_supply_locally_bounded`, local boundedness of the supply correspondence via a
recession-direction argument (Berge's maximum theorem is absent from Mathlib). All
convergence is coordinatewise on `Fin K → ℝ`, matching the explicit Euclidean
distance the statement is written in.
-/

lemma aux_s_one_div_tendsto : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ((n:ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  simp only [one_div]
  exact h1.inv_tendsto_atTop

lemma aux_s_tendsto_of_le (u : ℕ → ℝ) (L : ℝ) (D : ℕ → ℝ)
    (hD : Tendsto D atTop (𝓝 0)) (hle : ∀ n, |u n - L| ≤ D n) :
    Tendsto u atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]; intro η hη; rw [Metric.tendsto_atTop] at hD
  obtain ⟨N, hN⟩ := hD η hη
  refine ⟨N, fun n hn => ?_⟩; rw [Real.dist_eq]
  calc |u n - L| ≤ D n := hle n
    _ ≤ |D n| := le_abs_self _
    _ = dist (D n) 0 := by rw [Real.dist_eq, sub_zero]
    _ < η := hN n hn

lemma aux_box_subseq {K : ℕ} (S : Set (Fin K → ℝ)) (hS : IsCompact S)
    (u : ℕ → Fin K → ℝ) (hu : ∀ᶠ n in atTop, u n ∈ S) :
    ∃ x ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) := by
  have hle : map u atTop ≤ 𝓟 S := le_principal_iff.mpr hu
  obtain ⟨x, hxS, hcl⟩ := hS.exists_mapClusterPt hle
  obtain ⟨ψ, hψ, htend⟩ := hcl.tendsto_subseq
  exact ⟨x, hxS, ψ, hψ, htend⟩

/-- Internal helper, not a book item. Coordinatewise convergence forces the explicit
Euclidean distance to the limit to `0` (raw carrier). -/
lemma aux_s_dist_tendsto_zero {K : ℕ} (a : ℕ → Fin K → ℝ) (aStar : Fin K → ℝ)
    (ha : ∀ k, Tendsto (fun n => a n k) atTop (𝓝 (aStar k))) :
    Tendsto (fun n => Real.sqrt (∑ k, (a n k - aStar k) ^ 2)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n => ∑ k, (a n k - aStar k) ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => ∑ k : Fin K, (a n k - aStar k) ^ 2) atTop
        (𝓝 (∑ _k : Fin K, (0:ℝ))) := by
      apply tendsto_finsetSum
      intro k _
      have hk : Tendsto (fun n => a n k - aStar k) atTop (𝓝 0) := by
        have := (ha k).sub (tendsto_const_nhds (x := aStar k))
        simpa using this
      simpa using hk.pow 2
    simpa using h0
  have hcomp := (Real.continuous_sqrt.tendsto 0).comp hsum
  simpa only [Function.comp_def, Real.sqrt_zero] using hcomp

/-- Internal helper, not a book item. Limit of producer solutions is a producer
solution: if `qⁿ → p`, `zⁿ → x̂` coordinatewise, each `zⁿ` solves the producer's
problem at `qⁿ`, and `Z` is closed, then `x̂` solves the producer's problem at `p`. -/
lemma aux_s_lim_isProducerSolution {K : ℕ} (Z : Set (Fin K → ℝ)) (hZclosed : IsClosed Z)
    (p : Fin K → ℝ) (qS : ℕ → Fin K → ℝ) (zS : ℕ → Fin K → ℝ) (xhat : Fin K → ℝ)
    (hqconv : ∀ k, Tendsto (fun n => qS n k) atTop (𝓝 (p k)))
    (hsol : ∀ n, IsProducerSolution Z (qS n) (zS n))
    (hzconv : ∀ k, Tendsto (fun n => zS n k) atTop (𝓝 (xhat k))) :
    IsProducerSolution Z p xhat := by
  refine ⟨?_, ?_⟩
  · have htend : Tendsto zS atTop (𝓝 xhat) := tendsto_pi_nhds.mpr hzconv
    exact hZclosed.mem_of_tendsto htend (Eventually.of_forall (fun n => (hsol n).1))
  · intro z' hz'
    have hLHS : Tendsto (fun n => ∑ k, qS n k * z' k) atTop (𝓝 (∑ k, p k * z' k)) := by
      apply tendsto_finsetSum; intro k _; exact (hqconv k).mul_const (z' k)
    have hRHS : Tendsto (fun n => ∑ k, qS n k * zS n k) atTop (𝓝 (∑ k, p k * xhat k)) := by
      apply tendsto_finsetSum; intro k _; exact (hqconv k).mul (hzconv k)
    exact le_of_tendsto_of_tendsto' hLHS hRHS (fun n => (hsol n).2 z' hz')

/-- Internal helper, not a book item. Local boundedness of the supply correspondence
(the crux): near a price `p` where the producer's problem is uniquely solvable, the
supply stays within a fixed box of `z(p)`. Recession-direction argument. -/
lemma aux_s_supply_locally_bounded {K : ℕ} (Z : Set (Fin K → ℝ))
    (hZclosed : IsClosed Z) (hZconvex : Convex ℝ Z)
    (p : Fin K → ℝ) (hwd : ∃! z, IsProducerSolution Z p z) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, ∀ p' : Fin K → ℝ,
      ∀ hwd' : ∃! z, IsProducerSolution Z p' z,
      Real.sqrt (∑ k, (p' k - p k) ^ 2) < δ₀ →
      ∀ k, |supplyFunction Z p' hwd' k - supplyFunction Z p hwd k| ≤ C := by
  by_contra hcon
  push Not at hcon
  set zstar := supplyFunction Z p hwd with hzstar
  have hzstar_sol : IsProducerSolution Z p zstar := by
    rw [hzstar]; exact supplyFunction_isProducerSolution Z p hwd
  choose pS hwdS hb using (fun n : ℕ => hcon (1/((n:ℝ)+1)) (by positivity) (n:ℝ))
  set zS : ℕ → Fin K → ℝ := fun n => supplyFunction Z (pS n) (hwdS n) with hzS
  have hzS_sol : ∀ n, IsProducerSolution Z (pS n) (zS n) :=
    fun n => supplyFunction_isProducerSolution Z (pS n) (hwdS n)
  have hprice : ∀ n : ℕ, Real.sqrt (∑ k, (pS n k - p k)^2) < 1/((n:ℝ)+1) := fun n => (hb n).1
  have hgap : ∀ n : ℕ, ∃ k, (n:ℝ) < |zS n k - zstar k| := fun n => (hb n).2
  set rS : ℕ → ℝ := fun n => Real.sqrt (∑ k, (zS n k - zstar k)^2) with hrS
  -- rS n > n, so rS n > 0 and rS → ∞
  have hrgt : ∀ n : ℕ, (n:ℝ) < rS n := by
    intro n
    obtain ⟨k, hk⟩ := hgap n
    have hle : |zS n k - zstar k| ≤ rS n := by
      rw [hrS, ← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      exact Finset.single_le_sum (fun j _ => sq_nonneg (zS n j - zstar j)) (Finset.mem_univ k)
    exact lt_of_lt_of_le hk hle
  have hrpos : ∀ n, 0 < rS n := fun n => lt_of_le_of_lt (Nat.cast_nonneg n) (hrgt n)
  have hrto : Tendsto rS atTop atTop :=
    tendsto_atTop_mono (fun n => (hrgt n).le) tendsto_natCast_atTop_atTop
  -- price convergence
  have hpconv : ∀ k, Tendsto (fun n => pS n k) atTop (𝓝 (p k)) := by
    intro k
    refine aux_s_tendsto_of_le _ _ _
      (squeeze_zero (fun n => Real.sqrt_nonneg _) (fun n => (hprice n).le) aux_s_one_div_tendsto)
      (fun n => ?_)
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    exact Finset.single_le_sum (fun j _ => sq_nonneg (pS n j - p j)) (Finset.mem_univ k)
  -- normalized directions
  set dS : ℕ → Fin K → ℝ := fun n k => (zS n k - zstar k) / rS n with hdS
  have hsqsum : ∀ n, (rS n)^2 = ∑ k, (zS n k - zstar k)^2 := by
    intro n; rw [hrS]; exact Real.sq_sqrt (Finset.sum_nonneg (fun k _ => sq_nonneg _))
  have hsumd1 : ∀ n, ∑ k, (dS n k)^2 = 1 := by
    intro n
    have hr2 : (rS n)^2 ≠ 0 := pow_ne_zero 2 (hrpos n).ne'
    simp only [hdS, div_pow]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [← hsqsum n, mul_inv_cancel₀ hr2]
  have hdbound : ∀ n, dS n ∈ Set.univ.pi (fun _ : Fin K => Set.Icc (-1:ℝ) 1) := by
    intro n
    simp only [Set.mem_univ_pi, Set.mem_Icc]
    intro k
    have habs : |dS n k| ≤ 1 := by
      simp only [hdS, abs_div]
      rw [div_le_one (by rw [abs_of_pos (hrpos n)]; exact hrpos n)]
      rw [abs_of_pos (hrpos n)]
      rw [hrS, ← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      exact Finset.single_le_sum (fun j _ => sq_nonneg (zS n j - zstar j)) (Finset.mem_univ k)
    exact abs_le.mp habs
  -- extract convergent subsequence of directions
  obtain ⟨dd, -, φ, hφ, hddtend⟩ :=
    aux_box_subseq _ (isCompact_univ_pi (fun _ => isCompact_Icc)) dS
      (Eventually.of_forall hdbound)
  have hddcoord : ∀ k, Tendsto (fun j => dS (φ j) k) atTop (𝓝 (dd k)) :=
    fun k => tendsto_pi_nhds.mp hddtend k
  -- ∑ dd² = 1
  have hsumdd : ∑ k, (dd k)^2 = 1 := by
    have htend : Tendsto (fun j => ∑ k, (dS (φ j) k)^2) atTop (𝓝 (∑ k, (dd k)^2)) := by
      apply tendsto_finsetSum; intro k _; exact (hddcoord k).pow 2
    have hconst : Tendsto (fun j => ∑ k, (dS (φ j) k)^2) atTop (𝓝 1) := by
      simp only [hsumd1]; exact tendsto_const_nhds
    exact tendsto_nhds_unique htend hconst
  -- recession ray: zstar + t·dd ∈ Z for t ≥ 0
  have hray : ∀ t : ℝ, 0 ≤ t → (fun k => zstar k + t * dd k) ∈ Z := by
    intro t ht
    have hwtend : Tendsto (fun j => fun k => zstar k + t * dS (φ j) k) atTop
        (𝓝 (fun k => zstar k + t * dd k)) := by
      apply tendsto_pi_nhds.mpr; intro k
      exact tendsto_const_nhds.add ((hddcoord k).const_mul t)
    have hev : ∀ᶠ j in atTop, (fun k => zstar k + t * dS (φ j) k) ∈ Z := by
      have hrge : ∀ᶠ j in atTop, t ≤ rS (φ j) :=
        (hrto.comp hφ.tendsto_atTop).eventually_ge_atTop t
      filter_upwards [hrge] with j hj
      have hrp : 0 < rS (φ j) := hrpos (φ j)
      have hconv : (fun k => zstar k + t * dS (φ j) k)
          = (1 - t / rS (φ j)) • zstar + (t / rS (φ j)) • zS (φ j) := by
        funext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdS]
        field_simp
        ring
      rw [hconv]
      refine hZconvex hzstar_sol.1 (hzS_sol (φ j)).1 ?_ ?_ (by ring)
      · rw [sub_nonneg, div_le_one hrp]; exact hj
      · positivity
    exact hZclosed.mem_of_tendsto hwtend hev
  -- p·dd ≥ 0
  have hpd_ge : 0 ≤ ∑ k, p k * dd k := by
    have hnn : ∀ n, 0 ≤ ∑ k, pS n k * dS n k := by
      intro n
      have hopt := (hzS_sol n).2 zstar hzstar_sol.1
      have hstep : ∑ k, pS n k * dS n k
          = (∑ k, pS n k * (zS n k - zstar k)) / rS n := by
        rw [div_eq_mul_inv, Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _
        simp only [hdS]; ring
      rw [hstep]
      apply div_nonneg _ (hrpos n).le
      have hexp : ∑ k, pS n k * (zS n k - zstar k)
          = (∑ k, pS n k * zS n k) - (∑ k, pS n k * zstar k) := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro k _; ring
      rw [hexp]; linarith [hopt]
    have htend : Tendsto (fun j => ∑ k, pS (φ j) k * dS (φ j) k) atTop
        (𝓝 (∑ k, p k * dd k)) := by
      apply tendsto_finsetSum; intro k _
      exact ((hpconv k).comp hφ.tendsto_atTop).mul (hddcoord k)
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend (fun j => hnn (φ j))
  -- p·dd ≤ 0
  have hzstar_d_mem : (fun k => zstar k + 1 * dd k) ∈ Z := hray 1 (by norm_num)
  have hpd_le : ∑ k, p k * dd k ≤ 0 := by
    have hopt := hzstar_sol.2 (fun k => zstar k + 1 * dd k) hzstar_d_mem
    have hexp : ∑ k, p k * (zstar k + 1 * dd k)
        = (∑ k, p k * zstar k) + ∑ k, p k * dd k := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro k _; ring
    rw [hexp] at hopt
    linarith
  have hpd0 : ∑ k, p k * dd k = 0 := le_antisymm hpd_le hpd_ge
  -- zstar + dd is a producer solution at p
  have hsol' : IsProducerSolution Z p (fun k => zstar k + 1 * dd k) := by
    refine ⟨hzstar_d_mem, ?_⟩
    intro z' hz'
    have hval : ∑ k, p k * (zstar k + 1 * dd k) = ∑ k, p k * zstar k := by
      have hexp : ∑ k, p k * (zstar k + 1 * dd k)
          = (∑ k, p k * zstar k) + ∑ k, p k * dd k := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro k _; ring
      rw [hexp, hpd0, add_zero]
    rw [hval]
    exact hzstar_sol.2 z' hz'
  -- uniqueness forces dd = 0, contradicting ∑ dd² = 1
  have hEq : (fun k => zstar k + 1 * dd k) = zstar := by
    have h := supplyFunction_unique Z p hwd hsol'
    rwa [← hzstar] at h
  have hd0 : ∀ k, dd k = 0 := by
    intro k
    have h := congrFun hEq k
    simp only [one_mul] at h
    linarith
  have hsum0 : ∑ k, (dd k)^2 = 0 := by
    apply Finset.sum_eq_zero; intro k _; rw [hd0 k]; ring
  linarith [hsumdd, hsum0]

/-- **Property 2 — the supply function is continuous** (Rubinstein, printed p. 92):
*"z is continuous"* — the supply function `z` is continuous in the price vector `p`,
relative to its domain of definition: for a base price `p` where the producer's
problem has a unique solution (`hwd`) and every `ε > 0`, there is a `δ > 0` such that
every price `p′` **at which `z` is also defined** (`hwd′`) and within Euclidean
distance `δ` of `p` has `z(p′)` within Euclidean distance `ε` of `z(p)`, distances
written out as `Real.sqrt (∑ (·)²)` (no topology/metric instance on any carrier).

**The technology carries the book's own producer-section structure** (`hZclosed`,
`hZconvex`, `_hZbdd`). Unlike properties 1 and 3 — algebraic identities that hold for
an *arbitrary* `Z` — continuity genuinely rests on the regularity the book imposes on
the profit-maximizing producer's choice set *in this section*: printed p. 91,
*"the existence of a unique solution … requires … that Z be bounded from above (there
is some bound B such that B ≥ zₖ for any z ∈ Z) and that Z be strictly convex"*, and
printed p. 92, *"Structure (i.e., continuity and convexity) is imposed on the
profit-maximizing producer's choice set."* These render as:

* `hZclosed : IsClosed Z` — the book's *"continuity … imposed on the choice set"* (a
  set's "continuity" is closedness); the exact rendering L06-D6 (`Technology.lean`)
  fixes for the book's technology assumption 4.
* `hZconvex : Convex ℝ Z` — the book's *"convexity … imposed on the choice set"*; the
  L06-D6 rendering of assumption 5. Plain `Convex`, **not** `StrictConvex`: strict
  convexity's role in the book is to *force* a unique maximizer, and that uniqueness
  is already carried here by the `∃!` data (`hwd` / `hwd′`), so `Convex` is the weaker,
  faithful hypothesis (using strict convexity would strengthen beyond what the `∃!`
  guard already supplies).
* `_hZbdd : ∃ B, ∀ z ∈ Z, ∀ k, z k ≤ B` — the book's *"bounded from above"*, verbatim
  (a single scalar bound `B ≥ zₖ` on every coordinate of every feasible plan). Bounded
  **above only** — production plans carry negative input components, so `Z` is
  unbounded below; no compactness / `BddBelow` is added (that would strengthen past the
  book, which says bounded above).

`z` is the registered `supplyFunction` (`L06-D9`); the supply codomain is the raw
`Fin K → ℝ`, so coordinates are `(z p') k` with no `.val`. The per-`p′`
well-definedness `hwd′` on the neighborhood quantifier renders continuity **relative
to the domain** of the partial function `z` (prices are unrestricted here — extractor
flag 5 — so an ambient `∀ p, ∃! z, …` would force `Z` a singleton via the `p = 0`
tie and make the claim near-vacuous; see the section docstring). The book *asserts*
continuity with no proof (extractor flag 4). -/
theorem supplyFunction_continuous {K : ℕ} (Z : Set (Fin K → ℝ))
    (hZclosed : IsClosed Z) (hZconvex : Convex ℝ Z)
    (_hZbdd : ∃ B : ℝ, ∀ z ∈ Z, ∀ k, z k ≤ B)
    (p : Fin K → ℝ) (hwd : ∃! z, IsProducerSolution Z p z) :
    ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ p' : Fin K → ℝ, ∀ hwd' : ∃! z, IsProducerSolution Z p' z,
          Real.sqrt (∑ k, (p' k - p k) ^ 2) < δ →
            Real.sqrt (∑ k, (supplyFunction Z p' hwd' k -
              supplyFunction Z p hwd k) ^ 2) < ε := by
  intro ε hε
  by_contra hcon
  push Not at hcon
  set zstar := supplyFunction Z p hwd with hzstar
  choose pS hwdS hb using (fun n : ℕ => hcon (1/((n:ℝ)+1)) (by positivity))
  set zS : ℕ → Fin K → ℝ := fun n => supplyFunction Z (pS n) (hwdS n) with hzS
  have hprice : ∀ n : ℕ, Real.sqrt (∑ k, (pS n k - p k)^2) < 1/((n:ℝ)+1) := fun n => (hb n).1
  have hgap : ∀ n : ℕ, ε ≤ Real.sqrt (∑ k, (zS n k - zstar k)^2) := fun n => (hb n).2
  have hpconv : ∀ k, Tendsto (fun n => pS n k) atTop (𝓝 (p k)) := by
    intro k
    refine aux_s_tendsto_of_le _ _ _
      (squeeze_zero (fun n => Real.sqrt_nonneg _) (fun n => (hprice n).le) aux_s_one_div_tendsto)
      (fun n => ?_)
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    exact Finset.single_le_sum (fun j _ => sq_nonneg (pS n j - p j)) (Finset.mem_univ k)
  obtain ⟨δ₀, hδ₀, C, hC⟩ := aux_s_supply_locally_bounded Z hZclosed hZconvex p hwd
  set Sbox : Set (Fin K → ℝ) :=
    Set.univ.pi (fun k => Set.Icc (zstar k - C) (zstar k + C)) with hSbox
  have hScompact : IsCompact Sbox := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hSmem : ∀ᶠ n in atTop, zS n ∈ Sbox := by
    have h1 : ∀ᶠ n : ℕ in atTop, 1/((n:ℝ)+1) < δ₀ :=
      aux_s_one_div_tendsto.eventually (isOpen_Iio.mem_nhds hδ₀)
    filter_upwards [h1] with n hn
    have hlt : Real.sqrt (∑ k, (pS n k - p k)^2) < δ₀ := lt_trans (hprice n) hn
    have hbnd : ∀ k, |zS n k - zstar k| ≤ C := hC (pS n) (hwdS n) hlt
    simp only [hSbox, Set.mem_univ_pi, Set.mem_Icc]
    intro k
    have hb2 := abs_le.mp (hbnd k)
    exact ⟨by linarith [hb2.1], by linarith [hb2.2]⟩
  obtain ⟨xhat, -, φ, hφ, hsub⟩ := aux_box_subseq _ hScompact zS hSmem
  have hxsub : ∀ k, Tendsto (fun j => zS (φ j) k) atTop (𝓝 (xhat k)) :=
    fun k => tendsto_pi_nhds.mp hsub k
  have hsolhat : IsProducerSolution Z p xhat :=
    aux_s_lim_isProducerSolution Z hZclosed p (fun j => pS (φ j)) (fun j => zS (φ j)) xhat
      (fun k => (hpconv k).comp hφ.tendsto_atTop)
      (fun j => supplyFunction_isProducerSolution Z (pS (φ j)) (hwdS (φ j)))
      hxsub
  have hxhat_eq : xhat = zstar := by
    have h := supplyFunction_unique Z p hwd hsolhat
    rwa [← hzstar] at h
  have hbd : Tendsto (fun j => Real.sqrt (∑ k, (zS (φ j) k - zstar k)^2)) atTop (𝓝 0) := by
    apply aux_s_dist_tendsto_zero (fun j => zS (φ j)) zstar
    intro k; rw [← hxhat_eq]; exact hxsub k
  obtain ⟨j, hj⟩ := (hbd.eventually (isOpen_Iio.mem_nhds hε)).exists
  exact absurd (hgap (φ j)) (not_le.mpr hj)

/-- **Property 3 — the law of supply (the main inequality)** (Rubinstein, printed
p. 92): *"If z(p) ≠ z(p′), we have: (p − p′)∙[z(p) − z(p′)] = p∙[z(p) − z(p′)] +
p′∙[z(p′) − z(p)] > 0"* — for prices `p, p′` at which the supply is defined, whenever
the two chosen plans differ (`hne : z(p) ≠ z(p′)`), the price change and the supply
change have strictly positive dot product `∑ₖ (pₖ − p′ₖ)(zₖ(p) − zₖ(p′)) > 0`.

`z` is the registered `supplyFunction` (`L06-D9`), codomain raw `Fin K → ℝ` (no
`.val`). Strict (`0 < …`), riding on `hne`: `z(p)` and `z(p′)` are the *unique*
maximizers of `p∙z` and `p′∙z`, so each summand of the book's displayed split
`p∙[z(p) − z(p′)] + p′∙[z(p′) − z(p)]` is strictly positive once the plans differ.
The book contrasts this with the compensated law of demand
(`hicksianDemand_law_of_demand`, which is weak with no distinctness premise): the law
of supply is the strict form for the standard, uniqueness-carrying supply function.
The displayed algebraic split is a proof step, not surfaced as a separate theorem. -/
theorem supplyFunction_law_of_supply {K : ℕ} (Z : Set (Fin K → ℝ))
    (p p' : Fin K → ℝ)
    (hwd : ∃! z, IsProducerSolution Z p z)
    (hwd' : ∃! z, IsProducerSolution Z p' z)
    (hne : supplyFunction Z p hwd ≠ supplyFunction Z p' hwd') :
    0 < ∑ k, (p k - p' k) *
      (supplyFunction Z p hwd k - supplyFunction Z p' hwd' k) := by
  have hAfeas : supplyFunction Z p hwd ∈ Z := (supplyFunction_isProducerSolution Z p hwd).1
  have hBfeas : supplyFunction Z p' hwd' ∈ Z := (supplyFunction_isProducerSolution Z p' hwd').1
  -- `z(p)` uniquely maximizes `p∙·`, `z(p′)` uniquely maximizes `p′∙·`.
  -- `hb1 : ∑ pₖ z(p′)ₖ ≤ ∑ pₖ z(p)ₖ` (z(p′) feasible at p);
  -- `hb2 : ∑ p′ₖ z(p)ₖ ≤ ∑ p′ₖ z(p′)ₖ` (z(p) feasible at p′).
  have hb1 : (∑ k, p k * supplyFunction Z p' hwd' k)
      ≤ (∑ k, p k * supplyFunction Z p hwd k) :=
    (supplyFunction_isProducerSolution Z p hwd).2 _ hBfeas
  have hb2 : (∑ k, p' k * supplyFunction Z p hwd k)
      ≤ (∑ k, p' k * supplyFunction Z p' hwd' k) :=
    (supplyFunction_isProducerSolution Z p' hwd').2 _ hAfeas
  -- Strictness crux: if `∑ pₖ z(p′)ₖ = ∑ pₖ z(p)ₖ` then `z(p′)` also solves `max p∙·`, so
  -- `z(p′) = z(p)` by uniqueness — contradicting `hne`. This consumes the *uniqueness* of
  -- the maximizer (what makes the law of supply strict where the law of demand is weak).
  have hstrict : (∑ k, p k * supplyFunction Z p' hwd' k)
      < (∑ k, p k * supplyFunction Z p hwd k) := by
    refine lt_of_le_of_ne hb1 ?_
    intro heq
    have hBsol : IsProducerSolution Z p (supplyFunction Z p' hwd') := by
      refine ⟨hBfeas, ?_⟩
      intro z' hz'
      have hz := (supplyFunction_isProducerSolution Z p hwd).2 z' hz'
      rw [heq]; exact hz
    exact hne (supplyFunction_unique Z p hwd hBsol).symm
  -- Book's displayed split: `∑ (pₖ − p′ₖ)(z(p)ₖ − z(p′)ₖ) = (∑ p·z(p) − ∑ p·z(p′))
  -- + (∑ p′·z(p′) − ∑ p′·z(p))`; first bracket `> 0` (hstrict), second `≥ 0` (hb2).
  have hexp : ∑ k, (p k - p' k) * (supplyFunction Z p hwd k - supplyFunction Z p' hwd' k)
      = ((∑ k, p k * supplyFunction Z p hwd k) + (∑ k, p' k * supplyFunction Z p' hwd' k))
        - ((∑ k, p k * supplyFunction Z p' hwd' k) + (∑ k, p' k * supplyFunction Z p hwd k)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [hexp]
  linarith

/-- **Property 3 — the law of supply (single-coordinate specialization)**
(Rubinstein, printed p. 92): *"In particular, if (only) the k'th price increases,
then zₖ increases"* — for prices `p, p′` differing only in coordinate `k`, with
`p′ₖ < pₖ` (only the `k`'th price rises) and the chosen plans differing
(`hne : z(p) ≠ z(p′)`, the standing hypothesis of property 3), the `k`'th coordinate
of the supply strictly increases: `zₖ(p′) < zₖ(p)`.

`z` is the registered `supplyFunction` (`L06-D9`), codomain raw `Fin K → ℝ` (no
`.val`). Per extractor flag 3, the strictness is conditional on `hne`: with only
coordinate `k` differing, `z(p) ≠ z(p′)` forces `zₖ(p) ≠ zₖ(p′)`, and the main law
(`supplyFunction_law_of_supply`) pins the sign to `zₖ(p) > zₖ(p′)`; if instead
`z(p) = z(p′)`, `zₖ` is unchanged — so this is not an unconditional strict-increase
claim. The economic reading (output `k` with `zₖ > 0`: supply rises; input `k` with
`zₖ < 0`: demand `−zₖ` falls) is interpretive, carried by this one strict inequality
on `zₖ`. Companion of the dual `hicksianDemand_coord_le_of_price_increase` (weak,
opposite direction). -/
theorem supplyFunction_coord_lt_of_price_increase {K : ℕ} (Z : Set (Fin K → ℝ))
    (p p' : Fin K → ℝ) (k : Fin K) (hpk : p' k < p k)
    (hpj : ∀ j, j ≠ k → p j = p' j)
    (hwd : ∃! z, IsProducerSolution Z p z)
    (hwd' : ∃! z, IsProducerSolution Z p' z)
    (hne : supplyFunction Z p hwd ≠ supplyFunction Z p' hwd') :
    supplyFunction Z p' hwd' k < supplyFunction Z p hwd k := by
  -- Instantiate the main law of supply, then collapse the sum to index `k`:
  -- off-diagonal terms vanish because `pⱼ − p′ⱼ = 0` for `j ≠ k` (`hpj`).
  have hlaw := supplyFunction_law_of_supply Z p p' hwd hwd' hne
  rw [Finset.sum_eq_single k] at hlaw
  · -- hlaw : 0 < (pₖ − p′ₖ) · (z(p)ₖ − z(p′)ₖ); with `pₖ − p′ₖ > 0`, the factor is positive.
    have ha : 0 < p k - p' k := sub_pos.mpr hpk
    have hd : 0 < supplyFunction Z p hwd k - supplyFunction Z p' hwd' k :=
      (mul_pos_iff_of_pos_left ha).mp hlaw
    exact sub_pos.mp hd
  · intro j _ hj
    rw [hpj j hj]; ring
  · intro h; exact absurd (Finset.mem_univ k) h

end Rubinstein.Lecture06
