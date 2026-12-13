/-
Lecture 6 — Properties of the profit function `π(p)` of the profit-maximizing
producer (positive homogeneity, continuity, convexity, Hotelling's lemma, and the
symmetry of the substitution matrix).

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 6 "More Economic Agents", Part III "A Producer",
§ "The Supply Function of the Profit-Maximizing Producer", printed p. 92
(PDF p. 102) — the unlabelled numbered list "And here are some properties of the
profit function", properties 1–5.

The profit function `π(p)` and the supply function `z(p)` are the registered
objects of `L06-D9` (`profitFunction` / `supplyFunction`, `SupplyFunction.lean`):
`π(p) = max_{z∈Z} p∙z` is the attained maximum *value* of the profit-maximizing
producer's problem (defined where that max value exists, carried by the per-price
datum `hex : ∃ y, IsGreatest ((fun z => ∑ k, p k * z k) '' Z) y`), and `z(p)` is the
*unique* maximizing plan (defined where the producer's problem has a unique
solution, carried by `hwd : ∃! z, IsProducerSolution Z p z`). The five properties
are stated about exactly those objects. This is their concept file — split from
`SupplyFunction.lean` (the definition seat, already near the split threshold) per
CLAUDE.md §3.1, exactly as `SupplyProperties.lean` (the supply-side twin, L06-C8)
and `HicksianProperties.lean` (the dual consumer's properties the book itself names
as the analogue) were split off their definition seats.

## The five properties (Rubinstein, printed p. 92)

> "And here are some properties of the profit function:
> 1. `π(λp) = λπ(p)` (follows from `z(λp) = z(p)`).
> 2. `π` is continuous (follows from the continuity of the supply function).
> 3. `π` is convex (for any `p, p′` and `λ`, if `z∗` maximizes `(λp + (1 − λ)p′)∙z`,
>    then `π(λp + (1 − λ)p′) = λp∙z∗ + (1 − λ)p′∙z∗ ≤ λπ(p) + (1 − λ)π(p′)`).
> 4. Hotelling's lemma: For any vector `p∗`, `π(p) ≥ p·z(p∗)` for all `p`.
>    Therefore, the hyperplane `{(p, π) | π = p∙z(p∗)}` is tangent to the graph of
>    the function `π` (`{(p, π) | π = π(p)}`) at the point `(p∗, π(p∗))`. The
>    function `π` is differentiable (see Kreps (2013)) and `dπ/dpk(p∗) = zk(p∗)`.
> 5. From Hotelling's lemma, it follows that if `π` is twice continuously
>    differentiable, then `dzj/dpk(p∗) = dzk/dpj(p∗)`."

## Modeling decisions

**The properties are about the registered `profitFunction` / `supplyFunction`
(`L06-D9`), with the book's standing "where the max value / the unique solution
exists" carried as the per-price data these functions already require.** `π(p)`
carries the max-value-exists datum `hex` per price, `z(p)` the unique-solution
datum `hwd` per price — exactly the definedness presuppositions of `L06-D9`'s
partial functions, instantiated for the finitely many prices each property names,
and (for property 2's continuity) a **per-`p′` `hwd′` / `hex′`** attached to the
neighbourhood quantifier so that `π` is compared only at prices where it is
defined. This follows the choice-extracted in-file idiom of the supply-side twin
`SupplyProperties.lean` (L06-C8) and of the dual consumer's Hicksian properties
`HicksianProperties.lean` (L06-C6), the analogues the book names. These are the
book's own domain conditions instantiated, never a result disguised as a premise:
every conclusion below is an equation / inequality / continuity / tangency /
gradient / symmetry assertion about `π` and `z`, not a well-definedness claim.

**Prices unrestricted over `Fin K → ℝ` (extractor flag F4).** The passage places no
positivity on `p, p′, p∗`; `π(p)` and `z(p)` are `L06-D9`'s functions on the full
price space. No `p ≫ 0` is added — the strict-positive restriction appears only
later (input prices in the cost function), not here. This matches the supply-side
twin `SupplyProperties.lean`.

**Technology structure — imposed on continuity (property 2) only.** For the
*algebraic* properties 1, 3, 4a, 4b (and 4c/5, which carry differentiability as data),
`Z` is `L06-D6`'s / `L06-D9`'s bare `Set (Fin K → ℝ)`: none of p. 89's five menu
assumptions (`0 ∈ Z`, `NoFreeLunch`, `FreeDisposal`, `IsClosed`, `Convex`) is imposed,
nor the p. 91 `e.g.` remark's conditions — these identities / inequalities / tangency
hold for an arbitrary technology, so imposing structure would silently strengthen
(flag F4). Property **2 (continuity) is the exception**: like the supply-side twin
`supplyFunction_continuous` (L06-C8), it genuinely rests on the regularity the book
imposes on the profit-maximizing producer's choice set *in this section* — p. 91 "the
existence of a unique solution … requires … that Z be bounded from above … and that Z
be strictly convex", and p. 92 "Structure (i.e., continuity and convexity) is imposed
on the … choice set". So `profitFunction_continuous` alone carries `IsClosed Z` +
`Convex ℝ Z` (the L06-D6 renderings of assumptions 4/5) + bounded-above
(`∃ B, ∀ z ∈ Z, ∀ k, z k ≤ B`, the p. 91 clause verbatim). Plain `Convex` not
`StrictConvex` (strict convexity's uniqueness role is carried by the `∃!` data) and
bounded **above only** (plans carry negative input components — `Z` unbounded below):
no compactness / strict convexity past the book. The definedness the other properties
need is exactly what the `hex` / `hwd` data carry.

**Dot products written out as finite `∑` (playbook A2).** `p∙z = ∑ₖ pₖ zₖ` — the
`IsProducerSolution` / `profitFunction` convention; no `Matrix` / `EuclideanSpace` /
inner-product object, no typeclass on the plan carrier `Fin K → ℝ`. The supply
codomain is the **raw** `Fin K → ℝ` (negative input components allowed), so
coordinates are `(z(p)) k` with **no** `.val` (contrast the Hicksian / demand
precedents on `↥(nonnegOrthant K)`), matching the supply-side twin.

**Property 1 — the inferred `λ > 0` (extractor flag F1).** The book writes
`π(λp) = λπ(p)` with `λ` unrestricted, but its own justification annotates it
"follows from `z(λp) = z(p)`", the supply-side homogeneity of degree zero that holds
only for positive scaling (`λ = 0` makes every plan a maximizer; `λ < 0` turns max
into min, so `π(λp) = λ·min ≠ λ·max`). `hlam : 0 < lam` surfaces that inferred
positive-scaling domain — positive homogeneity of degree one — exactly as the
supply-side twin `supplyFunction_scale_invariant` (L06-C8) and the dual consumer's
`expenditure_scale_linear` (L06-C6) carry `0 < lam`. The equation names two problems,
so two `hex` data — at `p` and at `λp` — are carried; the one at `λp` is the
definedness datum "`π(λp)` is defined", without which the term `π(λp)` cannot be
written (the `expenditure_scale_linear` precedent), not laundering.

**Property 2 — continuity, explicit Euclidean ε–δ, re-scoped to the book's own
producer-section structure (extractor flag F2 / the book's "follows from the
continuity of the supply function", no self-contained proof).** "`π` is continuous" is
read as continuity of `π` as a function of the price vector `p`, **relative to its
domain of definition** — the prices where the producer's problem is uniquely solvable
(`π` a partial function, so continuity can only mean relative to that domain). Explicit
ε–δ with the price distance written out as Euclidean `Real.sqrt (∑ (·)²)` and the
(real-valued) profit gap as `|·|`, with **no** topology / metric typeclass on any
carrier (playbook A2/A3) — the supply-side `supplyFunction_continuous` (L06-C8) idiom.
Like that twin, it carries the book's producer-section structure on the choice set —
`IsClosed Z` + `Convex ℝ Z` + bounded-above (see the "Technology structure" note
above); the too-weak arbitrary-`Z` Wave-1 statement was refuted by a bounded-above
counterexample and is re-scoped here (the L06-C8 property-2 discipline). The book's own
justification — *"follows from the continuity of the supply function"* — is the
derivation route (π(p) = p∙z(p) at the unique maximizer, with `z` continuous by
L06-C8), so the domain data are the **unique-solution** `hwd` / `hwd′` (the section's
standing "when the producer's problem has a unique solution"), carried *per point
compared* — a `hwd` at the base `p` and a **per-`p′` `hwd′`** on the neighbourhood
quantifier (so the comparison is only at prices where `z`/`π` are defined; an ambient
`∀ p, ∃! z` would force `Z` a singleton via the `p = 0` tie, near-vacuous under
unrestricted prices) — together with `hex` / `hex′` (the definedness of the
`profitFunction` symbol, derivable from `hwd` / `hwd′`, carried denotationally to name
`π(p)` / `π(p′)`, the dual-datum pattern of 4b's `hwdstar` + `hexstar`).

**Property 3 — convexity, the explicit inequality at the combined point, NOT
Mathlib `ConvexOn` (extractor flag F2, the `λ ∈ [0,1]` range).** The book states it
with proof: for any `p, p′, λ`, `π(λp + (1−λ)p′) ≤ λπ(p) + (1−λ)π(p′)`. Rendered as
the explicit inequality at the combined point (the `expenditure_concave` (L06-C6) /
`budgetIndirectPreference_quasiconvex` (L06-C4) idiom), the sign mirror of
`expenditure_concave`'s concavity `≥`. **Deliberately not** Mathlib's `ConvexOn`,
whose first conjunct `Convex ℝ s` asserts the price *domain* is a convex set — a
condition the book's "convex function" claim does **not** state (and which would
silently strengthen it, CLAUDE.md §2.5; the same seam `expenditure_concave` refused
`ConcaveOn` for), compounded by `π` being a *partial* function with no single total
`f : (Fin K → ℝ) → ℝ` to feed `ConvexOn`. The book's own proof (its displayed
equality `π(λp + (1−λ)p′) = λp∙z∗ + (1−λ)p′∙z∗` at the combined maximizer `z∗`) needs
`λ ≥ 0` and `1 − λ ≥ 0`, so `λ ∈ [0,1]` (flag F2). The combined-price definedness is
carried as `hexc`; `z∗` is **not** surfaced as a premise (it is the argmax at the
combined price, a proof step) — carrying it would launder the "`z∗` maximizes" step,
so `expenditure_concave`'s premise-free-of-argmax shape is followed.

**Property 4 — Hotelling's lemma, split into three theorems** (the extractor's
scope call F5, each hypothesis footprint kept visible; the elementary parts 4a/4b
stand independently of the cited differentiability 4c):

* `profitFunction_ge_supply_dot` (4a — the supporting inequality) — `p∙z(p∗) ≤ π(p)`
  for every `p, p∗`. Elementary: `z(p∗) ∈ Z` (feasibility, from
  `supplyFunction_isProducerSolution`), so `p∙z(p∗)` is one feasible value of the max
  defining `π(p)` (`profitFunction_isGreatest`). The mirror of the dual consumer's
  `expenditure_le_cost_hicksianDemand` (L06-C6, `e(p,z) ≤ p·h(p′,z)`).

* `profitFunction_hyperplane_tangent` (4b — tangency of the hyperplane) — "tangent"
  is rendered, exactly as the book's own justification and the
  `expenditure_hyperplane_supporting` (L06-C6, "Dual of Roy's Identity") /
  `roy_hyperplane_supporting` (L06-CL1) precedent, as the **supporting-hyperplane**
  pair (no differentiability): **(i)** `π(p∗) = ∑ₖ p∗ₖ·zₖ(p∗)` — the hyperplane
  `{(p, π) | π = p∙z(p∗)}` passes through the graph of `π` at `(p∗, π(p∗))` (from
  `z(p∗)` being the unique maximizer, so `π(p∗) = p∗∙z(p∗)`); **(ii)** for every `p`
  (where `π(p)` is defined) `∑ₖ pₖ·zₖ(p∗) ≤ π(p)` — the affine map `p ↦ p∙z(p∗)` lies
  weakly below `π` everywhere (property 4a, ∀-quantified). Conjunct (ii) is the
  ∀-quantified 4a, exactly as `expenditure_hyperplane_supporting`'s conjunct (ii) is
  the ∀-quantified 2a — a deliberate, precedented restatement. `hexstar` (the
  definedness of `π(p∗)`) is carried so conjunct (i) can name `π(p∗)`.

* `profitFunction_hotelling_gradient` (4c — the gradient formula) — `∂π/∂pₖ(p∗) =
  zₖ(p∗)`. **Differentiability of `π` is the book's own cited antecedent, NOT proven
  and NOT laundered (extractor flag F3).** The book states "The function `π` is
  differentiable (see Kreps (2013))" — it imports differentiability from an external
  source. It is carried here as a *stated antecedent*: a total function `pi`
  agreeing with the profit function on its domain (`hrep`) together with its
  **elementary gradient field** `g` (`hgrad : HasPriceGradientField pi g`, the ε–δ
  directional-derivative notion of `HasGradientField` (L04-C12) /
  `HasIndirectGradientField` (L06-CL1), **not** Mathlib `fderiv`/`gradient`, so no
  normed / inner-product structure on the price carrier — playbook A2), **and the
  datum `hdef` that `π` is defined on a neighbourhood of `p∗`** (the max value exists
  at every price within some `δ`-ball). `hdef` is part of the very same cited
  antecedent — "`π` differentiable at `p∗`" presupposes `π` defined *near* `p∗`; the
  Wave-1 statement omitted it and was therefore unprovable (`hrep` ties `pi` to `π`
  only where `π` is defined, so without `hdef` the local supporting inequality
  `π(p) ≥ p∙z(p∗)` that pins the gradient cannot be formed near `p∗`). The gradient
  formula `g pstar k = zₖ(p∗)` is the conclusion (to be proven), differentiability
  (with its definedness-neighbourhood) the hypothesis — so it is a genuine antecedent,
  never a laundered premise that would make Hotelling's lemma vacuous (F3, CLAUDE.md
  §2.5). `hrep` ties `pi` to the actual profit function (without it `g` would be the
  gradient of an arbitrary function and the equation false / vacuous), the
  `roy_identity` (L06-CL1) `hrep` role.

**Property 5 — symmetry of the substitution matrix, conditional on `π ∈ C²`, rendered
via Mathlib's `ContDiff ℝ 2` (extractor flag F3, the C² antecedent).** The book: "if
`π` is twice continuously differentiable, then `∂zⱼ/∂pₖ(p∗) = ∂zₖ/∂pⱼ(p∗)`" — following
from Hotelling (4c: `zₖ = ∂π/∂pₖ`), so `∂zⱼ/∂pₖ = ∂²π/∂pₖ∂pⱼ` is symmetric by equality
of mixed partials (Schwarz / Clairaut) for a `C²` function. **The book's own antecedent
"twice continuously differentiable" is rendered verbatim as `hpi : ContDiff ℝ 2 pi`** —
a deliberate modeling shift from 4c's elementary `HasPriceGradientField` (surfaced for
gate (a)): the symmetry conclusion *is* Clairaut, whose only reachable proof is
Mathlib's (`ContDiffAt.isSymmSndFDerivAt`), stated for the Fréchet second derivative;
an elementary directional-derivative Clairaut is a large analytic kernel with no
project precedent (the Wave-1 elementary rendering was therefore unprovable). The two
data:

* `pi`, `hrep` — as in 4c: `pi` the profit function of prices, **tied to `π` by
  `hrep`** so `∂π/∂pⱼ = zⱼ` (Hotelling) and the second partials are the entries of the
  *substitution matrix* `∂z/∂p`, not of an arbitrary `C²` function (the `roy_identity`
  representation-clause role; `hrep` is the economic identification, load-bearing for
  *meaning*, unused by the Clairaut proof — hence the leading `_`);
* `hpi : ContDiff ℝ 2 pi` — "`π` is **twice continuously** differentiable", the
  Schwarz / Clairaut antecedent (the "continuously" is load-bearing — without it mixed
  partials need not commute), the book's own `C²`.

`ContDiff ℝ 2` uses the **ambient** normed structure on the concrete `Fin K → ℝ` (its
canonical Pi norm — an inferred instance on a concrete type, **not** a `[…]` binder
added to an abstract carrier, so no red-line-6 weakening; the same ambient-instance
status as property-2's `IsClosed` / `Convex`). The conclusion is
`∂zⱼ/∂pₖ(p∗) = ∂zₖ/∂pⱼ(p∗)`, spelled out via `fderiv`: with
`zⱼ = ∂π/∂pⱼ = fderiv ℝ pi · (Pi.single j 1)`,
`fderiv ℝ (fun p => fderiv ℝ pi p (Pi.single j 1)) pstar (Pi.single k 1) = ∂zⱼ/∂pₖ(p∗)`,
equal to its `(k, j)`-swap — the symmetry of the substitution matrix. [FLAGGED for
gate (a): the modeling shift from the elementary `HasPriceGradientField` (4c) to
Mathlib `ContDiff ℝ 2` / `fderiv` for property 5; the *hypothesis* — `π` twice
continuously differentiable — is the book's own explicit condition, FAITHFUL.]

Import narrowly (CLAUDE.md §3.4): `Rubinstein.Lecture06.SupplyFunction` supplies
`profitFunction` / `supplyFunction` / `IsProducerSolution` and their accessors (and,
transitively, the finite sum `∑ k, …` and `IsGreatest`); `Rubinstein.Lecture06.SupplyProperties`
supplies `supplyFunction_continuous` for property 2's derivation route (the book's own
"follows from the continuity of the supply function" — no import cycle, `SupplyProperties`
is a sink-adjacent sibling that does not import this file);
`Mathlib.Analysis.Real.Sqrt` supplies `Real.sqrt` for properties 2/4c's explicit
Euclidean distances; `Mathlib.Analysis.Convex.Basic` supplies `Convex ℝ Z` for property
2's technology structure; `Mathlib.Analysis.Calculus.FDeriv.Symmetric` supplies
`ContDiff` / `fderiv` / `IsSymmSndFDerivAt` (and the ambient normed structure on
`Fin K → ℝ`) for property 5; `Rubinstein.Lecture06.QuotientLimit` supplies
`aux_quotient_limit_zero_of_nonneg`, used in `profitFunction_hotelling_gradient`.
This file is a sink (nothing imports it); dependencies run
one way (CLAUDE.md §3.3).
-/
import Rubinstein.Lecture06.QuotientLimit
import Rubinstein.Lecture06.SupplyFunction
import Rubinstein.Lecture06.SupplyProperties
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace Rubinstein.Lecture06

/-- **Property 1 — positive homogeneity of degree one in prices** (Rubinstein,
printed p. 92): *"π(λp) = λπ(p)"* — for every technology `Z`, price vector `p`, and
scalar `λ > 0` (the inferred positive-scaling range; see the section docstring and
extractor flag F1), the profit at prices `λp` is `λ` times the profit at prices `p`.

`π` is the registered `profitFunction` (`L06-D9`). The two `hex` data are the book's
"where the max value exists" at the two problems the equation names — the one at `λp`
(`hexlam`) is the definedness datum "`π(λp)` is defined", carried so the statement can
name `π(λp)` (the `expenditure_scale_linear` (L06-C6) precedent). The book's
justification — "follows from `z(λp) = z(p)`", the supply-side homogeneity of degree
zero — is valid exactly for `λ > 0` (the supply-twin `supplyFunction_scale_invariant`,
L06-C8, carries the same `0 < lam`). -/
theorem profitFunction_scale_hom {K : ℕ} (Z : Set (Fin K → ℝ))
    (p : Fin K → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hex : ∃ y, IsGreatest ((fun z => ∑ k, p k * z k) '' Z) y)
    (hexlam : ∃ y, IsGreatest ((fun z => ∑ k, lam * p k * z k) '' Z) y) :
    profitFunction Z (fun k => lam * p k) hexlam = lam * profitFunction Z p hex := by
  -- `λ·π(p)` is the attained maximum of the scaled profit image, so it *is* `π(λp)`.
  have hbase := profitFunction_isGreatest Z p hex
  have hgreat : IsGreatest ((fun z => ∑ k, lam * p k * z k) '' Z)
      (lam * profitFunction Z p hex) := by
    constructor
    · -- Membership: the `p`-maximizer `z₀` attains `λ·π(p)` at the scaled prices.
      obtain ⟨z₀, hz₀Z, hz₀eq⟩ := hbase.1
      have hz₀eq' : ∑ k, p k * z₀ k = profitFunction Z p hex := hz₀eq
      refine ⟨z₀, hz₀Z, ?_⟩
      change ∑ k, lam * p k * z₀ k = lam * profitFunction Z p hex
      have hsum : ∑ k, lam * p k * z₀ k = lam * ∑ k, p k * z₀ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
      rw [hsum, hz₀eq']
    · -- Upper bound: every scaled profit `λ·(p∙z')` is `≤ λ·π(p)` (`λ ≥ 0`).
      rintro w ⟨z', hz'Z, rfl⟩
      change ∑ k, lam * p k * z' k ≤ lam * profitFunction Z p hex
      have hle : ∑ k, p k * z' k ≤ profitFunction Z p hex := hbase.2 ⟨z', hz'Z, rfl⟩
      have hsum : ∑ k, lam * p k * z' k = lam * ∑ k, p k * z' k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
      rw [hsum]
      exact mul_le_mul_of_nonneg_left hle hlam.le
  exact (profitFunction_unique Z (fun k => lam * p k) hexlam hgreat).symm

/-- (Internal helper, not a book item — CLAUDE.md §2.8.) The profit function equals the
dot product of the price with its own supply plan: `π(q) = ∑ₖ qₖ zₖ(q)`. The supply
`z(q)` is the unique maximizer (`supplyFunction_isProducerSolution`), so its profit
`∑ qₖ z(q)ₖ` is the greatest element of the profit image, hence *is* `π(q)`
(`profitFunction_unique`). Re-derived directly from the `L06-D9` API (the body of
property 4b conjunct (i)) so properties 2 and 4c need not cite the later property 4b. -/
lemma aux_profit_eq_supply_dot {K : ℕ} (Z : Set (Fin K → ℝ)) (q : Fin K → ℝ)
    (hwd : ∃! z, IsProducerSolution Z q z)
    (hex : ∃ y, IsGreatest ((fun z => ∑ k, q k * z k) '' Z) y) :
    profitFunction Z q hex = ∑ k, q k * supplyFunction Z q hwd k := by
  have hsol := supplyFunction_isProducerSolution Z q hwd
  have hg : IsGreatest ((fun z => ∑ k, q k * z k) '' Z)
      (∑ k, q k * supplyFunction Z q hwd k) := by
    constructor
    · exact ⟨supplyFunction Z q hwd, hsol.1, rfl⟩
    · rintro w ⟨z', hz'Z, rfl⟩
      exact hsol.2 z' hz'Z
  exact (profitFunction_unique Z q hex hg).symm

/-- (Internal helper, not a book item — CLAUDE.md §2.8.) The absolute-value Cauchy–Schwarz
inequality on `Fin K → ℝ` written in raw sqrt form:
`|∑ₖ aₖ bₖ| ≤ √(∑ aₖ²) · √(∑ bₖ²)`. Assembled from Mathlib's one-sided
`Real.sum_mul_le_sqrt_mul_sqrt` applied to `(a, b)` and to `(−a, b)` (the RHS is unchanged
since `(−aₖ)² = aₖ²`), then `abs_le`. No typeclass on the carrier (playbook A2). -/
lemma aux_abs_sum_mul_le_sqrt {K : ℕ} (a b : Fin K → ℝ) :
    |∑ i, a i * b i| ≤ Real.sqrt (∑ i, (a i) ^ 2) * Real.sqrt (∑ i, (b i) ^ 2) := by
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => -a i) b
  have hneg : ∑ i, (-a i) * b i = -∑ i, a i * b i := by
    simp only [neg_mul]
    rw [Finset.sum_neg_distrib]
  have hsq : ∑ i, (-a i) ^ 2 = ∑ i, (a i) ^ 2 := by
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hneg, hsq] at h2
  rw [abs_le]
  exact ⟨by linarith [h2], h1⟩

/-- (Internal helper, not a book item — CLAUDE.md §2.8.) The `L²` (Minkowski) triangle
inequality on `Fin K → ℝ` in raw sqrt form:
`√(∑ (aₖ + bₖ)²) ≤ √(∑ aₖ²) + √(∑ bₖ²)`. Assembled by expanding
`∑ (aₖ + bₖ)² = ∑ aₖ² + 2 ∑ aₖ bₖ + ∑ bₖ²`, bounding the cross term by Cauchy–Schwarz
(`Real.sum_mul_le_sqrt_mul_sqrt`) so that `∑ (aₖ+bₖ)² ≤ (√(∑a²)+√(∑b²))²`, then
`Real.sqrt_le_sqrt` + `Real.sqrt_sq`. No typeclass on the carrier (playbook A2). -/
lemma aux_sqrt_sum_add_le {K : ℕ} (a b : Fin K → ℝ) :
    Real.sqrt (∑ i, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i, (a i) ^ 2) + Real.sqrt (∑ i, (b i) ^ 2) := by
  have hA : 0 ≤ ∑ i, (a i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hB : 0 ≤ ∑ i, (b i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hAsq : Real.sqrt (∑ i, (a i) ^ 2) ^ 2 = ∑ i, (a i) ^ 2 := Real.sq_sqrt hA
  have hBsq : Real.sqrt (∑ i, (b i) ^ 2) ^ 2 = ∑ i, (b i) ^ 2 := Real.sq_sqrt hB
  have hCS : ∑ i, a i * b i ≤ Real.sqrt (∑ i, (a i) ^ 2) * Real.sqrt (∑ i, (b i) ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b
  have hexp : ∑ i, (a i + b i) ^ 2
      = ∑ i, (a i) ^ 2 + 2 * (∑ i, a i * b i) + ∑ i, (b i) ^ 2 := by
    have hpt : ∀ i, (a i + b i) ^ 2 = (a i) ^ 2 + 2 * (a i * b i) + (b i) ^ 2 :=
      fun i => by ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hRHSnonneg : 0 ≤ Real.sqrt (∑ i, (a i) ^ 2) + Real.sqrt (∑ i, (b i) ^ 2) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have key : ∑ i, (a i + b i) ^ 2
      ≤ (Real.sqrt (∑ i, (a i) ^ 2) + Real.sqrt (∑ i, (b i) ^ 2)) ^ 2 := by
    rw [hexp]; nlinarith [hCS, hAsq, hBsq]
  calc Real.sqrt (∑ i, (a i + b i) ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑ i, (a i) ^ 2) + Real.sqrt (∑ i, (b i) ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt key
    _ = Real.sqrt (∑ i, (a i) ^ 2) + Real.sqrt (∑ i, (b i) ^ 2) := Real.sqrt_sq hRHSnonneg

/-- **Property 2 — the profit function is continuous** (Rubinstein, printed p. 92):
*"π is continuous (follows from the continuity of the supply function)"* — the profit
function `π` is continuous in the price vector `p`, relative to its domain of
definition: for a base price `p` where the producer's problem is uniquely solvable
(`hwd`) and the max value exists (`hex`), and every `ε > 0`, there is a `δ > 0` such
that every price `p′` **at which the producer's problem is also uniquely solvable
(`hwd′`) and `π` is defined (`hex′`)** and within Euclidean distance `δ` of `p` has
`π(p′)` within `ε` of `π(p)` (the profit gap `|π(p′) − π(p)|`, real-valued), the price
distance written out as `Real.sqrt (∑ (·)²)` (no topology / metric instance on any
carrier).

**The technology carries the book's own producer-section structure** (`hZclosed`,
`hZconvex`, `_hZbdd`) — exactly as the supply-side twin `supplyFunction_continuous`
(L06-C8) does. Unlike properties 1 and 3 — algebraic identities that hold for an
*arbitrary* `Z` — continuity genuinely rests on the regularity the book imposes on the
profit-maximizing producer's choice set *in this section*: printed p. 91, *"the
existence of a unique solution … requires … that Z be bounded from above … and that Z
be strictly convex"*, and printed p. 92, *"Structure (i.e., continuity and convexity)
is imposed on the … choice set"*. These render as `IsClosed Z` (the "continuity" of
the set = closedness, the L06-D6 rendering of technology assumption 4), `Convex ℝ Z`
(the "convexity" of the set, L06-D6 assumption 5 — **plain `Convex`, not `StrictConvex`**:
strict convexity's uniqueness role is carried by the `∃!` data, so `Convex` is the
weaker faithful hypothesis), and `_hZbdd : ∃ B, ∀ z ∈ Z, ∀ k, z k ≤ B` (the p. 91
*"bounded from above"* verbatim — bounded **above only**, since production plans carry
negative input components, so no compactness is added past the book).

`π` is the registered `profitFunction` (`L06-D9`); the book's own justification —
*"follows from the continuity of the supply function"* — is the derivation route: with
`z` continuous (L06-C8 `supplyFunction_continuous`, under these same structural data)
and `π(p) = p∙z(p)` at the unique maximizer, `p ↦ p∙z(p)` is continuous. So the
domain data are the **unique-solution** `hwd` / `hwd′` (the section's standing
"when the producer's problem has a unique solution", the domain of `z`), together with
`hex` / `hex′` (the definedness of the `profitFunction` symbol — derivable from
`hwd` / `hwd′`, carried denotationally to name `π(p)` / `π(p′)`, the dual-datum pattern
of `profitFunction_hyperplane_tangent` (4b), which carries both `hwdstar` and `hexstar`
for the same price). The per-`p′` `hwd′` / `hex′` on the neighbourhood quantifier
renders continuity **relative to the domain** of the partial functions (prices are
unrestricted — extractor flag F4 — so an ambient `∀ p, ∃! z, …` would force `Z` a
singleton via the `p = 0` tie and make the claim near-vacuous; the
`supplyFunction_continuous` treatment). The book *asserts* continuity with no
self-contained proof (flag F2). -/
theorem profitFunction_continuous {K : ℕ} (Z : Set (Fin K → ℝ))
    (hZclosed : IsClosed Z) (hZconvex : Convex ℝ Z)
    (_hZbdd : ∃ B : ℝ, ∀ z ∈ Z, ∀ k, z k ≤ B)
    (p : Fin K → ℝ) (hwd : ∃! z, IsProducerSolution Z p z)
    (hex : ∃ y, IsGreatest ((fun z => ∑ k, p k * z k) '' Z) y) :
    ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ p' : Fin K → ℝ,
          ∀ hwd' : ∃! z, IsProducerSolution Z p' z,
          ∀ hex' : ∃ y, IsGreatest ((fun z => ∑ k, p' k * z k) '' Z) y,
            Real.sqrt (∑ k, (p' k - p k) ^ 2) < δ →
              |profitFunction Z p' hex' - profitFunction Z p hex| < ε := by
  intro ε hε
  -- Norms `‖·‖ = √(∑ ·²)`; the base price/supply norms and the target box radius `M`.
  set Np := Real.sqrt (∑ k, (p k) ^ 2) with hNpdef
  have hNp : 0 ≤ Np := Real.sqrt_nonneg _
  have hNp1 : (0 : ℝ) < Np + 1 := by linarith
  set Nzp := Real.sqrt (∑ k, (supplyFunction Z p hwd k) ^ 2) with hNzpdef
  have hNzp : 0 ≤ Nzp := Real.sqrt_nonneg _
  set M := Nzp + 1 with hMdef
  have hM : (0 : ℝ) < M := by rw [hMdef]; linarith
  -- Continuity of the supply function furnishes `δ₁` for the tolerance `ε₁`.
  set ε₁ := min 1 (ε / (2 * (Np + 1))) with hε₁def
  have hε₁pos : 0 < ε₁ := lt_min one_pos (div_pos hε (by positivity))
  have hε₁1 : ε₁ ≤ 1 := min_le_left _ _
  have hε₁2 : ε₁ ≤ ε / (2 * (Np + 1)) := min_le_right _ _
  obtain ⟨δ₁, hδ₁pos, hδ₁spec⟩ :=
    supplyFunction_continuous Z hZclosed hZconvex _hZbdd p hwd ε₁ hε₁pos
  refine ⟨min δ₁ (ε / (2 * M)), lt_min hδ₁pos (div_pos hε (by positivity)), ?_⟩
  intro p' hwd' hex' hdist
  set dp := Real.sqrt (∑ k, (p' k - p k) ^ 2) with hdpdef
  have hdp_lt_δ₁ : dp < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdp_lt_δ : dp < ε / (2 * M) := lt_of_lt_of_le hdist (min_le_right _ _)
  have hdz : Real.sqrt (∑ k, (supplyFunction Z p' hwd' k - supplyFunction Z p hwd k) ^ 2) < ε₁ :=
    hδ₁spec p' hwd' hdp_lt_δ₁
  set dz := Real.sqrt (∑ k, (supplyFunction Z p' hwd' k - supplyFunction Z p hwd k) ^ 2)
    with hdzdef
  -- The book's route: `π(q) = q ∙ z(q)`, so both profits become dot products.
  have hπp : profitFunction Z p hex = ∑ k, p k * supplyFunction Z p hwd k :=
    aux_profit_eq_supply_dot Z p hwd hex
  have hπp' : profitFunction Z p' hex' = ∑ k, p' k * supplyFunction Z p' hwd' k :=
    aux_profit_eq_supply_dot Z p' hwd' hex'
  rw [hπp, hπp']
  -- `π(p') − π(p) = ∑ (p'−p)ₖ z(p')ₖ + ∑ pₖ (z(p')−z(p))ₖ`.
  have hsplit : (∑ k, p' k * supplyFunction Z p' hwd' k) - (∑ k, p k * supplyFunction Z p hwd k)
      = (∑ k, (p' k - p k) * supplyFunction Z p' hwd' k)
        + (∑ k, p k * (supplyFunction Z p' hwd' k - supplyFunction Z p hwd k)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [hsplit]
  -- `‖z(p')‖ ≤ ‖z(p)‖ + ‖z(p')−z(p)‖ < ‖z(p)‖ + 1 = M` (triangle inequality).
  have hNzp'_le : Real.sqrt (∑ k, (supplyFunction Z p' hwd' k) ^ 2) ≤ M := by
    have hmink := aux_sqrt_sum_add_le (supplyFunction Z p hwd)
      (fun k => supplyFunction Z p' hwd' k - supplyFunction Z p hwd k)
    have hsum_eq : ∑ k, (supplyFunction Z p hwd k
          + (supplyFunction Z p' hwd' k - supplyFunction Z p hwd k)) ^ 2
        = ∑ k, (supplyFunction Z p' hwd' k) ^ 2 := by
      apply Finset.sum_congr rfl; intro k _; ring
    rw [hsum_eq] at hmink
    calc Real.sqrt (∑ k, (supplyFunction Z p' hwd' k) ^ 2)
        ≤ Nzp + dz := hmink
      _ ≤ M := by rw [hMdef]; linarith [hdz, hε₁1]
  -- Term 1: `|∑ (p'−p)ₖ z(p')ₖ| ≤ dp · ‖z(p')‖ ≤ dp · M < δ · M ≤ ε/2` (Cauchy–Schwarz).
  have hT1 : |∑ k, (p' k - p k) * supplyFunction Z p' hwd' k| ≤ dp * M := by
    have hcs := aux_abs_sum_mul_le_sqrt (fun k => p' k - p k) (supplyFunction Z p' hwd')
    calc |∑ k, (p' k - p k) * supplyFunction Z p' hwd' k|
        ≤ dp * Real.sqrt (∑ k, (supplyFunction Z p' hwd' k) ^ 2) := hcs
      _ ≤ dp * M := mul_le_mul_of_nonneg_left hNzp'_le (Real.sqrt_nonneg _)
  have hT1bound : |∑ k, (p' k - p k) * supplyFunction Z p' hwd' k| < ε / 2 := by
    have hstep : dp * M < ε / 2 := by
      have h1 : dp * M < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right hdp_lt_δ hM
      have h2 : (ε / (2 * M)) * M = ε / 2 := by field_simp
      linarith [h1, h2]
    linarith [hT1, hstep]
  -- Term 2: `|∑ pₖ (z(p')−z(p))ₖ| ≤ ‖p‖ · dz ≤ ‖p‖ · ε₁ ≤ ε/2` (Cauchy–Schwarz).
  have hT2 : |∑ k, p k * (supplyFunction Z p' hwd' k - supplyFunction Z p hwd k)| ≤ Np * dz :=
    aux_abs_sum_mul_le_sqrt p (fun k => supplyFunction Z p' hwd' k - supplyFunction Z p hwd k)
  have hT2bound : |∑ k, p k * (supplyFunction Z p' hwd' k - supplyFunction Z p hwd k)| ≤ ε / 2 := by
    have h2 : Np * dz ≤ Np * ε₁ := mul_le_mul_of_nonneg_left hdz.le hNp
    have h3 : Np * ε₁ ≤ ε / 2 := by
      have hle : Np * ε₁ ≤ Np * (ε / (2 * (Np + 1))) := mul_le_mul_of_nonneg_left hε₁2 hNp
      have hratio : Np / (Np + 1) ≤ 1 := by rw [div_le_one hNp1]; linarith
      have heq : Np * (ε / (2 * (Np + 1))) = (Np / (Np + 1)) * (ε / 2) := by field_simp
      have hfin : (Np / (Np + 1)) * (ε / 2) ≤ ε / 2 := by
        calc (Np / (Np + 1)) * (ε / 2) ≤ 1 * (ε / 2) :=
              mul_le_mul_of_nonneg_right hratio (by positivity)
          _ = ε / 2 := one_mul _
      linarith [hle, heq ▸ hfin]
    linarith [hT2, h2, h3]
  -- `|T1 + T2| ≤ |T1| + |T2| < ε/2 + ε/2 = ε`.
  calc |(∑ k, (p' k - p k) * supplyFunction Z p' hwd' k)
        + (∑ k, p k * (supplyFunction Z p' hwd' k - supplyFunction Z p hwd k))|
      ≤ |∑ k, (p' k - p k) * supplyFunction Z p' hwd' k|
        + |∑ k, p k * (supplyFunction Z p' hwd' k - supplyFunction Z p hwd k)| := abs_add_le _ _
    _ < ε := by linarith [hT1bound, hT2bound]

/-- **Property 3 — the profit function is convex in prices** (Rubinstein, printed
p. 92): *"π is convex … π(λp + (1 − λ)p′) = λp∙z∗ + (1 − λ)p′∙z∗ ≤ λπ(p) + (1 −
λ)π(p′)"* — for every technology `Z`, price vectors `p₁, p₂`, and `λ ∈ [0, 1]` (the
inferred range of the unquantified `λ`; the book's own proof needs `λ ≥ 0` and
`1 − λ ≥ 0`, flag F2), the convexity inequality holds at the combination
`λp₁ + (1 − λ)p₂`.

`π` is the registered `profitFunction` (`L06-D9`). Written as the explicit inequality
at the combined point (the `expenditure_concave` (L06-C6) idiom, sign-mirrored), **not**
Mathlib's `ConvexOn`, whose first conjunct (convexity of the price domain set) the
book's "convex function" claim does not assert (and `π` is a partial function with no
total `f` to feed `ConvexOn`; see the section docstring, the primary drift seam). The
three `hex` data are the definedness of `π` at the three problems the inequality names;
the combined maximizer `z∗` of the book's displayed proof is a proof step, **not**
surfaced as a premise (which would launder it). -/
theorem profitFunction_convex {K : ℕ} (Z : Set (Fin K → ℝ))
    (p1 : Fin K → ℝ) (p2 : Fin K → ℝ)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hex1 : ∃ y, IsGreatest ((fun z => ∑ k, p1 k * z k) '' Z) y)
    (hex2 : ∃ y, IsGreatest ((fun z => ∑ k, p2 k * z k) '' Z) y)
    (hexc : ∃ y, IsGreatest
      ((fun z => ∑ k, (lam * p1 k + (1 - lam) * p2 k) * z k) '' Z) y) :
    profitFunction Z (fun k => lam * p1 k + (1 - lam) * p2 k) hexc ≤
      lam * profitFunction Z p1 hex1 + (1 - lam) * profitFunction Z p2 hex2 := by
  -- Let `z∗` attain the max at the combined price; the book's displayed identity
  -- `π(comb) = λ(p₁∙z∗) + (1−λ)(p₂∙z∗)`, each dot bounded by its own `π`.
  obtain ⟨zs, hzsZ, hzseq⟩ := (profitFunction_isGreatest
    Z (fun k => lam * p1 k + (1 - lam) * p2 k) hexc).1
  have hsplit : ∑ k, (lam * p1 k + (1 - lam) * p2 k) * zs k
      = lam * (∑ k, p1 k * zs k) + (1 - lam) * (∑ k, p2 k * zs k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have hb1 : ∑ k, p1 k * zs k ≤ profitFunction Z p1 hex1 :=
    (profitFunction_isGreatest Z p1 hex1).2 ⟨zs, hzsZ, rfl⟩
  have hb2 : ∑ k, p2 k * zs k ≤ profitFunction Z p2 hex2 :=
    (profitFunction_isGreatest Z p2 hex2).2 ⟨zs, hzsZ, rfl⟩
  have hlam1' : (0 : ℝ) ≤ 1 - lam := by linarith
  calc profitFunction Z (fun k => lam * p1 k + (1 - lam) * p2 k) hexc
      = ∑ k, (lam * p1 k + (1 - lam) * p2 k) * zs k := hzseq.symm
    _ = lam * (∑ k, p1 k * zs k) + (1 - lam) * (∑ k, p2 k * zs k) := hsplit
    _ ≤ lam * profitFunction Z p1 hex1 + (1 - lam) * profitFunction Z p2 hex2 :=
        add_le_add (mul_le_mul_of_nonneg_left hb1 hlam0)
          (mul_le_mul_of_nonneg_left hb2 hlam1')

/-- **Property 4a — Hotelling's lemma, the supporting inequality** (Rubinstein,
printed p. 92): *"For any vector p∗, π(p) ≥ p·z(p∗) for all p"* — for every price
vector `p∗` (at which the supply `z(p∗)` is defined, `hwdstar`) and every price `p`
(at which the profit `π(p)` is defined, `hex`), the profit `π(p)` is at least the
value `p∙z(p∗) = ∑ₖ pₖ·zₖ(p∗)` of the supply plan `z(p∗)` at prices `p`.

`z` is the registered `supplyFunction`, `π` the `profitFunction` (`L06-D9`); the
supply codomain is the raw `Fin K → ℝ`, so `zₖ(p∗)` is `(supplyFunction …) k` with no
`.val`. Elementary: `z(p∗) ∈ Z` is feasible in the max defining `π(p)`, so its profit
`p∙z(p∗)` cannot exceed the maximum `π(p)`. The mirror of the dual consumer's
`expenditure_le_cost_hicksianDemand` (L06-C6). -/
theorem profitFunction_ge_supply_dot {K : ℕ} (Z : Set (Fin K → ℝ))
    (pstar : Fin K → ℝ) (hwdstar : ∃! z, IsProducerSolution Z pstar z)
    (p : Fin K → ℝ) (hex : ∃ y, IsGreatest ((fun z => ∑ k, p k * z k) '' Z) y) :
    ∑ k, p k * supplyFunction Z pstar hwdstar k ≤ profitFunction Z p hex := by
  -- `z(p∗) ∈ Z` is feasible in the max defining `π(p)`, so its profit `p∙z(p∗)`
  -- cannot exceed the maximum `π(p)`.
  have hfeas : supplyFunction Z pstar hwdstar ∈ Z :=
    (supplyFunction_isProducerSolution Z pstar hwdstar).1
  exact (profitFunction_isGreatest Z p hex).2 ⟨supplyFunction Z pstar hwdstar, hfeas, rfl⟩

/-- **Property 4b — Hotelling's lemma, tangency of the supporting hyperplane**
(Rubinstein, printed p. 92): *"the hyperplane `{(p, π) | π = p∙z(p∗)}` is tangent to
the graph of the function π (`{(p, π) | π = π(p)}`) at the point `(p∗, π(p∗))`"* —
"tangent" rendered as the **supporting-hyperplane** pair the book's own justification
establishes (no differentiability; the `expenditure_hyperplane_supporting` (L06-C6) /
`roy_hyperplane_supporting` (L06-CL1) reading of the book's "tangent"):

* **(i)** `π(p∗) = ∑ₖ p∗ₖ·zₖ(p∗)` — the hyperplane passes through the graph of `π` at
  `(p∗, π(p∗))` (`z(p∗)` is the unique maximizer, so the max value `π(p∗)` is attained
  by `z(p∗)`); and
* **(ii)** for every price `p` at which `π(p)` is defined,
  `∑ₖ pₖ·zₖ(p∗) ≤ π(p)` — the affine map `p ↦ p∙z(p∗)` lies weakly below the graph of
  `π` everywhere (property 4a, ∀-quantified; conjunct (ii) is the ∀-quantified 4a, as
  `expenditure_hyperplane_supporting`'s conjunct (ii) is the ∀-quantified 2a).

`z` is the registered `supplyFunction`, `π` the `profitFunction` (`L06-D9`);
`hwdstar` carries `z(p∗)`, `hexstar` the definedness of `π(p∗)` (so conjunct (i) can
name it), and the per-`p` `hex` the definedness of `π(p)` in conjunct (ii). -/
theorem profitFunction_hyperplane_tangent {K : ℕ} (Z : Set (Fin K → ℝ))
    (pstar : Fin K → ℝ) (hwdstar : ∃! z, IsProducerSolution Z pstar z)
    (hexstar : ∃ y, IsGreatest ((fun z => ∑ k, pstar k * z k) '' Z) y) :
    (profitFunction Z pstar hexstar =
        ∑ k, pstar k * supplyFunction Z pstar hwdstar k) ∧
      (∀ p : Fin K → ℝ,
        ∀ hex : ∃ y, IsGreatest ((fun z => ∑ k, p k * z k) '' Z) y,
          ∑ k, p k * supplyFunction Z pstar hwdstar k ≤ profitFunction Z p hex) := by
  refine ⟨?_, ?_⟩
  · -- (i) `z(p∗)` is the unique maximizer at `p∗`, so it attains the max value `π(p∗)`.
    have hsol := supplyFunction_isProducerSolution Z pstar hwdstar
    have hg : IsGreatest ((fun z => ∑ k, pstar k * z k) '' Z)
        (∑ k, pstar k * supplyFunction Z pstar hwdstar k) := by
      constructor
      · exact ⟨supplyFunction Z pstar hwdstar, hsol.1, rfl⟩
      · rintro w ⟨z', hz'Z, rfl⟩
        exact hsol.2 z' hz'Z
    exact (profitFunction_unique Z pstar hexstar hg).symm
  · -- (ii) is property 4a, ∀-quantified.
    intro p hex
    exact profitFunction_ge_supply_dot Z pstar hwdstar p hex

/-- (Internal statement-vocabulary for properties 4c and 5, **not** itself a book
Definition — like L04's `HasGradientField` (L04-C12) and L06's
`HasIndirectGradientField` (L06-CL1); unregistered per CLAUDE.md §2.8.) `g` is the
**elementary gradient field `∇π`** of a (total) function `pi` of the price vector on
`Fin K → ℝ`. For every price `p` and every direction `d : Fin K → ℝ`, the directional
derivative of `pi` at `p` along `d` equals `d · g(p) = ∑ₖ dₖ · g(p)ₖ`, written as the
explicit ε–δ limit of the difference quotient `[pi(p + ε·d) − pi(p)] / ε`. Thus
`g(p)ₖ = ∂π/∂pₖ`.

This is Rubinstein's elementary differentiability (printed p. 63/92) written out for
a function of prices — the exact price-only counterpart of `HasGradientField`
(L04-C12, on the commodity space) and `HasIndirectGradientField` (L06-CL1, on the
price–wealth space). `pi`
is a total function and the price domain `Fin K → ℝ` is the whole (open) space, so —
unlike L04's boundary-restricted `HasGradientField` — no feasibility binder is needed,
and — unlike the price–wealth `HasIndirectGradientField` — no positivity restriction
(prices are unrestricted here, extractor flag F4). The gradient `g p` is a **raw**
vector `Fin K → ℝ`, carrying no nonnegativity. See the section docstring and ledger
`L06-C9`. -/
def HasPriceGradientField {K : ℕ} (pi : (Fin K → ℝ) → ℝ)
    (g : (Fin K → ℝ) → (Fin K → ℝ)) : Prop :=
  ∀ (p : Fin K → ℝ) (d : Fin K → ℝ) (η : ℝ), 0 < η →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, ε ≠ 0 → |ε| < δ →
      |(pi (fun i => p i + ε * d i) - pi p) / ε - ∑ i, d i * g p i| < η

/-- **Property 4c — Hotelling's lemma, the gradient formula** (Rubinstein, printed
p. 92): *"The function π is differentiable (see Kreps (2013)) and dπ/dpk(p∗) =
zk(p∗)"* — under the book's own cited antecedent that `π` is differentiable, its
`k`'th price-partial at `p∗` equals the `k`'th coordinate of the supply `z(p∗)`.

**Differentiability is the book's stated, externally-cited antecedent — NOT proven
here and NOT laundered (extractor flag F3).** It is carried as: a total function `pi`
that agrees with the profit function on its domain (`hrep : ∀ p hex, pi p =
profitFunction Z p hex` — ties `pi` to the actual `π`, without which the gradient is
of an arbitrary function and the formula false / vacuous, the `roy_identity` (L06-CL1)
`hrep` role), together with its **elementary gradient field** `g`
(`hgrad : HasPriceGradientField pi g`, so `g p k = ∂π/∂pₖ(p)`; Rubinstein's
elementary differentiability, **not** Mathlib `fderiv` —
playbook A2), and the datum `hdef` that **`π` is defined on a neighbourhood of `p∗`**
(the max value exists at every price within some `δ`-ball of `p∗`). `hdef` is part of
the very same cited antecedent: "`π` is differentiable at `p∗`" presupposes `π` is
*defined on a neighbourhood* of `p∗` — one cannot differentiate a function defined only
at a point. Without it, `hrep` says nothing about `π` near `p∗` (it ties `pi` to `π`
only where `π` is defined), so the local supporting inequality `π(p) ≥ p∙z(p∗)` that
pins the gradient — Hotelling's argument, "`p∗` minimizes `φ(p) = π(p) − p∙z(p∗)`",
whose interior first-order condition is `∇φ(p∗) = 0`, i.e. `g(p∗) = z(p∗)` — cannot be
formed near `p∗`. `hdef` supplies exactly the neighbourhood on which `pi = π ≥ p∙z(p∗)`,
making the directional-derivative argument go through. It is a genuine external datum
(a property of `Z` and `p∗`), part of the book's differentiability antecedent, **not**
the conclusion in disguise (which is the gradient value, not "`π` defined nearby").

The gradient formula `g pstar k = zₖ(p∗)` is the **conclusion** (to be proven),
differentiability (with its definedness-neighbourhood) the hypothesis — so
differentiability is a genuine antecedent, never a premise that would make Hotelling's
lemma vacuous (CLAUDE.md §2.5). `z(p∗)` is the registered `supplyFunction` (`L06-D9`),
raw codomain (no `.val`). The exact profit-side analogue of `roy_identity` (L06-CL1):
a supply/demand read off as the gradient of a value function. -/
theorem profitFunction_hotelling_gradient {K : ℕ} (Z : Set (Fin K → ℝ))
    (pi : (Fin K → ℝ) → ℝ) (g : (Fin K → ℝ) → (Fin K → ℝ))
    (hgrad : HasPriceGradientField pi g)
    (hrep : ∀ p : Fin K → ℝ,
      ∀ hex : ∃ y, IsGreatest ((fun z => ∑ k, p k * z k) '' Z) y,
        pi p = profitFunction Z p hex)
    (pstar : Fin K → ℝ) (hwdstar : ∃! z, IsProducerSolution Z pstar z)
    (hdef : ∃ δ : ℝ, 0 < δ ∧ ∀ p' : Fin K → ℝ,
      Real.sqrt (∑ k, (p' k - pstar k) ^ 2) < δ →
        ∃ y, IsGreatest ((fun z => ∑ k, p' k * z k) '' Z) y)
    (k : Fin K) :
    g pstar k = supplyFunction Z pstar hwdstar k := by
  set zstar := supplyFunction Z pstar hwdstar with hzstar
  set e : Fin K → ℝ := Function.update (0 : Fin K → ℝ) k 1 with he
  obtain ⟨δ, hδpos, hδspec⟩ := hdef
  -- Axis dot product: `∑ᵢ eₖ(i) · aᵢ = aₖ`.
  have haxis : ∀ a : Fin K → ℝ, ∑ i, e i * a i = a k := by
    intro a
    rw [he, Fintype.sum_eq_single k]
    · rw [Function.update_self]; ring
    · intro j hj; rw [Function.update_of_ne hj]; simp
  -- `π` is defined at `p∗` (distance `0 < δ`), so `pi(p∗) = π(p∗) = ∑ p∗ᵢ z(p∗)ᵢ`.
  have hdist0 : Real.sqrt (∑ i, (pstar i - pstar i) ^ 2) < δ := by
    have h0 : ∑ i, (pstar i - pstar i) ^ 2 = 0 := by simp
    rw [h0, Real.sqrt_zero]; exact hδpos
  have hexstar := hδspec pstar hdist0
  have hpistar : pi pstar = ∑ i, pstar i * zstar i := by
    rw [hrep pstar hexstar]
    exact aux_profit_eq_supply_dot Z pstar hwdstar hexstar
  -- `φ(ε) := pi(p∗ + ε·eₖ) − pi(p∗) − ε·z(p∗)ₖ ≥ 0` on `|ε| < δ` (property 4a + tangency).
  have hmin : ∀ ε : ℝ, |ε| < δ →
      0 ≤ pi (fun i => pstar i + ε * e i) - pi pstar - ε * zstar k := by
    intro ε hε
    have hdistε : Real.sqrt (∑ i, ((pstar i + ε * e i) - pstar i) ^ 2) < δ := by
      have hs : ∑ i, ((pstar i + ε * e i) - pstar i) ^ 2 = ε ^ 2 := by
        rw [he, Fintype.sum_eq_single k]
        · rw [Function.update_self]; ring
        · intro j hj; rw [Function.update_of_ne hj]; simp
      rw [hs, Real.sqrt_sq_eq_abs]; exact hε
    have hexε := hδspec (fun i => pstar i + ε * e i) hdistε
    have hpiε : pi (fun i => pstar i + ε * e i)
        = profitFunction Z (fun i => pstar i + ε * e i) hexε :=
      hrep (fun i => pstar i + ε * e i) hexε
    have h4a := profitFunction_ge_supply_dot Z pstar hwdstar (fun i => pstar i + ε * e i) hexε
    rw [← hzstar] at h4a
    have hdotsplit : ∑ i, (pstar i + ε * e i) * zstar i
        = (∑ i, pstar i * zstar i) + ε * zstar k := by
      have hstep : ∑ i, (pstar i + ε * e i) * zstar i
          = ∑ i, (pstar i * zstar i + ε * (e i * zstar i)) := by
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, haxis zstar]
    rw [hdotsplit] at h4a
    rw [hpiε, hpistar]
    linarith [h4a]
  -- `φ(ε)/ε → g(p∗)ₖ − z(p∗)ₖ` (the directional derivative, from `hgrad` + axis dot).
  have hlim : ∀ η : ℝ, 0 < η → ∃ δ' : ℝ, 0 < δ' ∧
      ∀ ε : ℝ, ε ≠ 0 → |ε| < δ' →
        |(pi (fun i => pstar i + ε * e i) - pi pstar - ε * zstar k) / ε
          - (g pstar k - zstar k)| < η := by
    intro η hη
    obtain ⟨δ', hδ'pos, hspec⟩ := hgrad pstar e η hη
    refine ⟨δ', hδ'pos, fun ε hε0 hεδ => ?_⟩
    have hb := hspec ε hε0 hεδ
    rw [haxis (g pstar)] at hb
    have heq : (pi (fun i => pstar i + ε * e i) - pi pstar - ε * zstar k) / ε
        - (g pstar k - zstar k)
        = (pi (fun i => pstar i + ε * e i) - pi pstar) / ε - g pstar k := by
      field_simp
      ring
    rw [heq]; exact hb
  have hL : g pstar k - zstar k = 0 :=
    aux_quotient_limit_zero_of_nonneg
      (fun ε => pi (fun i => pstar i + ε * e i) - pi pstar - ε * zstar k)
      (g pstar k - zstar k) δ hδpos hmin hlim
  linarith [hL]

/-- **Property 5 — symmetry of the substitution matrix** (Rubinstein, printed p. 92):
*"From Hotelling's lemma, it follows that if π is twice continuously differentiable,
then dzj/dpk(p∗) = dzk/dpj(p∗)"* — if the profit function `π` is twice continuously
differentiable, the substitution matrix `∂zⱼ/∂pₖ` of the supply function is symmetric
at every price `p∗`.

**The book's own antecedent "π is twice continuously differentiable" is rendered
verbatim as Mathlib's `ContDiff ℝ 2 pi`** (`hpi`) — the exact meaning of `C²`. This is
a deliberate modeling shift from the elementary `HasPriceGradientField` of 4c
(surfaced for gate (a)): the symmetry conclusion **is** Clairaut / Schwarz's theorem
(equality of mixed second partials), whose only reachable proof is Mathlib's
(`ContDiffAt.isSymmSndFDerivAt`), stated for the Fréchet second derivative — an
elementary directional-derivative Clairaut is a large analytic kernel with no project
precedent. `ContDiff ℝ 2` uses the **ambient** normed structure on the concrete price
space `Fin K → ℝ` (its canonical Pi norm — an inferred instance on a concrete type,
**not** a `[…]` binder added to an abstract carrier, so no red-line-6 weakening; the
same ambient-instance status as property-2's `Continuous`); the *hypothesis* — `π`
twice continuously differentiable — is the book's own explicit condition, FAITHFUL.

* `pi`, `hrep` — as in 4c: `pi` the profit function as a function of prices, **tied to
  the actual `π` by `hrep`** so that `∂π/∂pⱼ = zⱼ` (Hotelling, 4c) and the second
  partials below are the entries of the *substitution matrix* `∂z/∂p`, not of an
  arbitrary `C²` function (the `roy_identity` (L06-CL1) representation-clause role;
  `hrep` is the economic identification, load-bearing for *meaning*, not for the
  Clairaut proof);
* `hpi : ContDiff ℝ 2 pi` — "`π` is **twice continuously** differentiable": the
  Schwarz / Clairaut antecedent (the "continuously" is genuinely load-bearing — without
  it mixed partials need not commute), rendered as the book's own `C²`.

The conclusion is `∂zⱼ/∂pₖ(p∗) = ∂zₖ/∂pⱼ(p∗)`: with `zⱼ = ∂π/∂pⱼ =`
`fderiv ℝ pi · (Pi.single j 1)` (the `j`'th price-partial of `π`, Hotelling),
`fderiv ℝ (fun p => fderiv ℝ pi p (Pi.single j 1)) pstar (Pi.single k 1)` is
`∂/∂pₖ(∂π/∂pⱼ)(p∗) = ∂zⱼ/∂pₖ(p∗)`, and the equation states it equals the `(k, j)`-swap
`∂zₖ/∂pⱼ(p∗)` — the symmetry of the substitution matrix (Clairaut for `C²` `π`). `Pi.single k 1`
is the `k`'th standard basis vector of `Fin K → ℝ`. -/
theorem supplyFunction_substitution_symmetric {K : ℕ} (Z : Set (Fin K → ℝ))
    (pi : (Fin K → ℝ) → ℝ)
    (_hrep : ∀ p : Fin K → ℝ,
      ∀ hex : ∃ y, IsGreatest ((fun z => ∑ k, p k * z k) '' Z) y,
        pi p = profitFunction Z p hex)
    (hpi : ContDiff ℝ 2 pi)
    (pstar : Fin K → ℝ) (j k : Fin K) :
    fderiv ℝ (fun p => fderiv ℝ pi p (Pi.single j 1)) pstar (Pi.single k 1)
      = fderiv ℝ (fun p => fderiv ℝ pi p (Pi.single k 1)) pstar (Pi.single j 1) := by
  -- Clairaut / Schwarz for the `C²` function `pi`: the mixed second Fréchet derivative is
  -- symmetric, and each scalar `fderiv` of `p ↦ ∂pi/∂pₖ` is the flipped second derivative.
  have hcda : ContDiffAt ℝ 2 pi pstar := hpi.contDiffAt
  have hsymm : IsSymmSndFDerivAt ℝ pi pstar := hcda.isSymmSndFDerivAt (by simp)
  have hc : DifferentiableAt ℝ (fderiv ℝ pi) pstar :=
    (hcda.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  -- Bridge: `fderiv ℝ (p ↦ fderiv ℝ pi p v) pstar w = fderiv ℝ (fderiv ℝ pi) pstar w v`.
  have bridge : ∀ v w : Fin K → ℝ,
      fderiv ℝ (fun p => fderiv ℝ pi p v) pstar w
        = fderiv ℝ (fderiv ℝ pi) pstar w v := by
    intro v w
    have key : fderiv ℝ (fun p => fderiv ℝ pi p v) pstar
        = (fderiv ℝ (fderiv ℝ pi) pstar).flip v := by
      rw [fderiv_clm_apply hc (differentiableAt_const v)]
      simp
    rw [key, ContinuousLinearMap.flip_apply]
  rw [bridge (Pi.single j 1) (Pi.single k 1), bridge (Pi.single k 1) (Pi.single j 1)]
  exact hsymm (Pi.single k 1) (Pi.single j 1)

end Rubinstein.Lecture06
