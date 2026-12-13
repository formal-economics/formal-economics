/-
Lecture 6 — Roy's Identity ("More Economic Agents", Part I, § "Roy's Identity").

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 6, printed p. 85 (PDF p. 95); the § "Roy's Identity"
motivation on printed p. 84 (PDF p. 94); standing budget-set setup printed p. 83
(PDF p. 93).

This file formalizes the two-part Claim of § "Roy's Identity" (printed p. 85) — the
method for recovering the consumer demand `x(p, w)` from the indirect preferences
`≽*` over budget sets. Under the Claim's standing assumption that demand is derived
from maximizing a **monotone** preference `≽`:

* **Part 1** — the hyperplane `H = {(p, w) | p·x(p*, w*) = w}` is *tangent* to the
  `≽*`-indifference curve at `(p*, w*)` (`roy_hyperplane_supporting`). The book's
  informal "tangent" is the **supporting-hyperplane** property its proof establishes
  (no differentiability is used): `H` passes through `(p*, w*)` (budget exhaustion,
  Walras' law) and lies in the weak upper-contour set of `≽*` at `(p*, w*)`.
* **Part 2 — Roy's identity** — if `≽*` is represented by a *differentiable* indirect
  utility `v`, then for every commodity `k`,
  `−[∂v/∂p_k(p*, w*)] / [∂v/∂w(p*, w*)] = x_k(p*, w*)` (`roy_identity`).

Both parts are the single book Claim `L06-CL1`, rendered as two Lean declarations
(the principal name is `roy_identity`; see ledger `L06-CL1`). Part 2's argument uses
Part 1, so `roy_hyperplane_supporting` is declared first (CLAUDE.md §3.3, the DAG
discipline within a file).

This is the § "Roy's Identity" companion to `BudgetSetPreferences.lean` (§ "Choosing
Among Budget Sets", the definition of `≽*` and its four properties, L06-D3/L06-C4):
it lives in its own concept file (CLAUDE.md §2.3 / §3.1) because it rests on an
additional apparatus — the *elementary differentiability* of the indirect utility
`v` and its gradient — that the neighbouring properties do not use, and
`BudgetSetPreferences.lean` is already past the ≈300-line split threshold.

Import narrowly (CLAUDE.md §3.4). Both parts reuse the budget-set indirect
preferences `≽* = budgetIndirectPreference` (L06-D3), the demand map `x`, the budget
set `B(p, w)` (`budgetSet`, Lecture 5), the `≽`-best characterization of demand
(`WeakPreference.IsBestIn`, Lecture 3), and monotonicity of `≽` (`IsMonotone`,
L04-D2) — all re-exported through `Rubinstein.Lecture06.BudgetSetPreferences`. Part 1
additionally reuses **Walras' law** (`walras_law`, L05-C6: a monotone preference's
demand exhausts the budget), so the file also imports `Rubinstein.Lecture05.WalrasLaw`
(a subset of `BudgetSetPreferences.lean`'s transitive closure). Part 2 additionally
reuses `aux_quotient_limit_zero_of_nonneg` (used in `aux_roy_gradient_proportional`),
so the file also imports `Rubinstein.Lecture06.QuotientLimit`. No Mathlib calculus
module is imported: differentiability is rendered elementarily (see below), exactly as
Lecture 4 renders utility differentiability (`HasGradientField`, L04-C12), so no
normed / inner-product structure is placed on any carrier.
-/

import Rubinstein.Lecture05.WalrasLaw
import Rubinstein.Lecture06.BudgetSetPreferences
import Rubinstein.Lecture06.QuotientLimit

namespace Rubinstein.Lecture06

open Rubinstein.Lecture01 Rubinstein.Lecture04 Rubinstein.Lecture05

/-!
## Part 1 — the hyperplane `H` supports the `≽*`-indifference curve at `(p*, w*)`
### (Lecture 6, p. 85 — § "Roy's Identity", Claim part 1)

*"1. The hyperplane `H = {(p, w) | p·x(p*, w*) = w}` is tangent to the
`≽*`-indifference curve at `(p*, w*)`."* — proof: *"By the monotonicity of the
preferences `(p*, w*) ∈ H`. For any `(p, w) ∈ H`, the bundle `x(p*, w*) ∈ B(p, w)`.
Hence `x(p, w) ≽ x(p*, w*)` and therefore `(p, w) ≽* (p*, w*)`."*

### Modeling decisions

**"Tangent" = the supporting-hyperplane property the proof establishes (extractor
flag 2, reading A).** The book never formally defines "tangent"; its own proof of
Part 1 uses **no differentiability** and establishes exactly two facts, which are the
faithful content of "`H` is tangent to the indifference curve at `(p*, w*)`":

* **(1a)** `(p*, w*) ∈ H`, i.e. `p*·x(p*, w*) = w*` — the demand exhausts the budget
  (Walras' law); and
* **(1b)** every `(p, w) ∈ H` (in the domain `ℝ^{K+1}₊₊` of `≽*`) satisfies
  `(p, w) ≽* (p*, w*)` — so `H` lies in the weak upper-contour set of `≽*` at
  `(p*, w*)`, which it touches at `(p*, w*)`.

That is: `H` is a *supporting hyperplane* to the `≽*`-indifference curve at
`(p*, w*)`. The calculus reading of "tangent" (first-order contact of a smooth
surface) is impossible here — no smoothness is assumed — and only enters Part 2, via
a differentiable `v`. Stating Part 1 as (1a)∧(1b) is therefore the faithful rendering
(the same resolution recorded in `STATUS.md`'s flag (iii)).

**(1b) restricted to `ℝ^{K+1}₊₊` (extractor flag 3).** `(p, w) ≽* (p*, w*)` is only
defined for `(p, w)` in the domain `ℝ^{K+1}₊₊` of `≽*`, so (1b) quantifies over `p`
with every `pₖ > 0` and `w > 0`, in addition to the membership constraint
`p·x(p*, w*) = w` that puts `(p, w)` on `H`. The book leaves this domain restriction
implicit.

**`H`, `x`, `≽*` reused from the budget-set setting.** `H = {(p, w) | p·x(p*, w*) = w}`
is rendered by the membership condition `∑ k, p k · (demand p* w*).val k = w` (the
inner product `p·x = ∑ₖ pₖxₖ`, written out on the codomain `ℝ` exactly as `budgetSet`
and `walras_law` do — playbook A2). `x(p, w) = demand p w`
(Lecture 5's demand datum) and `(p, w) ≽* (p*, w*) = budgetIndirectPreference pref
demand p w p* w*` (L06-D3). The reference point `(p*, w*)` is universally quantified
over `ℝ^{K+1}₊₊` (extractor flag 5), carried as the data `pstar wstar` with positivity.

**Hypothesis footprint = exactly the Claim's named ones.** The Claim names *demand
derived from maximizing a preference `≽` which satisfies monotonicity*: rendered as
`hdemand` (`demand p w` is the `≽`-best bundle of `B(p, w)`, `WeakPreference.IsBestIn`)
and `hmono` (`pref.IsMonotone`, the *weak* L04-D2 monotonicity, **not** strong).
Monotonicity is load-bearing for (1a) alone (Walras' law, `L05-C6`); (1b) needs only
`hdemand`. The standing classical assumptions the subsection also lists —
*continuity*, *convexity*, and *uniqueness* of demand (`huniq`) — are **not** used by
Part 1's argument and so appear in no hypothesis (adding them would be a silent
strengthening, CLAUDE.md §2.5 / §7 red line 4; the demand datum is single-valued by
its type, so `huniq` is not needed to name `x`). `K : ℕ` is a free datum, matching
every L04/L05/L06 sibling.
-/

/-- **Part 1 of Roy's Claim — the supporting hyperplane** (Lecture 6, p. 85, §
"Roy's Identity"): *"The hyperplane `H = {(p, w) | p·x(p*, w*) = w}` is tangent to the
`≽*`-indifference curve at `(p*, w*)`."* Given the base preference `≽` (`pref`) on the
commodity space `ℝ^K₊`, monotone (`hmono`, the weak L04-D2 monotonicity), and the
demand function `x` (`demand`) whose value at each positive `(p, w)` is the `≽`-best
bundle of the budget set `B(p, w)` (`hdemand`), for every reference point
`(p*, w*) ∈ ℝ^{K+1}₊₊` (`pstar`/`wstar`, positive) the hyperplane
`H = {(p, w) | p·x(p*, w*) = w}` is *tangent* to the `≽*`-indifference curve at
`(p*, w*)` — read as the **supporting-hyperplane** property the book's (differentiation-
free) proof establishes:

* **(1a)** `∑ k, p*ₖ · xₖ(p*, w*) = w*` — the demand exhausts the budget, so
  `(p*, w*) ∈ H` (Walras' law, `L05-C6`; here monotonicity is used); and
* **(1b)** every `(p, w) ∈ ℝ^{K+1}₊₊` with `∑ k, pₖ · xₖ(p*, w*) = w` (i.e.
  `(p, w) ∈ H`) satisfies `(p, w) ≽* (p*, w*)` — `H` lies in the weak upper-contour
  set of `≽*` at `(p*, w*)`.

`≽*` is `budgetIndirectPreference pref demand` (L06-D3); `x = demand`; the inner
product `p·x` is written out as `∑ₖ pₖxₖ` on `ℝ`. "Tangent" is the supporting-hyperplane
reading (extractor flag 2, reading A: no differentiability is used in Part 1); (1b) is
restricted to `ℝ^{K+1}₊₊`, the domain of `≽*` (extractor flag 3). Hypotheses are exactly
the Claim's named ones — no continuity/convexity/uniqueness of demand. See the section
docstring and ledger `L06-CL1` for the full modeling rationale. -/
theorem roy_hyperplane_supporting {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K)) (hmono : pref.IsMonotone)
    (demand : (Fin K → ℝ) → ℝ → ↥(nonnegOrthant K))
    (hdemand : ∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
      pref.IsBestIn (budgetSet p w) (demand p w))
    (pstar : Fin K → ℝ) (hpstar : ∀ k, 0 < pstar k)
    (wstar : ℝ) (hwstar : 0 < wstar) :
    (∑ k, pstar k * (demand pstar wstar).val k = wstar) ∧
      (∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
        (∑ k, p k * (demand pstar wstar).val k = w) →
        budgetIndirectPreference pref demand p w pstar wstar) := by
  refine ⟨?_, ?_⟩
  · -- (1a): the demand exhausts the budget — Walras' law (`L05-C6`).
    exact walras_law pref hmono pstar hpstar wstar hwstar
      (demand pstar wstar) (hdemand pstar hpstar wstar hwstar)
  · -- (1b): every `(p, w) ∈ H` weakly `≽*`-dominates `(p*, w*)`.
    intro p hp w hw hH
    -- `x(p, w)` is `≽`-best on `B(p, w)`.
    have hbest := hdemand p hp w hw
    -- `x(p*, w*) ∈ B(p, w)`: it lies exactly on `H`, so `p·x(p*, w*) = w ≤ w`.
    have hmem : demand pstar wstar ∈ budgetSet p w := le_of_eq hH
    -- Optimality of `x(p, w)` gives `x(p, w) ≽ x(p*, w*)`, i.e. `(p, w) ≽* (p*, w*)`.
    exact hbest.2 (demand pstar wstar) hmem

/-!
## Part 2 — Roy's identity
### (Lecture 6, p. 85 — § "Roy's Identity", Claim part 2)

*"2. Roy's identity: If the (indirect) preferences `≽*` are represented by a
differentiable (indirect) utility function `v`, then for every `k`:
`−[∂v/∂pₖ(p*, w*)] / [∂v/∂w(p*, w*)] = xₖ(p*, w*)`."*

The book's proof: rewrite `H` (via Walras `w* = p*·x(p*, w*)`, Part 1's (1a)) as
`{(p, w) | (x(p*, w*), −1)·(p − p*, w − w*) = 0}`; since `v` is differentiable, the
unique tangent to the `≽*`-indifference curve at `(p*, w*)` is the hyperplane
perpendicular to `∇v(p*, w*)`; by Part 1 that hyperplane **is** `H`, so `∇v(p*, w*)`
is proportional to `(x₁(p*, w*), …, x_K(p*, w*), −1)`, and Roy's identity follows.

### Modeling decisions

**"`v` differentiable" = an elementary gradient field, paralleling L04's
`HasGradientField` — not Mathlib `fderiv`.** Rubinstein's differentiability is the
*elementary* directional-derivative notion (as Lecture 4 already records, printed
p. 63): `v` has partials, the gradient `∇v` is the vector of partials, and along any
direction the difference quotient tends to the dot product with `∇v`. The project
renders exactly this notion elementarily for a utility on the commodity space
(`HasGradientField`, `Differentiability.lean`, L04-C12), *deliberately avoiding*
Mathlib's `fderiv`/`gradient` — which would force a normed / inner-product structure
on the carrier. `HasIndirectGradientField` below is the same construction for the
indirect utility `v` on the price–wealth parameter space `ℝ^{K+1}₊₊`: for every
positive `(p, w)` and every direction `(dp, dw)`, the difference quotient
`[v(p + ε·dp, w + ε·dw) − v(p, w)]/ε` tends (ε → 0) to `∑ₖ dpₖ·gpₖ(p, w) + dw·gw(p, w)`,
where `gp(p, w) = (∂v/∂p₁, …, ∂v/∂p_K)` is the **price-gradient field** and
`gw(p, w) = ∂v/∂w` the **wealth partial**. So `∂v/∂pₖ(p*, w*) = gp p* w* k` and
`∂v/∂w(p*, w*) = gw p* w*`. Unlike L04's `HasGradientField`, `v` is a total function
on all of `(Fin K → ℝ) × ℝ`, so no feasibility binder is needed — the parameter domain
`ℝ^{K+1}₊₊` is open, so a small enough `δ` keeps the perturbed point inside it.

**The gradient data `gp`/`gw` carried explicitly, pinned by `hgrad`.** "`v` is
differentiable with gradient `∇v`" is rendered by carrying the gradient fields
`gp`/`gw` together with `hgrad : HasIndirectGradientField v gp gw` — exactly L04's
pattern of carrying the gradient `g` with `HasGradientField u g`. The gradient is
determined by `v` (uniqueness of the directional derivative), so "for **any** such
`gp`/`gw`" reads as "**the** gradient of `v`"; and the conclusion can name the partials
`gp p* w* k`, `gw p* w*` directly. `gp p* w*` is a **raw** vector `Fin K → ℝ` (playbook
A2/L04-C12: no orthant typing, no smuggled nonnegativity).

**"`≽*` represented by `v`" = the raw-relation `Represents` shape (L06-C2 precedent).**
`hrep` states, for positive parameters, `(p, w) ≽* (p', w') ↔ v(p, w) ≥ v(p', w')` —
the verbatim `Represents` shape (L02-D1) instantiated at the raw relation
`≽* = budgetIndirectPreference` and `v`, **not** a bundled `WeakPreference`. Bundling
would demand `≽*` be a preference relation (a *neighbouring, separate* fact), smuggled
as an added premise the Claim does not state — the same faithful choice as L06-C2/C3.
The representation is on the domain `ℝ^{K+1}₊₊`, so it is restricted to positive
parameters.

**Conclusion = the book's displayed ratio; `∂v/∂w(p*, w*) ≠ 0` its own presupposition
(extractor flag 4).** The conclusion is `−(∂v/∂pₖ)/(∂v/∂w) = xₖ` verbatim (`= gp p* w* k`
and `gw p* w*`). The book divides by `∂v/∂w(p*, w*)` without stating it is nonzero — a
condition without which the ratio is not even well-formed (in Lean, `a/0 = 0`, which
would make the displayed equation *false* wherever `∂v/∂w = 0`). It is **not**
determined by the stated hypotheses (a representing differentiable `v` can have
`∇v(p*, w*) = 0` at a point), so it is a genuine side-condition — the book's own
implicit presupposition — carried as `hvw : gw pstar wstar ≠ 0` (a **LEAN-ONLY** row,
surfaced for gate (a); it launders nothing, as it is not something the book proves).
The division-free equivalent `∂v/∂pₖ(p*, w*) = −xₖ(p*, w*)·∂v/∂w(p*, w*)` — the exact
proportionality `∇v ∝ (x, −1)` the book's proof derives — holds with no such
presupposition; the ratio form is chosen here to transcribe the book's displayed
"Roy's identity" (CLAUDE.md §6.1, book-faithful when unsure).

**Hypothesis footprint.** `hmono` and `hdemand` (Part 2 uses Part 1, whose (1a) needs
monotonicity), the differentiable representing `v` (`gp`/`gw`/`hgrad`/`hrep`), the
reference point `(p*, w*) ∈ ℝ^{K+1}₊₊`, the presupposition `hvw`, and the commodity
index `k` (the Claim's "for every `k`"). No continuity/convexity/uniqueness of demand.
`K : ℕ` is a free datum.
-/

/-- (Internal statement-vocabulary for the Claim `L06-CL1`, **not** itself a book
Definition — like L04's `HasGradientField` / `IsQuasiconcaveOnOrthant`; unregistered
per CLAUDE.md §2.8.) `(gp, gw)` is the **elementary gradient field of the indirect
utility `v`** on the price–wealth parameter space `ℝ^{K+1}₊₊`. For every parameter
`(p, w)` with `p ≫ 0`, `w > 0` and every direction `(dp, dw) ∈ ℝ^K × ℝ`, the
directional derivative of `v` at `(p, w)` along `(dp, dw)` equals
`∑ₖ dpₖ · gp(p, w)ₖ + dw · gw(p, w)`, written as the explicit ε-δ limit of the
difference quotient `[v(p + ε·dp, w + ε·dw) − v(p, w)]/ε`. Thus `gp(p, w)ₖ = ∂v/∂pₖ`
is the price-gradient field and `gw(p, w) = ∂v/∂w` the wealth partial. This is
Rubinstein's elementary differentiability (printed p. 63/85) written out — the exact
counterpart of `HasGradientField` (L04-C12) for a function of `(prices, wealth)`.
`v` is a total function, so — unlike L04's boundary-restricted `HasGradientField` — no
feasibility binder is needed (the domain `ℝ^{K+1}₊₊` is open, so a small `δ` keeps the
perturbed point inside). The gradients `gp(p, w)`, `gw(p, w)` are **raw** (a vector
`Fin K → ℝ` and a scalar), carrying no nonnegativity. See the section docstring and
ledger `L06-CL1`. -/
def HasIndirectGradientField {K : ℕ} (v : (Fin K → ℝ) → ℝ → ℝ)
    (gp : (Fin K → ℝ) → ℝ → (Fin K → ℝ)) (gw : (Fin K → ℝ) → ℝ → ℝ) : Prop :=
  ∀ (p : Fin K → ℝ), (∀ k, 0 < p k) → ∀ (w : ℝ), 0 < w →
    ∀ (dp : Fin K → ℝ) (dw : ℝ) (η : ℝ), 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, ε ≠ 0 → |ε| < δ →
        |(v (fun i => p i + ε * dp i) (w + ε * dw) - v p w) / ε
            - ((∑ i, dp i * gp p w i) + dw * gw p w)| < η

/-- (Internal helper, not a book item — CLAUDE.md §2.8.) The **division-free
proportionality** `∇v ∝ (x, −1)` underlying Roy's identity: for each commodity `k`,
`∂v/∂pₖ(p*, w*) + xₖ(p*, w*) · ∂v/∂w(p*, w*) = 0`, i.e. `gp p* w* k + xₖ · gw p* w* = 0`.
It needs **no** `hvw` (the ratio's nonzero-denominator presupposition enters only in the
final division of `roy_identity`). Proof: along the axis-`k` perturbation
`p(ε) = p* + ε·eₖ`, `w(ε) = w* + ε·xₖ` of the supporting hyperplane `H`, every perturbed
parameter stays *on* `H` (Walras, Part 1 (1a)) and hence weakly `≽*`-above `(p*, w*)`
(Part 1 (1b) + `hrep`), so `(p*, w*)` minimizes the differentiable indirect utility `v`
in that direction; the directional derivative — pinned by the gradient field to
`gp p* w* k + xₖ · gw p* w*` — therefore vanishes. -/
theorem aux_roy_gradient_proportional {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K)) (hmono : pref.IsMonotone)
    (demand : (Fin K → ℝ) → ℝ → ↥(nonnegOrthant K))
    (hdemand : ∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
      pref.IsBestIn (budgetSet p w) (demand p w))
    (v : (Fin K → ℝ) → ℝ → ℝ)
    (gp : (Fin K → ℝ) → ℝ → (Fin K → ℝ)) (gw : (Fin K → ℝ) → ℝ → ℝ)
    (hgrad : HasIndirectGradientField v gp gw)
    (hrep : ∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
      ∀ p' : Fin K → ℝ, (∀ k, 0 < p' k) → ∀ w' : ℝ, 0 < w' →
        (budgetIndirectPreference pref demand p w p' w' ↔ v p w ≥ v p' w'))
    (pstar : Fin K → ℝ) (hpstar : ∀ k, 0 < pstar k)
    (wstar : ℝ) (hwstar : 0 < wstar) (k : Fin K) :
    gp pstar wstar k + (demand pstar wstar).val k * gw pstar wstar = 0 := by
  -- Part 1: `(1a)` budget exhaustion and `(1b)` the supporting-hyperplane property.
  have hpart1 := roy_hyperplane_supporting pref hmono demand hdemand pstar hpstar wstar hwstar
  -- The axis direction `eₖ = update 0 k 1`; its dot product with `∇ₚv` picks out coord `k`.
  have hdot : ∑ i, (Function.update (0 : Fin K → ℝ) k 1) i * gp pstar wstar i
      = gp pstar wstar k := by
    rw [Fintype.sum_eq_single k]
    · rw [Function.update_self]; ring
    · intro j hj; rw [Function.update_of_ne hj]; simp
  have hxk_nonneg : 0 ≤ (demand pstar wstar).val k := (demand pstar wstar).2 k
  -- Radius keeping the perturbed prices/wealth strictly positive (both signs of `ε`).
  set δ₀ := min (pstar k) (wstar / ((demand pstar wstar).val k + 1)) with hδ₀_def
  have hδ₀pos : 0 < δ₀ := lt_min (hpstar k) (div_pos hwstar (by linarith))
  have hb1 : δ₀ ≤ pstar k := min_le_left _ _
  have hb2 : δ₀ ≤ wstar / ((demand pstar wstar).val k + 1) := min_le_right _ _
  -- `(p*, w*)` minimizes `v` along the axis-`k` perturbation of `H`.
  have hmin : ∀ ε : ℝ, |ε| < δ₀ →
      0 ≤ v (fun i => pstar i + ε * (Function.update (0 : Fin K → ℝ) k 1) i)
              (wstar + ε * (demand pstar wstar).val k) - v pstar wstar := by
    intro ε hε
    -- Perturbed prices stay positive: only coordinate `k` moves, by `< pstar k`.
    have hppos : ∀ j, 0 < pstar j + ε * (Function.update (0 : Fin K → ℝ) k 1) j := by
      intro j
      by_cases hjk : j = k
      · rw [hjk, Function.update_self, mul_one]
        have hlt : |ε| < pstar k := lt_of_lt_of_le hε hb1
        rw [abs_lt] at hlt
        linarith [hlt.1]
      · simp only [Function.update_of_ne hjk, Pi.zero_apply, mul_zero, add_zero]
        exact hpstar j
    -- Perturbed wealth stays positive: `|ε|·xₖ < w*`.
    have hwpos : 0 < wstar + ε * (demand pstar wstar).val k := by
      have hden : (0 : ℝ) < (demand pstar wstar).val k + 1 := by linarith
      have hlt : |ε| < wstar / ((demand pstar wstar).val k + 1) := lt_of_lt_of_le hε hb2
      rw [lt_div_iff₀ hden, mul_add, mul_one] at hlt
      have h1 : -(|ε| * (demand pstar wstar).val k) ≤ ε * (demand pstar wstar).val k := by
        rw [← neg_mul]
        exact mul_le_mul_of_nonneg_right (neg_abs_le ε) hxk_nonneg
      linarith [abs_nonneg ε]
    -- The perturbed point lies on `H`: `p(ε)·x(p*, w*) = w(ε)` (Walras + axis dot).
    have hH : ∑ j, (pstar j + ε * (Function.update (0 : Fin K → ℝ) k 1) j)
                * (demand pstar wstar).val j
            = wstar + ε * (demand pstar wstar).val k := by
      have hdotx : ∑ j, (Function.update (0 : Fin K → ℝ) k 1) j * (demand pstar wstar).val j
          = (demand pstar wstar).val k := by
        rw [Fintype.sum_eq_single k]
        · rw [Function.update_self]; ring
        · intro j hj; rw [Function.update_of_ne hj]; simp
      have hstep : ∑ j, (pstar j + ε * (Function.update (0 : Fin K → ℝ) k 1) j)
                * (demand pstar wstar).val j
          = (∑ j, pstar j * (demand pstar wstar).val j)
            + ε * (∑ j, (Function.update (0 : Fin K → ℝ) k 1) j * (demand pstar wstar).val j) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hstep, hpart1.1, hdotx]
    -- Part 1 (1b) puts `(p(ε), w(ε)) ≽* (p*, w*)`; `hrep` turns it into `v ≥ v*`.
    have hbip := hpart1.2 (fun i => pstar i + ε * (Function.update (0 : Fin K → ℝ) k 1) i)
      hppos (wstar + ε * (demand pstar wstar).val k) hwpos hH
    have hge := (hrep (fun i => pstar i + ε * (Function.update (0 : Fin K → ℝ) k 1) i)
      hppos (wstar + ε * (demand pstar wstar).val k) hwpos pstar hpstar wstar hwstar).mp hbip
    linarith [hge]
  -- The directional derivative of `v` along `(eₖ, xₖ)` vanishes (two-sided minimum).
  have hR : (∑ i, (Function.update (0 : Fin K → ℝ) k 1) i * gp pstar wstar i)
      + (demand pstar wstar).val k * gw pstar wstar = 0 :=
    aux_quotient_limit_zero_of_nonneg
      (fun ε => v (fun i => pstar i + ε * (Function.update (0 : Fin K → ℝ) k 1) i)
                  (wstar + ε * (demand pstar wstar).val k) - v pstar wstar)
      ((∑ i, (Function.update (0 : Fin K → ℝ) k 1) i * gp pstar wstar i)
        + (demand pstar wstar).val k * gw pstar wstar)
      δ₀ hδ₀pos hmin
      (fun η hη => hgrad pstar hpstar wstar hwstar
        (Function.update (0 : Fin K → ℝ) k 1) ((demand pstar wstar).val k) η hη)
  rwa [hdot] at hR

/-- **Part 2 of Roy's Claim — Roy's identity** (Lecture 6, p. 85, § "Roy's Identity"):
*"If the (indirect) preferences `≽*` are represented by a differentiable (indirect)
utility function `v`, then for every `k`: `−[∂v/∂pₖ(p*, w*)] / [∂v/∂w(p*, w*)]
= xₖ(p*, w*)`."*

Given the base preference `≽` (`pref`), monotone (`hmono`), with demand `x` (`demand`)
the `≽`-best bundle of each budget set (`hdemand`); an indirect utility `v` on the
parameter space that is **differentiable** — has an elementary gradient field
`(gp, gw)` (`hgrad : HasIndirectGradientField v gp gw`, with `gp = (∂v/∂p₁, …, ∂v/∂p_K)`
and `gw = ∂v/∂w`) — and **represents `≽*`** on `ℝ^{K+1}₊₊`
(`hrep : (p, w) ≽* (p', w') ↔ v(p, w) ≥ v(p', w')`); a reference point
`(p*, w*) ∈ ℝ^{K+1}₊₊` (`pstar`/`wstar`, positive); and the presupposition that the
denominator is nonzero (`hvw : ∂v/∂w(p*, w*) ≠ 0` — the book's own implicit condition
for writing the ratio, a LEAN-ONLY side condition); then for every commodity `k`,
Roy's identity holds:

`−[∂v/∂pₖ(p*, w*)] / [∂v/∂w(p*, w*)] = xₖ(p*, w*)`,

i.e. `−(gp p* w* k) / (gw p* w*) = (demand p* w*).val k`. Part 2's argument uses Part 1
(`roy_hyperplane_supporting`), so `hmono`/`hdemand` are load-bearing. `≽*` and `v`'s
representation are on the raw relation (L06-C2/C3 precedent, no bundled preference
smuggled in); differentiability is the elementary gradient field paralleling L04-C12
(no Mathlib `fderiv`). The division-free equivalent
`∂v/∂pₖ = −xₖ·∂v/∂w` needs no `hvw`; the ratio here transcribes the book's displayed
formula. Hypotheses are the Claim's named ones only — no continuity/convexity/uniqueness
of demand. See the section docstring and ledger `L06-CL1` for the full rationale. -/
theorem roy_identity {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K)) (hmono : pref.IsMonotone)
    (demand : (Fin K → ℝ) → ℝ → ↥(nonnegOrthant K))
    (hdemand : ∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
      pref.IsBestIn (budgetSet p w) (demand p w))
    (v : (Fin K → ℝ) → ℝ → ℝ)
    (gp : (Fin K → ℝ) → ℝ → (Fin K → ℝ)) (gw : (Fin K → ℝ) → ℝ → ℝ)
    (hgrad : HasIndirectGradientField v gp gw)
    (hrep : ∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
      ∀ p' : Fin K → ℝ, (∀ k, 0 < p' k) → ∀ w' : ℝ, 0 < w' →
        (budgetIndirectPreference pref demand p w p' w' ↔ v p w ≥ v p' w'))
    (pstar : Fin K → ℝ) (hpstar : ∀ k, 0 < pstar k)
    (wstar : ℝ) (hwstar : 0 < wstar)
    (hvw : gw pstar wstar ≠ 0) (k : Fin K) :
    (- (gp pstar wstar k)) / (gw pstar wstar) = (demand pstar wstar).val k := by
  -- The division-free proportionality `∂v/∂pₖ + xₖ · ∂v/∂w = 0` (needs no `hvw`).
  have hprop := aux_roy_gradient_proportional pref hmono demand hdemand
    v gp gw hgrad hrep pstar hpstar wstar hwstar k
  -- Divide by `∂v/∂w(p*, w*) ≠ 0` to recover the book's displayed ratio.
  rw [div_eq_iff hvw]
  linarith [hprop]

end Rubinstein.Lecture06
