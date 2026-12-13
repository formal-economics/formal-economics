/-
Lecture 6 — Indirect preferences over budget sets ("More Economic Agents",
Part I, § "Choosing Among Budget Sets").

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 6, printed p. 83 (PDF p. 93).

This file is the concept file for the *budget-set specialization* of Lecture 6's
indirect preferences: the relation `≽*` an agent holds over budget-set parameters
`(p, w) ∈ ℝ^{K+1}₊₊`, induced from his basic preference `≽` over bundles by
comparing the bundles he would demand at each parameter. So far it contains:

* **page 83 (PDF p. 93), § "Choosing Among Budget Sets"** — the *indirect
  preferences* `≽*` on `ℝ^{K+1}₊₊`, `(p, w) ≽* (p′, w′)` iff `x(p, w) ≽ x(p′, w′)`
  — the pullback of `≽` along the demand function `x` (`budgetIndirectPreference`).
* **pages 83–84 (PDF pp. 93–94)** — the book's four numbered *properties of the
  indirect preferences* `≽*`, each a separate top-level theorem: (1) invariance to
  presentation (`budgetIndirectPreference_scale_indiff`); (2) monotonicity, split
  by the book's own deliberate strict/weak asymmetry into weakly-decreasing-in-price
  (`budgetIndirectPreference_of_price_le`) and strictly-increasing-in-wealth
  (`strict_budgetIndirectPreference_of_wealth_lt`); (3) continuity — `≻*` is
  preserved on neighborhoods (`strict_budgetIndirectPreference_locallyPreserved`);
  (4) the "quasi-convexity of the indirect utility" property of Fig 6.1
  (`budgetIndirectPreference_quasiconvex`).

This is the consumer-theory counterpart of the general indirect preferences over
abstract choice sets in `IndirectPreferences.lean` (L06-D1): there the choice
problems are arbitrary sets `A ∈ D` and the choice function is the abstract `C≽`;
here the choice problems are the budget sets `B(p, w)` parametrized by `(p, w)`
and the choice function is Lecture 5's demand function `x(p, w)`. It lives in its
own concept file (CLAUDE.md §2.3/§3.1) because it rests on a different apparatus —
the commodity space `ℝ^K₊`, the demand function, budget sets (Lectures 4–5) — than
the abstract-choice `IndirectPreferences.lean` (already past the ≈300-line split
threshold), which it therefore does not extend.

Import narrowly (CLAUDE.md §3.4). The *definition* `x(p, w) ≽ x(p′, w′)` references
only the base preference `≽` (`WeakPreference`, L01-D2) and the demand map `x` into
the commodity space `ℝ^K₊` (`nonnegOrthant`, L04-D1). The *property claims* below
additionally use the budget set `B(p, w)` (`budgetSet`, Lecture 5), the `≽`-best
characterization of demand (`WeakPreference.IsBestIn`, Lecture 3), monotonicity and
continuity of `≽` (L04-D1 / L04-D4), and — for the continuity property — the
continuity of the demand function (`demand_continuous_of_isContinuous`, L05-C7). All
of these are re-exported through `Rubinstein.Lecture05.DemandFunction` (which imports
`Lecture05.ConsumerProblem` → `Lecture03.Choice`, `Lecture04.Continuity` →
`Lecture04.Monotonicity`), so the file imports exactly that one project module — the
single narrow project import the whole file needs (never a bare `import Mathlib`).
The demand function `x` is Lecture 5's witness-datum, entering as a value of the very
type Lecture 5 gives it; the standing setup (the demand's well-definedness and the
classical assumptions on `≽`) is carried as explicit hypotheses by the property
claims that use it, exactly as Lecture 5 carries the demand's `hdemand`/`huniq` on
each demand claim — see the properties' section docstring below.
-/

import Rubinstein.Lecture05.DemandFunction

namespace Rubinstein.Lecture06

open Rubinstein.Lecture01 Rubinstein.Lecture04 Rubinstein.Lecture05

/-!
## The indirect preferences `≽*` over budget sets
### (Lecture 6, p. 83 — § "Choosing Among Budget Sets")

*"A budget set is characterized by the `K + 1` parameters `(p, w)`. We assume that
he has a preference relation `≽` on the set of bundles satisfying the classical
assumptions (monotonicity, continuity and convexity) and that demand, `x(p, w)`,
is always well-defined. This leads to the following definition of the indirect
preferences `≽∗` on the set `ℝ^{K+1}₊₊`: `(p, w) ≽∗ (p′, w′)` if
`x(p, w) ≽ x(p′, w′)`."*

This is a *definition*: it introduces a binary relation `≽*` on the parameter
space `ℝ^{K+1}₊₊` of budget sets, comparing two price–wealth pairs by comparing —
under the basic `≽` on bundles — the bundle the agent would demand at each. It is
the **pullback of the base preference `≽` along the demand map `x`**: the
budget-set specialization of the general indirect preferences of L06-D1
(`IndirectPreferences.lean`), with the abstract choice problems `A ∈ D` taken to be
the budget sets `B(p, w)` and the abstract choice function `C≽` taken to be the
demand function `x(p, w)` (Lecture 5).

### Modeling decisions

**The defining clause references only `≽` and `x` — the structural call.** The
book's *defining biconditional* `(p, w) ≽* (p′, w′) ↔ x(p, w) ≽ x(p′, w′)` mentions
exactly two objects: the base preference `≽` and the demand map `x`. The
subsection's *other* standing assumptions — monotonicity, continuity and convexity
of `≽` (Lecture 4's three classical assumptions), and the well-definedness of the
demand `x` (that every consumer problem has a unique solution, so `x` is a
single-valued function) — sit in the book's "We assume … *This leads to* the
following definition" *setup*, not in the "following definition" itself: they power
the later *properties* of `≽*` (the book's numbered list — invariance to
presentation, monotonicity, continuity — each a separate item) and underlie `x`
being the actual demand function, but they are **not** part of the defining clause.
So the Lean definition carries only the two referenced objects, `pref` (`≽`) and
`demand` (`x`); none of monotonicity / continuity / convexity / well-definedness
sits in it. This is the extractor's delegated structural call, resolved this way —
neither the classical assumptions nor the well-definedness of `x` in the
definition, only `≽` and `x` — and it drops nothing: those standing assumptions are
carried as explicit hypotheses by the *later claims* about `≽*` (separate items),
exactly as Lecture 5 carries the demand's well-definedness on each demand claim
(next paragraph).

**`x` is Lecture 5's demand function, reused as a witness-datum.** Lecture 5 renders
the demand function `x(p, w)` not as a stand-alone `def` but as a *witness-datum*: a
total function `demand : (Fin K → ℝ) → ℝ → ↥(nonnegOrthant K)` whose defining
property — `demand p w` is *the unique* `≽`-best bundle of `B(p, w)`, for every
`(p, w)` in the domain `ℝ^{K+1}₊₊` — is carried by hypotheses `hdemand`/`huniq` on
each claim (see `DemandFunction.lean`: this keeps the standing "unique-solution"
assumption visible in signatures rather than buried in a definition). `≽*` reuses
that same datum: `demand` here is the very `demand` of Lecture 5. Being a
witness-datum, `demand` is already a single-valued total function *by its type*, so
`≽*`'s definition — the pullback `pref.rel (demand p w) (demand p′ w′)` — is
well-formed for the datum alone; the content that makes `demand` the *actual* demand
function (`hdemand`/`huniq`) is the well-definedness standing assumption, carried by
the later claims, not by this definition. (Contrast L06-D1, whose `indirectPreference`
*does* carry `hwd`: there the choice function `C≽` is *constructed* by choice from
`hwd`, a denotation necessity; here `demand` is a *given* datum, so no such
hypothesis is definitionally required, and adding it would be an unused binder plus a
gratuitous Lecture-5 import.)

**Carrier and domain — the `ℝ^{K+1}₊₊` totalization precedent.** `≽*` is a relation
on the parameter space `ℝ^{K+1}₊₊` — pairs `(p, w)` with every price `pₖ > 0` and
wealth `w > 0`. Following the project's established handling of this exact domain
(Lecture 5's `budgetSet`, `demand`, `demandCorrespondence`; playbook A5), the
relation is **totalized**: `budgetIndirectPreference pref demand` is a relation on
all pairs `(p : Fin K → ℝ)` `(w : ℝ)`, with the standing positivity `ℝ^{K+1}₊₊`
carried as explicit hypotheses by the *claims* about `≽*` (a Definition has no
conclusion to weaken; off the positive domain the values are unreferenced junk,
since `demand` itself is constrained only there). Prices and wealth are kept as two
separate arguments `p w p′ w′`, matching `demand p w` / `budgetSet p w` throughout
Lecture 5.

**Definitional "if" read as "iff".** The book writes "`(p, w) ≽∗ (p′, w′)` **if**
`x(p, w) ≽ x(p′, w′)`" — the standard definitional "if". Rendered as a `def`, so
`(p, w) ≽* (p′, w′)` holds *exactly when* `x(p, w) ≽ x(p′, w′)`, by definitional
equality.

**Nothing strengthened.** `≽` is the plain Lecture-1 preference relation
(`WeakPreference`, L01-D2: reflexive, complete-on-distinct, transitive) — not an
order, not antisymmetric. `K : ℕ` is left a free datum (no `K ≥ 1`, the extractor's
mild inferred flag), matching Lecture 4/5 (`L04-D1`, `L05-C1`–`C8`): at `K = 0` the
carrier is a single point and the relation is trivially total, a faithful degenerate
case, not the intended content, which lives at `K ≥ 1`. `budgetIndirectPreference`
is `Prop`-valued and takes `demand` as a datum (no choice extraction), so it needs
no `noncomputable` marker.
-/

/-- **The indirect preferences `≽*` over budget sets** (Lecture 6, p. 83, § "Choosing
Among Budget Sets"). Given the basic preference relation `≽` on the commodity space
`X = ℝ^K₊` (`pref : WeakPreference ↥(nonnegOrthant K)`, L01-D2 / L04-D1) and the
demand function `x` (`demand`, Lecture 5's witness-datum of type
`(Fin K → ℝ) → ℝ → ↥(nonnegOrthant K)`), the *indirect preferences* `≽*` relate the
price–wealth pairs `(p, w)` and `(p′, w′)` exactly when the bundle the agent would
demand at `(p, w)` is weakly preferred, under the basic `≽`, to the bundle he would
demand at `(p′, w′)`:

`(p, w) ≽* (p′, w′)  ↔  x(p, w) ≽ x(p′, w′)`.

It is the pullback of `≽` along `x` — the budget-set specialization of L06-D1's
general indirect preferences (`IndirectPreferences.lean`), with budget sets as the
choice problems and the demand `x` as the choice function. The defining clause
references only `≽` and `x`; the subsection's other standing assumptions —
monotonicity / continuity / convexity of `≽`, and the well-definedness of `x` — are
**not** carried here (they are the setup of the later claims about `≽*`, exactly as
Lecture 5 carries the demand's `hdemand`/`huniq`). The relation is totalized over
all `(p, w)` (the `budgetSet` / `demand` precedent; the domain `ℝ^{K+1}₊₊` enters the
claims as explicit positivity hypotheses), and the book's definitional "if" is a
`def`, so the biconditional holds by definitional equality. See the section docstring
above for the full modeling rationale. -/
def budgetIndirectPreference {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K))
    (demand : (Fin K → ℝ) → ℝ → ↥(nonnegOrthant K))
    (p : Fin K → ℝ) (w : ℝ) (p' : Fin K → ℝ) (w' : ℝ) : Prop :=
  pref.rel (demand p w) (demand p' w')

/-!
## Properties of the indirect preferences `≽*`
### (Lecture 6, pp. 83–84 — the book's numbered list)

*"Following are some properties of indirect preferences:*
1. *Invariance to presentation: `(λp, λw) ∼∗ (p, w)` for all `p, w, λ > 0`. This
   follows from `x(λp, λw) = x(p, w)`.*
2. *Monotonicity: The indirect preferences are weakly decreasing in `pₖ` and
   strictly increasing in `w`. …*
3. *Continuity: If `(p, w) ≻∗ (p′, w′)`, then `y = x(p, w) ≻ x(p′, w′) = y′`. By
   continuity, there are neighborhoods … such that … `z ≻ z′`. By continuity of the
   demand function, there is a neighborhood around `(p, w)` … For any two budget sets
   in these two neighborhoods, `≻∗` is preserved.*
4. *"Concavity": If `(p¹, w¹) ≽∗ (p², w²)`, then for all `1 ≥ λ ≥ 0` we have
   `(p¹, w¹) ≽∗ (λp¹ + (1−λ)p², λw¹ + (1−λ)w²)` (see fig. 6.1)."*

The book presents these as a numbered list of distinct properties, each with its own
short inline argument. They are **four (five) separate top-level theorems**, not one
conjunction: they have different conclusions and — the point of the modeling below —
different hypothesis footprints, and folding them together would hide which
assumption each one actually rests on (CLAUDE.md §2.5, §2.3).

### Modeling decisions

**`≻*` and `∼*` are rendered as the explicit strict / indifferent parts of the raw
relation `≽*` (`budgetIndirectPreference`).** The book writes `≻*` (property 3) and
`∼*` (property 1) without redefining them; they are the strict and indifferent parts
of `≽*`, and since `≽*` tracks `≽` on the demanded bundles, `(p,w) ≻* (p′,w′)` is
`x(p,w) ≻ x(p′,w′)` and `(p,w) ∼* (p′,w′)` is `x(p,w) ∼ x(p′,w′)`. They are spelled
out inline — `∼*` as `≽* ∧ (flip ≽*)`, `≻*` as `≽* ∧ ¬(flip ≽*)` — on the *raw*
relation `budgetIndirectPreference`, **not** as `WeakPreference.Strict`/`.Indiff` of
a bundled `≽*`: `budgetIndirectPreference` is a plain `Prop`-valued relation, not a
`WeakPreference`, and keeping `≽*` visible as the subject of each property is the
faithful rendering (the L06-C3 precedent: `≻*` on the raw relation, so no
"`≽*` is a preference relation" fact is smuggled in as a premise).

**Each property carries only its genuine load-bearing hypotheses — the classical
assumptions and the demand-datum clauses enter a claim only where its book argument
uses them (the delegated §2.5 call).** The subsection's standing setup — `≽` monotone,
continuous, convex, and demand `x` well-defined — is the ambient context under which
`≽*` is *defined* (it is what makes `x` an actual demand function); it is **not** a
per-property hypothesis bundle. Rubinstein proves each property from the weakest
conditions its argument needs, and this project renders the demand function `x` as a
*witness-datum* whose defining clauses (`hdemand` = `x(p,w)` is the `≽`-best bundle of
`B(p,w)`, `huniq` = uniqueness, `hhomog` = homogeneity of degree zero) are carried
exactly where used — precisely as Lecture 5 does (L05-C1 continuity only, L05-C6
monotone only, L05-C7 `hdemand`+`huniq`, L05-C9/C10 `hdemand`+`hhomog`). Bolting the
full classical bundle (or all the demand clauses) onto every property would be silent
strengthening — a weaker theorem than the book's, and forbidden by CLAUDE.md §2.5 / §7
red line 4. The audited footprints, read off each argument:
* **(1) invariance:** `hhomog` + reflexivity of `≽` (both free of any classical
  assumption on `≽`; the book's own one-line proof cites only `x(λp,λw) = x(p,w)`).
* **(2a) weak in price:** `hdemand` alone — `p ≤ p′` gives `B(p′,w) ⊆ B(p,w)` (using
  the bundles' nonnegativity), so the demand at `(p′,w)` is feasible at `(p,w)` where
  the demand at `(p,w)` is `≽`-best. No monotonicity/continuity/convexity of `≽`.
* **(2b) strict in wealth:** `hdemand` **and monotonicity** of `≽` (its strict
  clause) + transitivity — more wealth affords a strictly larger bundle. Monotonicity
  is genuinely load-bearing here (without it, `≽*` under total indifference is not
  strict). No continuity/convexity.
* **(3) continuity:** **continuity** of `≽` (`hcont`) — which also underwrites the
  continuity of the demand function `x` (L05-C7, itself needing `hdemand`+`huniq`),
  invoked in the book's argument. No monotonicity/convexity.
* **(4) quasi-convexity:** `hdemand` + transitivity of `≽` — a pure budget-set
  convex-combination argument. No monotonicity/continuity/convexity of `≽`.
* **Convexity of `≽` is load-bearing for none of the four**: in the book it (with
  continuity) guarantees demand is single-valued, a role played here by `huniq`; so it
  appears in no property signature. (`huniq` itself is load-bearing only for (3).)

**Property 2 is two theorems, with the strict / weak asymmetry preserved, not tidied.**
The book states "weakly decreasing in `pₖ` and strictly increasing in `w`" — two
clauses with different dependencies (2b needs monotonicity, 2a does not) and different
conclusions (weak `≽*` for price, strict `≻*` for wealth). They are split so each
dependency is visible. The asymmetry is deliberate and load-bearing: a strict-in-price
statement would be **false** (raising a price weakly can leave demand — hence `≽*` —
unchanged), and a merely-weak-in-wealth statement would drop the book's own claim.
The price monotonicity is stated with the **componentwise (full-vector) order**
`∀ k, p k ≤ p′ k` (same `w`): this is the direct rendering of the budget-inclusion
argument `B(p′,w) ⊆ B(p,w)`, and it captures "weakly decreasing in each `pₖ`" (the
single-coordinate reading is its special case `p′ⱼ = pⱼ` for `j ≠ k`).

**Property 4's name follows the displayed formula, not either disputed label.** The
book's section title calls it *"Concavity"* (in scare quotes), while Fig 6.1's caption
says the indirect utility is *quasi-convex*. The displayed inequality is exactly
quasi-convexity of the indirect utility `v` (`v(λa+(1−λ)b) ≤ max{v(a), v(b)}`, i.e. the
better endpoint `≽*`-dominates the whole segment), so the theorem is named
`budgetIndirectPreference_quasiconvex` after that content (Fig 6.1). Both book labels
are recorded here; nothing hinges on the name — the statement is the displayed formula.

**Domain positivity `ℝ^{K+1}₊₊` is carried per property; the scaled / combined point's
positivity is entailed, not premised.** Each property's parameters carry the standing
`p ≫ 0`, `w > 0` of the parameter space `ℝ^{K+1}₊₊` (on which `≽*` lives). The scaled
point `(λp, λw)` (property 1, `λ > 0`) and the convex-combination point
`(λp¹+(1−λ)p², λw¹+(1−λ)w²)` (property 4, `λ ∈ [0,1]`) lie in `ℝ^{K+1}₊₊`
automatically — that is derived inside the proof from the endpoints' positivity, never
added as a hypothesis (the demand `x` being total, the values there are defined for the
datum alone; playbook D2's "no entailed guard").
-/

/-- **Property 1 — invariance to presentation** (Lecture 6, p. 83, property 1). For a
demand function `x` that is *homogeneous of degree zero* (`hhomog`), scaling both prices
and wealth by any `λ > 0` leaves the indirect preferences unchanged:
`(λp, λw) ∼* (p, w)`. Here `∼*` is the indifferent part of `≽*` (`budgetIndirectPreference`)
— both `(λp, λw) ≽* (p, w)` and `(p, w) ≽* (λp, λw)` — which unfolds to
`x(λp, λw) ∼ x(p, w)`. The book's one-line argument: "this follows from
`x(λp, λw) = x(p, w)`" (homogeneity) together with reflexivity of `≽`; those are the
only two facts used, so the signature carries `hhomog` and no classical assumption on
`≽` and no `hdemand`/`huniq` (see the section docstring for this delegated §2.5 call).
`hhomog` is the exact Lecture-5 homogeneity clause; positivity of `(λp, λw)` follows
from `hp`/`hw`/`hlam`. -/
theorem budgetIndirectPreference_scale_indiff {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K))
    (demand : (Fin K → ℝ) → ℝ → ↥(nonnegOrthant K))
    (hhomog : ∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
      ∀ lam : ℝ, 0 < lam → demand (fun k => lam * p k) (lam * w) = demand p w)
    (p : Fin K → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w)
    (lam : ℝ) (hlam : 0 < lam) :
    budgetIndirectPreference pref demand (fun k => lam * p k) (lam * w) p w ∧
      budgetIndirectPreference pref demand p w (fun k => lam * p k) (lam * w) := by
  have h : demand (fun k => lam * p k) (lam * w) = demand p w :=
    hhomog p hp w hw lam hlam
  unfold budgetIndirectPreference
  rw [h]
  exact ⟨pref.refl _, pref.refl _⟩

/-- **Property 2a — weakly decreasing in prices** (Lecture 6, p. 83, property 2, first
clause). Raising every price weakly (at the same wealth) never helps: if `p ≤ p′`
componentwise, then `(p, w) ≽* (p′, w)`. The book's argument is "shrinking the choice
set is never beneficial" — `p ≤ p′` gives `B(p′, w) ⊆ B(p, w)` (using that bundles are
nonnegative), so `x(p′, w)` is feasible at `(p, w)`, where `x(p, w)` is the `≽`-best
bundle (`hdemand`); hence `x(p, w) ≽ x(p′, w)`. The conclusion is **weak** `≽*`, not
strict — the deliberate asymmetry with property 2b (a strict-in-price claim would be
false). The only hypothesis about `x` is `hdemand` (the `≽`-best characterization of
demand); no monotonicity / continuity / convexity of `≽`, no `huniq` / `hhomog` — see
the section docstring. Componentwise price order `∀ k, p k ≤ p′ k` is the direct
rendering of the budget-inclusion argument. -/
theorem budgetIndirectPreference_of_price_le {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K))
    (demand : (Fin K → ℝ) → ℝ → ↥(nonnegOrthant K))
    (hdemand : ∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
      pref.IsBestIn (budgetSet p w) (demand p w))
    (p p' : Fin K → ℝ) (hp : ∀ k, 0 < p k) (hp' : ∀ k, 0 < p' k)
    (w : ℝ) (hw : 0 < w) (hle : ∀ k, p k ≤ p' k) :
    budgetIndirectPreference pref demand p w p' w := by
  -- `x(p, w)` is `≽`-best on `B(p, w)`.
  have hbest := hdemand p hp w hw
  -- `x(p', w)` is feasible at `(p', w)`: `∑ₖ p′ₖ x(p′,w)ₖ ≤ w`.
  have hfeas' : ∑ k, p' k * (demand p' w).val k ≤ w := (hdemand p' hp' w hw).1
  -- Since `p ≤ p′` componentwise and bundles are nonnegative, `B(p′, w) ⊆ B(p, w)`,
  -- so `x(p′, w)` is feasible at `(p, w)`.
  have hmem : demand p' w ∈ budgetSet p w := by
    have hstep : ∑ k, p k * (demand p' w).val k ≤ ∑ k, p' k * (demand p' w).val k := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_right (hle k) ((demand p' w).2 k)
    exact le_trans hstep hfeas'
  -- Optimality of `x(p, w)` on `B(p, w)` gives `x(p, w) ≽ x(p′, w)`.
  exact hbest.2 (demand p' w) hmem

/-- (Internal helper, not a book item — CLAUDE.md §2.8.) Affordable strict-improvement
bundle for the wealth-monotonicity property: from budget slack `∑ₖ pₖxₖ < w` (and
`0 < ∑ₖ pₖ`, which holds when `K ≥ 1`), the uniform bump `δ := (w − ∑ₖ pₖxₖ)/(∑ₖ pₖ) > 0`
gives a still-affordable bundle `y := x + δ·𝟙` that is strictly larger than `x` in every
coordinate — so monotonicity's strict clause makes `y ≻ x`. (This is the same
construction as Lecture 5's `walras_perturb`, reproved locally here so this file keeps a
single narrow project import; cf. the mirrored-sibling precedent, playbook C2/C4.) -/
lemma aux_wealth_perturb {K : ℕ} (p : Fin K → ℝ) (w : ℝ)
    (x : ↥(nonnegOrthant K)) (hpos : 0 < ∑ k, p k)
    (hslack : ∑ k, p k * x.val k < w) :
    ∃ y : ↥(nonnegOrthant K), (∀ k, x.val k < y.val k) ∧ y ∈ budgetSet p w := by
  set S := ∑ k, p k * x.val k with hS
  set δ := (w - S) / (∑ k, p k) with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]; exact div_pos (sub_pos.mpr hslack) hpos
  refine ⟨⟨fun k => x.val k + δ, fun k => add_nonneg (x.2 k) (le_of_lt hδpos)⟩, ?_, ?_⟩
  · intro k
    exact lt_add_of_pos_right (x.val k) hδpos
  · change ∑ k, p k * (x.val k + δ) ≤ w
    have hdist : ∑ k, p k * (x.val k + δ) = S + δ * (∑ k, p k) := by
      rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    have hcancel : δ * (∑ k, p k) = w - S := by
      rw [hδdef, div_mul_cancel₀ _ (ne_of_gt hpos)]
    rw [hdist, hcancel]; linarith

/-- **Property 2b — strictly increasing in wealth** (Lecture 6, p. 83, property 2,
second clause). More wealth is strictly better: if `w < w′` (at the same prices), then
`(p, w′) ≻* (p, w)`. The book's argument: "additional wealth makes it possible to
consume bundles containing more of all commodities" — `x(p, w) + ε·𝟙` is affordable at
`(p, w′)` for small `ε > 0` (feasibility of `x(p, w)`), and is strictly preferred to
`x(p, w)` by the **strict clause of monotonicity** (`hmono`); optimality of `x(p, w′)`
(`hdemand`) and transitivity of `≽` then give `x(p, w′) ≻ x(p, w)`. Here `≻*` is the
strict part of `≽*` — `(p, w′) ≽* (p, w)` and `¬ (p, w) ≽* (p, w′)`. Monotonicity is
genuinely load-bearing (under total indifference `≽*` is not strict), and it is the
*plain* monotonicity `IsMonotone` (L04-D1), not strong; no continuity/convexity, no
`huniq`/`hhomog` — see the section docstring. -/
theorem strict_budgetIndirectPreference_of_wealth_lt {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K)) (hmono : pref.IsMonotone)
    (demand : (Fin K → ℝ) → ℝ → ↥(nonnegOrthant K))
    (hdemand : ∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
      pref.IsBestIn (budgetSet p w) (demand p w))
    (p : Fin K → ℝ) (hp : ∀ k, 0 < p k) (w w' : ℝ) (hw : 0 < w) (hw' : 0 < w')
    (hlt : w < w') :
    budgetIndirectPreference pref demand p w' p w ∧
      ¬ budgetIndirectPreference pref demand p w p w' := by
  rcases isEmpty_or_nonempty (Fin K) with hemp | hne
  · -- `K = 0`: the hypotheses are contradictory. The strict clause of monotonicity fires
    -- vacuously (no coordinates), giving `x(p,w) ≻ x(p,w)`, refuted by irreflexivity.
    haveI := hemp
    exact absurd (hmono.2 (demand p w) (demand p w) (fun k => isEmptyElim k))
      (WeakPreference.Strict.irrefl pref _)
  · -- `K ≥ 1`: build the affordable strict improvement.
    haveI := hne
    have hpos : 0 < ∑ k, p k := Finset.sum_pos (fun k _ => hp k) Finset.univ_nonempty
    -- `x(p, w)` is feasible at `(p, w)`, hence strictly within budget at the larger `w′`.
    have hfeas : ∑ k, p k * (demand p w).val k ≤ w := (hdemand p hp w hw).1
    have hslack : ∑ k, p k * (demand p w).val k < w' := lt_of_le_of_lt hfeas hlt
    -- A bundle `y` strictly larger than `x(p, w)` in every coordinate, affordable at `(p, w′)`.
    obtain ⟨y, hylarger, hymem⟩ := aux_wealth_perturb p w' (demand p w) hpos hslack
    -- Monotonicity's strict clause: `y ≻ x(p, w)`.
    have hstrict : pref.Strict y (demand p w) := hmono.2 y (demand p w) hylarger
    -- Optimality of `x(p, w′)` on `B(p, w′)`: `x(p, w′) ≽ y`.
    have hrel : pref.rel (demand p w') y := (hdemand p hp w' hw').2 y hymem
    -- Mixed transitivity `≽ ∘ ≻ ⇒ ≻` gives `x(p, w′) ≻ x(p, w)` — the two goal conjuncts.
    exact ⟨pref.trans _ _ _ hrel hstrict.1,
      fun hba => hstrict.2 (pref.trans _ _ _ hba hrel)⟩

/-- **Property 3 — continuity** (Lecture 6, p. 83, property 3): `≻*` is preserved on
neighborhoods. If `(p, w) ≻* (p′, w′)`, there are radii `δ, δ′ > 0` such that every
parameter pair `(q, m) ∈ ℝ^{K+1}₊₊` within `δ` of `(p, w)` and every `(q′, m′) ∈
ℝ^{K+1}₊₊` within `δ′` of `(p′, w′)` still satisfy `(q, m) ≻* (q′, m′)` — i.e. `≻*` is
an open relation. The book's argument: `x(p, w) ≻ x(p′, w′)`, so by **continuity of
`≽`** (`hcont`) there are bundle-neighborhoods on which `≻` is preserved, and by
continuity of the demand function `x` (L05-C7, from `hcont` with `hdemand`+`huniq`)
there are parameter-neighborhoods whose demands fall in those bundle-neighborhoods. The
`δ`-balls and distances are the explicit Euclidean form of Lecture 4/5 (matching L05-C7's
`demand_continuous_of_isContinuous`), restricted to the strictly-positive parameter
domain. Hypotheses about `x`: `hdemand` and `huniq` (needed exactly to invoke the
demand-function continuity); no monotonicity/convexity, no `hhomog` — see the section
docstring. `≻*` is the strict part of `≽*` throughout. -/
theorem strict_budgetIndirectPreference_locallyPreserved {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K)) (hcont : pref.IsContinuous)
    (demand : (Fin K → ℝ) → ℝ → ↥(nonnegOrthant K))
    (hdemand : ∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
      pref.IsBestIn (budgetSet p w) (demand p w))
    (huniq : ∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
      ∀ z : ↥(nonnegOrthant K), pref.IsBestIn (budgetSet p w) z → z = demand p w)
    (p : Fin K → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w)
    (p' : Fin K → ℝ) (hp' : ∀ k, 0 < p' k) (w' : ℝ) (hw' : 0 < w')
    (hstrict : budgetIndirectPreference pref demand p w p' w' ∧
      ¬ budgetIndirectPreference pref demand p' w' p w) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ δ' : ℝ, 0 < δ' ∧
      ∀ q : Fin K → ℝ, (∀ k, 0 < q k) → ∀ m : ℝ, 0 < m →
        Real.sqrt ((∑ k, (q k - p k) ^ 2) + (m - w) ^ 2) < δ →
      ∀ q' : Fin K → ℝ, (∀ k, 0 < q' k) → ∀ m' : ℝ, 0 < m' →
        Real.sqrt ((∑ k, (q' k - p' k) ^ 2) + (m' - w') ^ 2) < δ' →
        budgetIndirectPreference pref demand q m q' m' ∧
          ¬ budgetIndirectPreference pref demand q' m' q m := by
  -- `≻*` on demands is the strict `≻` on the demanded bundles.
  have hstr : pref.Strict (demand p w) (demand p' w') := hstrict
  -- Continuity of `≽`: a common bundle-radius `ε` on which `≻` survives.
  obtain ⟨ε, hε, hεnbhd⟩ := hcont (demand p w) (demand p' w') hstr
  -- Continuity of demand at each parameter point gives the two parameter radii.
  obtain ⟨δ, hδ, hδspec⟩ :=
    demand_continuous_of_isContinuous pref hcont demand hdemand huniq p hp w hw ε hε
  obtain ⟨δ', hδ', hδ'spec⟩ :=
    demand_continuous_of_isContinuous pref hcont demand hdemand huniq p' hp' w' hw' ε hε
  refine ⟨δ, hδ, δ', hδ', ?_⟩
  intro q hq m hm hqmball q' hq' m' hm' hq'm'ball
  -- The two demands land in the `ε`-balls around `x(p,w)` and `x(p′,w′)`.
  have h1 : Real.sqrt (∑ k, ((demand q m).val k - (demand p w).val k) ^ 2) < ε :=
    hδspec q hq m hm hqmball
  have h2 : Real.sqrt (∑ k, ((demand q' m').val k - (demand p' w').val k) ^ 2) < ε :=
    hδ'spec q' hq' m' hm' hq'm'ball
  -- Hence `≻` is preserved on the demanded bundles — the two goal conjuncts.
  exact hεnbhd (demand q m) (demand q' m') ⟨h1, h2⟩

/-- **Property 4 — quasi-convexity of the indirect utility** (Lecture 6, p. 84,
property 4; Fig 6.1). The better endpoint `≽*`-dominates the whole convex-combination
segment: if `(p¹, w¹) ≽* (p², w²)`, then for every `λ ∈ [0, 1]`,
`(p¹, w¹) ≽* (λp¹ + (1−λ)p², λw¹ + (1−λ)w²)`. This is exactly quasi-convexity of the
indirect utility `v` (`v(combination) ≤ max{v(a), v(b)}`, Fig 6.1's caption); the book's
section title calls it "Concavity" (scare-quoted), but the displayed formula is the
content, hence the `quasiconvex` name (see the section docstring). The book's argument:
let `z = x` at the combined point; feasibility gives `(λp¹+(1−λ)p²)·z ≤ λw¹+(1−λ)w²`,
so `p¹·z ≤ w¹` **or** `p²·z ≤ w²` (a convex combination cannot exceed its bound on both),
i.e. `z ∈ B(p¹, w¹)` or `z ∈ B(p², w²)`; optimality (`hdemand`) gives `x(p¹, w¹) ≽ z`
or `x(p², w²) ≽ z`, and with the hypothesis `x(p¹, w¹) ≽ x(p², w²)` plus transitivity,
`x(p¹, w¹) ≽ z`. The only hypothesis about `x` is `hdemand`; no monotonicity /
continuity / convexity of `≽`, no `huniq`/`hhomog`. Positivity of the combined point is
derived from the endpoints' positivity and `λ ∈ [0, 1]`, not premised. -/
theorem budgetIndirectPreference_quasiconvex {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K))
    (demand : (Fin K → ℝ) → ℝ → ↥(nonnegOrthant K))
    (hdemand : ∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
      pref.IsBestIn (budgetSet p w) (demand p w))
    (p1 : Fin K → ℝ) (hp1 : ∀ k, 0 < p1 k) (w1 : ℝ) (hw1 : 0 < w1)
    (p2 : Fin K → ℝ) (hp2 : ∀ k, 0 < p2 k) (w2 : ℝ) (hw2 : 0 < w2)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hpref : budgetIndirectPreference pref demand p1 w1 p2 w2) :
    budgetIndirectPreference pref demand p1 w1
      (fun k => lam * p1 k + (1 - lam) * p2 k) (lam * w1 + (1 - lam) * w2) := by
  -- The combined price/wealth point and the bundle `z = x` demanded there.
  set c : Fin K → ℝ := fun k => lam * p1 k + (1 - lam) * p2 k with hc_def
  set cw : ℝ := lam * w1 + (1 - lam) * w2 with hcw_def
  -- The combined point lies in `ℝ^{K+1}₊₊` (derived, not premised).
  have hc : ∀ k, 0 < c k := by
    intro k
    simp only [hc_def]
    nlinarith [hp1 k, hp2 k, mul_nonneg hlam0 (hp1 k).le,
      mul_nonneg (by linarith : (0:ℝ) ≤ 1 - lam) (hp2 k).le]
  have hcw : 0 < cw := by
    simp only [hcw_def]
    nlinarith [mul_nonneg hlam0 hw1.le,
      mul_nonneg (by linarith : (0:ℝ) ≤ 1 - lam) hw2.le]
  -- Feasibility of `z` at the combined budget: `(λp¹+(1−λ)p²)·z ≤ λw¹+(1−λ)w²`.
  have hzfeas : ∑ k, c k * (demand c cw).val k ≤ cw := (hdemand c hc cw hcw).1
  -- Split the combined budget sum along the price convex combination.
  have hsplit : ∑ k, c k * (demand c cw).val k
      = lam * (∑ k, p1 k * (demand c cw).val k)
        + (1 - lam) * (∑ k, p2 k * (demand c cw).val k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [hc_def]
    ring
  -- Rewrite feasibility into the convex-combination form (`cw` unfolds definitionally).
  have hcombined : lam * (∑ k, p1 k * (demand c cw).val k)
      + (1 - lam) * (∑ k, p2 k * (demand c cw).val k) ≤ lam * w1 + (1 - lam) * w2 := by
    rw [← hsplit]; exact hzfeas
  -- A convex combination cannot exceed its bound on both parts: `p¹·z ≤ w¹` or `p²·z ≤ w²`.
  have hdisj : (∑ k, p1 k * (demand c cw).val k ≤ w1)
      ∨ (∑ k, p2 k * (demand c cw).val k ≤ w2) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have ha : 0 < (∑ k, p1 k * (demand c cw).val k) - w1 := sub_pos.mpr h1
    have hb : 0 < (∑ k, p2 k * (demand c cw).val k) - w2 := sub_pos.mpr h2
    -- If both strictly exceed their bounds, the convex combination does too.
    have key : 0 < lam * ((∑ k, p1 k * (demand c cw).val k) - w1)
        + (1 - lam) * ((∑ k, p2 k * (demand c cw).val k) - w2) := by
      nlinarith [mul_nonneg hlam0 ha.le,
        mul_nonneg (by linarith : (0:ℝ) ≤ 1 - lam) hb.le]
    nlinarith [key, hcombined]
  -- `z ∈ B(p¹,w¹)` or `z ∈ B(p²,w²)`; optimality (and `hpref` + transitivity) closes it.
  have hpref' : pref.rel (demand p1 w1) (demand p2 w2) := hpref
  rcases hdisj with hmem1 | hmem2
  · exact (hdemand p1 hp1 w1 hw1).2 (demand c cw) hmem1
  · have hz2 : pref.rel (demand p2 w2) (demand c cw) :=
      (hdemand p2 hp2 w2 hw2).2 (demand c cw) hmem2
    exact pref.trans _ _ _ hpref' hz2

end Rubinstein.Lecture06
