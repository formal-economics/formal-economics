/-
Lecture 5 — Demand: Consumer Choice — the compensated law of demand.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 5, § "'The Law of Demand'", printed pp. 77–78
(PDF pp. 87–88); statement and proof printed p. 78 (the lecture's last formal
item, just before the Bibliographic Notes); compensated-price-change setting
and fig. 5.4 printed p. 77; demand-function definition printed p. 66; Walras'
law printed p. 70; the Weak Axiom of Revealed Preference (consumer-model form)
printed p. 74; budget-set setting printed p. 66.

This file is the concept file for the **compensated law of demand** — the
comparison of demand across a *compensated price change* `(p, w) → (p′, w′)`
with `w′ = p′·x(p, w)`, the wealth exactly compensating the consumer to afford
the old bundle at the new prices — and formalizes the lecture's closing Claim
(printed p. 78):

> "**Claim:** Let `x` be a demand function satisfying Walras' law and WA and
> `B(p, w)` some budget set. Let `w′ = p′·x(p, w)`, then either
> `x(p′, w′) = x(p, w)` or `[p′ − p]·[x(p′, w′) − x(p, w)] < 0`."

(`compensated_law_of_demand`, this file.) The surrounding passage stresses
that the claim holds for **any** demand function satisfying only the two
axioms — "the claim holds for any demand function and not necessarily to one
which induces from a maximization of some preference relation" — so no
preference relation, rationalizability, monotonicity, continuity, or convexity
appears anywhere in the statement. (The passage also names the compensated
demand function `y(p′) = x(p′, p′·x(p, w))` and remarks that the claim implies
`y_k` is decreasing in `p_k` — motivation/commentary, not part of the Claim.)

Why its own file (CLAUDE.md §2.3, §3.1): the compensated law of demand is the
concept of the book's closing section ("'The Law of Demand'", printed
pp. 77–78) — a comparative-statics property of an *arbitrary* demand function
under the two revealed-preference axioms — distinct from
`RationalizableDemand.lean` (pp. 72–75: whether a demand function is
consistent with preference maximization), from `DemandFunction.lean`
(pp. 70–71: the demand function *induced* by a given preference), and from
`WalrasLaw.lean` (p. 70: a property of solutions of one consumer problem under
monotonicity). Dependencies run one way: this file imports earlier Lecture 5
material only (CLAUDE.md §3.3).

Binder naming: as in the sibling Lecture-5 files, the book reserves `w` for
*wealth*, and the demand-function binder is `demand` (the book's `x(·,·)` —
the letter `x` is kept for bundles). No preference binder exists: the Claim
has no preference relation.

Import narrowly (CLAUDE.md §3.4): `Rubinstein.Lecture05.ConsumerProblem`
supplies `budgetSet` (and, transitively, `nonnegOrthant`);
`Mathlib.Algebra.BigOperators.Group.Finset.Basic` supplies the finite sum
`∑ k, …` used by the written-out inner products.
-/

import Rubinstein.Lecture05.ConsumerProblem
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Rubinstein.Lecture05

open Rubinstein.Lecture04

/-!
## The compensated law of demand (Lecture 5, printed p. 78)

The book (printed p. 78, § "'The Law of Demand'"):

> "**Claim:** Let `x` be a demand function satisfying Walras' law and WA and
> `B(p, w)` some budget set. Let `w′ = p′·x(p, w)`, then either
> `x(p′, w′) = x(p, w)` or `[p′ − p]·[x(p′, w′) − x(p, w)] < 0`."

One-way implication (hypotheses ⇒ disjunction), universally quantified over
the budget set `B(p, w)` ("some budget set") and the new price vector `p′`,
with `w′` *defined* as the compensated wealth `p′·x(p, w)`. The two disjuncts
are mutually exclusive as a matter of arithmetic (equal bundles give dot
product `0`, not `< 0`), so the inclusive `∨` is equivalent to the conditional
form in which the book's proof argues ("Assume that `x(p′, w′) ≠ x(p, w)` …").

### Modeling decisions

* **The demand function is a quantified datum with the p. 66 definitional
  clauses as hypotheses** — the witness-datum pattern of `L05-C3`–`L05-C9`.
  `demand : (Fin K → ℝ) → ℝ → ↥(nonnegOrthant K)` is the book's `x(·,·)`;
  "assigns … a **unique** bundle" is borne by `demand` being a Lean *function*
  (single-valued by type); `hdemand` is the valuedness clause
  `x(p, w) ∈ B(p, w)` and `hhomog` the homogeneity-of-degree-zero clause —
  both kept although the Claim's own sentence never invokes them separately:
  they are part of the book's defined term "demand function", which the Claim
  quantifies over (exactly the `L05-C9` treatment; trimming them would state
  the Claim about a wider class of functions than the book's). `demand` is
  total over all `(p, w)`; every clause carries the book's domain `ℝ^{K+1}₊₊`
  (every price `pₖ > 0`, wealth `w > 0`, the p. 66 standing setting) as
  explicit positivity antecedents; off that domain the values are unreferenced
  junk that changes no mathematics (playbook A5, the `budgetSet` precedent).
* **"Satisfying Walras' law" = the demand-function property**
  `p·x(p, w) = w` for every admissible `(p, w)` (`hwalras`) — the property the
  book names Walras' law when predicated of a demand function (its content
  pinned by the p. 70 Claim's parenthetical "located on its budget curve
  (that is, `p·x = w`)", and invoked as a demand-function property at
  pp. 75, 78). For a preference-induced demand it is *derived* from
  monotonicity (`L05-C6`); here it is *assumed* of the arbitrary demand
  function, exactly as the Claim's "satisfying" requires — the book's p. 78
  proof uses it at both `(p, w)` and `(p′, w′)`. Written with the explicit
  inner product `∑ₖ pₖ xₖ` of `budgetSet`. (`hwalras` implies `hdemand`'s
  inequality, so keeping both adds no strength; `hdemand` stays as part of
  the defined term, per the previous bullet.)
* **"Satisfying WA" = the consumer-model inequality form** (printed p. 74:
  "In the context of the consumer model, the Weak Axiom can be written as: if
  `x(p, w) ≠ x(p′, w′)` and `p·x(p′, w′) ≤ w`, then `p′·x(p, w) > w′`"),
  quantified over pairs of the demand function's domain `ℝ^{K+1}₊₊` (`hwa`) —
  the form the book's p. 78 proof invokes ("By WA, the right-hand side of the
  equation is less than 0"). The book also gives WA abstractly ("it is
  impossible that both `a` is revealed to be better than `b` and `b` is
  revealed to be better than `a`", p. 74); read literally with `a = b` that
  form is instantly violated, and the book's own consumer-model rewriting
  makes the distinctness `x(p, w) ≠ x(p′, w′)` explicit — it is the operative
  hypothesis (the extractor's recorded resolution of the discrepancy between
  the two formulations).
* **`w′` is a quantified datum bound by its defining equation**
  `hw' : w′ = p′·x(p, w)` — the book's "Let `w′ = p′·x(p, w)`", in the curried
  house form (`L05-C9`'s `ha : a = demand p w` precedent): logically
  equivalent to substituting the sum everywhere, and it keeps the conclusion
  in the book's shape. `w′` is *not* a free wealth choice — the equation pins
  it to the compensated wealth.
* **`p′` carries the explicit positivity `hp'`** — the extractor's inferred
  flag 1: the Claim's sentence never constrains `p′`, but `B(p′, w′)` must be
  a budget set and `(p′, w′)` must lie in the demand function's domain
  `ℝ^{K+1}₊₊`, so strict positivity is the standing p. 66 setting carried
  implicitly; entered as an explicit hypothesis rather than silently (the
  `L05-C8` limit-pair precedent).
* **`w′ > 0` is NOT assumed** — the extractor's flag 2: the book neither
  assumes nor remarks on it, and it is *derivable* (Walras' law at `(p, w)`
  gives `p·x(p, w) = w > 0`, so `x(p, w) ≠ 0`, and `p′ ≫ 0` then forces
  `w′ = p′·x(p, w) > 0`); it must be derived, never added as a premise
  (§7 red line 4). In particular, instantiating `hwa` at the pair `(p′, w′)`
  requires deriving that positivity first.
* **Conclusion = the book's inclusive disjunction**, equality first, with the
  dot product written out:
  `x(p′, w′) = x(p, w) ∨ ∑ₖ (p′ₖ − pₖ)·(x(p′, w′)ₖ − x(p, w)ₖ) < 0`
  (strict `<`, glyph-verified by the extractor).
* `K : ℕ` is left a free datum (no `K ≥ 1`), matching `L05-C1`–`L05-C9`: at
  `K = 0` the empty-sum Walras' law `0 = w` is unsatisfiable against `w > 0`,
  so the Claim holds vacuously there; for `K ≥ 1` it is contentful — a
  faithful generalization containing the book's claim.
-/

/-- **Claim** (Lecture 5, printed p. 78 — the compensated law of demand):
*"Let `x` be a demand function satisfying Walras' law and WA and `B(p, w)`
some budget set. Let `w′ = p′·x(p, w)`, then either `x(p′, w′) = x(p, w)` or
`[p′ − p]·[x(p′, w′) − x(p, w)] < 0`."*

If `demand` is a demand function (printed p. 66: valued in its budget set on
the domain `ℝ^{K+1}₊₊` — `hdemand` — and homogeneous of degree zero —
`hhomog`; single-valuedness borne by the function type) satisfying **Walras'
law** (`hwalras`: `p·x(p, w) = w` for every admissible `(p, w)`) and the
**Weak Axiom of Revealed Preference** in the book's consumer-model form
(`hwa`, printed p. 74: for admissible pairs, `x(p, w) ≠ x(p′, w′)` and
`p·x(p′, w′) ≤ w` imply `p′·x(p, w) > w′`), then for every budget set
`B(p, w)` (prices and wealth strictly positive, the p. 66 setting) and every
strictly positive price vector `p′` (the standing domain, carried implicitly
by the book), setting the compensated wealth `w′ = p′·x(p, w)` (`hw'`):
either `x(p′, w′) = x(p, w)`, or the compensated price change and the demand
change have strictly negative dot product,
`∑ₖ (p′ₖ − pₖ)·(x(p′, w′)ₖ − x(p, w)ₖ) < 0`.

One-way; the two disjuncts are mutually exclusive, so this is equivalently:
if `x(p′, w′) ≠ x(p, w)`, then `(p′ − p)·(x(p′, w′) − x(p, w)) < 0`. No
preference relation and no rationalizability hypothesis appears — the claim
holds for any demand function satisfying the two axioms (the book's own
emphasis). `w′ > 0` is not assumed: it is derivable from `hwalras`, `hw`, and
`hp'`. See the section docstring and ledger `L05-C10` for the modeling
decisions. -/
theorem compensated_law_of_demand {K : ℕ}
    (demand : (Fin K → ℝ) → ℝ → ↥(nonnegOrthant K))
    (hdemand : ∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
      demand p w ∈ budgetSet p w)
    (hhomog : ∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
      ∀ lam : ℝ, 0 < lam → demand (fun k => lam * p k) (lam * w) = demand p w)
    (hwalras : ∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
      ∑ k, p k * (demand p w).val k = w)
    (hwa : ∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w →
      ∀ p' : Fin K → ℝ, (∀ k, 0 < p' k) → ∀ w' : ℝ, 0 < w' →
        demand p w ≠ demand p' w' → ∑ k, p k * (demand p' w').val k ≤ w →
          w' < ∑ k, p' k * (demand p w).val k)
    (p : Fin K → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w)
    (p' : Fin K → ℝ) (hp' : ∀ k, 0 < p' k)
    (w' : ℝ) (hw' : w' = ∑ k, p' k * (demand p w).val k) :
    demand p' w' = demand p w ∨
      ∑ k, (p' k - p k) * ((demand p' w').val k - (demand p w).val k) < 0 := by
  by_cases heq : demand p' w' = demand p w
  · exact Or.inl heq
  · refine Or.inr ?_
    -- S1: derive `0 < w′`. Walras' law at `(p, w)` makes the sum `∑ₖ pₖ x(p,w)ₖ = w`
    -- positive, so some coordinate `x(p,w)_{k₀}` is positive; with `p′ ≫ 0` the
    -- compensated wealth `w′ = ∑ₖ p′ₖ x(p,w)ₖ` is then a positive sum of nonneg terms.
    have hsum : ∑ k, p k * (demand p w).val k = w := hwalras p hp w hw
    have hsumpos : 0 < ∑ k, p k * (demand p w).val k := by rw [hsum]; exact hw
    have hex : ∃ k ∈ Finset.univ, (0 : ℝ) < p k * (demand p w).val k := by
      apply Finset.exists_lt_of_sum_lt
      simpa using hsumpos
    have hw'pos : 0 < w' := by
      rw [hw']
      apply Finset.sum_pos'
      · intro k _
        exact mul_nonneg (le_of_lt (hp' k)) ((demand p w).2 k)
      · obtain ⟨k₀, _, hk₀⟩ := hex
        have hvalk₀ : 0 < (demand p w).val k₀ := (pos_iff_pos_of_mul_pos hk₀).mp (hp k₀)
        exact ⟨k₀, Finset.mem_univ k₀, mul_pos (hp' k₀) hvalk₀⟩
    -- S2: expand the goal's dot product termwise into four finite sums.
    have hsplit : ∑ k, (p' k - p k) * ((demand p' w').val k - (demand p w).val k)
        = (∑ k, p' k * (demand p' w').val k) - (∑ k, p' k * (demand p w).val k)
          - (∑ k, p k * (demand p' w').val k) + (∑ k, p k * (demand p w).val k) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    -- S3: WA at reference pair `(p, w)`, tested pair `(p′, w′)`, gives `w < ∑ₖ pₖ x(p′,w′)ₖ`.
    -- (Assuming the reverse `≤ w` would let WA conclude `w′ < w′`, absurd.)
    have hpx' : w < ∑ k, p k * (demand p' w').val k := by
      by_contra hcon
      have hcon' : ∑ k, p k * (demand p' w').val k ≤ w := not_lt.mp hcon
      have hlt := hwa p hp w hw p' hp' w' hw'pos (Ne.symm heq) hcon'
      rw [← hw'] at hlt
      exact lt_irrefl w' hlt
    -- S4: with Walras' law at `(p′, w′)` (∑ p′x′ = w′), the definition of `w′` (∑ p′x = w′),
    -- Walras' law at `(p, w)` (∑ px = w), and S3, the split telescopes to a negative value.
    have hA : ∑ k, p' k * (demand p' w').val k = w' := hwalras p' hp' w' hw'pos
    have hB : ∑ k, p' k * (demand p w).val k = w' := hw'.symm
    rw [hsplit]
    linarith [hA, hB, hsum, hpx']

end Rubinstein.Lecture05
