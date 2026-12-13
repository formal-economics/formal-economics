/-
Lecture 5 — Demand: Consumer Choice — the consumer problem with differentiable
preferences.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 5, § "The Consumer Problem with Differentiable
Preferences", printed pp. 68–70 (PDF pp. 78–80); illustrated by fig. 5.1
(printed p. 69).

This file formalizes the section's **Claim** (printed p. 68), the
**Conclusion** the book draws from it (printed p. 69), and the section's
closing **Claim** (printed pp. 69–70 — sufficient conditions for
maximization). The first Claim: at an optimal
bundle `x*` of a consumer problem `B(p, w)`, the "value per dollar"
`v_k(x*)/p_k` of a *consumed* commodity `k` (one with `x*_k > 0`) is at least
the "value per dollar" `v_j(x*)/p_j` of every other commodity `j` — where
`v : X → ℝ^K₊` is the subjective-value function witnessing the differentiability
of the consumer's preferences in Lecture 4's sense
(`value_div_price_le_of_isBestIn_budgetSet_of_pos`, this file). The Conclusion:
across two *consumed* commodities `k` and `j` (both `x*_k > 0` and `x*_j > 0`),
the subjective-value ratio `v_k(x*)/v_j(x*)` equals the price ratio `p_k/p_j`
(`value_mul_price_eq_of_isBestIn_budgetSet_of_pos_pos`, this file — rendered
cross-multiplied; see that section's docstring). The closing Claim (the
sufficiency direction, under strictly more hypotheses): if the preferences are
strongly monotonic, convex, continuous, and differentiable with
subjective-value function `v`, and at `x*` the budget is exhausted
(`p·x* = w`) and the "value per dollar" of every *consumed* commodity is
maximal (`v_k(x*)/p_k ≥ v_j(x*)/p_j` for every `k` with `x*_k > 0` and every
`j`), then `x*` is a solution to the consumer problem `B(p, w)`
(`isBestIn_budgetSet_of_value_div_price_le`, this file).

The standing setting is the consumer setting of `ConsumerProblem.lean`,
continued: the commodity space is `X = ℝ^K₊` (`nonnegOrthant K`, `L04-D1`), the
preference relation is Lecture 1's `WeakPreference` (`L01-D2`), budget sets and
solutions are `budgetSet` / `WeakPreference.IsBestIn` (`L05-C1`), and the
differentiability apparatus is Lecture 4's (`L04-D17`–`L04-D19`): the
preference-driven improvement-direction set `D_≿(x)` (`improvementDirSet`), the
value-vector evaluation set `D_v(x)` (`valueEvalSet`), and differentiability as
their equality for a witnessing `v : X → ℝ^K₊`.

This is the book's next section after the existence/convexity/uniqueness Claims
of `ConsumerProblem.lean` — a distinct concept (the differentiable-preferences
analysis of the consumer problem), so it lives in its own concept file
(CLAUDE.md §2.3, §3.1 — grow on demand; `ConsumerProblem.lean` is already at the
split threshold).

Binder naming: as in `ConsumerProblem.lean`, the book reserves `w` for *wealth*
in this lecture, so the preference binder is `pref` (its `rel` is the book's
`≿`).

Import narrowly (CLAUDE.md §3.4): `Rubinstein.Lecture05.ConsumerProblem`
supplies `budgetSet` and (transitively) `WeakPreference.IsBestIn`;
`Rubinstein.Lecture04.Differentiability` supplies `improvementDirSet` (`D_≿(x)`)
and `valueEvalSet` (`D_v(x)`), and — transitively, through its own imports of
`Convexity` and `Continuity` (and via `Convexity`, `Monotonicity`) — the
sufficiency Claim's preference-property vocabulary `IsStronglyMonotone`
(`L04-D2`), `IsConvex1` (`L04-D5`), and `IsContinuous` (`L04-D4`), so no new
import is needed. Dependencies run one way — this file is a sink; nothing
imports it (CLAUDE.md §3.3).
-/

import Rubinstein.Lecture04.Differentiability
import Rubinstein.Lecture05.ConsumerProblem

namespace Rubinstein.Lecture05

open Rubinstein.Lecture01 Rubinstein.Lecture04

/-!
## The Claim — "value per dollar" is maximal at a consumed commodity
   (Lecture 5, printed p. 68, PDF p. 78)

The book (printed p. 68, § "The Consumer Problem with Differentiable
Preferences"; proof on the same page, fig. 5.1 on p. 69):

> "**Claim:** Assume that the consumer's preferences are differentiable and
> denote by `v(x*) = (v₁(x*), …, v_K(x*))` the vector of 'subjective value
> numbers' at `x*` (see the definition of differentiable preferences in
> Lecture 4). If `x*` is an optimal bundle in the consumer problem and `k` is a
> consumed commodity (i.e., `x*_k > 0`), then it must be that
> `v_k(x*)/p_k ≥ v_j(x*)/p_j` for all other `j`."

One-way implication only (a **necessary** condition on the optimum): the
converse — sufficiency, under strictly more hypotheses (strong monotonicity,
convexity, continuity) — is the book's separate, later Claim (printed
pp. 69–70) and is *not* part of this item. Universally quantified over `K`, the
preference, the witnessing `v`, `(p, w)`, `x*`, and `k`; the conclusion is
itself universally quantified over the *other* commodities `j ≠ k` (the book's
"for all other `j`"), with a **weak** inequality (`≥`, verified against the
rendered page).

### Modeling decisions

* **The differentiability hypothesis is carried as the witness pair
  `(v, hv)`.** The book's preamble — "Assume that the consumer's preferences
  are differentiable and **denote by** `v(x*)` … the vector of subjective value
  numbers" — fixes a subjective-value function `v` because the conclusion
  speaks of `v`'s components. Lecture 4's definition (`L04-D19`) only asserts
  *existence* of a witnessing `v` (no uniqueness), so "the" vector `v(x*)` is
  rendered in the form the extractor pinned as faithful: `v : X → ℝ^K₊` is a
  universally quantified **datum** and
  `hv : ∀ x, improvementDirSet pref x = valueEvalSet v x` is the hypothesis
  that `v` witnesses differentiability — i.e. the conclusion is asserted for
  **any** function `v` that witnesses it (extractor ambiguity flag 2; the book
  never separates "every witness" from "the one fixed", and the definite
  article is only well-formed on a fixed witness — surfaced for gate (a)).
  `(v, hv)` immediately implies `pref.IsDifferentiable` (`L04-D19`), so the
  book's "preferences are differentiable" is fully carried — nothing dropped.
* **`hv` is global, not weakened to `x*`.** The book's hypothesis as written is
  that the *preferences are differentiable* — at every `x ∈ X` (`L04-D19`'s
  global notion) — not merely differentiable at `x*` (extractor note 6). The
  hypothesis quantifies over all `x` accordingly.
* **"Differentiable" is the formal `L04-D19` condition only — no
  monotonicity/convexity conjunct** (extractor ambiguity flag 1, reading (B)).
  Lecture 4 prefaces its definition with a confinement of the discussion to
  monotone + convex preferences, but the registered `L04-D19` modeling records
  that confinement as the *ambient class*, not part of the definiens; this
  Claim's hypothesis "the consumer's preferences are differentiable" is
  rendered by exactly that definiens (the witnessed set equality), and no
  monotonicity or convexity premise is added (adding one would silently
  strengthen the premises — CLAUDE.md §7 red line 4). Surfaced for gate (a).
* **`v`'s codomain is `ℝ^K₊`** — `↥(nonnegOrthant K) → ↥(nonnegOrthant K)`,
  the book's own type for a subjective-value function (nonnegative values,
  part of Lecture 4's definition; extractor hypothesis 3), exactly
  `valueEvalSet`'s value-function slot.
* **"Optimal bundle in the consumer problem" = `IsBestIn`,** exactly as
  `L05-C1`/`L05-C2`: `x* ∈ B(p, w)` and `x* ≿ y` for every `y ∈ B(p, w)` (the
  book's `≽`-best bundle, weak `≿` — glyph verified by the extractor).
* **"`k` is a consumed commodity" = `0 < x*_k`,** the book's own gloss
  ("i.e., `x*_k > 0`").
* **Conclusion:** for every `j ≠ k`,
  `v_j(x*)/p_j ≤ v_k(x*)/p_k` — the book's weak `v_k(x*)/p_k ≥ v_j(x*)/p_j`
  written with `≤` (orientation flipped only; Mathlib convention). Real
  division, well-defined because prices are strictly positive (`hp`). The
  `∀ j ≠ k` quantifier lives in the conclusion, matching the book's logical
  shape ("then … for all other `j`"). At `K = 1` the range of `j` is empty and
  the conclusion is trivially true — the book constrains `K` no further, and
  no `K ≥ 2` is imposed (extractor note 7).
* **Admissibility as explicit hypotheses**, exactly as `L05-C1`/`L05-C2`: the
  consumer problem's data `(p, w)` carry the book's standing p. 66 setting —
  `p` a vector of *positive* numbers (`hp`, also what makes the conclusion's
  divisions well-defined) and `w` a *positive* number (`hw`).
* `K : ℕ` is left a free datum (no `K ≥ 1`), matching `L04-D17`–`L04-D19` and
  `L05-C1`/`L05-C2`.
-/

/-- **Claim** (Lecture 5, printed p. 68): *"Assume that the consumer's
preferences are differentiable and denote by `v(x*) = (v₁(x*), …, v_K(x*))` the
vector of 'subjective value numbers' at `x*` (see the definition of
differentiable preferences in Lecture 4). If `x*` is an optimal bundle in the
consumer problem and `k` is a consumed commodity (i.e., `x*_k > 0`), then it
must be that `v_k(x*)/p_k ≥ v_j(x*)/p_j` for all other `j`."*

If the consumer's preference relation `pref` (`pref.rel` is the book's `≿`) on
the commodity space `X = ℝ^K₊` is differentiable with subjective-value function
`v : X → ℝ^K₊` — i.e. `v` witnesses Lecture 4's differentiability at every
bundle: `D_≿(x) = D_v(x)` (`hv`, the `L04-D19` witnessing property, asserted
for any such `v`) — and `x*` is an optimal bundle of the consumer problem for
`(p, w)` (a `≿`-best bundle of `B(p, w)`, `IsBestIn`, as `L05-C1`) with
`x*_k > 0` (`k` a **consumed** commodity), then for every other commodity
`j ≠ k` the "value per dollar" of `j` is at most that of `k`:
`v_j(x*)/p_j ≤ v_k(x*)/p_k` (the book's weak `≥`, orientation flipped).

A necessary condition only — the converse (sufficiency) is the book's separate
later Claim with strictly more hypotheses and is not part of this item. No
monotonicity, convexity, or continuity of `≿` is assumed: the hypothesis is
exactly the witnessed `L04-D19` set equality (Lecture 4's monotone+convex
confinement is the ambient class, not the definiens — see the section
docstring and ledger `L05-C3` for this and the witness-quantification design
call). -/
theorem value_div_price_le_of_isBestIn_budgetSet_of_pos {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K))
    (v : ↥(nonnegOrthant K) → ↥(nonnegOrthant K))
    (hv : ∀ x, improvementDirSet pref x = valueEvalSet v x)
    (p : Fin K → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w)
    (xstar : ↥(nonnegOrthant K))
    (hopt : pref.IsBestIn (budgetSet p w) xstar)
    (k : Fin K) (hk : 0 < xstar.val k) :
    ∀ j : Fin K, j ≠ k → (v xstar).val j / p j ≤ (v xstar).val k / p k := by
  intro j hjk
  by_contra hcon
  rw [not_le] at hcon
  -- `hcon : v_k(x*)/p_k < v_j(x*)/p_j`. Build the budget-neutral swap direction
  -- `d` (raise commodity `j` by `p_k/p_j`, lower commodity `k` by `1`; book fig. 5.1),
  -- show it is a strictly-value-improving feasible direction, transport it across
  -- differentiability to a `≿`-improvement direction, and take a small feasible step
  -- to a *strictly preferred* bundle that is *still in the budget set* — contradicting
  -- optimality of `x*`.
  set d : Fin K → ℝ :=
    fun i => (if i = j then p k / p j else 0) + (if i = k then (-1 : ℝ) else 0) with hd_def
  have hdj : d j = p k / p j := by
    simp only [hd_def, if_true, add_zero, if_neg hjk]
  have hdk : d k = -1 := by
    simp only [hd_def, if_true, zero_add, if_neg (Ne.symm hjk)]
  -- Step A: the subjective value of the swap direction is strictly positive.
  have hsumA : linearValue d (v xstar)
      = (p k / p j) * (v xstar).val j + (-1) * (v xstar).val k := by
    simp only [linearValue, hd_def, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hval_pos : 0 < linearValue d (v xstar) := by
    rw [hsumA]
    have hcross : (v xstar).val k * p j < (v xstar).val j * p k :=
      (div_lt_div_iff₀ (hp k) (hp j)).mp hcon
    have hrw : (p k / p j) * (v xstar).val j + (-1) * (v xstar).val k
        = ((v xstar).val j * p k - (v xstar).val k * p j) / p j := by
      field_simp [ne_of_gt (hp j)]
      ring
    rw [hrw]
    exact div_pos (by linarith) (hp j)
  -- Step C: the swap is budget-neutral (`∑ pᵢ dᵢ = 0`), so the budget spend is
  -- unchanged along the whole ray `x* + λ·d`.
  have hsumC : ∑ i, p i * d i = 0 := by
    have hpart : ∑ i, p i * d i = p j * (p k / p j) + p k * (-1) := by
      simp only [hd_def, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hpart]
    field_simp [ne_of_gt (hp j)]
    ring
  have hbudget_preserved : ∀ lam : ℝ,
      ∑ i, p i * (xstar.val + lam • d) i = ∑ i, p i * xstar.val i := by
    intro lam
    have hexpand : ∀ i, p i * (xstar.val + lam • d) i
        = p i * xstar.val i + lam * (p i * d i) := by
      intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hexpand i), Finset.sum_add_distrib,
      ← Finset.mul_sum, hsumC, mul_zero, add_zero]
  -- Step B: the swap is a feasible direction at `x*` (witness `λ* = x*_k > 0`).
  have hfeas : IsFeasibleDirection xstar d := by
    refine ⟨xstar.val k, hk, ?_⟩
    intro lam hlam0 hlamk i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · rw [hij, hdj]
      exact add_nonneg (xstar.2 j) (le_of_lt (mul_pos hlam0 (div_pos (hp k) (hp j))))
    · by_cases hik : i = k
      · rw [hik, hdk]
        linarith
      · have hdi0 : d i = 0 := by
          simp only [hd_def, if_neg hij, if_neg hik, add_zero]
        rw [hdi0, mul_zero, add_zero]
        exact xstar.2 i
  -- Step D: assembly. `d ∈ D_v(x*)`, hence `d ∈ D_≿(x*)`; a small step along `d`
  -- lands on a strictly preferred bundle still in `B(p, w)`, contradicting optimality.
  have hd_val : d ∈ valueEvalSet v xstar := ⟨hfeas, hval_pos⟩
  have hd_imp : d ∈ improvementDirSet pref xstar := by rw [hv xstar]; exact hd_val
  obtain ⟨lamStar, hlamStar, hstep⟩ := hd_imp
  obtain ⟨hmem, hstrict⟩ := hstep (lamStar / 2) (by linarith) (by linarith)
  have hbud : (⟨xstar.val + (lamStar / 2) • d, hmem⟩ : ↥(nonnegOrthant K)) ∈ budgetSet p w := by
    change ∑ i, p i * (xstar.val + (lamStar / 2) • d) i ≤ w
    rw [hbudget_preserved (lamStar / 2)]
    exact hopt.1
  exact hstrict.2 (hopt.2 _ hbud)

/-!
## The Conclusion — value ratio = price ratio across consumed commodities
   (Lecture 5, printed p. 69, PDF p. 79)

The book (printed p. 69, immediately after fig. 5.1, § "The Consumer Problem
with Differentiable Preferences"):

> "**Conclusion:** If `x*` is a solution to the consumer problem `B(p, w)` and
> both `x*_k > 0` and `x*_j > 0`, then the ratio `v_k(x*)/v_j(x*)` must be
> equal to the price ratio `p_k/p_j`."

The book's own label is "Conclusion" — a corollary of the immediately preceding
Claim (`value_div_price_le_of_isBestIn_budgetSet_of_pos`, this file), stated
without its own proof: with *both* `k` and `j` consumed, the Claim applies in
both directions (once for `k`, once with the roles of `k` and `j` exchanged),
pinning the two "values per dollar" equal. One-way implication only; no
converse is asserted. Universally quantified over `K`, the preference, the
witnessing `v`, `(p, w)`, `x*`, and the pair of commodity indices `k`, `j`.

### Modeling decisions

* **The standing setup is identical to the Claim's**, hypothesis for
  hypothesis — the Conclusion's own sentence restates none of it and inherits
  it from the section context (extractor hypotheses 1–4): the commodity space
  `X = ℝ^K₊`, the preference `pref` (`WeakPreference`, the book's `≿`), the
  witness pair `(v, hv)` carrying "the consumer's preferences are
  differentiable" (`hv` global, `v` a universally quantified datum — the
  conclusion asserted for **any** witnessing `v`; extractor's inferred flag 2),
  "differentiable" as the formal `L04-D19` set equality only (no
  monotonicity/convexity conjunct — the registered `L04-D19` ambient-class
  call, as the Claim), and the consumer problem's data `(p, w)` with the
  standing p. 66 positivity (`hp`, `hw`). See the Claim's section docstring
  above for the full rationale of each; none of it changes here.
* **The conclusion is rendered cross-multiplied:**
  `v_k(x*) · p_j = p_k · v_j(x*)` — the direct cross-multiplication of the
  book's literal ratio equality `v_k(x*)/v_j(x*) = p_k/p_j` (the extractor's
  ambiguity flag 1, reading (b); the key design call of this item, surfaced
  for gate (a)). Why not the literal quotient form: the book nowhere supplies
  `v_j(x*) ≠ 0` (Lecture 4's own example has zero components,
  `v((5,3,8,6)) = (0,1,0,0)`), and under Lean's totalized division the literal
  rendering `v_k(x*)/v_j(x*) = p_k/p_j` would assert `0/0 = p_k/p_j` whenever
  `v(x*) = 0` — a claim the book does not make, and one that is **false**
  under this item's hypotheses (e.g. total indifference witnessed by `v ≡ 0`,
  where every premise holds and `p_k/p_j > 0`). Adding `v_j(x*) ≠ 0` as a
  premise instead would strengthen the hypotheses beyond the book (CLAUDE.md
  §7 red line 4). The cross-multiplied form is equal to the book's equation
  in exactly the regime where the book's expression is mathematically
  well-formed (`v_j(x*) ≠ 0`, prices positive), needs no non-book hypothesis,
  and is precisely what the book's own derivation — the preceding Claim
  applied in both directions — yields, including in the degenerate cases.
  Division-free, so no reliance on Lean's junk-value semantics anywhere.
* **No distinctness `k ≠ j` is imposed** (extractor's inferred flag 1): the
  book writes "both `x*_k > 0` and `x*_j > 0`" with no "other"/distinctness
  (unlike the preceding Claim's "for all other `j`"); at `k = j` the rendered
  equation is trivially true, so quantifying over all pairs adds nothing and
  drops nothing.
* **Both consumption conditions are the book's literal hypotheses**:
  `hk : 0 < x*_k` and `hj : 0 < x*_j` ("both `x*_k > 0` and `x*_j > 0`").
* `K : ℕ` is left a free datum (no `K ≥ 1`/`K ≥ 2` — extractor's inferred
  flag 3 notes the book leaves the index range implicit), matching the Claim
  and `L05-C1`/`L05-C2`.
-/

/-- **Conclusion** (Lecture 5, printed p. 69): *"If `x*` is a solution to the
consumer problem `B(p, w)` and both `x*_k > 0` and `x*_j > 0`, then the ratio
`v_k(x*)/v_j(x*)` must be equal to the price ratio `p_k/p_j`."*

If the consumer's preference relation `pref` (`pref.rel` is the book's `≿`) on
the commodity space `X = ℝ^K₊` is differentiable with subjective-value function
`v : X → ℝ^K₊` (`hv`, the `L04-D19` witnessing property at every bundle,
asserted for any such `v` — the standing setup of the section, identical to
`value_div_price_le_of_isBestIn_budgetSet_of_pos`), `x*` is a solution of the
consumer problem for `(p, w)` (`IsBestIn`, as `L05-C1`), and **both** `k` and
`j` are consumed commodities (`x*_k > 0` and `x*_j > 0`), then the subjective
value ratio of `k` to `j` equals their price ratio, rendered cross-multiplied:
`v_k(x*) · p_j = p_k · v_j(x*)`. This is the book's ratio equality
`v_k(x*)/v_j(x*) = p_k/p_j` freed of its implicit well-definedness
presupposition — equal to it whenever `v_j(x*) ≠ 0`, and in the degenerate
cases exactly what the book's derivation (the preceding Claim, both
directions) gives; no `v_j(x*) ≠ 0` premise is added, since the book states
none (see the section docstring and ledger `L05-C4` for this design call). No
distinctness `k ≠ j` is imposed (the book states none; at `k = j` the equation
is trivial). A corollary of the preceding Claim — the book's label
"Conclusion", stated there without its own proof. -/
theorem value_mul_price_eq_of_isBestIn_budgetSet_of_pos_pos {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K))
    (v : ↥(nonnegOrthant K) → ↥(nonnegOrthant K))
    (hv : ∀ x, improvementDirSet pref x = valueEvalSet v x)
    (p : Fin K → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w)
    (xstar : ↥(nonnegOrthant K))
    (hopt : pref.IsBestIn (budgetSet p w) xstar)
    (k j : Fin K) (hk : 0 < xstar.val k) (hj : 0 < xstar.val j) :
    (v xstar).val k * p j = p k * (v xstar).val j := by
  -- The book's derivation: apply the preceding Claim
  -- (`value_div_price_le_of_isBestIn_budgetSet_of_pos`, L05-C3) in both
  -- directions. With both `k` and `j` consumed, each is the "consumed" index
  -- for the other, pinning the two "values per dollar" equal; cross-multiply.
  rcases eq_or_ne k j with hkj | hkj
  · -- Degenerate `k = j`: the cross-multiplied equation is `mul_comm`.
    rw [hkj]; ring
  · -- Main case `k ≠ j`: two applications of L05-C3.
    have hjk : j ≠ k := Ne.symm hkj
    -- Consumed `k`, other `j`: `v_j/p_j ≤ v_k/p_k`.
    have h1 : (v xstar).val j / p j ≤ (v xstar).val k / p k :=
      value_div_price_le_of_isBestIn_budgetSet_of_pos pref v hv p hp w hw xstar hopt k hk j hjk
    -- Consumed `j`, other `k`: `v_k/p_k ≤ v_j/p_j`.
    have h2 : (v xstar).val k / p k ≤ (v xstar).val j / p j :=
      value_div_price_le_of_isBestIn_budgetSet_of_pos pref v hv p hp w hw xstar hopt j hj k hkj
    -- Antisymmetry gives the ratio equality; cross-multiply (prices positive).
    have heq : (v xstar).val k / p k = (v xstar).val j / p j := le_antisymm h2 h1
    rw [div_eq_div_iff (ne_of_gt (hp k)) (ne_of_gt (hp j))] at heq
    linarith [heq]

/-!
## The Claim — sufficient conditions for maximization
   (Lecture 5, printed pp. 69–70, PDF pp. 79–80)

The book (printed p. 69, § "The Consumer Problem with Differentiable
Preferences", immediately after the Conclusion; proof running onto p. 70):

> "In order to establish sufficient conditions for maximization, we also
> require that the preferences be convex.
>
> **Claim:** If `≽` is strongly monotonic, convex, continuous, and
> differentiable, and if at `x*`
> * `px* = w`,
> * `vₖ(x*)/pₖ ≥ vⱼ(x*)/pⱼ` for any `k` such that `x*ₖ > 0`, and for any `j`,
>
> then `x*` is a solution to the consumer problem."

One-way implication only (**sufficiency**): the converse — necessity, under
the strictly weaker hypotheses of the section's opening — is the book's
separate earlier Claim (printed p. 68, `value_div_price_le_of_isBestIn_budgetSet_of_pos`
above) and is *not* part of this item. The relation in the statement is the
**weak** `≽` (verified on the rendered page; the strict `≻` appears only in
the book's proof). Universally quantified over `K`, the preference, the
witnessing `v`, `(p, w)`, and `x*`.

### Modeling decisions

* **The four preference-class hypotheses are the registered Lecture-4/5
  predicates**, one for one: "strongly monotonic" = `IsStronglyMonotone`
  (`L04-D2`, the book's exact definition); "convex" = `IsConvex1` (`L04-D5` —
  the book's unqualified "convex", rendered by the headline definition exactly
  as in `L05-C2`, unconditionally interchangeable with `IsConvex2`/`IsConvex3`
  via `L04-C2`); "continuous" = `IsContinuous` (`L04-D4`, the book's own
  Lecture-4 specialization of Lecture 2's continuity to `ℝ^K₊` with the
  standard Euclidean `d`, exactly as in `L05-C1`); "differentiable" = the
  witness pair `(v, hv)` — `v : X → ℝ^K₊` a universally quantified datum and
  `hv` the global `L04-D19` witnessing property `D_≿(x) = D_v(x)` at every
  bundle — exactly the form of the section's necessity Claim and Conclusion
  above. No monotonicity/convexity conjunct is folded into "differentiable"
  itself (the registered `L04-D19` ambient-class call); here the confinement
  adds nothing anyway, since strong monotonicity (`hmono`) and convexity
  (`hconv`) are this Claim's own explicit
  hypotheses (the extractor's note 4).
* **The witness-quantification design call (the extractor's ambiguity flag
  3, resolved here under this run's delegation): reading (a).** The book's
  differentiability is existential in `v` and its condition `vₖ(x*)/pₖ ≥
  vⱼ(x*)/pⱼ` speaks of "the" `v(x*)`. Rendered as: `v` is a universally
  quantified **datum**, with `hv` (that `v` witnesses differentiability) and
  `hval` (the value-per-dollar condition *for that same `v`*) as hypotheses
  about it. By currying this is logically the extractor's reading (a) — "there
  *exists* a witness `v` of differentiability such that the condition holds at
  `x*`, then `x*` is a solution" — the **weaker** hypothesis (hence stronger
  theorem), the reading matching the book's practice of treating `v` as given
  alongside differentiability, and the one the book's own proof establishes
  (it uses exactly one witness). Reading (b) (the condition demanded of
  *every* witness) would weaken the theorem and is not taken. Surfaced for the
  faithfulness checkpoint.
* **"px* = w" is the explicit budget-exhaustion equality**
  `∑ k, p k * xstar.val k = w`, written with the same explicit inner product
  as `budgetSet` (this lecture's rendering of `p·x`). In particular
  `x* ∈ B(p, w)` follows from it (`p·x* = w ≤ w`) and is **not** a separate
  premise — membership sits inside the conclusion (`IsBestIn`'s first
  conjunct), where it is derived, not assumed.
* **The value-per-dollar condition keeps the book's quantifier structure:**
  `∀ k, x*ₖ > 0 → ∀ j, vⱼ(x*)/pⱼ ≤ vₖ(x*)/pₖ` — the book's "for any `k` such
  that `x*ₖ > 0`, and for any `j`", with `j` **unrestricted** (the book writes
  "for any `j`" here, unlike the necessity Claim's "for all *other* `j`";
  `j = k` is included and trivially true). The book's weak `≥` is written with
  `≤` (orientation flip only, as `L05-C3`); real division, well-defined by
  `hp`. That the ratio `vₖ(x*)/pₖ` is one common value `μ` across all consumed
  `k` is a *consequence* of this condition applied symmetrically — not a
  separate hypothesis (the extractor's note), so no `μ` appears.
* **"Solution to the consumer problem" = `IsBestIn`**, exactly as
  `L05-C1`–`L05-C4`: `x* ∈ B(p, w)` and `x* ≽ z` for every `z ∈ B(p, w)` (the
  weak-`≽` best-bundle reading, glyph verified).
* **Admissibility as explicit hypotheses**, exactly as `L05-C1`–`L05-C4`: the
  consumer problem's data `(p, w)` carry the book's standing p. 66 setting —
  `p` a vector of *positive* numbers (`hp`, also what makes the divisions in
  `hval` well-defined) and `w` a *positive* number (`hw`).
* `K : ℕ` is left a free datum (no `K ≥ 1`), matching `L05-C1`–`L05-C4`.
-/

/-- **Claim** (Lecture 5, printed pp. 69–70): *"If `≽` is strongly monotonic,
convex, continuous, and differentiable, and if at `x*`: `px* = w`, and
`vₖ(x*)/pₖ ≥ vⱼ(x*)/pⱼ` for any `k` such that `x*ₖ > 0` and for any `j`, then
`x*` is a solution to the consumer problem."*

If the consumer's preference relation `pref` (`pref.rel` is the book's `≽`) on
the commodity space `X = ℝ^K₊` is strongly monotonic (`IsStronglyMonotone`,
`L04-D2`), convex (`IsConvex1`, `L04-D5` — the book's unqualified "convex",
interchangeable with `IsConvex2`/`IsConvex3` via `L04-C2`), continuous
(`IsContinuous`, `L04-D4`), and differentiable with subjective-value function
`v : X → ℝ^K₊` (`hv`, the global `L04-D19` witnessing property `D_≿(x) =
D_v(x)` at every bundle — the same witness-pair form as the section's
necessity Claim), and the bundle `x*` exhausts the budget (`p·x* = w`,
`hbudget`) and has maximal "value per dollar" at every consumed commodity —
for every `k` with `x*ₖ > 0` and **every** `j` (unrestricted, the book's "for
any `j`"; `j = k` trivial), `vⱼ(x*)/pⱼ ≤ vₖ(x*)/pₖ` (`hval`, the book's weak
`≥` orientation-flipped) — then `x*` is a solution to the consumer problem for
`(p, w)`: a `≽`-best bundle of `B(p, w)` (`IsBestIn`, as `L05-C1`–`L05-C4`;
its membership conjunct `x* ∈ B(p, w)` is derived from `hbudget`, not
assumed).

Sufficiency only — the converse (necessity, under weaker hypotheses) is the
section's separate earlier Claim (`value_div_price_le_of_isBestIn_budgetSet_of_pos`).
See the section docstring and ledger `L05-C5` for the modeling decisions — in
particular the witness-quantification call (`v` a quantified datum with `hv`
and `hval` about that same `v` — logically the "some witness `v` satisfies the
value-per-dollar condition" reading) and why no monotonicity/convexity
conjunct is folded into the differentiability hypothesis. -/
theorem isBestIn_budgetSet_of_value_div_price_le {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K))
    (hmono : pref.IsStronglyMonotone) (hconv : pref.IsConvex1)
    (hcont : pref.IsContinuous)
    (v : ↥(nonnegOrthant K) → ↥(nonnegOrthant K))
    (hv : ∀ x, improvementDirSet pref x = valueEvalSet v x)
    (p : Fin K → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w)
    (xstar : ↥(nonnegOrthant K))
    (hbudget : ∑ k, p k * xstar.val k = w)
    (hval : ∀ k, 0 < xstar.val k →
      ∀ j, (v xstar).val j / p j ≤ (v xstar).val k / p k) :
    pref.IsBestIn (budgetSet p w) xstar := by
  -- The budget is positive and exhausted, so some commodity `k₀` is consumed
  -- (`x*_{k₀} > 0`); let `μ = v_{k₀}(x*)/p_{k₀}` be its (common) "value per dollar".
  obtain ⟨k₀, hk₀⟩ : ∃ k, 0 < xstar.val k := by
    have hnonneg : ∀ k ∈ Finset.univ, 0 ≤ p k * xstar.val k :=
      fun k _ => mul_nonneg (hp k).le (xstar.property k)
    have hsumpos : 0 < ∑ k, p k * xstar.val k := by rw [hbudget]; exact hw
    obtain ⟨k₀, -, hk₀pos⟩ := (Finset.sum_pos_iff_of_nonneg hnonneg).mp hsumpos
    refine ⟨k₀, ?_⟩
    rcases mul_pos_iff.mp hk₀pos with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h (not_lt.mpr (hp k₀).le)
  set μ := (v xstar).val k₀ / p k₀ with hμ_def
  have hμ0 : 0 ≤ μ := div_nonneg ((v xstar).property k₀) (hp k₀).le
  -- Every commodity's value per dollar is `≤ μ` (`hval` at the consumed `k₀`), so
  -- `v_k(x*) ≤ μ·p_k`; a *consumed* commodity has value per dollar exactly `μ`.
  have hle : ∀ k, (v xstar).val k ≤ μ * p k := fun k =>
    (div_le_iff₀ (hp k)).mp (hval k₀ hk₀ k)
  have heq : ∀ k, 0 < xstar.val k → (v xstar).val k = μ * p k := by
    intro k hkpos
    have h1 : (v xstar).val k / p k ≤ μ := hval k₀ hk₀ k
    have h2 : μ ≤ (v xstar).val k / p k := hval k hkpos k₀
    have hratio : (v xstar).val k / p k = μ := le_antisymm h1 h2
    rwa [div_eq_iff (ne_of_gt (hp k))] at hratio
  -- Membership `x* ∈ B(p,w)` is `p·x* = w ≤ w`; the work is the "best" part.
  refine ⟨le_of_eq hbudget, ?_⟩
  intro z hz
  by_contra hnrel
  -- `hnrel : ¬ x* ≿ z`. With completeness this gives the strict `z ≻ x*`.
  have hzne : z ≠ xstar := by
    intro h; rw [h] at hnrel; exact hnrel (pref.refl xstar)
  have hstrict : pref.Strict z xstar := by
    rcases pref.complete z xstar hzne with h | h
    · exact ⟨h, hnrel⟩
    · exact absurd h hnrel
  -- The swap direction `d = z − x*`: `x* + d = z` is feasible and `x* + d ≻ x*`,
  -- so `d` is an improvement at `x*`.
  set d : Fin K → ℝ := fun k => z.val k - xstar.val k with hd_def
  have hmemd : xstar.val + d ∈ nonnegOrthant K := by
    intro k
    have hcoord : (xstar.val + d) k = z.val k := by
      simp only [Pi.add_apply, hd_def]; ring
    rw [hcoord]; exact z.property k
  have hImp : pref.IsImprovement xstar d := by
    refine ⟨hmemd, ?_⟩
    have hzeq : (⟨xstar.val + d, hmemd⟩ : ↥(nonnegOrthant K)) = z := by
      apply Subtype.ext
      funext k
      change (xstar.val + d) k = z.val k
      simp only [Pi.add_apply, hd_def]; ring
    rw [hzeq]; exact hstrict
  -- Strong monotonicity + continuity + convexity (note 3, L04-C11 remark 3) turn
  -- the improvement `d` into an improvement *direction*: `d ∈ D_≿(x*)`.
  have hconv3 : pref.IsConvex3 := (pref.isConvex_tfae.out 0 2).mp hconv
  have hdir : d ∈ improvementDirSet pref xstar :=
    improvement_mem_improvementDirSet_of_stronglyMonotone_continuous_convex
      pref hmono hcont hconv3 xstar d hImp
  -- Differentiability transports `d ∈ D_≿(x*)` to `d ∈ D_v(x*)`, giving the strict
  -- value inequality `0 < d · v(x*)`.
  rw [hv xstar] at hdir
  have hpos : 0 < linearValue d (v xstar) := hdir.2
  -- Per coordinate `d_k·v_k(x*) ≤ d_k·(μ·p_k)`: equality at a consumed `k`; at a
  -- non-consumed `k` (`x*_k = 0`) the direction `d_k = z_k ≥ 0` and `v_k ≤ μ·p_k`.
  have hcoordbound : ∀ k, d k * (v xstar).val k ≤ d k * (μ * p k) := by
    intro k
    by_cases hkpos : 0 < xstar.val k
    · exact le_of_eq (by rw [heq k hkpos])
    · have hk0 : xstar.val k = 0 := le_antisymm (not_lt.mp hkpos) (xstar.property k)
      have hdk_nonneg : 0 ≤ d k := by
        have hdz : d k = z.val k := by simp only [hd_def, hk0]; ring
        rw [hdz]; exact z.property k
      exact mul_le_mul_of_nonneg_left (hle k) hdk_nonneg
  -- Summing: `d · v(x*) ≤ μ·(p·z − p·x*) ≤ 0`, since `p·z ≤ w = p·x*` and `μ ≥ 0`.
  have hsum_le : ∑ k, d k * (v xstar).val k ≤ ∑ k, d k * (μ * p k) :=
    Finset.sum_le_sum (fun k _ => hcoordbound k)
  have hrhs_eq : ∑ k, d k * (μ * p k) = μ * ∑ k, d k * p k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have hdp_eq : ∑ k, d k * p k = (∑ k, p k * z.val k) - (∑ k, p k * xstar.val k) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun k _ => by simp only [hd_def]; ring)
  have hzbud : ∑ k, p k * z.val k ≤ w := hz
  have hdp_le : ∑ k, d k * p k ≤ 0 := by rw [hdp_eq, hbudget]; linarith
  have hrhs_le : ∑ k, d k * (μ * p k) ≤ 0 := by
    rw [hrhs_eq]; exact mul_nonpos_of_nonneg_of_nonpos hμ0 hdp_le
  have hlin_le : linearValue d (v xstar) ≤ 0 := by
    change ∑ k, d k * (v xstar).val k ≤ 0
    exact le_trans hsum_le hrhs_le
  exact absurd hpos (not_lt.mpr hlin_le)

end Rubinstein.Lecture05
