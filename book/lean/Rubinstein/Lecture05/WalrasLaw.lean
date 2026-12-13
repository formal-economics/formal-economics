/-
Lecture 5 — Demand: Consumer Choice — Walras' Law.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 5, printed p. 70 (PDF p. 80), § "The Demand
Function of a Rational Consumer"; budget-set setting printed p. 66;
monotonicity from Lecture 4 (printed p. 49).

This file formalizes the lecture's only **named** claim:

> "**Claim (Walras' Law):** If the preferences are monotonic, then any
> solution `x` to the consumer problem `B(p, w)` is located on its budget
> curve (that is, `p·x = w`)."

(`walras_law`, this file.)

The standing setting is the consumer setting of `ConsumerProblem.lean`,
continued: the commodity space is `nonnegOrthant K` (`L04-D1`), the preference
relation is Lecture 1's `WeakPreference` (`L01-D2`), the budget set is
`budgetSet` (`L05-C1`, printed p. 66), a *solution* of the consumer problem is
a `≿`-best bundle of `B(p, w)` — the reused `WeakPreference.IsBestIn`
(Lecture 3), exactly as `L05-C1`–`L05-C5` — and monotonicity is Lecture 4's
`WeakPreference.IsMonotone` (`L04-D2`'s file; printed p. 49). Dependencies run
one way: this file imports Lectures 4 and 5 material only (CLAUDE.md §3.3).

Binder naming: as in the sibling Lecture-5 files, the book reserves `w` for
*wealth*, so the preference binder is `pref` (its `rel` is the book's `≿`).

Import narrowly (CLAUDE.md §3.4): `Rubinstein.Lecture04.Monotonicity` supplies
`WeakPreference.IsMonotone` (and, transitively, `nonnegOrthant` and
`WeakPreference` / `WeakPreference.Strict`); `Rubinstein.Lecture05.ConsumerProblem`
supplies `budgetSet` (and, transitively, `WeakPreference.IsBestIn`);
`Mathlib.Algebra.BigOperators.Group.Finset.Basic` supplies the finite sum
`∑ k, …` used by the inner product `p·x = ∑ₖ pₖ xₖ`.
-/

import Rubinstein.Lecture04.Monotonicity
import Rubinstein.Lecture05.ConsumerProblem
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Rubinstein.Lecture05

open Rubinstein.Lecture01 Rubinstein.Lecture04

/-!
## Walras' Law (Lecture 5, printed p. 70)

The book (printed p. 70, § "The Demand Function of a Rational Consumer"):

> "**Claim (Walras' Law):** If the preferences are monotonic, then any
> solution `x` to the consumer problem `B(p, w)` is located on its budget
> curve (that is, `p·x = w`)."

One-way "if … then"; universal over all consumer problems — every price
vector `p` with all components strictly positive and every wealth `w > 0`
(the book's standing setting for `B(p, w)`, printed p. 66) — and over **any**
solution `x` of the consumer problem for `(p, w)`. The conclusion is the
equality `p·x = w`. Nothing is asserted about the existence or uniqueness of
solutions: the claim is (vacuously) silent when no solution exists.

### Modeling decisions

* **"Monotonic" = `IsMonotone`, the *weak* Lecture-4 monotonicity.** The
  book's word is "monotonic", and Lecture 4 (printed p. 49) distinguishes
  *monotonicity* from *strong monotonicity* by name; the extractor pinned the
  weak notion. Rendered by the exact Lecture-4 definition
  `WeakPreference.IsMonotone`: (i) `(∀ k, xₖ ≥ yₖ) → x ≿ y` and
  (ii) `(∀ k, xₖ > yₖ) → x ≻ y`. **Not** `IsStronglyMonotone`.
* **"Any solution `x` to the consumer problem" — the claim's own quantifier,
  not the section's standing demand-function assumption.** The section opens
  (same page) by assuming every consumer problem has a *unique* solution, to
  define the demand function `x(p, w)`; the claim's own sentence instead
  quantifies over "**any solution** `x`" and never mentions the demand
  function. The extractor flagged the two readings (its flag 2); this run
  delegates the resolution to the owning worker, and the statement follows
  the claim's own wording: universally quantified over any solution, with
  **no** existence/uniqueness hypothesis (adding the standing assumption
  would strengthen the premises, §7 red line 4). The demand-function form
  `p·x(p, w) = w` is the instance of this statement at the unique solution,
  so nothing of the section-context reading is lost.
* **"Solution" = `WeakPreference.IsBestIn`**, exactly as `L05-C1`–`L05-C5`:
  a solution of the consumer problem for `(p, w)` is a bundle `x ∈ B(p, w)`
  with `x ≿ y` for every `y ∈ B(p, w)` (the consumer problem, printed p. 67 —
  the *weak* `≿`, the extractor's glyph verification; the claim's own sentence
  contains no preference glyph).
* **"Located on its budget curve (that is, `p·x = w`)"** — the book's own
  parenthetical pins the mathematical content: the equality
  `∑ k, p k * x.val k = w`, with the same written-out inner product
  `p·x = ∑ₖ pₖ xₖ` as `budgetSet`.
* **Admissibility as explicit hypotheses**, exactly as `L05-C1`–`L05-C5`:
  "the consumer problem `B(p, w)`" ranges over `p` a vector of *positive*
  numbers and `w` a *positive* number (printed p. 66), rendered as the
  quantified data `p`, `w` with `∀ k, 0 < p k` and `0 < w`.
* **No nonemptiness of `B(p, w)` is added** (the extractor's flag 4): it is
  automatic from positivity (`0 ∈ B(p, w)`), and the statement needs no such
  premise — a solution `x` is given.
* `K : ℕ` is left a free datum (no `K ≥ 1`), matching `L04-D1`–`L04-D2` and
  `L05-C1`–`L05-C5`. At `K = 0` the hypotheses are jointly unsatisfiable —
  on the one-point carrier `IsMonotone`'s strict clause has a vacuously true
  antecedent yet demands the irreflexive `x ≻ x`, so no monotone preference
  exists there — and the claim holds vacuously; for `K ≥ 1` it is contentful,
  so leaving `K` free is a faithful generalization containing the book's
  claim.
-/

/-- (Internal helper, not a book item — CLAUDE.md §2.8.) Perturbation bundle for
Walras' Law: from budget slack `∑ₖ pₖxₖ < w` (and `0 < ∑ₖ pₖ`, which holds when
`K ≥ 1`), the *uniform* bump `δ := (w − ∑ₖ pₖxₖ)/(∑ₖ pₖ) > 0` produces a
still-affordable bundle `y := x + δ·𝟙` that is strictly larger than `x` in
**every** coordinate. The uniform (all-coordinate) bump is what lets the witness
monotonicity's strict clause `(∀ k, yₖ > xₖ) → y ≻ x` refute optimality of `x`. -/
lemma walras_perturb {K : ℕ} (p : Fin K → ℝ) (w : ℝ)
    (x : ↥(nonnegOrthant K)) (hpos : 0 < ∑ k, p k)
    (hlt : ∑ k, p k * x.val k < w) :
    ∃ y : ↥(nonnegOrthant K), (∀ k, x.val k < y.val k) ∧ y ∈ budgetSet p w := by
  set S := ∑ k, p k * x.val k with hS
  set δ := (w - S) / (∑ k, p k) with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]; exact div_pos (sub_pos.mpr hlt) hpos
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

/-- **Claim (Walras' Law)** (Lecture 5, printed p. 70): *"If the preferences
are monotonic, then any solution `x` to the consumer problem `B(p, w)` is
located on its budget curve (that is, `p·x = w`)."*

If the consumer's preference relation `pref` (`pref.rel` is the book's `≿`) on
the commodity space `X = ℝ^K₊` is monotonic (`WeakPreference.IsMonotone` —
Lecture 4's *weak* monotonicity, printed p. 49, **not** strong monotonicity),
then for every price vector `p` with all components strictly positive, every
wealth `w > 0`, and every solution `x` of the consumer problem for `(p, w)` —
a bundle `x ∈ B(p, w)` with `x ≿ y` for every `y ∈ B(p, w)`, i.e.
`pref.IsBestIn (budgetSet p w) x` — the solution exhausts the budget:
`p·x = ∑ₖ pₖ xₖ = w`.

One-way; universally quantified over **any** solution (no existence or
uniqueness of solutions is asserted or assumed — in particular the section's
standing unique-solution/demand-function assumption is *not* a hypothesis; the
demand-function form `p·x(p, w) = w` is the instance at the unique solution).
See the section docstring and ledger `L05-C6` for the modeling decisions. -/
theorem walras_law {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K)) (hmono : pref.IsMonotone)
    (p : Fin K → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w)
    (x : ↥(nonnegOrthant K)) (hx : pref.IsBestIn (budgetSet p w) x) :
    ∑ k, p k * x.val k = w := by
  have hle : ∑ k, p k * x.val k ≤ w := hx.1
  refine le_antisymm hle (not_lt.mp ?_)
  intro hlt
  rcases isEmpty_or_nonempty (Fin K) with hempty | hne
  · -- `K = 0`: the strict clause fires vacuously, forcing the irreflexive `x ≻ x`.
    exact WeakPreference.Strict.irrefl pref x (hmono.2 x x (fun k => hempty.elim k))
  · -- `K ≥ 1`: the perturbation `y ≻ x` is affordable, contradicting `x` best.
    haveI := hne
    have hpos : 0 < ∑ k, p k := Finset.sum_pos (fun k _ => hp k) Finset.univ_nonempty
    obtain ⟨y, hylt, hymem⟩ := walras_perturb p w x hpos hlt
    exact (hmono.2 y x hylt).2 (hx.2 y hymem)

end Rubinstein.Lecture05
