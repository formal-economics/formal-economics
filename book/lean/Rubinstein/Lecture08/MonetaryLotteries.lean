/-
Lecture 8 — Risk Aversion: lotteries with monetary prizes and first-order
stochastic dominance.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 8, printed pp. 113–115 (PDF pp. 123–125).

This file formalizes the lecture's opening vocabulary (section *Lotteries with
Monetary Prizes*, printed p. 113) and the first Claim (section *First-Order
Stochastic Dominance*, printed pp. 114–115):

* the **space of lotteries** `L(Z)` over a set `Z` of real numbers — probability
  functions with finite support (printed p. 113) — `Lottery`;
* the **expected-utility functional** `Eu(p) = Σ_{z∈Z} p(z)u(z)` (printed
  p. 113) — `Lottery.expectedUtility`;
* **first-order stochastic dominance** `p D₁ q` (printed p. 114) —
  `Lottery.FirstOrderStochDom`;
* the tail probability **`G(p, x) = Σ_{z≥x} p(z)`** and the cumulative
  distribution function **`F(p, x) = Σ_{z≤x} p(z)`** (printed p. 114) —
  `Lottery.tailProb`, `Lottery.cdf`;
* the **Claim** characterizing `D₁` (stated printed p. 114) —
  `Lottery.firstOrderStochDom_iff_tailProb_ge` (ledger `L08-C1`), together with
  the book's parenthetical alternative formulation through the CDF —
  `Lottery.firstOrderStochDom_iff_cdf_le`.

### Why Lecture 7's lottery space is not reused

Lecture 7's `Rubinstein.Lecture07.Lottery Z` is the standard simplex
`stdSimplex ℝ Z`, whose defining sum `∑ z, p z = 1` consumes that lecture's
standing assumption `[Fintype Z]`. Lecture 8's explicit point of departure
(printed p. 113) is that *"we now apply the expected utility approach to an
infinite set"* — `Z` may be infinite, and only the lotteries keep finite
support. So the simplex object does not match, and this lecture's `L(Z)` is
defined afresh, carrying exactly the book's conditions. (Mathlib offers no
match either: `PMF` is `ℝ≥0∞`-valued and `tsum`-based with no finite-support
condition; `stdSimplex` requires `[Fintype]`; `Finsupp` carries no probability
conditions — checked before defining our own, CLAUDE.md §6.3–6.4.)

Imports (narrow, CLAUDE.md §3.4). The statement vocabulary:
`Mathlib.Data.Real.Basic` for `ℝ`; `Mathlib.Algebra.BigOperators.Finprod` for
the finite-support sum `∑ᶠ` (`finsum`), the book's `Σ_{z∈Z}` over a
possibly-infinite index set; `Mathlib.Order.Interval.Set.Defs` for the rays
`Set.Ici x = {z | z ≥ x}` and `Set.Iic x = {z | z ≤ x}` that `G` and `F` sum
over. The order-theoretic machinery the Claim's characterization arguments rest
on: `Mathlib.Data.Finset.Sort` for the increasing enumeration
`Finset.orderEmbOfFin` of a finite prize grid; and
`Mathlib.Algebra.BigOperators.Module` for the Abel summation-by-parts identity
`Finset.sum_range_by_parts`, which relates expected-utility differences to the
tail probabilities `G`. Every one of these modules is instantiated
only at `ℝ` — whose order and arithmetic the book itself supplies ("`Z` is a set
of real numbers") — and none imposes any typeclass instance on the prize space
`Z`; the signatures below stay instance-free.
-/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Module

namespace Rubinstein.Lecture08

/-!
## The space of lotteries with monetary prizes (Lecture 8, printed p. 113)

The standing setup of Lecture 8: the space of prizes `Z` is a **set of real
numbers** (`a ∈ Z` read as "the sum of money $a"), *possibly infinite* — the
lecture's departure from Lecture 7 — and

> *"we will still only consider lotteries with finite support. In other words,
> a lottery `p` is a real function on `Z` such that `p(z) ≥ 0` for all `z ∈ Z`,
> and there is a finite set `Y` such that `Σ_{z∈Y} p(z) = 1`"* (printed p. 113).

### Encoding decisions

**`Z` is a `Set ℝ`.** The book's `Z` is literally a set of real numbers, so the
prizes carry `ℝ`'s own order and arithmetic — no typeclass instance is imposed
on any carrier (all structure lives on `ℝ`, which the book itself supplies).

**A "real function on `Z`" is rendered as its extension by zero to `ℝ`:**
`prob : ℝ → ℝ` with `Function.support prob ⊆ Z`. A lottery enters every formula
of the lecture only through its finitely many nonzero values (all inside `Z`),
so the extension by zero is the canonical identification; it lets the sums
`Σ_{z≥x} p(z)`, `Σ_{z≤x} p(z)` and the comparisons `z ≥ x` live directly on
`ℝ`, where the book's order on prizes already lives. Nonnegativity is stated
for all `z : ℝ` — off `Z` the value is `0` anyway (by `support_subset`), so
this is the book's "`p(z) ≥ 0` for all `z ∈ Z`", not a strengthening.

**Finite support carrying total probability 1.** The book's literal wording
"there is a finite set `Y` such that `Σ_{z∈Y} p(z) = 1`" does not by itself
force `p` to vanish outside `Y`; the intended meaning is fixed by the preceding
sentence *"we will still only consider lotteries with finite support"*. The
fields `finite_support` and `total_one` render that intended reading: the
support is finite and the values total `1` (the book's `Y` can be taken to be
the support itself). The total is the finite-support sum `∑ᶠ` (`finsum`), which
for a finitely-supported function is genuinely the sum of its nonzero values.
-/

/-- The **space of lotteries** `L(Z)` with monetary prizes (Lecture 8, printed
p. 113): `Z` is a set of real numbers (possibly infinite), and a lottery is a
real function on `Z` — rendered as its extension by zero to `ℝ` — with
`p(z) ≥ 0` for all `z`, finite support inside `Z`, and total probability `1`.
No typeclass instance is imposed anywhere: the prizes' order and arithmetic are
`ℝ`'s own, per the book's "`Z` is a set of real numbers". -/
structure Lottery (Z : Set ℝ) where
  /-- The probability `p(z)` of the prize `z` — the book's real function on
  `Z`, extended by zero to all of `ℝ`. -/
  prob : ℝ → ℝ
  /-- The book's "`p(z) ≥ 0` for all `z ∈ Z`" (off `Z` the value is `0` by
  `support_subset`, so quantifying over all of `ℝ` adds nothing). -/
  nonneg : ∀ z, 0 ≤ prob z
  /-- The prizes that `p` can yield lie in the prize space `Z` — the rendering
  of "a real function **on `Z`**" via extension by zero. -/
  support_subset : Function.support prob ⊆ Z
  /-- The book's standing restriction: *"we will still only consider lotteries
  with finite support"* (printed p. 113). -/
  finite_support : (Function.support prob).Finite
  /-- Total probability `1` — with `finite_support`, the intended reading of
  the book's "there is a finite set `Y` such that `Σ_{z∈Y} p(z) = 1`". -/
  total_one : ∑ᶠ z, prob z = 1

variable {Z : Set ℝ}

/-- The **expected-utility functional** `Eu(p) = Σ_{z∈Z} p(z)u(z)` (Lecture 8,
printed p. 113): the expectation of the prize values `u(z)` under the lottery
`p` — a genuinely finite sum, by the finite support of `p`. Since `p` vanishes
off its support (⊆ `Z`), the sum reads `u` only at finitely many points of `Z`;
no condition whatsoever is placed on `u` here. -/
noncomputable def Lottery.expectedUtility (u : ℝ → ℝ) (p : Lottery Z) : ℝ :=
  ∑ᶠ z, p.prob z * u z

/-!
## First-order stochastic dominance `D₁` (Lecture 8, printed p. 114)

The book introduces `p D₁ q` by two glosses in one breath:

* **(A)** *"`p ≿ q` for any `≿` on `L(Z)` satisfying vNM assumptions as well
  as monotonicity in money"*;
* **(B)** *"That is, `p D₁ q` if `Eu(p) ≥ Eu(q)` for all increasing `u`."*

### Modeling decisions

**The definition renders gloss (B).** The book's proof of the Claim below works
exclusively with gloss (B). So (B) is the definition and (A) is recorded here in
prose, not as a Lean definition (per the extractor's scope call for `L08-C1`).

**"Increasing" is read as *strictly* increasing** (`StrictMonoOn u Z`). The
book does not say strict or weak; the strict reading is the one consistent
with the surrounding text — monotonicity in money is strict (`a > b` implies
`[a] ≻ [b]`, printed p. 113), the standing discussion pairs an "increasing and
continuous" `u` with a monotone preference, and the book's converse witness is
built with every increment positive (printed p. 115).

**No continuity on `u`.** The standing focus (printed p. 113) is on `u`
"increasing and continuous", but gloss (B) — and the book's entire proof —
quantifies over "all increasing `u`" with no continuity condition; the
definition follows gloss (B) as written.

**`u` is totalized to `ℝ → ℝ`, constrained only on `Z`.** The book leaves
`u`'s domain implicit; every step of the Claim and its proof needs `u` only on
`Z`. `StrictMonoOn u Z` constrains `u` nowhere off `Z`, and `Eu` reads `u`
only on the (finite) support ⊆ `Z`, so the off-`Z` values are unconstrained
and unread: quantifying over such `u` is exactly quantifying over the
increasing functions defined on `Z`.
-/

/-- **First-order stochastic dominance** `p D₁ q` (Lecture 8, printed p. 114),
in the book's gloss (B): `Eu(p) ≥ Eu(q)` for all increasing `u` — here, all
`u : ℝ → ℝ` strictly increasing on `Z` (off-`Z` values unconstrained and
unread). The book's primary gloss (A) — `p ≿ q` for every preference on `L(Z)`
satisfying the vNM assumptions and monotonicity in money — is not formalized. -/
def Lottery.FirstOrderStochDom (p q : Lottery Z) : Prop :=
  ∀ u : ℝ → ℝ, StrictMonoOn u Z →
    Lottery.expectedUtility u p ≥ Lottery.expectedUtility u q

/-- The tail probability **`G(p, x) = Σ_{z≥x} p(z)`** (Lecture 8, printed
p. 114): *"the probability that the lottery `p` yields a prize at least as
large as `x`"*, defined — as in the book — *"for any lottery `p` and a number
`x`"* (any real `x`). A genuinely finite sum, by the finite support of `p`. -/
noncomputable def Lottery.tailProb (p : Lottery Z) (x : ℝ) : ℝ :=
  ∑ᶠ z ∈ Set.Ici x, p.prob z

/-- The **cumulative distribution function** `F(p, x) = Σ_{z≤x} p(z)`
(Lecture 8, printed p. 114), defined for any real `x`. A genuinely finite sum,
by the finite support of `p`. -/
noncomputable def Lottery.cdf (p : Lottery Z) (x : ℝ) : ℝ :=
  ∑ᶠ z ∈ Set.Iic x, p.prob z

/-!
## The Claim (Lecture 8, printed p. 114) — ledger `L08-C1`

> **Claim:** `p D₁ q` iff for all `x`, `G(p, x) ≥ G(q, x)` (alternatively,
> `p D₁ q` iff for all `x`, `F(p, x) ≤ F(q, x)`).

A biconditional, stated for generic lotteries `p, q ∈ L(Z)` with no further
hypothesis — no preference relation, no continuity, no boundedness, no
finiteness of `Z`. The quantifier "for all `x`" ranges over all real numbers:
the book defines `G` "for any lottery `p` and a number `x`" (the alternative
reading "all `x ∈ Z`" was flagged by the extractor; the all-reals reading is
the natural one and is taken here). The parenthetical CDF formulation is
asserted by the book as an interchangeable restatement, with no separate
argument given; it is registered as its own theorem below so that assertion is
not silently dropped — note that at a fixed `x` the two conditions are *not*
pointwise interchangeable (`G(p, x) = 1 − F(p, x) + p(x)`); only the fully
`x`-quantified conditions correspond.

### Proof infrastructure (internal helpers, not book items)

The book's proof reduces both biconditionals to finite sums over the increasing
enumeration `x₀ < x₁ < … < x_{K}` of the union of the supports of `p` and `q`.
The lemmas below (none of them a book item — auxiliary to `L08-C1`, CLAUDE.md
§2.8) set this up: they rewrite `Eu`, `G`, `F` and the total probability as
`Finset` sums over that grid (`…_eq_finsetSum`, `exists_orderedGrid`), package
the book's Abel summation-by-parts identity
`Eu(p) = u(x₀) + Σ_{k≥1} G(p, xₖ)(u(xₖ) − u(x_{k−1}))` as a monotone-comparison
kernel (`abelSummation_le` for the CDF form, `abelSummation_tail_le` for the tail
form via reflection), and assemble the four one-directional implications
(`…_of_fosd` the book's necessity construction with a strictly-increasing witness
`u_ε(z) = ε·z ± 𝟙`, `fosd_of_…` its Abel-summation sufficiency).
-/

open Finset in
/-- (Internal helper for `L08-C1`, not a book item.) The expected utility as a
`Finset` sum over any finite `T` containing the support of `p`. -/
lemma Lottery.expectedUtility_eq_finsetSum (p : Lottery Z) (u : ℝ → ℝ) (T : Finset ℝ)
    (hT : Function.support p.prob ⊆ ↑T) : p.expectedUtility u = ∑ z ∈ T, p.prob z * u z := by
  rw [Lottery.expectedUtility, finsum_eq_finsetSum_of_support_subset _ (s := T) ?_]
  exact (Function.support_mul_subset_left _ _).trans hT

open Finset in
/-- (Internal helper for `L08-C1`, not a book item.) Total probability `1` as a
`Finset` sum over any finite `T` containing the support of `p`. -/
lemma Lottery.sum_prob_eq_one (p : Lottery Z) (T : Finset ℝ)
    (hT : Function.support p.prob ⊆ ↑T) : ∑ z ∈ T, p.prob z = 1 := by
  rw [← finsum_eq_finsetSum_of_support_subset _ hT, p.total_one]

open Finset in
/-- (Internal helper for `L08-C1`, not a book item.) The tail probability
`G(p, x) = Σ_{z ≥ x} p(z)` as a `Finset` sum over any finite `T ⊇ supp p`. -/
lemma Lottery.tailProb_eq_finsetSum (p : Lottery Z) (T : Finset ℝ)
    (hT : Function.support p.prob ⊆ ↑T) (x : ℝ) :
    p.tailProb x = ∑ z ∈ T, if x ≤ z then p.prob z else 0 := by
  rw [Lottery.tailProb, finsum_mem_def, finsum_eq_finsetSum_of_support_subset _ (s := T) ?_]
  · exact Finset.sum_congr rfl fun z _ => by rw [Set.indicator_apply]; simp [Set.mem_Ici]
  · refine Set.Subset.trans ?_ hT
    intro z hz; rw [Function.mem_support] at hz ⊢
    intro h; apply hz; rw [Set.indicator_apply]; simp [h]

open Finset in
/-- (Internal helper for `L08-C1`, not a book item.) The cumulative distribution
`F(p, x) = Σ_{z ≤ x} p(z)` as a `Finset` sum over any finite `T ⊇ supp p`. -/
lemma Lottery.cdf_eq_finsetSum (p : Lottery Z) (T : Finset ℝ)
    (hT : Function.support p.prob ⊆ ↑T) (x : ℝ) :
    p.cdf x = ∑ z ∈ T, if z ≤ x then p.prob z else 0 := by
  rw [Lottery.cdf, finsum_mem_def, finsum_eq_finsetSum_of_support_subset _ (s := T) ?_]
  · exact Finset.sum_congr rfl fun z _ => by rw [Set.indicator_apply]; simp [Set.mem_Iic]
  · refine Set.Subset.trans ?_ hT
    intro z hz; rw [Function.mem_support] at hz ⊢
    intro h; apply hz; rw [Set.indicator_apply]; simp [h]

open Finset in
/-- (Internal helper for `L08-C1`, not a book item.) The increasing enumeration
`x₀ < x₁ < … < x_{n−1}` of the union of the supports of `p` and `q`, together
with the reindexed forms of `Eu`, the total, `F` and `G` at the grid points that
the Claim's proof runs on. All grid points lie in `Z`. -/
lemma Lottery.exists_orderedGrid (p q : Lottery Z) :
    ∃ (n : ℕ) (x : ℕ → ℝ),
      (∀ i, i < n → x i ∈ Z) ∧
      (∀ i j, i < n → j < n → i < j → x i < x j) ∧
      (∀ u : ℝ → ℝ, p.expectedUtility u = ∑ i ∈ range n, p.prob (x i) * u (x i)) ∧
      (∀ u : ℝ → ℝ, q.expectedUtility u = ∑ i ∈ range n, q.prob (x i) * u (x i)) ∧
      (∑ i ∈ range n, p.prob (x i) = 1) ∧
      (∑ i ∈ range n, q.prob (x i) = 1) ∧
      (∀ k, k < n → p.cdf (x k) = ∑ i ∈ range (k + 1), p.prob (x i)) ∧
      (∀ k, k < n → q.cdf (x k) = ∑ i ∈ range (k + 1), q.prob (x i)) ∧
      (∀ k, k < n → p.tailProb (x k) = ∑ i ∈ Finset.Ico k n, p.prob (x i)) ∧
      (∀ k, k < n → q.tailProb (x k) = ∑ i ∈ Finset.Ico k n, q.prob (x i)) := by
  classical
  have hfin : (Function.support p.prob ∪ Function.support q.prob).Finite :=
    p.finite_support.union q.finite_support
  set T := hfin.toFinset with hTdef
  have hcoe : (↑T : Set ℝ) = Function.support p.prob ∪ Function.support q.prob :=
    hfin.coe_toFinset
  have hTp : Function.support p.prob ⊆ ↑T := by rw [hcoe]; exact Set.subset_union_left
  have hTq : Function.support q.prob ⊆ ↑T := by rw [hcoe]; exact Set.subset_union_right
  have hTZ : (↑T : Set ℝ) ⊆ Z := by
    rw [hcoe]; exact Set.union_subset p.support_subset q.support_subset
  set n := T.card with hndef
  have hn : T.card = n := rfl
  set x : ℕ → ℝ := fun i => if h : i < n then T.orderEmbOfFin hn ⟨i, h⟩ else 0 with hxdef
  have hxle : ∀ i k, i < n → k < n → (x i ≤ x k ↔ i ≤ k) := by
    intro i k hi hk
    simp only [hxdef, dif_pos hi, dif_pos hk, OrderEmbedding.le_iff_le]
    exact Fin.mk_le_mk
  have RF : ∀ F : ℝ → ℝ, ∑ z ∈ T, F z = ∑ i ∈ range n, F (x i) := by
    intro F
    conv_lhs => rw [← Finset.map_orderEmbOfFin_univ T hn, Finset.sum_map]
    rw [← Fin.sum_univ_eq_sum_range (fun i => F (x i)) n]
    apply Finset.sum_congr rfl
    intro i _
    simp only [RelEmbedding.coe_toEmbedding, hxdef, dif_pos i.isLt]
  refine ⟨n, x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    apply hTZ; rw [Finset.mem_coe]; simp only [hxdef, dif_pos hi]
    exact Finset.orderEmbOfFin_mem T hn _
  · intro i j hi hj hij
    simp only [hxdef, dif_pos hi, dif_pos hj]
    exact (T.orderEmbOfFin hn).strictMono (Fin.mk_lt_mk.mpr hij)
  · intro u; rw [Lottery.expectedUtility_eq_finsetSum p u T hTp]; exact RF _
  · intro u; rw [Lottery.expectedUtility_eq_finsetSum q u T hTq]; exact RF _
  · rw [← RF p.prob]; exact Lottery.sum_prob_eq_one p T hTp
  · rw [← RF q.prob]; exact Lottery.sum_prob_eq_one q T hTq
  · intro k hk
    rw [Lottery.cdf_eq_finsetSum p T hTp, RF (fun z => if z ≤ x k then p.prob z else 0),
      ← Finset.sum_filter]
    apply Finset.sum_congr
    · ext i; simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hi, hle⟩; rw [hxle i k hi hk] at hle; omega
      · intro hi; have hi' : i < n := by omega
        exact ⟨hi', (hxle i k hi' hk).mpr (by omega)⟩
    · intro i _; rfl
  · intro k hk
    rw [Lottery.cdf_eq_finsetSum q T hTq, RF (fun z => if z ≤ x k then q.prob z else 0),
      ← Finset.sum_filter]
    apply Finset.sum_congr
    · ext i; simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hi, hle⟩; rw [hxle i k hi hk] at hle; omega
      · intro hi; have hi' : i < n := by omega
        exact ⟨hi', (hxle i k hi' hk).mpr (by omega)⟩
    · intro i _; rfl
  · intro k hk
    rw [Lottery.tailProb_eq_finsetSum p T hTp, RF (fun z => if x k ≤ z then p.prob z else 0),
      ← Finset.sum_filter]
    apply Finset.sum_congr
    · ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨hi, hle⟩; rw [hxle k i hk hi] at hle; exact ⟨hle, hi⟩
      · rintro ⟨hki, hi⟩; exact ⟨hi, (hxle k i hk hi).mpr hki⟩
    · intro i _; rfl
  · intro k hk
    rw [Lottery.tailProb_eq_finsetSum q T hTq, RF (fun z => if x k ≤ z then q.prob z else 0),
      ← Finset.sum_filter]
    apply Finset.sum_congr
    · ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨hi, hle⟩; rw [hxle k i hk hi] at hle; exact ⟨hle, hi⟩
      · rintro ⟨hki, hi⟩; exact ⟨hi, (hxle k i hk hi).mpr hki⟩
    · intro i _; rfl

open Finset in
/-- (Internal helper for `L08-C1`, not a book item.) Abel summation-by-parts,
packaged as a monotone comparison: if the forward partial sums of `a` dominate
those of `b` from below (`Σ_{i≤k} a ≤ Σ_{i≤k} b`), the totals agree, and `u` is
nondecreasing, then `Σ b·u ≤ Σ a·u`. This is the book's CDF-form identity
`Eu = u(x_{n−1}) − Σ_k F(x_k)(u(x_{k+1}) − u(x_k))`. -/
lemma abelSummation_le (n : ℕ) (a b u : ℕ → ℝ)
    (htot : ∑ i ∈ range n, a i = ∑ i ∈ range n, b i)
    (hcdf : ∀ k, k < n → ∑ i ∈ range (k + 1), a i ≤ ∑ i ∈ range (k + 1), b i)
    (humono : ∀ i, i + 1 < n → u i ≤ u (i + 1)) :
    ∑ i ∈ range n, b i * u i ≤ ∑ i ∈ range n, a i * u i := by
  have hdiff : ∑ i ∈ range n, (a i - b i) = 0 := by
    rw [Finset.sum_sub_distrib, htot, sub_self]
  have habel := Finset.sum_range_by_parts u (fun j => a j - b j) n
  rw [hdiff] at habel
  simp only [smul_eq_mul, mul_zero, zero_sub] at habel
  have hsum_le : ∑ i ∈ range (n - 1),
      (u (i + 1) - u i) * (∑ j ∈ range (i + 1), (a j - b j)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    rw [Finset.mem_range] at hi
    have h1 : 0 ≤ u (i + 1) - u i := sub_nonneg.mpr (humono i (by omega))
    have h2 : (∑ j ∈ range (i + 1), (a j - b j)) ≤ 0 := by
      rw [Finset.sum_sub_distrib]; exact sub_nonpos.mpr (hcdf i (by omega))
    exact mul_nonpos_of_nonneg_of_nonpos h1 h2
  have hmain : 0 ≤ ∑ i ∈ range n, u i * (a i - b i) := by
    rw [habel]; exact neg_nonneg.mpr hsum_le
  have hexp : ∑ i ∈ range n, u i * (a i - b i)
      = ∑ i ∈ range n, a i * u i - ∑ i ∈ range n, b i * u i := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hexp] at hmain
  exact sub_nonneg.mp hmain

open Finset in
/-- (Internal helper for `L08-C1`, not a book item.) Reflection of an initial
range segment into a tail `Ico`: `Σ_{i≤k} F(n−1−i) = Σ_{j ∈ [n−1−k, n)} F j`. -/
lemma sum_range_reflect_Ico (F : ℕ → ℝ) (n k : ℕ) (hk : k < n) :
    ∑ i ∈ range (k + 1), F (n - 1 - i) = ∑ j ∈ Finset.Ico (n - 1 - k) n, F j := by
  apply Finset.sum_nbij' (fun i => n - 1 - i) (fun j => n - 1 - j)
  · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Ico]; omega
  · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
  · intro i hi; simp only [Finset.mem_range] at hi; omega
  · intro j hj; simp only [Finset.mem_Ico] at hj; omega
  · intro i hi; simp only [Finset.mem_range] at hi; rfl

open Finset in
/-- (Internal helper for `L08-C1`, not a book item.) The tail-sum counterpart of
`abelSummation_le`: if the tail sums of `a` dominate those of `b`
(`Σ_{i≥k} b ≤ Σ_{i≥k} a`), totals agree, and `u` is nondecreasing, then
`Σ b·u ≤ Σ a·u`. Proved by reflecting the grid and negating `u` in
`abelSummation_le`. This is the book's tail-form identity
`Eu = u(x₀) + Σ_k G(x_k)(u(x_k) − u(x_{k−1}))`. -/
lemma abelSummation_tail_le (n : ℕ) (a b u : ℕ → ℝ)
    (htot : ∑ i ∈ range n, a i = ∑ i ∈ range n, b i)
    (htail : ∀ k, k < n → ∑ i ∈ Finset.Ico k n, b i ≤ ∑ i ∈ Finset.Ico k n, a i)
    (humono : ∀ i, i + 1 < n → u i ≤ u (i + 1)) :
    ∑ i ∈ range n, b i * u i ≤ ∑ i ∈ range n, a i * u i := by
  have key := abelSummation_le n (fun i => b (n - 1 - i)) (fun i => a (n - 1 - i))
    (fun i => -u (n - 1 - i)) ?_ ?_ ?_
  · have refl_a : ∑ i ∈ range n, a (n - 1 - i) * -u (n - 1 - i)
        = - ∑ i ∈ range n, a i * u i := by
      rw [Finset.sum_range_reflect (fun i => a i * -u i) n, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have refl_b : ∑ i ∈ range n, b (n - 1 - i) * -u (n - 1 - i)
        = - ∑ i ∈ range n, b i * u i := by
      rw [Finset.sum_range_reflect (fun i => b i * -u i) n, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [refl_a, refl_b] at key
    exact neg_le_neg_iff.mp key
  · rw [Finset.sum_range_reflect (fun i => b i) n, Finset.sum_range_reflect (fun i => a i) n]
    exact htot.symm
  · intro k hk
    rw [sum_range_reflect_Ico b n k hk, sum_range_reflect_Ico a n k hk]
    exact htail (n - 1 - k) (by omega)
  · intro i hi
    rw [neg_le_neg_iff]
    have e1 : n - 1 - (i + 1) + 1 = n - 1 - i := by omega
    rw [← e1]; exact humono (n - 1 - (i + 1)) (by omega)

open Finset in
/-- (Internal helper for `L08-C1`, not a book item.) Sufficiency for the CDF
form: pointwise `F(p, x) ≤ F(q, x)` implies `p D₁ q`. This is the book's Abel
summation-by-parts argument. -/
lemma Lottery.fosd_of_cdf_le (p q : Lottery Z) (h : ∀ x, p.cdf x ≤ q.cdf x) :
    p.FirstOrderStochDom q := by
  obtain ⟨n, x, hmemZ, hmono, hEup, hEuq, honep, honeq, hcdfp, hcdfq, _, _⟩ :=
    Lottery.exists_orderedGrid p q
  intro u hu
  rw [ge_iff_le, hEup u, hEuq u]
  refine abelSummation_le n (fun i => p.prob (x i)) (fun i => q.prob (x i)) (fun i => u (x i))
    ?_ ?_ ?_
  · rw [honep, honeq]
  · intro k hk; rw [← hcdfp k hk, ← hcdfq k hk]; exact h (x k)
  · intro i hi
    exact le_of_lt (hu (hmemZ i (by omega)) (hmemZ (i + 1) hi)
      (hmono i (i + 1) (by omega) hi (Nat.lt_succ_self i)))

open Finset in
/-- (Internal helper for `L08-C1`, not a book item.) Sufficiency for the tail
form: pointwise `G(p, x) ≥ G(q, x)` implies `p D₁ q`. Book's Abel summation. -/
lemma Lottery.fosd_of_tailProb_ge (p q : Lottery Z) (h : ∀ x, p.tailProb x ≥ q.tailProb x) :
    p.FirstOrderStochDom q := by
  obtain ⟨n, x, hmemZ, hmono, hEup, hEuq, honep, honeq, _, _, htailp, htailq⟩ :=
    Lottery.exists_orderedGrid p q
  intro u hu
  rw [ge_iff_le, hEup u, hEuq u]
  refine abelSummation_tail_le n (fun i => p.prob (x i)) (fun i => q.prob (x i)) (fun i => u (x i))
    ?_ ?_ ?_
  · rw [honep, honeq]
  · intro k hk; rw [← htailp k hk, ← htailq k hk]; exact h (x k)
  · intro i hi
    exact le_of_lt (hu (hmemZ i (by omega)) (hmemZ (i + 1) hi)
      (hmono i (i + 1) (by omega) hi (Nat.lt_succ_self i)))

open Finset in
/-- (Internal helper for `L08-C1`, not a book item.) Necessity for the tail
form: `p D₁ q` implies pointwise `G(p, x) ≥ G(q, x)`. Book's converse witness — a
strictly-increasing `u_ε(z) = ε·z + 𝟙[x* ≤ z]` with a unit jump at a hypothetical
violating prize and vanishing slope forces `Eu(p) < Eu(q)`, contradicting `D₁`. -/
lemma Lottery.tailProb_ge_of_fosd (p q : Lottery Z) (h : p.FirstOrderStochDom q) :
    ∀ x, p.tailProb x ≥ q.tailProb x := by
  classical
  intro xstar
  by_contra hcon
  rw [not_le] at hcon
  have hfin : (Function.support p.prob ∪ Function.support q.prob).Finite :=
    p.finite_support.union q.finite_support
  set T := hfin.toFinset with hTdef
  have hcoe : (↑T : Set ℝ) = Function.support p.prob ∪ Function.support q.prob :=
    hfin.coe_toFinset
  have hTp : Function.support p.prob ⊆ ↑T := by rw [hcoe]; exact Set.subset_union_left
  have hTq : Function.support q.prob ⊆ ↑T := by rw [hcoe]; exact Set.subset_union_right
  set δ := q.tailProb xstar - p.tailProb xstar with hδ
  have hδpos : 0 < δ := sub_pos.mpr hcon
  set c := (∑ z ∈ T, p.prob z * z) - (∑ z ∈ T, q.prob z * z) with hc
  have H : ∀ ε : ℝ, 0 < ε → δ ≤ ε * c := by
    intro ε hε
    set uε : ℝ → ℝ := fun z => ε * z + (if xstar ≤ z then (1 : ℝ) else 0) with huε
    have hmono_uε : StrictMonoOn uε Z := by
      apply StrictMono.strictMonoOn
      apply (strictMono_mul_left_of_pos hε).add_monotone
      intro a b hab
      dsimp only
      split_ifs with h1 h2 h2
      · exact le_refl _
      · exact absurd (le_trans h1 hab) h2
      · exact zero_le_one
      · exact le_refl _
    have hge := h uε hmono_uε
    have hcomp : ∀ (r : Lottery Z), Function.support r.prob ⊆ ↑T →
        r.expectedUtility uε = ε * (∑ z ∈ T, r.prob z * z) + r.tailProb xstar := by
      intro r hr
      rw [Lottery.expectedUtility_eq_finsetSum r uε T hr, Lottery.tailProb_eq_finsetSum r T hr,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      simp only [huε]
      rw [mul_add, mul_boole]; ring
    rw [hcomp p hTp, hcomp q hTq, ge_iff_le] at hge
    have hnn : 0 ≤ (ε * (∑ z ∈ T, p.prob z * z) + p.tailProb xstar)
        - (ε * (∑ z ∈ T, q.prob z * z) + q.tailProb xstar) := sub_nonneg.mpr hge
    have key : ε * c - δ = (ε * (∑ z ∈ T, p.prob z * z) + p.tailProb xstar)
        - (ε * (∑ z ∈ T, q.prob z * z) + q.tailProb xstar) := by
      simp only [hc, hδ]; ring
    have hcδ : 0 ≤ ε * c - δ := by rw [key]; exact hnn
    exact sub_nonneg.mp hcδ
  rcases le_or_gt c 0 with hcle | hcgt
  · have h1 := H 1 one_pos
    rw [one_mul] at h1
    exact absurd (le_trans h1 hcle) (not_le.mpr hδpos)
  · have hεpos : 0 < (δ / 2) / c := div_pos (half_pos hδpos) hcgt
    have h2 := H ((δ / 2) / c) hεpos
    rw [div_mul_cancel₀ (δ / 2) (ne_of_gt hcgt)] at h2
    exact absurd h2 (not_le.mpr (half_lt_self hδpos))

open Finset in
/-- (Internal helper for `L08-C1`, not a book item.) Necessity for the CDF form:
`p D₁ q` implies pointwise `F(p, x) ≤ F(q, x)`. Mirror of `tailProb_ge_of_fosd`
with witness `u_ε(z) = ε·z − 𝟙[z ≤ x*]`. -/
lemma Lottery.cdf_le_of_fosd (p q : Lottery Z) (h : p.FirstOrderStochDom q) :
    ∀ x, p.cdf x ≤ q.cdf x := by
  classical
  intro xstar
  by_contra hcon
  rw [not_le] at hcon
  have hfin : (Function.support p.prob ∪ Function.support q.prob).Finite :=
    p.finite_support.union q.finite_support
  set T := hfin.toFinset with hTdef
  have hcoe : (↑T : Set ℝ) = Function.support p.prob ∪ Function.support q.prob :=
    hfin.coe_toFinset
  have hTp : Function.support p.prob ⊆ ↑T := by rw [hcoe]; exact Set.subset_union_left
  have hTq : Function.support q.prob ⊆ ↑T := by rw [hcoe]; exact Set.subset_union_right
  set δ := p.cdf xstar - q.cdf xstar with hδ
  have hδpos : 0 < δ := sub_pos.mpr hcon
  set c := (∑ z ∈ T, p.prob z * z) - (∑ z ∈ T, q.prob z * z) with hc
  have H : ∀ ε : ℝ, 0 < ε → δ ≤ ε * c := by
    intro ε hε
    set uε : ℝ → ℝ := fun z => ε * z + (if z ≤ xstar then (-1 : ℝ) else 0) with huε
    have hmono_uε : StrictMonoOn uε Z := by
      apply StrictMono.strictMonoOn
      apply (strictMono_mul_left_of_pos hε).add_monotone
      intro a b hab
      dsimp only
      split_ifs with h1 h2 h2
      · exact le_refl _
      · norm_num
      · exact absurd (le_trans hab h2) h1
      · exact le_refl _
    have hge := h uε hmono_uε
    have hcomp : ∀ (r : Lottery Z), Function.support r.prob ⊆ ↑T →
        r.expectedUtility uε = ε * (∑ z ∈ T, r.prob z * z) - r.cdf xstar := by
      intro r hr
      rw [Lottery.expectedUtility_eq_finsetSum r uε T hr, Lottery.cdf_eq_finsetSum r T hr,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro z _
      simp only [huε]
      rw [mul_add]; split_ifs with hP <;> ring
    rw [hcomp p hTp, hcomp q hTq, ge_iff_le] at hge
    have hnn : 0 ≤ (ε * (∑ z ∈ T, p.prob z * z) - p.cdf xstar)
        - (ε * (∑ z ∈ T, q.prob z * z) - q.cdf xstar) := sub_nonneg.mpr hge
    have key : ε * c - δ = (ε * (∑ z ∈ T, p.prob z * z) - p.cdf xstar)
        - (ε * (∑ z ∈ T, q.prob z * z) - q.cdf xstar) := by
      simp only [hc, hδ]; ring
    have hcδ : 0 ≤ ε * c - δ := by rw [key]; exact hnn
    exact sub_nonneg.mp hcδ
  rcases le_or_gt c 0 with hcle | hcgt
  · have h1 := H 1 one_pos
    rw [one_mul] at h1
    exact absurd (le_trans h1 hcle) (not_le.mpr hδpos)
  · have hεpos : 0 < (δ / 2) / c := div_pos (half_pos hδpos) hcgt
    have h2 := H ((δ / 2) / c) hεpos
    rw [div_mul_cancel₀ (δ / 2) (ne_of_gt hcgt)] at h2
    exact absurd h2 (not_le.mpr (half_lt_self hδpos))

/-- **Claim** (Lecture 8, printed p. 114) — first-order stochastic dominance is
characterized by the pointwise dominance of the tail probabilities:
`p D₁ q` **iff** `G(p, x) ≥ G(q, x)` for all (real) `x`. -/
theorem Lottery.firstOrderStochDom_iff_tailProb_ge (p q : Lottery Z) :
    p.FirstOrderStochDom q ↔ ∀ x : ℝ, p.tailProb x ≥ q.tailProb x :=
  ⟨Lottery.tailProb_ge_of_fosd p q, Lottery.fosd_of_tailProb_ge p q⟩

/-- **Claim, parenthetical alternative formulation** (Lecture 8, printed
p. 114): `p D₁ q` **iff** `F(p, x) ≤ F(q, x)` for all (real) `x` — the same
characterization through the cumulative distribution functions, with the
inequality reversed. The book presents it as an interchangeable restatement of
the `G`-formulation, without a separate argument. -/
theorem Lottery.firstOrderStochDom_iff_cdf_le (p q : Lottery Z) :
    p.FirstOrderStochDom q ↔ ∀ x : ℝ, p.cdf x ≤ q.cdf x :=
  ⟨Lottery.cdf_le_of_fosd p q, Lottery.fosd_of_cdf_le p q⟩

end Rubinstein.Lecture08
