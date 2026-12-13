/-
Lecture 7 — Expected Utility: subjective expected utility (de Finetti) — bets over
K events, the three properties (Continuity, Weak Monotonicity, Additivity), and
the Claim eliciting a subjective probability vector from preferences.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 7, section "Subjective Expected Utility (de
Finetti's)", printed pp. 106–109 (PDF pp. 116–119); the setup (bets, `B`) and the
three properties printed pp. 106–107, the Claim printed p. 108.

This file formalizes:

* the **set of bets** `B = ℝ^K` (printed pp. 106–107) — `Bet`;
* **Weak Monotonicity** (printed p. 107) —
  `WeakPreference.SatisfiesWeakMonotonicity`;
* **Additivity** (printed p. 107) — `WeakPreference.SatisfiesAdditivity`;
* the **Claim** (de Finetti; printed p. 108) —
  `WeakPreference.continuous_weakMono_additive_iff_exists_probabilityVector_representation`
  (ledger `L07-C1`; declared in this lecture's namespace, as Lecture 2's C1 ⇔ C2
  Claim is, so the two property `def`s above keep the `Lecture01.WeakPreference`
  dot-notation namespace while the theorem's own name stays within line limits).

The section's remaining property, **Continuity** — *"the standard continuity
property used on the Euclidean space"* (printed p. 107) — is deliberately **not**
re-defined here: the book defers to the standard earlier-lecture notion rather
than restating it, and this file accordingly reuses Lecture 2's Definition C1
(`WeakPreference.Continuous`, `L02-D3`) at `X = Bet K` (see the Continuity
section docstring below for the metric note).

This is a separate concept file from `Lotteries.lean` / `ExpectedUtility.lean`
(CLAUDE.md §2.3, §3.1): the de Finetti section *replaces* the lottery by the bet —
`B = ℝ^K` carries no probability data — and elicits the probabilities from the
preference instead of taking them as given; a distinct concept with a disjoint
vocabulary.

Imports (narrow, CLAUDE.md §3.4): `Rubinstein.Lecture01.Indifference` supplies
`WeakPreference` (transitively, Definition 2 = `L01-D2`) and its induced strict
part `WeakPreference.Strict`; `Rubinstein.Lecture02.Continuity` supplies the
Lecture-2 continuity C1 (`WeakPreference.Continuous`, `L02-D3`);
`Rubinstein.Lecture02.Utility` supplies `Represents` (`L02-D1`, the Lecture-2
sense in which a real-valued function represents a preference — the shape of the
Claim's representation condition); `Mathlib.Topology.MetricSpace.Basic` supplies
the `MetricSpace (Fin K → ℝ)` instance (`metricSpacePi`) that `Continuous`
consumes on the concrete carrier; `Mathlib.Algebra.BigOperators.Group.Finset.Basic`
supplies the finite sums `∑ k, π k` and `∑ k, π k * x k`;
`Mathlib.Analysis.LocallyConvex.Separation` supplies the geometric Hahn–Banach
open-set separation theorem (`geometric_hahn_banach_open`) together with the
`Convex` API, both applying to the concrete carrier `Fin K → ℝ` with its
canonical topological-vector-space instances auto-synthesized. Dependencies run
one way: Lecture 7 imports Lectures 1–2, never conversely (CLAUDE.md §3.3).
-/

import Rubinstein.Lecture01.Indifference
import Rubinstein.Lecture02.Continuity
import Rubinstein.Lecture02.Utility
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.LocallyConvex.Separation

namespace Rubinstein.Lecture07

open Rubinstein.Lecture01 Rubinstein.Lecture02

/-!
## Bets and the set `B = ℝ^K` (Lecture 7, printed pp. 106–107)

The de Finetti setup (printed pp. 106–107) replaces the lottery by the **bet**:

> *"Think about someone betting on a race with `K` horses (and, needless to say,
> the list of horses stands for any exhaustive list of exclusive events). A bet
> is a vector `(x₁, …, x_K)` with the interpretation that if horse `k` wins, the
> decision maker receives `x_k` units of money (`x_k` can be any real number).
> Let `B` be the set of all bets."*

So a bet is an arbitrary vector in `ℝ^K` — every coordinate any real number, no
sign or boundedness restriction — and `B` is the **whole** space `ℝ^K`, rendered
as the full function space `Fin K → ℝ` (the same `ℝ^K` encoding used by the
Lecture-4 commodity space, there restricted to the nonnegative orthant; here
unrestricted, as the book's `x_k` "can be any real number").

`K` — the number of horses (an exhaustive list of exclusive events) — is a free
datum `K : ℕ` with **no positivity constraint**: the book states none, and the
Claim below needs none (see its section docstring).
-/

/-- The **set of bets** `B = ℝ^K` (Lecture 7, printed pp. 106–107): a bet is a
vector `(x₁, …, x_K)` paying `x_k` units of money if horse/event `k` obtains,
each `x_k` **any** real number; `B` is the set of **all** such vectors — the
whole space `ℝ^K`, rendered as the full function space `Fin K → ℝ`, with no
sign, boundedness, or further restriction. A reducible `abbrev` by design, so
all of Mathlib's structure on `Fin K → ℝ` (coordinatewise `+`, the product
metric, finite sums) applies to bets directly. -/
abbrev Bet (K : ℕ) := Fin K → ℝ

variable {K : ℕ}

/-!
## The three properties of a preference relation on `B` (Lecture 7, printed p. 107)

The book: *"We will consider three properties of a preference relation on `B`"* —
Continuity, Weak Monotonicity, and Additivity. The preference `≽` is the book's
standing Lecture-1 notion (complete and transitive; Definition 2, `L01-D2`),
rendered as `WeakPreference (Bet K)`; `≻` is its derived strict part
(`WeakPreference.Strict`, the book's `x ≻ y` iff `x ≽ y` and not `y ≽ x`).

### Continuity — reused from Lecture 2, not re-defined

The book's first property is stated only as:

> *"Continuity: This is the standard continuity property used on the Euclidean
> space."*

It defines nothing new — it points at the standard notion of the earlier
lectures (Lecture 2's Definition C1, restated on `ℝ^K₊` in Lecture 4). This
file therefore **reuses** the registered Lecture-2 concept
`WeakPreference.Continuous` (`L02-D3`) at `X = Bet K`, instead of minting a
duplicate definition (CLAUDE.md §2.1, reuse before reinvention): whenever
`a ≻ b` (C1's in-line strict `¬ (b ≽ a)`), there are balls around `a` and `b`
such that every `x` in the first is strictly preferred to every `y` in the
second.

**Metric note (the one modeling call).** At the concrete `X = Bet K = Fin K → ℝ`
the `[MetricSpace X]` that C1 consumes resolves to Mathlib's fixed product
instance `metricSpacePi` — the sup metric `dist x y = max_k |x_k − y_k|` —
rather than the Euclidean `d(x, y) = √(∑ (x_k − y_k)²)` that "the Euclidean
space" evokes. This changes no mathematics: on the finite-dimensional `ℝ^K` the
two metrics generate the same topology (all norms there are equivalent), and
the C1 predicate is **invariant** under replacing the metric by any metric
generating the same topology — C1 asserts the *existence* of a ball around each
of the two points all of whose members separate strictly, any ball of one
metric contains a ball of the other around the same centre, and shrinking a
ball preserves the asserted `∀`-property. So `w.Continuous` here is exactly the
book's "standard continuity property used on the Euclidean space" — the same
predicate an explicit-Euclidean-distance rendering (the Lecture-4 `IsContinuous`
pattern, which is typed on the orthant subtype and hence not reusable here)
would define. No typeclass lands on any free type: the instance is Mathlib's
canonical one on the concrete `Fin K → ℝ`.

### Weak Monotonicity and Additivity — defined in place (the book defines them here)
-/

/-- **Weak Monotonicity** (Lecture 7, printed p. 107): a preference `≽` on the
set of bets `B = ℝ^K` satisfies Weak Monotonicity iff for all bets `x, y`, if
`x_k > y_k` for **every** coordinate `k` (strict inequality in every
coordinate), then `x ≻ y` — the **strict** preference (`WeakPreference.Strict`,
the book's derived `x ≻ y` iff `x ≽ y` and not `y ≽ x`; the strict glyph is
verified against the page). A one-way implication, exactly as the book states
it: nothing is asserted when only some coordinates rise. -/
def _root_.Rubinstein.Lecture01.WeakPreference.SatisfiesWeakMonotonicity
    (w : WeakPreference (Bet K)) : Prop :=
  ∀ x y : Bet K, (∀ k, x k > y k) → w.Strict x y

/-- **Additivity** (Lecture 7, printed p. 107): a preference `≽` on the set of
bets `B = ℝ^K` satisfies Additivity iff for all bets `x, y` and **every** bet
`z`, if `x ≽ y` then `x + z ≽ y + z` — the **weak** relation on both sides
(verified against the page), a one-way implication, with `+` the coordinatewise
vector addition of bets and `z` ranging over **all** of `B` (including vectors
whose coordinates depend on `k` — the book stresses this is what makes the
property strong). The book's parenthetical — that this implies the strict
analogue `x ≻ y ⟹ x + z ≻ y + z` — is a noted *consequence*, not an additional
condition, and is deliberately not part of this definition. -/
def _root_.Rubinstein.Lecture01.WeakPreference.SatisfiesAdditivity
    (w : WeakPreference (Bet K)) : Prop :=
  ∀ x y z : Bet K, w.rel x y → w.rel (x + z) (y + z)

/-!
## Auxiliary lemmas for the de Finetti Claim (proof-internal, not book items)

All declarations in this section are **proof-internal helpers** (CLAUDE.md §2.8):
they exist only to prove the Claim `L07-C1` below and are **not** registered in the
book-reference ledger. They develop, from the three properties, the geometry the
book's proof invokes — additivity as two-sided cancellation, the upper contour set
`{x | x ≽ 0}` as a closed convex cone and its complement as an open convex cone —
so that Mathlib's geometric Hahn–Banach separation delivers the probability vector.
-/

section deFinettiAux

variable (w : WeakPreference (Bet K))

-- (Internal helper, not a book item.) Additivity gives two-sided cancellation of a
-- common shift `z`: `x + z ≽ y + z ↔ x ≽ y` (forward via the shift `-z`).
theorem aux_additive_iff (hA : w.SatisfiesAdditivity) (x y z : Bet K) :
    w.rel (x + z) (y + z) ↔ w.rel x y := by
  constructor
  · intro h
    have h2 := hA (x + z) (y + z) (-z) h
    rwa [add_neg_cancel_right, add_neg_cancel_right] at h2
  · intro h
    exact hA x y z h

-- (Internal helper, not a book item.) `x ≽ y ↔ x - y ≽ 0`, from `aux_additive_iff`.
theorem aux_rel_iff_sub (hA : w.SatisfiesAdditivity) (x y : Bet K) :
    w.rel x y ↔ w.rel (x - y) 0 := by
  have key := aux_additive_iff w hA x y (-y)
  rw [add_neg_cancel, ← sub_eq_add_neg] at key
  exact key.symm

-- (Internal helper, not a book item.) The strict analogue of additivity (the book's
-- parenthetical remark): `x ≻ y → x + z ≻ y + z`.
theorem aux_additive_strict (hA : w.SatisfiesAdditivity) {x y : Bet K}
    (h : w.Strict x y) (z : Bet K) : w.Strict (x + z) (y + z) := by
  refine ⟨(aux_additive_iff w hA x y z).mpr h.1, ?_⟩
  intro hcon
  exact h.2 ((aux_additive_iff w hA y x z).mp hcon)

-- (Internal helper, not a book item.) `¬ x ≽ 0` is exactly the strict `0 ≻ x`.
theorem aux_not_rel_zero_iff_strict {x : Bet K} : ¬ w.rel x 0 ↔ w.Strict 0 x := by
  constructor
  · intro h
    have hne : x ≠ 0 := by rintro rfl; exact h (w.refl 0)
    rcases w.complete 0 x hne.symm with h0 | h0
    · exact ⟨h0, h⟩
    · exact absurd h0 h
  · intro h
    exact h.2

-- (Internal helper, not a book item.) `{x | x ≽ 0}` is closed under `+`.
theorem aux_U_add (hA : w.SatisfiesAdditivity) {x y : Bet K}
    (hx : w.rel x 0) (hy : w.rel y 0) : w.rel (x + y) 0 := by
  have h1 : w.rel (x + y) (0 + y) := hA x 0 y hx
  rw [zero_add] at h1
  exact w.trans (x + y) y 0 h1 hy

-- (Internal helper, not a book item.) `{x | ¬ x ≽ 0}` is closed under `+`.
theorem aux_D_add (hA : w.SatisfiesAdditivity) {x y : Bet K}
    (hx : ¬ w.rel x 0) (hy : ¬ w.rel y 0) : ¬ w.rel (x + y) 0 := by
  rw [aux_not_rel_zero_iff_strict] at hx hy ⊢
  have h1 : w.Strict (0 + y) (x + y) := aux_additive_strict w hA hx y
  rw [zero_add] at h1
  exact WeakPreference.Strict.trans w hy h1

-- (Internal helper, not a book item.) `{x | ¬ x ≽ 0}` is open (from Continuity C1).
theorem aux_isOpen_D (hC : w.Continuous) : IsOpen {y : Bet K | ¬ w.rel y 0} := by
  rw [Metric.isOpen_iff]
  intro p hp
  obtain ⟨rₐ, hrₐ, r_b, hr_b, hsep⟩ := hC 0 p hp
  refine ⟨r_b, hr_b, ?_⟩
  intro y hy
  exact hsep 0 (Metric.mem_ball_self hrₐ) y hy

-- (Internal helper, not a book item.) `{x | x ≽ 0}` is closed (complement of `D`).
theorem aux_isClosed_U (hC : w.Continuous) : IsClosed {y : Bet K | w.rel y 0} := by
  rw [← isOpen_compl_iff]
  exact aux_isOpen_D w hC

-- (Internal helper, not a book item.) The analytic kernel: `{x | x ≽ 0}` is a cone —
-- closed under scaling by every nonnegative real. Proved by showing `{s | s • x ≽ 0}`
-- is a closed set containing every nonnegative dyadic `m / 2ⁿ`, and using their
-- density in `[0, ∞)`.
theorem aux_U_smul_nonneg (hC : w.Continuous) (hA : w.SatisfiesAdditivity)
    (t : ℝ) (x : Bet K) (ht : 0 ≤ t) (hx : w.rel x 0) : w.rel (t • x) 0 := by
  -- natural multiples stay in the cone
  have hnat : ∀ n : ℕ, w.rel ((n : ℝ) • x) 0 := by
    intro n
    induction n with
    | zero => simpa using w.refl 0
    | succ m ih =>
      have he : ((m + 1 : ℕ) : ℝ) • x = (m : ℝ) • x + x := by
        push_cast; rw [add_smul, one_smul]
      rw [he]; exact aux_U_add w hA ih hx
  -- halving stays in the cone (if not, `D_add` doubles it back to `x ∈ D`)
  have hhalf : ∀ y : Bet K, w.rel y 0 → w.rel ((1 / 2 : ℝ) • y) 0 := by
    intro y hy
    by_contra hcon
    have hdd := aux_D_add w hA hcon hcon
    have heq : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y = y := by rw [← add_smul]; norm_num
    rw [heq] at hdd; exact hdd hy
  -- nonnegative dyadics stay in the cone
  have hdya : ∀ (m n : ℕ), w.rel (((m : ℝ) / 2 ^ n) • x) 0 := by
    intro m n
    induction n with
    | zero => simpa using hnat m
    | succ p ih =>
      have heq : ((m : ℝ) / 2 ^ (p + 1)) • x = (1 / 2 : ℝ) • (((m : ℝ) / 2 ^ p) • x) := by
        rw [smul_smul]; congr 1; rw [pow_succ]; field_simp
      rw [heq]; exact hhalf _ ih
  -- `{s | s • x ≽ 0}` is closed
  have hcont : Continuous (fun s : ℝ => s • x) := continuous_id.smul continuous_const
  have hSclosed : IsClosed {s : ℝ | w.rel (s • x) 0} :=
    (aux_isClosed_U w hC).preimage hcont
  -- `t` is a limit of nonnegative dyadics, hence in the closed set
  have htcl : t ∈ closure {s : ℝ | w.rel (s • x) 0} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨((⌊t * 2 ^ n⌋₊ : ℝ) / 2 ^ n), hdya _ n, ?_⟩
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have hle : ((⌊t * 2 ^ n⌋₊ : ℝ)) ≤ t * 2 ^ n := Nat.floor_le (by positivity)
    have hlt : t * 2 ^ n < (⌊t * 2 ^ n⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdle : ((⌊t * 2 ^ n⌋₊ : ℝ) / 2 ^ n) ≤ t := by rw [div_le_iff₀ h2n]; linarith
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    have e1 : (1 / 2 : ℝ) ^ n = 1 / 2 ^ n := by rw [div_pow, one_pow]
    have hgap : t - (⌊t * 2 ^ n⌋₊ : ℝ) / 2 ^ n < (1 / 2 : ℝ) ^ n := by
      rw [e1, lt_div_iff₀ h2n, sub_mul, div_mul_cancel₀ _ h2n.ne']
      linarith
    exact lt_trans hgap hn
  have hSeq := hSclosed.closure_eq
  rw [hSeq] at htcl
  exact htcl

-- (Internal helper, not a book item.) `{x | ¬ x ≽ 0}` is closed under positive scaling.
theorem aux_D_smul_pos (hC : w.Continuous) (hA : w.SatisfiesAdditivity) {t : ℝ}
    (ht : 0 < t) {x : Bet K} (hx : ¬ w.rel x 0) : ¬ w.rel (t • x) 0 := by
  intro hcon
  have h2 : w.rel (t⁻¹ • (t • x)) 0 :=
    aux_U_smul_nonneg w hC hA t⁻¹ (t • x) (le_of_lt (inv_pos.mpr ht)) hcon
  rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at h2
  exact hx h2

-- (Internal helper, not a book item.) `{x | x ≽ 0}` is convex.
theorem aux_convex_U (hC : w.Continuous) (hA : w.SatisfiesAdditivity) :
    Convex ℝ {y : Bet K | w.rel y 0} := by
  intro p hp q hq α β hα hβ _
  exact aux_U_add w hA (aux_U_smul_nonneg w hC hA α p hα hp)
    (aux_U_smul_nonneg w hC hA β q hβ hq)

-- (Internal helper, not a book item.) `{x | ¬ x ≽ 0}` is convex.
theorem aux_convex_D (hC : w.Continuous) (hA : w.SatisfiesAdditivity) :
    Convex ℝ {y : Bet K | ¬ w.rel y 0} := by
  intro p hp q hq α β hα hβ hαβ
  rcases hα.lt_or_eq with hα0 | hα0
  · rcases hβ.lt_or_eq with hβ0 | hβ0
    · exact aux_D_add w hA (aux_D_smul_pos w hC hA hα0 hp)
        (aux_D_smul_pos w hC hA hβ0 hq)
    · rw [← hβ0]; simp only [zero_smul, add_zero]
      have hα1 : α = 1 := by rw [← hβ0, add_zero] at hαβ; exact hαβ
      rw [hα1, one_smul]; exact hp
  · rw [← hα0]; simp only [zero_smul, zero_add]
    have hβ1 : β = 1 := by rw [← hα0, zero_add] at hαβ; exact hαβ
    rw [hβ1, one_smul]; exact hq

-- (Internal helper, not a book item.) `{x | ¬ x ≽ 0}` is nonempty: the all-`(-1)` bet.
theorem aux_nonempty_D (hWM : w.SatisfiesWeakMonotonicity) :
    ¬ w.rel (fun _ => (-1 : ℝ)) 0 := by
  have h : w.Strict (0 : Bet K) (fun _ => (-1 : ℝ)) :=
    hWM 0 (fun _ => (-1 : ℝ)) (fun k => by simp only [Pi.zero_apply]; norm_num)
  exact h.2

-- (Internal helper, not a book item.) A continuous linear functional on `ℝ^K` is the
-- expected payoff of its coordinate vector `k ↦ f (eₖ)`.
theorem aux_pi_of_functional (f : (Bet K) →L[ℝ] ℝ) (x : Bet K) :
    f x = ∑ k, f (Pi.single k (1 : ℝ)) * x k := by
  have h := LinearMap.pi_apply_eq_sum_univ f.toLinearMap x
  rw [ContinuousLinearMap.coe_coe] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro k _
  have hunit : (fun j => if k = j then (1 : ℝ) else 0) = Pi.single k (1 : ℝ) := by
    funext j; rw [Pi.single_apply]
    by_cases hkj : k = j
    · rw [if_pos hkj, if_pos hkj.symm]
    · rw [if_neg hkj, if_neg (fun h => hkj h.symm)]
  rw [hunit, smul_eq_mul, mul_comm]

end deFinettiAux

/-!
## Claim — de Finetti's subjective expected utility (Lecture 7, printed p. 108) — ledger `L07-C1`

> **Claim:** A preference relation `≽` satisfies Continuity, Weak Monotonicity,
> and Additivity if and only if there is a vector `(π₁, …, π_K)` of non-negative
> numbers which sum up to 1, such that `x ≽ y` if and only if
> `∑ π_k x_k ≥ ∑ π_k y_k`.

Faithfulness notes:

* **A genuine `iff`, both directions asserted.** The subject — "a preference
  relation `≽`" on `B`, the book's standing complete + transitive notion — is a
  hypothesis of the *whole* biconditional, standing on both directions; it is
  borne by the type of the input `w : WeakPreference (Bet K)` (`L01-D2`). The
  theorem carries **no** other premise: the three properties sit **inside the
  left-hand side of the iff** (they are what the equivalence is *about*, not
  hypotheses of the theorem), and the existence of `π` sits wholly inside the
  right-hand side.
* **Nested biconditional.** The outer `↔` links (A) "satisfies the three
  properties" with (B) "some probability vector represents `≽` by expected
  payoff"; inside (B) there is a second `↔` — the representation condition,
  universally quantified over all pairs of bets — rendered as
  `Represents w (fun x => ∑ k, π k * x k)` (`L02-D1`), which unfolds
  definitionally to the book's display
  `∀ x y, x ≽ y ↔ ∑ k, π k * x k ≥ ∑ k, π k * y k`. Quantifier order: one
  existential choice of `π` first, then the biconditional over all pairs.
* **The vector `π`.** Exactly the book's two side conditions and nothing more:
  nonnegativity `∀ k, 0 ≤ π k` and total mass `(∑ k, π k) = 1`, written out as
  the book lists them. Only **existence** is asserted — the book claims no
  uniqueness (the interpretation of `π_k` as a subjective probability is the
  book's *post-Claim commentary*, not statement content).
* **No `K ≥ 1` hypothesis.** The book never states one, and none is needed: at
  `K = 0` **both** sides of the biconditional are unsatisfiable — Weak
  Monotonicity's antecedent `∀ k, x_k > y_k` is vacuously true on the empty
  index, so it would force `x ≻ x`, which is impossible for the derived strict
  relation (`x ≽ x ∧ ¬ x ≽ x`); and no `π` on an empty index sums to 1 (the
  empty sum is 0) — so the equivalence holds vacuously there, and adding
  `K ≥ 1` would insert a premise the book does not state (CLAUDE.md §2.5, §7
  red line 4).
* **Continuity** is the reused Lecture-2 C1 `w.Continuous` — see the metric
  note in the section docstring above.
-/

/-- **Claim — de Finetti's subjective expected utility** (Lecture 7, printed
p. 108). A preference relation `≽` on the set of bets `B = ℝ^K` satisfies
Continuity (the standard Euclidean-space continuity, Lecture 2's C1 —
`WeakPreference.Continuous`), Weak Monotonicity, and Additivity **if and only
if** there is a vector `(π₁, …, π_K)` of non-negative reals summing to 1 such
that for all bets `x, y`: `x ≽ y ↔ ∑ k, π_k x_k ≥ ∑ k, π_k y_k` (the expected
payoff under `π` represents `≽`, in the Lecture-2 sense `Represents`).

Both directions are asserted; only existence of `π` is claimed (no uniqueness).
See the section docstring for the faithfulness notes — in particular the
placement of the three properties inside the iff (not as premises), the
quantifier order `∃ π, ∀ x y`, and why no `K ≥ 1` hypothesis appears. -/
theorem WeakPreference.continuous_weakMono_additive_iff_exists_probabilityVector_representation
    (w : WeakPreference (Bet K)) :
    (w.Continuous ∧ w.SatisfiesWeakMonotonicity ∧ w.SatisfiesAdditivity) ↔
      ∃ π : Fin K → ℝ, (∀ k, 0 ≤ π k) ∧ (∑ k, π k) = 1 ∧
        Represents w (fun x => ∑ k, π k * x k) := by
  constructor
  · -- (⇒) The three properties give a separating functional; read off `π`.
    rintro ⟨hC, hWM, hA⟩
    -- The upper contour cone `{x | x ≽ 0}` is closed and convex; its complement
    -- `{x | 0 ≻ x}` is open, convex, and disjoint from it.
    have hopenD : IsOpen {y : Bet K | ¬ w.rel y 0} := aux_isOpen_D w hC
    have hconvU : Convex ℝ {y : Bet K | w.rel y 0} := aux_convex_U w hC hA
    have hconvD : Convex ℝ {y : Bet K | ¬ w.rel y 0} := aux_convex_D w hC hA
    have hdisj : Disjoint {y : Bet K | ¬ w.rel y 0} {y : Bet K | w.rel y 0} := by
      rw [Set.disjoint_left]; intro a ha ha'; exact ha ha'
    -- Geometric Hahn–Banach: a continuous functional `f` separating them.
    obtain ⟨f, u, hDlt, hUge⟩ := geometric_hahn_banach_open hconvD hopenD hconvU hdisj
    -- Express `f` through its coordinate vector `g k = f (eₖ)`.
    obtain ⟨g, hfsum⟩ : ∃ g : Fin K → ℝ, ∀ x : Bet K, f x = ∑ k, g k * x k :=
      ⟨fun k => f (Pi.single k (1 : ℝ)), aux_pi_of_functional f⟩
    have hsingle : ∀ (k : Fin K), (∑ i, g i * (Pi.single k (1 : ℝ) : Bet K) i) = g k := by
      intro k
      rw [Finset.sum_eq_single k]
      · rw [Pi.single_eq_same, mul_one]
      · intro i _ hik; rw [Pi.single_eq_of_ne hik, mul_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
    -- The direction `(-1, …, -1)` lies in the open cone (Weak Monotonicity).
    have hdneg : ¬ w.rel (fun _ => (-1 : ℝ)) 0 := aux_nonempty_D w hWM
    -- `0 ∈ U` forces `u ≤ 0`.
    have hu_le : u ≤ 0 := by have h := hUge 0 (w.refl 0); rwa [map_zero] at h
    -- Homogeneity of the open cone forces `u = 0`.
    have hu0 : u = 0 := by
      refine le_antisymm hu_le ?_
      by_contra hlt
      rw [not_le] at hlt
      have hfd : f (fun _ => (-1 : ℝ)) < u := hDlt _ hdneg
      have hfdneg : f (fun _ => (-1 : ℝ)) < 0 := lt_trans hfd hlt
      have hlam : (0 : ℝ) < u / (2 * f (fun _ => (-1 : ℝ))) := by
        rw [div_pos_iff]; right; exact ⟨hlt, by linarith⟩
      have hmem : ¬ w.rel ((u / (2 * f (fun _ => (-1 : ℝ)))) • (fun _ => (-1 : ℝ))) 0 :=
        aux_D_smul_pos w hC hA hlam hdneg
      have hlt2 : f ((u / (2 * f (fun _ => (-1 : ℝ)))) • (fun _ => (-1 : ℝ))) < u :=
        hDlt _ hmem
      rw [map_smul, smul_eq_mul] at hlt2
      have hfdne : f (fun _ => (-1 : ℝ)) ≠ 0 := ne_of_lt hfdneg
      have hcalc : (u / (2 * f (fun _ => (-1 : ℝ)))) * f (fun _ => (-1 : ℝ)) = u / 2 := by
        field_simp
      rw [hcalc] at hlt2
      linarith
    -- Each coordinate `g k` is nonnegative (from Weak Monotonicity + `u = 0`).
    have hpi_nonneg : ∀ k, 0 ≤ g k := by
      intro k
      have Hε : ∀ ε : ℝ, 0 < ε → 0 ≤ g k + ε * (∑ i, g i) := by
        intro ε hε
        have hvU : w.rel (Pi.single k (1 : ℝ) + ε • (fun _ => (1 : ℝ))) 0 :=
          (hWM (Pi.single k (1 : ℝ) + ε • (fun _ => (1 : ℝ))) 0 (by
            intro j
            simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_one]
            have hnn : 0 ≤ (Pi.single k (1 : ℝ) : Bet K) j := by
              rw [Pi.single_apply]; split <;> norm_num
            linarith)).1
        have hfv := hUge _ hvU
        rw [hu0, hfsum] at hfv
        have hsum : (∑ i, g i * ((Pi.single k (1 : ℝ) + ε • (fun _ => (1 : ℝ)) : Bet K)) i)
            = g k + ε * (∑ i, g i) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, mul_add]
          rw [Finset.sum_add_distrib, hsingle k]
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => mul_comm (g i) ε)
        rw [hsum] at hfv
        exact hfv
      by_contra hneg
      rw [not_le] at hneg
      rcases le_or_gt (∑ i, g i) 0 with hS | hS
      · have h1 := Hε 1 one_pos; rw [one_mul] at h1; linarith
      · have hSne : (∑ i, g i) ≠ 0 := ne_of_gt hS
        have hεpos : (0 : ℝ) < -g k / (2 * (∑ i, g i)) := by
          apply div_pos <;> linarith
        have hcalc : -g k / (2 * (∑ i, g i)) * (∑ i, g i) = -g k / 2 := by
          field_simp
        have h2 := Hε _ hεpos; rw [hcalc] at h2; linarith
    -- The total mass is strictly positive (else `f` vanishes on the witness).
    have hSpos : 0 < ∑ i, g i := by
      have hSnn : 0 ≤ ∑ i, g i := Finset.sum_nonneg (fun k _ => hpi_nonneg k)
      rcases hSnn.lt_or_eq with h | h
      · exact h
      · exfalso
        have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hpi_nonneg k)).mp h.symm
        have hf0 : f (fun _ => (-1 : ℝ)) = 0 := by
          rw [hfsum]; apply Finset.sum_eq_zero; intro k _
          rw [hall k (Finset.mem_univ k), zero_mul]
        have hflt : f (fun _ => (-1 : ℝ)) < 0 := by
          have h2 := hDlt _ hdneg; rwa [hu0] at h2
        rw [hf0] at hflt; exact lt_irrefl 0 hflt
    -- `U` is exactly the half-space `{x | 0 ≤ f x}`.
    have hUhalf : ∀ x : Bet K, w.rel x 0 ↔ 0 ≤ f x := by
      intro x
      constructor
      · intro hx; have h := hUge x hx; rwa [hu0] at h
      · intro hx
        by_contra hcon
        have h := hDlt x hcon
        rw [hu0] at h; linarith
    -- `f` represents `≽` (via additivity `x ≽ y ↔ x - y ≽ 0`).
    have hrepr : ∀ x y : Bet K, w.rel x y ↔ f y ≤ f x := by
      intro x y
      rw [aux_rel_iff_sub w hA x y, hUhalf (x - y), map_sub]
      constructor <;> intro h <;> linarith
    -- Normalize: `π k = g k / (∑ g)`.
    refine ⟨fun k => g k / (∑ i, g i),
      fun k => div_nonneg (hpi_nonneg k) (le_of_lt hSpos), ?_, ?_⟩
    · simp only [div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ (ne_of_gt hSpos)
    · intro x y
      have hLnorm : ∀ z : Bet K, (∑ k, (g k / (∑ i, g i)) * z k) = f z / (∑ i, g i) := by
        intro z
        rw [hfsum z, div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        ring
      change w.rel x y ↔
        (∑ k, (g k / (∑ i, g i)) * x k) ≥ (∑ k, (g k / (∑ i, g i)) * y k)
      rw [hLnorm x, hLnorm y, hrepr x y, ge_iff_le, div_le_div_iff_of_pos_right hSpos]
  · -- (⇐) A probability vector representation yields the three properties.
    rintro ⟨π, hπ0, hπ1, hR⟩
    set L : Bet K → ℝ := fun x => ∑ k, π k * x k with hLdef
    have hLcont : Continuous L := by
      rw [hLdef]
      exact continuous_finsetSum Finset.univ
        (fun k _ => continuous_const.mul (continuous_apply k))
    refine ⟨?_, ?_, ?_⟩
    · -- Continuity
      intro a b hab
      have hLab : L b < L a := not_le.mp (fun h => hab ((hR b a).mpr h))
      set m := (L a + L b) / 2 with hm
      have hoa : IsOpen {x : Bet K | m < L x} := isOpen_Ioi.preimage hLcont
      have hob : IsOpen {x : Bet K | L x < m} := isOpen_Iio.preimage hLcont
      have hma : m < L a := by rw [hm]; linarith
      have hmb : L b < m := by rw [hm]; linarith
      obtain ⟨rₐ, hrₐ, hballa⟩ := Metric.isOpen_iff.mp hoa a hma
      obtain ⟨r_b, hr_b, hballb⟩ := Metric.isOpen_iff.mp hob b hmb
      refine ⟨rₐ, hrₐ, r_b, hr_b, ?_⟩
      intro x hx y hy
      have hLx : m < L x := hballa hx
      have hLy : L y < m := hballb hy
      intro hcon
      have h := (hR y x).mp hcon
      linarith
    · -- Weak Monotonicity
      intro x y hxy
      have hkpos : ∃ k, 0 < π k := by
        by_contra h
        have hle : ∀ k, π k ≤ 0 := fun k => not_lt.mp (fun hlt => h ⟨k, hlt⟩)
        have hz : ∀ k, π k = 0 := fun k => le_antisymm (hle k) (hπ0 k)
        have hs0 : (∑ k, π k) = 0 := Finset.sum_eq_zero (fun k _ => hz k)
        rw [hs0] at hπ1; exact one_ne_zero hπ1.symm
      obtain ⟨k₀, hk₀⟩ := hkpos
      have hLxy : L y < L x := by
        simp only [hLdef]
        apply Finset.sum_lt_sum
        · intro k _; exact mul_le_mul_of_nonneg_left (le_of_lt (hxy k)) (hπ0 k)
        · exact ⟨k₀, Finset.mem_univ k₀, mul_lt_mul_of_pos_left (hxy k₀) hk₀⟩
      refine ⟨(hR x y).mpr (le_of_lt hLxy), ?_⟩
      intro hcon
      have h := (hR y x).mp hcon
      linarith
    · -- Additivity
      intro x y z hxy
      rw [hR x y] at hxy
      rw [hR (x + z) (y + z)]
      have hLadd : ∀ a b : Bet K, L (a + b) = L a + L b := by
        intro a b
        simp only [hLdef, Pi.add_apply, mul_add]
        rw [Finset.sum_add_distrib]
      rw [hLadd, hLadd]
      linarith

end Rubinstein.Lecture07
