/-
Kahneman & Tversky (1979), "Prospect Theory: An Analysis of Decision under Risk" — full
reference in `papers/README.md`. Section 2 ("Critique"), printed p. 264: tenet (iii) of
expected utility theory, *Risk Aversion*; the risk-averse person; and the claim the page states
of them (catalogue item `KT79-04`).
-/

import Papers.KahnemanTversky1979.ExpectedUtility
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace Papers.KahnemanTversky1979

/-- **Tenet (iii) of expected utility theory, *Risk Aversion*** (catalogue item `KT79-04`).

The printed tenet this renders is transcribed at one host: the entry `KT79-04` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `RiskAversion` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The elections this rendering makes are disclosed in full at that host** — that row, filed
under precedent key `P-52` of `ledger/book-reference/_precedents.md`, and the row of the binder
`u`, filed under `P-51`. Written out in full: the printed word and the printed parenthetical are
rendered as their conjunction — `ConcaveOn ℝ Set.univ u` for the word, and for the parenthetical
`u` and `deriv u` differentiable, the presupposition of the printed second derivative, with
`deriv (deriv u) x < 0` at every point `x`; and `u` is a function of amounts of money, typed
`ℝ`. The readings not taken — the word alone, the word read as strict concavity, the
parenthetical at some point only or without its presupposition, an interval of `ℝ` for the
domain, and tenet (ii)'s final states — are separated from this one by the instances written
at those rows. -/
def RiskAversion (u : ℝ → ℝ) : Prop :=
  ConcaveOn ℝ Set.univ u ∧ Differentiable ℝ u ∧ Differentiable ℝ (deriv u) ∧
    ∀ x, deriv (deriv u) x < 0

/-- **The expected value of a prospect of money** (catalogue item `KT79-04`).

The printed term and the printed gloss this renders are transcribed at one host: the entry
`KT79-04` of `ledger/paper-reference/KahnemanTversky1979.md`, its `Prospect.expectedValue`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The election this rendering makes is disclosed in full at that host** — that row, filed under
precedent key `P-110` of `ledger/book-reference/_precedents.md` (the key set by
`ProblemSet7.md` `PS7-P1(b)-T5a`), together with that entry's *Modeling* bullet. The election,
written out in full: the expected value of a prospect is the sum, over its pairs, of each
probability times its outcome — `Prospect.expectedUtility` at the identity. -/
def Prospect.expectedValue (P : Prospect ℝ) : ℝ :=
  P.expectedUtility id

/-- **A risky prospect** (catalogue item `KT79-04`).

The printed word and the printed gloss this renders are transcribed at one host: the entry
`KT79-04` of `ledger/paper-reference/KahnemanTversky1979.md`, its `Prospect.IsRisky`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The election this rendering makes is disclosed in full at that host** — that row, filed under
precedent key `P-110` of `ledger/book-reference/_precedents.md` (the key set by
`ProblemSet7.md` `PS7-P1(b)-T5a`), together with that entry's *Modeling* bullet. The election,
written out in full: a prospect is risky when it is not riskless, and riskless when it yields
some outcome `y` with certainty — every pair whose outcome is not `y` having probability `0`.
The readings not taken — a prospect risky when it is not, as an object, `Prospect.sure y` for any
`y`, and risky when it is written with two or more pairs — are separated from this one by the
instances written at that row. -/
def Prospect.IsRisky {X : Type*} (P : Prospect X) : Prop :=
  ¬ ∃ y : X, ∀ q ∈ P.pairs, q.1 ≠ y → q.2 = 0

/-- **A risk-averse person** (catalogue item `KT79-04`), of a person's preference between
prospects of money, `prefers P Q` reading *he prefers `P` to `Q`*.

The printed definition this renders is transcribed at one host: the entry `KT79-04` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `RiskAverse` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The readings this rendering takes are disclosed in full at that host.** Written out in full:
the printed *if* is read as the definition's own biconditional, *any* as every, and the letter
`x` as every amount of money; `(x)` is `Prospect.sure x`, inherited unchanged from the entry
`KT79-01`. The readings not taken — *if* as a sufficient condition only, and *any* as at least
one — are separated from this one by the instances written at that row. -/
def RiskAverse (prefers : Prospect ℝ → Prospect ℝ → Prop) : Prop :=
  ∀ (x : ℝ) (P : Prospect ℝ), P.IsRisky → P.expectedValue = x →
    prefers (Prospect.sure x) P

/-- (Internal helper, not a book item.) **The expected utility of `Prospect.sure x`.** -/
theorem Prospect.expectedUtility_sure {X : Type*} (u : X → ℝ) (x : X) :
    (Prospect.sure x).expectedUtility u = u x := by
  simp [Prospect.expectedUtility, Prospect.sure]

/-- (Internal helper, not a book item.) **`RiskAverse`, restated through `hU` and `hpref`.** -/
theorem aux_riskAverse_iff_forall_risky (prefers : Prospect ℝ → Prospect ℝ → Prop)
    (U : Prospect ℝ → ℝ) (u : ℝ → ℝ) (hU : Expectation U u)
    (hpref : ∀ P Q : Prospect ℝ, prefers P Q ↔ U P > U Q) :
    RiskAverse prefers ↔
      ∀ P : Prospect ℝ, P.IsRisky → P.expectedUtility u < u P.expectedValue := by
  constructor
  · intro hRA P hP
    have h := (hpref _ _).mp (hRA P.expectedValue P hP rfl)
    rwa [hU, hU, Prospect.expectedUtility_sure] at h
  · intro h x P hP hx
    subst hx
    refine (hpref _ _).mpr ?_
    rw [hU, hU, Prospect.expectedUtility_sure]
    exact h P hP

/-- (Internal helper, not a book item.) **The prospect whose pairs are `(x, a)` and
`(y, b)`.** -/
def Prospect.twoPoint {X : Type*} (x y : X) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : Prospect X where
  pairs := {(x, a), (y, b)}
  prob_nonneg := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro q (rfl | rfl)
    · exact ha
    · exact hb
  sum_prob := by simpa using hab

/-- (Internal helper, not a book item.) **Riskiness of `Prospect.twoPoint`.** -/
theorem Prospect.twoPoint_isRisky {X : Type*} {x y : X} {a b : ℝ} (hxy : x ≠ y)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    (Prospect.twoPoint x y a b ha.le hb.le hab).IsRisky := by
  rintro ⟨z, hz⟩
  by_cases hxz : x = z
  · subst hxz
    exact hb.ne' (hz (y, b) (by simp [Prospect.twoPoint]) (Ne.symm hxy))
  · exact ha.ne' (hz (x, a) (by simp [Prospect.twoPoint]) hxz)

/-- (Internal helper, not a book item.) **The expected utility of `Prospect.twoPoint`.** -/
theorem Prospect.twoPoint_expectedUtility {X : Type*} (x y : X) (a b : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) (u : X → ℝ) :
    (Prospect.twoPoint x y a b ha hb hab).expectedUtility u = a * u x + b * u y := by
  simp [Prospect.twoPoint, Prospect.expectedUtility]

/-- (Internal helper, not a book item.) **The expected value of `Prospect.twoPoint`.** -/
theorem Prospect.twoPoint_expectedValue (x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    (Prospect.twoPoint x y a b ha hb hab).expectedValue = a * x + b * y :=
  Prospect.twoPoint_expectedUtility x y a b ha hb hab id

/-- (Internal helper, not a book item.) **Strict concavity of `u` from the inequality
`P.expectedUtility u < u P.expectedValue` on risky prospects.** -/
theorem aux_strictConcaveOn_of_forall_risky (u : ℝ → ℝ)
    (h : ∀ P : Prospect ℝ, P.IsRisky → P.expectedUtility u < u P.expectedValue) :
    StrictConcaveOn ℝ Set.univ u := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  have key := h (Prospect.twoPoint x y a b ha.le hb.le hab)
    (Prospect.twoPoint_isRisky hxy ha hb hab)
  rw [Prospect.twoPoint_expectedUtility, Prospect.twoPoint_expectedValue] at key
  simpa only [smul_eq_mul] using key

/-- (Internal helper, not a book item.) **The inequality `P.expectedUtility u < u P.expectedValue`
on a risky prospect, from strict concavity of `u`.** -/
theorem aux_expectedUtility_lt_of_strictConcaveOn (u : ℝ → ℝ)
    (hu : StrictConcaveOn ℝ Set.univ u) (P : Prospect ℝ) (hP : P.IsRisky) :
    P.expectedUtility u < u P.expectedValue := by
  have hEU : P.expectedUtility u =
      ∑ q ∈ P.pairs.toFinset, ((P.pairs.count q : ℝ) * q.2) • u q.1 := by
    rw [Prospect.expectedUtility, Finset.sum_multiset_map_count]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [nsmul_eq_mul, smul_eq_mul, mul_assoc]
  have hEV : P.expectedValue =
      ∑ q ∈ P.pairs.toFinset, ((P.pairs.count q : ℝ) * q.2) • q.1 := by
    rw [Prospect.expectedValue, Prospect.expectedUtility, Finset.sum_multiset_map_count]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [nsmul_eq_mul, smul_eq_mul, mul_assoc]
    rfl
  have h₀ : ∀ q ∈ P.pairs.toFinset, 0 ≤ (P.pairs.count q : ℝ) * q.2 := fun q hq =>
    mul_nonneg (Nat.cast_nonneg _) (P.prob_nonneg q (Multiset.mem_toFinset.mp hq))
  have h₁ : ∑ q ∈ P.pairs.toFinset, (P.pairs.count q : ℝ) * q.2 = 1 := by
    have hs := P.sum_prob
    rw [Finset.sum_multiset_map_count] at hs
    rw [← hs]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [nsmul_eq_mul]
  have hR : ∃ q ∈ P.pairs, q.1 ≠ P.expectedValue ∧ q.2 ≠ 0 := by
    by_contra hcon
    exact hP ⟨P.expectedValue, fun q hq hne => by_contra fun hq2 => hcon ⟨q, hq, hne, hq2⟩⟩
  obtain ⟨q, hq, hne, hq2⟩ := hR
  rw [hEU, hEV]
  refine (hu.lt_map_sum_iff_of_nonneg' h₀ h₁ (fun _ _ => Set.mem_univ _)).mpr ?_
  refine ⟨q, Multiset.mem_toFinset.mpr hq, ?_, ?_⟩
  · exact mul_ne_zero (Nat.cast_ne_zero.mpr (Multiset.count_ne_zero.mpr hq)) hq2
  · rw [← hEV]
    exact hne

/-- **A person whose preference is that of expected utility theory is risk averse exactly when
the utility function is strictly concave** (catalogue item `KT79-04`).

The printed sentence this renders is transcribed at one host: the entry `KT79-04` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `— (conclusion) —` row (CLAUDE.md
§2.10, the durable-prose contract, rule 1).

**The elections this statement makes are disclosed in full at that host** — its
`— (conclusion) —` row, filed under precedent keys `P-29` (the key set by `ProblemSet6.md`
`PS6-P10(b)`) and `P-52`, and its `hpref` row, filed under `P-53`. Written out in full: the
claim's *risk aversion* is the risk-averse person of `RiskAverse`, not tenet (iii); its
*concavity* is strict concavity; and its scope, expected utility theory, is tenet (i), `hU`,
with the link `hpref`: the person prefers `P` to `Q` exactly when `U P > U Q`. The readings not
taken — tenet (iii) on the left, concavity read weakly, and a weak or a one-way link — are
separated from this one by the instances written at those rows. -/
theorem riskAverse_iff_strictConcaveOn (prefers : Prospect ℝ → Prospect ℝ → Prop)
    (U : Prospect ℝ → ℝ) (u : ℝ → ℝ) (hU : Expectation U u)
    (hpref : ∀ P Q : Prospect ℝ, prefers P Q ↔ U P > U Q) :
    RiskAverse prefers ↔ StrictConcaveOn ℝ Set.univ u := by
  exact (aux_riskAverse_iff_forall_risky prefers U u hU hpref).trans
    ⟨aux_strictConcaveOn_of_forall_risky u, aux_expectedUtility_lt_of_strictConcaveOn u⟩

end Papers.KahnemanTversky1979
