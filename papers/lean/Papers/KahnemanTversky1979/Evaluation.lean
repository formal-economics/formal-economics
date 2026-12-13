/-
Kahneman & Tversky (1979), "Prospect Theory: An Analysis of Decision under Risk" — full
reference in `papers/README.md`. Section 3 ("Theory"), printed pp. 274–276: the evaluation phase —
the overall value `V`, the decision weight `π` and the value `v`; simple prospects and their
classes; equations (1) and (2) (catalogue item `KT79-09`).
-/

import Papers.KahnemanTversky1979.Prospects
import Mathlib.Topology.UnitInterval

namespace Papers.KahnemanTversky1979

/-! ### Simple prospects and their classes -/

open Classical in
/-- **The simple prospect `(x, p; y, q)`** (catalogue item `KT79-09`).

The printed text this renders is transcribed at one host: the entry `KT79-09` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Prospect.simple` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The election this rendering makes is disclosed in full at that host.** Written out in full:
`(x, p; y, q)` is the prospect holding the pairs `(x, p)` and `(y, q)` and, when `p + q < 1`, the
pair `(0, 1 - p - q)` of the null outcome; when `p + q = 1` it holds the two pairs `(x, p)` and
`(y, q)` alone. The readings not taken are separated from this one by the instances written at
that row. The outcomes are typed `ℝ`, amounts of money, under precedent key `P-51` of
`ledger/book-reference/_precedents.md`, at that entry's row of the binder `(x : ℝ)` of
`Prospect.simple`. -/
noncomputable def Prospect.simple (x : ℝ) (p : unitInterval) (y : ℝ) (q : unitInterval)
    (hpq : (p : ℝ) + q ≤ 1) : Prospect ℝ where
  pairs := if (p : ℝ) + q = 1 then {(x, (p : ℝ)), (y, (q : ℝ))}
    else {(x, (p : ℝ)), (y, (q : ℝ)), (0, 1 - (p : ℝ) - (q : ℝ))}
  prob_nonneg := by
    split_ifs with h
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
      rintro r (rfl | rfl)
      · exact p.2.1
      · exact q.2.1
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
      rintro r (rfl | rfl | rfl)
      · exact p.2.1
      · exact q.2.1
      · simp only
        linarith
  sum_prob := by
    split_ifs with h
    · simpa using h
    · simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.sum_cons, Multiset.sum_singleton]
      ring

/-- **A strictly positive simple prospect `(x, p; y, q)`** (catalogue item `KT79-09`).

The printed text this renders is transcribed at one host: the entry `KT79-09` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `IsStrictlyPositiveProspect` `— (definiens) —`
row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The election this rendering makes is disclosed in full at that host.** Written out in full: the
printed formula `x, y > 0 and p + q = 1` is the definiens. The readings not taken are separated
from this one by the instances written at that row. -/
def IsStrictlyPositiveProspect (x : ℝ) (p : unitInterval) (y : ℝ) (q : unitInterval) : Prop :=
  0 < x ∧ 0 < y ∧ (p : ℝ) + q = 1

/-- **A strictly negative simple prospect `(x, p; y, q)`** (catalogue item `KT79-09`).

The printed text this renders is transcribed at one host: the entry `KT79-09` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `IsStrictlyNegativeProspect` `— (definiens) —`
row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The election this rendering makes is disclosed in full at that host.** Written out in full:
`x < 0`, `y < 0` and `p + q = 1`. The readings not taken are separated from this one by the
instances written at that row. -/
def IsStrictlyNegativeProspect (x : ℝ) (p : unitInterval) (y : ℝ) (q : unitInterval) : Prop :=
  x < 0 ∧ y < 0 ∧ (p : ℝ) + q = 1

/-- **A regular simple prospect `(x, p; y, q)`** (catalogue item `KT79-09`).

The printed text this renders is transcribed at one host: the entry `KT79-09` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `IsRegularProspect` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
def IsRegularProspect (x : ℝ) (p : unitInterval) (y : ℝ) (q : unitInterval) : Prop :=
  ¬ IsStrictlyPositiveProspect x p y q ∧ ¬ IsStrictlyNegativeProspect x p y q

/-- **The parenthetical gloss of a regular prospect** (catalogue item `KT79-09`).

The printed text this renders is named at one host: the entry `KT79-09` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
theorem isRegularProspect_iff (x : ℝ) (p : unitInterval) (y : ℝ) (q : unitInterval)
    (hpq : (p : ℝ) + q ≤ 1) :
    IsRegularProspect x p y q ↔ (p : ℝ) + q < 1 ∨ (x ≥ 0 ∧ 0 ≥ y) ∨ (x ≤ 0 ∧ 0 ≤ y) := by
  unfold IsRegularProspect IsStrictlyPositiveProspect IsStrictlyNegativeProspect
  rcases lt_or_eq_of_le hpq with h | h
  · -- `p + q < 1`: neither class applies, and the first disjunct holds.
    exact ⟨fun _ => Or.inl h,
      fun _ => ⟨fun ⟨_, _, h'⟩ => absurd h' h.ne, fun ⟨_, _, h'⟩ => absurd h' h.ne⟩⟩
  · -- `p + q = 1`: a sign analysis of `x` and `y`.
    simp only [h, and_true, not_and, not_lt, lt_irrefl, false_or]
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_or_gt x 0 with hx | hx
      · rcases le_or_gt 0 y with hy | hy
        · exact Or.inr ⟨hx, hy⟩
        · rcases lt_or_eq_of_le hx with hx' | hx'
          · exact absurd (h2 hx') (not_le.mpr hy)
          · exact Or.inl ⟨hx'.ge, hy.le⟩
      · exact Or.inl ⟨hx.le, h1 hx⟩
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact ⟨fun _ => hy, fun hx' => absurd hx' (not_lt.mpr hx)⟩
      · exact ⟨fun hx' => absurd hx' (not_lt.mpr hx), fun _ => hy⟩

/-! ### Evaluation -/

/-- **Equation (1), the basic equation of the theory** (catalogue item `KT79-09`).

The printed text this renders is transcribed at one host: the entry `KT79-09` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Equation1` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The election this rendering makes is disclosed in full at that host.** Written out in full:
`V`, `π` and `v` are given functions, and equation (1), with its three normalizations, is a
condition on them; `V` is constrained by it at the regular simple prospects only. The readings
not taken are separated from this one by the instances written at that row. -/
def Equation1 (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ) (v : ℝ → ℝ) : Prop :=
  v 0 = 0 ∧ π 0 = 0 ∧ π 1 = 1 ∧
    ∀ (x : ℝ) (p : unitInterval) (y : ℝ) (q : unitInterval) (hpq : (p : ℝ) + q ≤ 1),
      IsRegularProspect x p y q → V (Prospect.simple x p y q hpq) = π p * v x + π q * v y

/-- (Internal helper, not a book item.) **Under `Equation1`, if `0 ≤ a` and `b ≤ 0`, then
`V (Prospect.simple a p b q _) = π p * v a + π q * v b`.** -/
theorem aux_evaluation_value_simple_of_nonneg_of_nonpos {V : Prospect ℝ → ℝ}
    {π : unitInterval → ℝ} {v : ℝ → ℝ} (h1 : Equation1 V π v) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ 0) (p q : unitInterval) (hpq : (p : ℝ) + q ≤ 1) :
    V (Prospect.simple a p b q hpq) = π p * v a + π q * v b :=
  h1.2.2.2 a p b q hpq ((isRegularProspect_iff a p b q hpq).mpr (Or.inr (Or.inl ⟨ha, hb⟩)))

/-- **The two scales coincide for sure prospects** (catalogue item `KT79-09`).

The printed text this renders is transcribed at one host: the entry `KT79-09` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `SureProspectsCoincide`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The election this rendering makes is disclosed in full at that host.** Written out in full:
the printed sentence is a condition on `V` and `v`, at every outcome `x`, `(x, 1.0)` rendered by
`Prospect.withNull x 1` and `(x)` by `Prospect.sure x` (both registered at the entry `KT79-01`).
The reading not taken is separated from this one by the instance written at that row. -/
def SureProspectsCoincide (V : Prospect ℝ → ℝ) (v : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, V (Prospect.withNull x 1 zero_le_one le_rfl) = V (Prospect.sure x) ∧
    V (Prospect.sure x) = v x

/-- **Equation (2)** (catalogue item `KT79-09`).

The printed text this renders is transcribed at one host: the entry `KT79-09` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Equation2` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
def Equation2 (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ) (v : ℝ → ℝ) : Prop :=
  ∀ (x : ℝ) (p : unitInterval) (y : ℝ) (q : unitInterval) (h : (p : ℝ) + q = 1),
    (x > y ∧ y > 0 ∨ x < y ∧ y < 0) →
      V (Prospect.simple x p y q h.le) = v y + π p * (v x - v y)

/-- **The printed example of equation (2)** (catalogue item `KT79-09`).

The printed text this renders is named at one host: the entry `KT79-09` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
theorem equation2_example (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ) (v : ℝ → ℝ)
    (h2 : Equation2 V π v) :
    V (Prospect.simple 400 ⟨0.25, by norm_num, by norm_num⟩ 100 ⟨0.75, by norm_num, by norm_num⟩
        (by norm_num)) =
      v 100 + π ⟨0.25, by norm_num, by norm_num⟩ * (v 400 - v 100) :=
  h2 400 _ 100 _ (by norm_num) (Or.inl ⟨by norm_num, by norm_num⟩)

/-- **The right-hand side of equation (2)** (catalogue item `KT79-09`).

The printed text this renders is named at one host: the entry `KT79-09` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
theorem equation2_rhs_eq (π : unitInterval → ℝ) (v : ℝ → ℝ) (x y : ℝ) (p : unitInterval) :
    v y + π p * (v x - v y) = π p * v x + (1 - π p) * v y := by
  ring

/-- **Equation (2) reduces to equation (1) if `π(p) + π(1 − p) = 1`** (catalogue item
`KT79-09`).

The printed text this renders is named at one host: the entry `KT79-09` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
theorem equation2_reduces_to_equation1 (π : unitInterval → ℝ) (v : ℝ → ℝ) (x y : ℝ)
    (p : unitInterval) (h : π p + π (unitInterval.symm p) = 1) :
    v y + π p * (v x - v y) = π p * v x + π (unitInterval.symm p) * v y := by
  rw [equation2_rhs_eq, eq_sub_of_add_eq' h]

/-! ### Choice -/

/-- **`c` is the prospect of highest value among the edited prospects `S`** (catalogue item
`KT79-09`).

The printed text this renders is transcribed at one host: the entry `KT79-09` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `IsProspectOfHighestValue`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The election this rendering makes is disclosed in full at that host.** Written out in full:
`c` is one of the prospects `S`, and every other prospect of `S` has a strictly lower value
`V`. The readings not taken are separated from this one by the instances written at that
row. -/
def IsProspectOfHighestValue (V : Prospect ℝ → ℝ) (S : Set (Prospect ℝ)) (c : Prospect ℝ) :
    Prop :=
  c ∈ S ∧ ∀ P ∈ S, P ≠ c → V P < V c

end Papers.KahnemanTversky1979
