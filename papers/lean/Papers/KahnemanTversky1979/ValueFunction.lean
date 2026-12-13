/-
Kahneman & Tversky (1979), "Prospect Theory: An Analysis of Decision under Risk" — full
reference in `papers/README.md`. Section 3 ("Theory"), subsection "The Value Function", printed
pp. 278–280: the curvature of the value function, Problems 13 and 13′, losses looming larger than
gains, the summary of the proposed value function and its steepness at the reference point, and
decision weights with a linear value function (catalogue item `KT79-10`).
-/

import Papers.KahnemanTversky1979.Evaluation
import Papers.KahnemanTversky1979.ExpectedUtility
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Order.Monotone.Defs
import Mathlib.Tactic.NormNum

namespace Papers.KahnemanTversky1979

/-! ### The curvature of the value function -/

/-- **The value function is concave above the reference point** (catalogue item `KT79-10`).

The printed text this renders is transcribed at one host: the entry `KT79-10` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `ConcaveForGains` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The elections this rendering makes are disclosed in full at that host**, filed under precedent
key `P-80` of `ledger/book-reference/_precedents.md`. Written out in full: the printed word and
the printed parenthetical are rendered as their conjunction on the gains `Set.Ioi 0` —
`ConcaveOn ℝ (Set.Ioi 0) v` for the word, and for the parenthetical `v` and `deriv v`
differentiable on `Set.Ioi 0`, the presupposition of the printed second derivative, with
`deriv (deriv v) x < 0` at every `x > 0`; the hedge *normally* is rendered by no condition
(precedent key `P-82`). The readings not taken are separated from this one by the instances
written at that row. -/
def ConcaveForGains (v : ℝ → ℝ) : Prop :=
  ConcaveOn ℝ (Set.Ioi 0) v ∧ DifferentiableOn ℝ v (Set.Ioi 0) ∧
    DifferentiableOn ℝ (deriv v) (Set.Ioi 0) ∧ ∀ x : ℝ, 0 < x → deriv (deriv v) x < 0

/-- **The value function is convex below the reference point** (catalogue item `KT79-10`).

The printed text this renders is named at one host: the entry `KT79-10` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `ConvexForLosses` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The elections this rendering makes are disclosed in full at that host**, filed under precedent
key `P-80` of `ledger/book-reference/_precedents.md`. Written out in full: the printed word and
the printed parenthetical are rendered as their conjunction on the losses `Set.Iio 0` —
`ConvexOn ℝ (Set.Iio 0) v` for the word, and for the parenthetical `v` and `deriv v`
differentiable on `Set.Iio 0`, the presupposition of the printed second derivative, with
`0 < deriv (deriv v) x` at every `x < 0`; the hedge *often* is rendered by no condition
(precedent key `P-82`). The readings not taken are separated from this one by the instances
written at that row. -/
def ConvexForLosses (v : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Set.Iio 0) v ∧ DifferentiableOn ℝ v (Set.Iio 0) ∧
    DifferentiableOn ℝ (deriv v) (Set.Iio 0) ∧ ∀ x : ℝ, x < 0 → 0 < deriv (deriv v) x

/-! ### Problems 13 and 13′

The printed problems this section renders are transcribed at one host: the entry `KT79-10` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `— (definiens) —` rows of these
declarations (CLAUDE.md §2.10, the durable-prose contract, rule 1). -/

/-- **Problem 13's prospect `(6,000, .25)`** (catalogue item `KT79-10`). -/
def Problem13.A : Prospect ℝ := Prospect.withNull 6000 0.25 (by norm_num) (by norm_num)

/-- **Problem 13's prospect `(4,000, .25; 2,000, .25)`** (catalogue item `KT79-10`). -/
noncomputable def Problem13.B : Prospect ℝ :=
  Prospect.simple 4000 ⟨0.25, by norm_num, by norm_num⟩ 2000 ⟨0.25, by norm_num, by norm_num⟩
    (by norm_num)

/-- **Problem 13′'s prospect `(−6,000, .25)`** (catalogue item `KT79-10`). -/
def Problem13'.A : Prospect ℝ := Prospect.withNull (-6000) 0.25 (by norm_num) (by norm_num)

/-- **Problem 13′'s prospect `(−4,000, .25; −2,000, .25)`** (catalogue item `KT79-10`). -/
noncomputable def Problem13'.B : Prospect ℝ :=
  Prospect.simple (-4000) ⟨0.25, by norm_num, by norm_num⟩ (-2000)
    ⟨0.25, by norm_num, by norm_num⟩ (by norm_num)

/-- (Internal helper, not a book item.) **`Prospect.withNull x p` is the simple prospect
`Prospect.simple x ⟨p, _⟩ 0 ⟨1 - p, _⟩`.** -/
theorem aux_valueFunction_withNull_eq_simple (x p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    Prospect.withNull x p hp₀ hp₁ =
      Prospect.simple x ⟨p, hp₀, hp₁⟩ 0 ⟨1 - p, by linarith, by linarith⟩ (by simp) := by
  unfold Prospect.withNull Prospect.simple
  have h : p + (1 - p) = 1 := by ring
  simp only [h, if_true]

/-- (Internal helper, not a book item.) **Under `Equation1`,
`V (Prospect.withNull x p _ _) = π ⟨p, _⟩ * v x`.** -/
theorem aux_valueFunction_value_withNull {V : Prospect ℝ → ℝ} {π : unitInterval → ℝ}
    {v : ℝ → ℝ} (h1 : Equation1 V π v) (x p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    V (Prospect.withNull x p hp₀ hp₁) = π ⟨p, hp₀, hp₁⟩ * v x := by
  rw [aux_valueFunction_withNull_eq_simple,
    h1.2.2.2 _ _ _ _ _ ((isRegularProspect_iff _ _ _ _ (by simp)).mpr
      (Or.inr ((le_total 0 x).imp (fun hx => ⟨hx, le_rfl⟩) (fun hx => ⟨hx, le_rfl⟩)))),
    h1.1, mul_zero, add_zero]

/-- (Internal helper, not a book item.) **Under `Equation1`,
`V Problem13.A = π(.25) * v 6000`.** -/
theorem aux_valueFunction_value_problem13A {V : Prospect ℝ → ℝ} {π : unitInterval → ℝ}
    {v : ℝ → ℝ} (h1 : Equation1 V π v) :
    V Problem13.A = π ⟨0.25, by norm_num, by norm_num⟩ * v 6000 :=
  aux_valueFunction_value_withNull h1 6000 0.25 _ _

/-- (Internal helper, not a book item.) **Under `Equation1`,
`V Problem13.B = π(.25) * (v 4000 + v 2000)`.** -/
theorem aux_valueFunction_value_problem13B {V : Prospect ℝ → ℝ} {π : unitInterval → ℝ}
    {v : ℝ → ℝ} (h1 : Equation1 V π v) :
    V Problem13.B = π ⟨0.25, by norm_num, by norm_num⟩ * (v 4000 + v 2000) := by
  rw [Problem13.B, h1.2.2.2 _ _ _ _ _
    ((isRegularProspect_iff _ _ _ _ (by norm_num)).mpr (Or.inl (by norm_num))), mul_add]

/-- (Internal helper, not a book item.) **Under `Equation1`,
`V Problem13'.A = π(.25) * v (-6000)`.** -/
theorem aux_valueFunction_value_problem13'A {V : Prospect ℝ → ℝ} {π : unitInterval → ℝ}
    {v : ℝ → ℝ} (h1 : Equation1 V π v) :
    V Problem13'.A = π ⟨0.25, by norm_num, by norm_num⟩ * v (-6000) :=
  aux_valueFunction_value_withNull h1 (-6000) 0.25 _ _

/-- (Internal helper, not a book item.) **Under `Equation1`,
`V Problem13'.B = π(.25) * (v (-4000) + v (-2000))`.** -/
theorem aux_valueFunction_value_problem13'B {V : Prospect ℝ → ℝ} {π : unitInterval → ℝ}
    {v : ℝ → ℝ} (h1 : Equation1 V π v) :
    V Problem13'.B = π ⟨0.25, by norm_num, by norm_num⟩ * (v (-4000) + v (-2000)) := by
  rw [Problem13'.B, h1.2.2.2 _ _ _ _ _
    ((isRegularProspect_iff _ _ _ _ (by norm_num)).mpr (Or.inl (by norm_num))), mul_add]

/-- **Equation (1) applied to the modal preferences of Problems 13 and 13′** (catalogue item
`KT79-10`).

The printed text this renders is named at one host: the entry `KT79-10` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The election this statement makes is disclosed in full at that host** — its `hpref` row, filed
under precedent key `P-81` of `ledger/book-reference/_precedents.md`. Written out in full: a
preference for `P` over `Q` gives `V Q < V P`; no converse is imposed. The readings not taken are
separated from this one by the instances written at that row. -/
theorem problem13_problem13'_weighted_values (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ)
    (v : ℝ → ℝ) (prefers : Prospect ℝ → Prospect ℝ → Prop) (h1 : Equation1 V π v)
    (hpref : ∀ P Q : Prospect ℝ, prefers P Q → V P > V Q) :
    (prefers Problem13.B Problem13.A →
      π ⟨0.25, by norm_num, by norm_num⟩ * v 6000 <
        π ⟨0.25, by norm_num, by norm_num⟩ * (v 4000 + v 2000)) ∧
    (prefers Problem13'.A Problem13'.B →
      π ⟨0.25, by norm_num, by norm_num⟩ * v (-6000) >
        π ⟨0.25, by norm_num, by norm_num⟩ * (v (-4000) + v (-2000))) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hV := hpref _ _ h
    rwa [aux_valueFunction_value_problem13B h1, aux_valueFunction_value_problem13A h1] at hV
  · have hV := hpref _ _ h
    rwa [aux_valueFunction_value_problem13'A h1, aux_valueFunction_value_problem13'B h1] at hV

/-- (Internal helper, not a book item.) **With `v 0 = 0`, `Prospect.expectedUtility v` meets
`Equation1` at the weight `fun q => (q : ℝ)`.** -/
theorem aux_valueFunction_equation1_expectedUtility {v : ℝ → ℝ} (hv : v 0 = 0) :
    Equation1 (Prospect.expectedUtility v) (fun q => (q : ℝ)) v := by
  refine ⟨hv, rfl, rfl, fun x p y q hpq _ => ?_⟩
  unfold Prospect.expectedUtility Prospect.simple
  split_ifs <;> simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, hv, mul_zero, add_zero]

/-- (Internal helper, not a book item.) **The derivative of `fun x => -x ^ 3` is
`fun x => -(3 * x ^ 2)`.** -/
theorem aux_valueFunction_deriv_negCube :
    deriv (fun x : ℝ => -x ^ 3) = fun x => -(3 * x ^ 2) := by
  funext x
  have h : HasDerivAt (fun x : ℝ => -x ^ 3) (-(↑3 * x ^ (3 - 1))) x := (hasDerivAt_pow 3 x).neg
  exact h.deriv.trans (by norm_num)

/-- (Internal helper, not a book item.) **The second derivative of `fun x => -x ^ 3` at `x` is
`-(6 * x)`.** -/
theorem aux_valueFunction_deriv2_negCube (x : ℝ) :
    deriv (deriv (fun x : ℝ => -x ^ 3)) x = -(6 * x) := by
  rw [aux_valueFunction_deriv_negCube]
  have h : HasDerivAt (fun x : ℝ => -(3 * x ^ 2)) (-(3 * (↑2 * x ^ (2 - 1)))) x :=
    ((hasDerivAt_pow 2 x).const_mul 3).neg
  rw [h.deriv]
  norm_num
  ring

/-- (Internal helper, not a book item.) **`fun x => -x ^ 3` and its derivative are
differentiable.** -/
theorem aux_valueFunction_differentiable_negCube :
    Differentiable ℝ (fun x : ℝ => -x ^ 3) ∧ Differentiable ℝ (deriv fun x : ℝ => -x ^ 3) := by
  rw [aux_valueFunction_deriv_negCube]
  exact ⟨by fun_prop, by fun_prop⟩

/-- (Internal helper, not a book item.) **`ConcaveForGains (fun x => -x ^ 3)`.** -/
theorem aux_valueFunction_concaveForGains_negCube : ConcaveForGains (fun x : ℝ => -x ^ 3) := by
  obtain ⟨hd, hd'⟩ := aux_valueFunction_differentiable_negCube
  refine ⟨?_, hd.differentiableOn, hd'.differentiableOn, fun x hx => ?_⟩
  · refine (strictConcaveOn_of_deriv2_neg (convex_Ioi 0) hd.continuous.continuousOn
      fun x hx => ?_).concaveOn
    rw [interior_Ioi] at hx
    rw [Function.iterate_succ_apply, Function.iterate_one, aux_valueFunction_deriv2_negCube]
    have hx' : (0 : ℝ) < x := hx
    linarith
  · rw [aux_valueFunction_deriv2_negCube]
    linarith

/-- (Internal helper, not a book item.) **`ConvexForLosses (fun x => -x ^ 3)`.** -/
theorem aux_valueFunction_convexForLosses_negCube : ConvexForLosses (fun x : ℝ => -x ^ 3) := by
  obtain ⟨hd, hd'⟩ := aux_valueFunction_differentiable_negCube
  refine ⟨?_, hd.differentiableOn, hd'.differentiableOn, fun x hx => ?_⟩
  · refine (strictConvexOn_of_deriv2_pos (convex_Iio 0) hd.continuous.continuousOn
      fun x hx => ?_).convexOn
    rw [interior_Iio] at hx
    rw [Function.iterate_succ_apply, Function.iterate_one, aux_valueFunction_deriv2_negCube]
    have hx' : x < (0 : ℝ) := hx
    linarith
  · rw [aux_valueFunction_deriv2_negCube]
    linarith

/-- **The modal preferences of Problems 13 and 13′ are in accord with the curvature hypothesis**
(catalogue item `KT79-10`).

The printed text this renders is transcribed at one host: the entry `KT79-10` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The election this statement makes is disclosed in full at that host.** Written out in full:
*in accord with* is rendered as the hypothesis admitting the preferences — some `V`, `π`, `v` and
preference meet equation (1), the link of `problem13_problem13'_weighted_values`, both
`ConcaveForGains v` and `ConvexForLosses v`, and both modal preferences. The reading not taken is
separated from this one by the instance written at that row. -/
theorem problem13_problem13'_in_accord :
    ∃ (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ) (v : ℝ → ℝ)
      (prefers : Prospect ℝ → Prospect ℝ → Prop),
      Equation1 V π v ∧ (∀ P Q : Prospect ℝ, prefers P Q → V P > V Q) ∧
        ConcaveForGains v ∧ ConvexForLosses v ∧
          prefers Problem13.B Problem13.A ∧ prefers Problem13'.A Problem13'.B := by
  have h1 := aux_valueFunction_equation1_expectedUtility (v := fun x : ℝ => -x ^ 3) (by norm_num)
  refine ⟨_, _, _, fun P Q => Prospect.expectedUtility (fun x : ℝ => -x ^ 3) P >
      Prospect.expectedUtility (fun x : ℝ => -x ^ 3) Q, h1, fun _ _ h => h,
    aux_valueFunction_concaveForGains_negCube, aux_valueFunction_convexForLosses_negCube, ?_, ?_⟩
  · change _ > _
    rw [aux_valueFunction_value_problem13B h1, aux_valueFunction_value_problem13A h1]
    norm_num
  · change _ > _
    rw [aux_valueFunction_value_problem13'A h1, aux_valueFunction_value_problem13'B h1]
    norm_num

/-- **What the modal preferences of Problems 13 and 13′ imply for `v`, with `0 < π(.25)`**
(catalogue item `KT79-10`, entry `KT79-10(W1)`) — **our corrected self-set target**, paired
with the book-literal record `KT79-10(W1)-book`, which registers the printed sentence untouched,
`BOOK-ISSUE`.

The printed text this renders is named at one host: the entry `KT79-10(W1)` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `— (conclusion) —` row, which points at the
rows of `KT79-10(W1)-book` that transcribe it (CLAUDE.md §2.10, the durable-prose contract,
rule 1).

**The added condition, stated openly:** `hπ : 0 < π ⟨0.25, _, _⟩`, which the printed sentence
does not carry. Its row is the `hπ` row of the entry `KT79-10(W1)`, `BOOK-ISSUE`, with the
counterexample that makes it load-bearing.

**The link `hpref` is disclosed in full at the entry `KT79-10`, its `hpref` row**, filed under
precedent key `P-81` of `ledger/book-reference/_precedents.md`. Written out in full: a preference
for `P` over `Q` gives `V Q < V P`. -/
theorem problem13_problem13'_value_inequalities (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ)
    (v : ℝ → ℝ) (prefers : Prospect ℝ → Prospect ℝ → Prop) (h1 : Equation1 V π v)
    (hpref : ∀ P Q : Prospect ℝ, prefers P Q → V P > V Q)
    (hπ : 0 < π ⟨0.25, by norm_num, by norm_num⟩) :
    (prefers Problem13.B Problem13.A → v 6000 < v 4000 + v 2000) ∧
    (prefers Problem13'.A Problem13'.B → v (-6000) > v (-4000) + v (-2000)) := by
  obtain ⟨ha, hb⟩ := problem13_problem13'_weighted_values V π v prefers h1 hpref
  exact ⟨fun h => lt_of_mul_lt_mul_left (ha h) hπ.le,
    fun h => lt_of_mul_lt_mul_left (hb h) hπ.le⟩

/-! ### The printed sentences of Problems 13 and 13′ — the book-literal record `KT79-10(W1)-book`

RECORD-SHAPE: NO DECLARATION — the paper defines no "preference" at this object type; nothing is registered under this ID.

The printed sentences are transcribed, with their page, in the ledger entry `KT79-10(W1)-book`
(`ledger/paper-reference/KahnemanTversky1979.md`), which also carries the vocabulary test that
puts this record in the declaration-free shape of `ledger/book-reference/_format.md`'s
*undetermined-content* exception — trigger B. The theorem above is the corrected self-set target
paired with that record.
-/

/-! ### Losses loom larger than gains -/

/-- **The symmetric bet `(x, .50; −x, .50)`** (catalogue item `KT79-10`).

The printed text this renders is transcribed at one host: the entry `KT79-10` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Prospect.symmetricBet` `— (definiens) —`
row (CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
noncomputable def Prospect.symmetricBet (x : ℝ) : Prospect ℝ :=
  Prospect.simple x ⟨0.5, by norm_num, by norm_num⟩ (-x) ⟨0.5, by norm_num, by norm_num⟩
    (by norm_num)

/-- **The value function is steeper for losses than for gains** (catalogue item `KT79-10`).

The printed text this renders is named at one host: the entry `KT79-10` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `SteeperForLosses` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The election this rendering makes is disclosed in full at that host.** Written out in full:
for every `x > y ≥ 0`, the rise `v (-y) - v (-x)` of `v` from the loss `-x` to the loss `-y`
exceeds its rise `v x - v y` from the gain `y` to the gain `x`. The readings not taken are
separated from this one by the instances written at that row. -/
def SteeperForLosses (v : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, x > y → y ≥ 0 → v (-y) - v (-x) > v x - v y

/-- (Internal helper, not a book item.) **Under `Equation1`, for `0 ≤ y`,
`V (Prospect.symmetricBet y) = π(.50) * (v y + v (-y))`.** -/
theorem aux_valueFunction_value_symmetricBet {V : Prospect ℝ → ℝ} {π : unitInterval → ℝ}
    {v : ℝ → ℝ} (h1 : Equation1 V π v) {y : ℝ} (hy : 0 ≤ y) :
    V (Prospect.symmetricBet y) = π ⟨0.5, by norm_num, by norm_num⟩ * (v y + v (-y)) := by
  rw [Prospect.symmetricBet, h1.2.2.2 _ _ _ _ _ ((isRegularProspect_iff _ _ _ _ (by norm_num)).mpr
    (Or.inr (Or.inl ⟨hy, by linarith⟩))), mul_add]

/-- **Equation (1) applied to the aversiveness of symmetric bets, with `0 < π(.50)`: the two
printed inequalities** (catalogue item `KT79-10`, entry `KT79-10(C1)`) — **our corrected self-set
target**, paired with the book-literal record `KT79-10(C1)-book`, which registers the printed
sentences untouched, `BOOK-ISSUE`.

The printed text this renders is named at one host: the entry `KT79-10(C1)` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row, which
points at the rows of `KT79-10(C1)-book` that transcribe it (CLAUDE.md §2.10, the durable-prose
contract, rule 1).

**The added condition, stated openly:** `hπ : 0 < π ⟨0.5, _, _⟩`, which the printed sentences do
not carry. Its row is the `hπ` row of the entry `KT79-10(C1)`, `BOOK-ISSUE`, with the
counterexample that makes it load-bearing.

**The readings this statement takes are disclosed in full at the entry `KT79-10(C1)`, its `hLA`
row, and at the entry `KT79-10`, its `hpref` row** (precedent key `P-81`). Written out in full:
the printed premise is read at every `x > y ≥ 0`, and a preference for `P` over `Q` gives
`V Q < V P`. -/
theorem lossAversion_value_inequalities (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ)
    (v : ℝ → ℝ) (prefers : Prospect ℝ → Prospect ℝ → Prop) (h1 : Equation1 V π v)
    (hpref : ∀ P Q : Prospect ℝ, prefers P Q → V P > V Q)
    (hLA : ∀ x y : ℝ, x > y → y ≥ 0 →
      prefers (Prospect.symmetricBet y) (Prospect.symmetricBet x))
    (hπ : 0 < π ⟨0.5, by norm_num, by norm_num⟩) :
    ∀ x y : ℝ, x > y → y ≥ 0 →
      v y + v (-y) > v x + v (-x) ∧ v (-y) - v (-x) > v x - v y := by
  intro x y hxy hy
  have h := hpref _ _ (hLA x y hxy hy)
  rw [aux_valueFunction_value_symmetricBet h1 hy,
    aux_valueFunction_value_symmetricBet h1 (by linarith : 0 ≤ x)] at h
  have h' := lt_of_mul_lt_mul_left h hπ.le
  exact ⟨h', by linarith⟩

/-- **Setting `y = 0`: `v x < -v (-x)`, with `0 < π(.50)`** (catalogue item `KT79-10`, entry
`KT79-10(C1)`) — **our corrected self-set target**, paired with the book-literal record
`KT79-10(C1)-book`, which registers the printed sentences untouched, `BOOK-ISSUE`.

The printed text this renders is named at one host: the entry `KT79-10(C1)` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row, which
points at the row of `KT79-10(C1)-book` that transcribes it (CLAUDE.md §2.10, the durable-prose
contract, rule 1).

**The added condition, stated openly:** `hπ : 0 < π ⟨0.5, _, _⟩`, which the printed sentences do
not carry. Its row is the `hπ` row of the entry `KT79-10(C1)`, `BOOK-ISSUE`, with the
counterexample that makes it load-bearing. -/
theorem lossAversion_lt_neg_neg (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ) (v : ℝ → ℝ)
    (prefers : Prospect ℝ → Prospect ℝ → Prop) (h1 : Equation1 V π v)
    (hpref : ∀ P Q : Prospect ℝ, prefers P Q → V P > V Q)
    (hLA : ∀ x y : ℝ, x > y → y ≥ 0 →
      prefers (Prospect.symmetricBet y) (Prospect.symmetricBet x))
    (hπ : 0 < π ⟨0.5, by norm_num, by norm_num⟩) :
    ∀ x : ℝ, x > 0 → v x < -v (-x) := by
  intro x hx
  have h := (lossAversion_value_inequalities V π v prefers h1 hpref hLA hπ x 0 hx le_rfl).1
  rw [neg_zero, h1.1] at h
  linarith

/-- **Letting `y` approach `x`: `v′(x) ≤ v′(−x)` where `v` is differentiable at `x` and at `−x`,
with `0 < π(.50)`** (catalogue item `KT79-10`, entry `KT79-10(C1)`) — **our corrected self-set
target**, paired with the book-literal record `KT79-10(C1)-book`, which registers the printed
sentences untouched, `BOOK-ISSUE`.

The printed text this renders is named at one host: the entry `KT79-10(C1)` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row, which
points at the row of `KT79-10(C1)-book` that transcribes it (CLAUDE.md §2.10, the durable-prose
contract, rule 1).

**The two departures from the printed sentence, stated openly:** the added condition
`hπ : 0 < π ⟨0.5, _, _⟩`, whose row is the `hπ` row of the entry `KT79-10(C1)`, and the printed
`<` registered as `≤`, whose row is this theorem's `— (conclusion) —` row there; each is
`BOOK-ISSUE`, with the counterexample that makes it load-bearing.

**The reading of the printed proviso is disclosed in full at that `— (conclusion) —` row.**
Written out in full: *provided v′ exists* is `v` differentiable at `x` and at `-x`. -/
theorem lossAversion_deriv_le (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ) (v : ℝ → ℝ)
    (prefers : Prospect ℝ → Prospect ℝ → Prop) (h1 : Equation1 V π v)
    (hpref : ∀ P Q : Prospect ℝ, prefers P Q → V P > V Q)
    (hLA : ∀ x y : ℝ, x > y → y ≥ 0 →
      prefers (Prospect.symmetricBet y) (Prospect.symmetricBet x))
    (hπ : 0 < π ⟨0.5, by norm_num, by norm_num⟩) :
    ∀ x : ℝ, x > 0 → DifferentiableAt ℝ v x → DifferentiableAt ℝ v (-x) →
      deriv v x ≤ deriv v (-x) := by
  intro x hx hdx hdnx
  have hg : AntitoneOn (fun t => v t + v (-t)) (Set.Ioi 0) := by
    intro a ha b _ hab
    rcases eq_or_lt_of_le hab with h | h
    · rw [h]
    · exact (lossAversion_value_inequalities V π v prefers h1 hpref hLA hπ b a h
        (le_of_lt ha)).1.le
  have hd : HasDerivAt (fun t => v t + v (-t)) (deriv v x - deriv v (-x)) x :=
    (hdx.hasDerivAt.add (hdnx.hasDerivAt.comp x (hasDerivAt_neg x))).congr_deriv (by ring)
  have h := hd.hasDerivWithinAt.nonpos_of_antitoneOn (isOpen_Ioi.preperfect x hx) hg
  linarith

/-- **The value function for losses is steeper than the value function for gains, with
`0 < π(.50)`** (catalogue item `KT79-10`, entry `KT79-10(C1)`) — **our corrected self-set
target**, paired with the book-literal record `KT79-10(C1)-book`, which registers the printed
sentences untouched, `BOOK-ISSUE`.

The printed text this renders is named at one host: the entry `KT79-10(C1)` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row, which
points at the row of `KT79-10(C1)-book` that transcribes it (CLAUDE.md §2.10, the durable-prose
contract, rule 1).

**The added condition, stated openly:** `hπ : 0 < π ⟨0.5, _, _⟩`, which the printed sentences do
not carry. Its row is the `hπ` row of the entry `KT79-10(C1)`, `BOOK-ISSUE`, with the
counterexample that makes it load-bearing. -/
theorem lossAversion_steeperForLosses (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ)
    (v : ℝ → ℝ) (prefers : Prospect ℝ → Prospect ℝ → Prop) (h1 : Equation1 V π v)
    (hpref : ∀ P Q : Prospect ℝ, prefers P Q → V P > V Q)
    (hLA : ∀ x y : ℝ, x > y → y ≥ 0 →
      prefers (Prospect.symmetricBet y) (Prospect.symmetricBet x))
    (hπ : 0 < π ⟨0.5, by norm_num, by norm_num⟩) :
    SteeperForLosses v := fun x y hxy hy =>
  (lossAversion_value_inequalities V π v prefers h1 hpref hLA hπ x y hxy hy).2

/-! ### The printed sentences on losses and gains — the book-literal record `KT79-10(C1)-book`

RECORD-SHAPE: NO DECLARATION — the paper defines no "preferred" at this object type; nothing is registered under this ID.

The printed sentences are transcribed, with their page, in the ledger entry `KT79-10(C1)-book`
(`ledger/paper-reference/KahnemanTversky1979.md`), which also carries the vocabulary test that
puts this record in the declaration-free shape of `ledger/book-reference/_format.md`'s
*undetermined-content* exception — trigger B. The four theorems above are the corrected self-set
targets paired with that record.
-/

/-! ### The proposed value function -/

/-- **The proposed value function** (catalogue item `KT79-10`).

The printed text this renders is transcribed at one host: the entry `KT79-10` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `ProposedValueFunction`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The elections this rendering makes are disclosed in full at that host.** Written out in full:
clause (i) is the type of `v`, a function of the signed change; clause (ii) is
`ConcaveForGains v ∧ ConvexForLosses v`, its hedges *generally* and *commonly* rendered by no
condition (precedent key `P-82`); clause (iii) is `SteeperForLosses v`. The readings not taken
are separated from this one by the instances written at that row. -/
def ProposedValueFunction (v : ℝ → ℝ) : Prop :=
  ConcaveForGains v ∧ ConvexForLosses v ∧ SteeperForLosses v

/-- **The proposed S-shaped value function is steepest at the reference point** (catalogue item
`KT79-10`).

The printed text this renders is transcribed at one host: the entry `KT79-10` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The elections this statement makes are disclosed in full at that host** — its `hv` row and its
`— (conclusion) —` row. Written out in full: *the proposed S-shaped value function* is a `v` with
`ProposedValueFunction v`; *steepest at the reference point* is `deriv v` strictly decreasing on
the gains and strictly increasing on the losses, the slope growing toward `0` from either side.
The readings not taken are separated from this one by the instances written at those rows. -/
theorem steepest_at_referencePoint (v : ℝ → ℝ) (hv : ProposedValueFunction v) :
    StrictAntiOn (deriv v) (Set.Ioi 0) ∧ StrictMonoOn (deriv v) (Set.Iio 0) := by
  obtain ⟨⟨_, _, hg2, hg3⟩, ⟨_, _, hl2, hl3⟩, _⟩ := hv
  refine ⟨strictAntiOn_of_deriv_neg (convex_Ioi 0) hg2.continuousOn fun x hx => ?_,
    strictMonoOn_of_deriv_pos (convex_Iio 0) hl2.continuousOn fun x hx => ?_⟩
  · rw [interior_Ioi] at hx
    exact hg3 x hx
  · rw [interior_Iio] at hx
    exact hl3 x hx

/-! ### Decision weights with a linear value function -/

/-- (Internal helper, not a book item.) **A weight `π` with `π 0 = 0` and `π 1 = 1` and a `v`
with `v 0 = 0` admit a `V` meeting `Equation1 V π v` and `SureProspectsCoincide V v`: the
`π`-weighted sum of `v` over the outcome–probability pairs.** -/
theorem aux_valueFunction_exists_equation1 {π : unitInterval → ℝ} {v : ℝ → ℝ}
    (hπ0 : π 0 = 0) (hπ1 : π 1 = 1) (hv : v 0 = 0) :
    ∃ V : Prospect ℝ → ℝ, Equation1 V π v ∧ SureProspectsCoincide V v := by
  refine ⟨fun P => (P.pairs.map fun q => π (Set.projIcc 0 1 zero_le_one q.2) * v q.1).sum,
    ⟨hv, hπ0, hπ1, fun x p y q hpq _ => ?_⟩, fun x => ?_⟩
  · unfold Prospect.simple
    split_ifs <;> simp [Set.projIcc_val, hv]
  · simp [Prospect.withNull, Prospect.sure, hπ1, hv]

/-- **Decision weights can produce risk aversion and risk seeking with a linear value function**
(catalogue item `KT79-10`, entry `KT79-10(61)`).

The printed text this renders is transcribed at one host: the entry `KT79-10(61)` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `— (conclusion) —` row (CLAUDE.md §2.10,
the durable-prose contract, rule 1).

**The elections this statement makes are disclosed in full at that host.** Written out in full:
*could produce* is the existence of a decision weight `π` at which some `V` meets equation (1)
and the sure-prospect sentence with the identity; *a linear value function* is the identity; and,
for every `V` meeting equation (1) and the sure-prospect sentence at `π` and the identity,
*risk aversion* is the choice of the sure prospect `(px)` over the gamble `(x, p)` and *risk
seeking* the choice of the gamble `(x, p)` over `(px)`, each by the choice rule
`IsProspectOfHighestValue`, each at some `x` and `p`. -/
theorem decisionWeights_riskAversion_riskSeeking_linear :
    ∃ π : unitInterval → ℝ,
      (∃ V : Prospect ℝ → ℝ, Equation1 V π id ∧ SureProspectsCoincide V id) ∧
      ∀ V : Prospect ℝ → ℝ, Equation1 V π id → SureProspectsCoincide V id →
        (∃ (x p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1),
          IsProspectOfHighestValue V
            {Prospect.withNull x p hp₀ hp₁, Prospect.sure (p * x)} (Prospect.sure (p * x))) ∧
        (∃ (x p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1),
          IsProspectOfHighestValue V
            {Prospect.withNull x p hp₀ hp₁, Prospect.sure (p * x)}
            (Prospect.withNull x p hp₀ hp₁)) := by
  refine ⟨fun p => if (p : ℝ) = 0 then 0 else if (p : ℝ) = 1 then 1 else 1 / 2,
    aux_valueFunction_exists_equation1 (by simp) (by simp) rfl,
    fun V h1 hs => ⟨⟨1, 3 / 4, by norm_num, by norm_num, Set.mem_insert_of_mem _ rfl,
      fun P hP hne => ?_⟩, ⟨1, 1 / 4, by norm_num, by norm_num, Set.mem_insert _ _,
      fun P hP hne => ?_⟩⟩⟩
  · rcases hP with rfl | hP
    · rw [aux_valueFunction_value_withNull h1, (hs _).2]
      norm_num
    · exact absurd hP hne
  · rcases hP with rfl | hP
    · exact absurd rfl hne
    · rw [Set.mem_singleton_iff] at hP
      rw [hP, aux_valueFunction_value_withNull h1, (hs _).2]
      norm_num

end Papers.KahnemanTversky1979
