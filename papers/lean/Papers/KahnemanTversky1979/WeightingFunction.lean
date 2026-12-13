/-
Kahneman & Tversky (1979), "Prospect Theory: An Analysis of Decision under Risk" — full
reference in `papers/README.md`. Section 3 ("Theory"), subsection "The Weighting Function",
printed pp. 280–281: the coincidence of the two scales under the expectation principle, the
standing properties of the weighting function, subadditivity, and Problems 7, 7′, 8 and 8′
(catalogue item `KT79-11`).
-/

import Papers.KahnemanTversky1979.ValueFunction
import Papers.KahnemanTversky1979.ChoiceProblems

namespace Papers.KahnemanTversky1979

/-! ### The two scales and the expectation principle -/

/-- **The expectation principle holds** of the overall value `V` and the value `v` (catalogue
item `KT79-11`).

The printed text this renders is named at one host: the entry `KT79-11` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `ExpectationPrinciple` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The election this rendering makes is disclosed in full at that host**, filed under precedent
key `P-1110` of `ledger/book-reference/_precedents.md`. Written out in full: at every regular
simple prospect `(x, p; y, q)` of the entry `KT79-09`, `V` is the expected value of `v` under the
prospect's own probabilities, `Prospect.expectedUtility` of the entry `KT79-02`. The readings not
taken are separated from this one by the instances written at that row. -/
def ExpectationPrinciple (V : Prospect ℝ → ℝ) (v : ℝ → ℝ) : Prop :=
  ∀ (x : ℝ) (p : unitInterval) (y : ℝ) (q : unitInterval) (hpq : (p : ℝ) + q ≤ 1),
    IsRegularProspect x p y q →
      V (Prospect.simple x p y q hpq) = (Prospect.simple x p y q hpq).expectedUtility v

/-- **If the expectation principle does not hold, the two scales do not coincide** (catalogue
item `KT79-11`) — the printed words *but not otherwise*.

The printed text this renders is named at one host: the entry `KT79-11` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row, which
transcribes it (CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The election this statement makes is disclosed in full at that host.** Written out in full:
*the two scales coincide* is `π p = p` at every probability `p`. The reading not taken is
separated from this one by the instance written at that row. -/
theorem not_weights_eq_prob_of_not_expectationPrinciple (V : Prospect ℝ → ℝ)
    (π : unitInterval → ℝ) (v : ℝ → ℝ) (h1 : Equation1 V π v)
    (hE : ¬ ExpectationPrinciple V v) : ¬ ∀ p : unitInterval, π p = (p : ℝ) := by
  intro hπ
  refine hE fun x p y q hpq hr => ?_
  rw [h1.2.2.2 x p y q hpq hr, hπ p, hπ q]
  exact ((aux_valueFunction_equation1_expectedUtility h1.1).2.2.2 x p y q hpq hr).symm

/-- **If the expectation principle holds, the two scales coincide, with `v x < -v (-x)` at every
`x > 0`** (catalogue item `KT79-11`, entry `KT79-11(C1)`).

The printed text this renders is named at one host: the entry `KT79-11(C1)` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `— (conclusion) —` row, which transcribes it
(CLAUDE.md §2.10, the durable-prose contract, rule 1). The row of `hloss` is the `hloss` row of
that entry.

**The election this statement makes is disclosed in full at the entry `KT79-11`**, at the
`— (conclusion) —` row of `not_weights_eq_prob_of_not_expectationPrinciple`, and is inherited
here unchanged: *the two scales coincide* is `π p = p` at every probability `p`. -/
theorem weights_eq_prob_of_expectationPrinciple (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ)
    (v : ℝ → ℝ) (h1 : Equation1 V π v) (hloss : ∀ t : ℝ, 0 < t → v t < -v (-t))
    (hE : ExpectationPrinciple V v) : ∀ p : unitInterval, π p = (p : ℝ) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, v x₀ ≠ 0 := by
    by_contra h
    have h0 : ∀ x : ℝ, v x = 0 := fun x => not_not.mp fun hx => h ⟨x, hx⟩
    have hl := hloss 1 one_pos
    rw [h0 1, h0 (-1), neg_zero] at hl
    exact lt_irrefl 0 hl
  intro p
  have hpq : (p : ℝ) + (unitInterval.symm p : ℝ) ≤ 1 := by
    rw [unitInterval.coe_symm_eq]; linarith
  have hr : IsRegularProspect x₀ p 0 (unitInterval.symm p) :=
    ⟨fun h => lt_irrefl _ h.2.1, fun h => lt_irrefl _ h.2.1⟩
  have key : π p * v x₀ + π (unitInterval.symm p) * v 0 =
      (p : ℝ) * v x₀ + (unitInterval.symm p : ℝ) * v 0 :=
    (h1.2.2.2 x₀ p 0 _ hpq hr).symm.trans ((hE x₀ p 0 _ hpq hr).trans
      ((aux_valueFunction_equation1_expectedUtility h1.1).2.2.2 x₀ p 0 _ hpq hr))
  rw [h1.1, mul_zero, mul_zero, add_zero, add_zero] at key
  exact mul_right_cancel₀ hx₀ key

/-! ### The standing properties of the weighting function -/

/-- **The weighting function is increasing, with `π(0) = 0` and `π(1) = 1`** (catalogue item
`KT79-11`).

The printed text this renders is transcribed at one host: the entry `KT79-11` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `IncreasingNormalized` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The elections this rendering makes are disclosed in full at that host.** Written out in full:
the sentence is rendered as a condition on `π`, registered as its own definition; the printed
word *increasing* is read strictly, `StrictMono π`, on the whole of `unitInterval`. The readings
not taken are separated from this one by the instances written at that row. -/
def IncreasingNormalized (π : unitInterval → ℝ) : Prop :=
  StrictMono π ∧ π 0 = 0 ∧ π 1 = 1

/-! ### Subadditivity -/

/-- **`π` is subadditive over the probabilities `S`**: `π(rp) > rπ(p)` at every `p` of `S` and
every `0 < r < 1` (catalogue item `KT79-11`).

The printed text this renders is transcribed at one host: the entry `KT79-11` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `SubadditiveOn` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The election this rendering makes is disclosed in full at that host.** Written out in full: the
printed word *subadditive* is rendered by the formula the page prints after *i.e.*, not by the
additive notion `π(a + b) ≤ π(a) + π(b)`; the probabilities `p` it is asserted at are the
parameter `S`. The reading not taken is separated from this one by the instance written at that
row. -/
def SubadditiveOn (π : unitInterval → ℝ) (S : Set unitInterval) : Prop :=
  ∀ p ∈ S, ∀ r : unitInterval, 0 < (r : ℝ) → (r : ℝ) < 1 → π (r * p) > (r : ℝ) * π p

/-- (Internal helper, not a book item.) **The weight `t ↦ t - t ^ 2 + t ^ 3`.** -/
private def aux_weightingModel_w (t : ℝ) : ℝ := t - t ^ 2 + t ^ 3

/-- (Internal helper, not a book item.) **The value
`x ↦ x - x ^ 3 / (10 ^ 6) ^ 2 - x ^ 4 / (12 * (10 ^ 6) ^ 3) - x ^ 5 / (20 * (10 ^ 6) ^ 4)`.** -/
private noncomputable def aux_weightingModel_v (x : ℝ) : ℝ :=
  x - x ^ 3 / (10 ^ 6) ^ 2 - x ^ 4 / (12 * (10 ^ 6) ^ 3) - x ^ 5 / (20 * (10 ^ 6) ^ 4)

/-- (Internal helper, not a book item.) **The sum over a prospect's pairs `(z, r)` of
`aux_weightingModel_w r * aux_weightingModel_v z`.** -/
private noncomputable def aux_weightingModel_V (P : Prospect ℝ) : ℝ :=
  (P.pairs.map fun r => aux_weightingModel_w r.2 * aux_weightingModel_v r.1).sum

/-- (Internal helper, not a book item.) **`aux_weightingModel_v 0 = 0`.** -/
private theorem aux_weightingModel_v_zero : aux_weightingModel_v 0 = 0 := by
  simp [aux_weightingModel_v]

/-- (Internal helper, not a book item.) **`aux_weightingModel_V`, the weight restricted to
`unitInterval` and `aux_weightingModel_v` meet `Equation1`.** -/
private theorem aux_weightingModel_equation1 :
    Equation1 aux_weightingModel_V (fun q => aux_weightingModel_w q) aux_weightingModel_v := by
  refine ⟨aux_weightingModel_v_zero, by simp [aux_weightingModel_w],
    by simp [aux_weightingModel_w], fun x p y q hpq _ => ?_⟩
  unfold aux_weightingModel_V Prospect.simple
  split_ifs <;> simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, aux_weightingModel_v_zero, mul_zero, add_zero]

/-- (Internal helper, not a book item.) **`aux_weightingModel_V (Prospect.withNull x p _ _)` is
`aux_weightingModel_w p * aux_weightingModel_v x`.** -/
private theorem aux_weightingModel_V_withNull (x p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    aux_weightingModel_V (Prospect.withNull x p hp₀ hp₁) =
      aux_weightingModel_w p * aux_weightingModel_v x :=
  aux_valueFunction_value_withNull aux_weightingModel_equation1 x p hp₀ hp₁

/-- (Internal helper, not a book item.) **The weight `aux_weightingModel_w`, restricted to
`unitInterval`, meets `IncreasingNormalized`.** -/
private theorem aux_weightingModel_increasing :
    IncreasingNormalized (fun q : unitInterval => aux_weightingModel_w q) := by
  refine ⟨fun a b hab => ?_, by simp [aux_weightingModel_w], by simp [aux_weightingModel_w]⟩
  have hab' : (a : ℝ) < b := hab
  change aux_weightingModel_w a < aux_weightingModel_w b
  unfold aux_weightingModel_w
  have hf : 0 < 1 - ((a : ℝ) + b) + (a : ℝ) ^ 2 + a * b + (b : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((a : ℝ) - 1 / 3), sq_nonneg ((b : ℝ) - 1 / 3),
      sq_nonneg ((a : ℝ) + b - 2 / 3)]
  have : (b : ℝ) - b ^ 2 + b ^ 3 - (a - a ^ 2 + a ^ 3)
      = (b - a) * (1 - (a + b) + a ^ 2 + a * b + b ^ 2) := by ring
  nlinarith [mul_pos (sub_pos.mpr hab') hf]

/-- (Internal helper, not a book item.) **The weight `aux_weightingModel_w`, restricted to
`unitInterval`, is subadditive over `{p | 0 < p < 1 / 2}`.** -/
private theorem aux_weightingModel_subadditive_small :
    SubadditiveOn (fun q : unitInterval => aux_weightingModel_w q)
      {p | 0 < (p : ℝ) ∧ (p : ℝ) < 1 / 2} := by
  intro p hp r hr0 hr1
  obtain ⟨hp0, hp1⟩ := hp
  change aux_weightingModel_w ((r * p : unitInterval) : ℝ) > (r : ℝ) * aux_weightingModel_w p
  rw [Set.Icc.coe_mul]
  have key : aux_weightingModel_w ((r : ℝ) * p) - r * aux_weightingModel_w p
      = r * (p : ℝ) ^ 2 * (1 - r) * (1 - p * (1 + r)) := by
    unfold aux_weightingModel_w; ring
  have h1 : 0 < 1 - (p : ℝ) * (1 + r) := by nlinarith
  have : 0 < (r : ℝ) * (p : ℝ) ^ 2 * (1 - r) * (1 - p * (1 + r)) := by
    have := sub_pos.mpr hr1; positivity
  linarith

/-- (Internal helper, not a book item.) **No `ε > 0` makes the weight `aux_weightingModel_w`,
restricted to `unitInterval`, subadditive over `{p | 1 - ε < p < 1}`.** -/
private theorem aux_weightingModel_not_subadditive_large :
    ¬ ∃ ε : ℝ, 0 < ε ∧ SubadditiveOn (fun q : unitInterval => aux_weightingModel_w q)
      {p | 1 - ε < (p : ℝ) ∧ (p : ℝ) < 1} := by
  rintro ⟨ε, hε, h⟩
  obtain ⟨p0, hp0⟩ : ∃ p0 : ℝ, p0 = max (1 - ε / 2) (3 / 4) := ⟨_, rfl⟩
  have hp0a : 1 - ε / 2 ≤ p0 := hp0 ▸ le_max_left _ _
  have hp0b : (3 / 4 : ℝ) ≤ p0 := hp0 ▸ le_max_right _ _
  have hp0c : p0 < 1 := hp0 ▸ max_lt (by linarith) (by norm_num)
  have := h ⟨p0, by linarith, hp0c.le⟩ ⟨by linarith, hp0c⟩ ⟨1 / 2, by norm_num, by norm_num⟩
    (by norm_num) (by norm_num)
  change aux_weightingModel_w (1 / 2 * p0) > 1 / 2 * aux_weightingModel_w p0 at this
  unfold aux_weightingModel_w at this
  have key : (1 / 2 * p0 - (1 / 2 * p0) ^ 2 + (1 / 2 * p0) ^ 3) - 1 / 2 * (p0 - p0 ^ 2 + p0 ^ 3)
      = p0 ^ 2 / 4 * (1 - 3 * p0 / 2) := by ring
  have : p0 ^ 2 / 4 * (1 - 3 * p0 / 2) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith)
  linarith

/-- (Internal helper, not a book item.) **`aux_weightingModel_v` has derivative
`1 - 3 x ^ 2 / (10 ^ 6) ^ 2 - 4 x ^ 3 / (12 (10 ^ 6) ^ 3) - 5 x ^ 4 / (20 (10 ^ 6) ^ 4)` at
`x`.** -/
private theorem aux_weightingModel_hasDerivAt_v (x : ℝ) :
    HasDerivAt aux_weightingModel_v (1 - 3 * x ^ 2 / (10 ^ 6) ^ 2
      - 4 * x ^ 3 / (12 * (10 ^ 6) ^ 3) - 5 * x ^ 4 / (20 * (10 ^ 6) ^ 4)) x := by
  have h := (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const ((10 ^ 6 : ℝ) ^ 2))).sub
    ((hasDerivAt_pow 4 x).div_const (12 * (10 ^ 6 : ℝ) ^ 3))).sub
    ((hasDerivAt_pow 5 x).div_const (20 * (10 ^ 6 : ℝ) ^ 4))
  have hf : aux_weightingModel_v = ((id - fun x => x ^ 3 / (10 ^ 6 : ℝ) ^ 2) -
      fun x => x ^ 4 / (12 * (10 ^ 6 : ℝ) ^ 3)) - fun x => x ^ 5 / (20 * (10 ^ 6 : ℝ) ^ 4) := by
    funext y; simp [aux_weightingModel_v]
  rw [hf]
  exact h.congr_deriv (by push_cast; ring)

/-- (Internal helper, not a book item.) **The derivative of `aux_weightingModel_v`.** -/
private theorem aux_weightingModel_deriv_v : deriv aux_weightingModel_v = fun x =>
    1 - 3 * x ^ 2 / (10 ^ 6) ^ 2 - 4 * x ^ 3 / (12 * (10 ^ 6) ^ 3)
      - 5 * x ^ 4 / (20 * (10 ^ 6) ^ 4) := by
  funext x; exact (aux_weightingModel_hasDerivAt_v x).deriv

/-- (Internal helper, not a book item.) **`deriv aux_weightingModel_v` has derivative
`-(x / (10 ^ 6) ^ 2) * (6 + x / 10 ^ 6 + (x / 10 ^ 6) ^ 2)` at `x`.** -/
private theorem aux_weightingModel_hasDerivAt_deriv_v (x : ℝ) :
    HasDerivAt (deriv aux_weightingModel_v)
      (-(x / (10 ^ 6) ^ 2) * (6 + x / 10 ^ 6 + (x / 10 ^ 6) ^ 2)) x := by
  rw [aux_weightingModel_deriv_v]
  have h := ((((hasDerivAt_const x (1 : ℝ)).sub
    (((hasDerivAt_pow 2 x).const_mul 3).div_const ((10 ^ 6 : ℝ) ^ 2))).sub
    (((hasDerivAt_pow 3 x).const_mul 4).div_const (12 * (10 ^ 6 : ℝ) ^ 3))).sub
    (((hasDerivAt_pow 4 x).const_mul 5).div_const (20 * (10 ^ 6 : ℝ) ^ 4)))
  have hf : (fun x : ℝ => 1 - 3 * x ^ 2 / (10 ^ 6) ^ 2 - 4 * x ^ 3 / (12 * (10 ^ 6) ^ 3)
      - 5 * x ^ 4 / (20 * (10 ^ 6) ^ 4)) = (((fun _ => (1 : ℝ)) -
      fun x => 3 * x ^ 2 / (10 ^ 6 : ℝ) ^ 2) - fun x => 4 * x ^ 3 / (12 * (10 ^ 6 : ℝ) ^ 3)) -
      fun x => 5 * x ^ 4 / (20 * (10 ^ 6 : ℝ) ^ 4) := by
    funext y; simp
  rw [hf]
  exact h.congr_deriv (by push_cast; ring)

/-- (Internal helper, not a book item.) **The second derivative of `aux_weightingModel_v` at
`x` is `-(x / (10 ^ 6) ^ 2) * (6 + x / 10 ^ 6 + (x / 10 ^ 6) ^ 2)`.** -/
private theorem aux_weightingModel_deriv2_v (x : ℝ) :
    deriv (deriv aux_weightingModel_v) x =
      -(x / (10 ^ 6) ^ 2) * (6 + x / 10 ^ 6 + (x / 10 ^ 6) ^ 2) :=
  (aux_weightingModel_hasDerivAt_deriv_v x).deriv

/-- (Internal helper, not a book item.) **`0 < 6 + u + u ^ 2`.** -/
private theorem aux_weightingModel_quadratic_pos (u : ℝ) : 0 < 6 + u + u ^ 2 := by
  nlinarith [sq_nonneg (u + 1 / 2)]

/-- (Internal helper, not a book item.) **`ProposedValueFunction aux_weightingModel_v`.** -/
private theorem aux_weightingModel_proposed : ProposedValueFunction aux_weightingModel_v := by
  have hd : Differentiable ℝ aux_weightingModel_v :=
    fun x => (aux_weightingModel_hasDerivAt_v x).differentiableAt
  have hd' : Differentiable ℝ (deriv aux_weightingModel_v) :=
    fun x => (aux_weightingModel_hasDerivAt_deriv_v x).differentiableAt
  have hneg : ∀ x : ℝ, 0 < x → deriv (deriv aux_weightingModel_v) x < 0 := by
    intro x hx
    rw [aux_weightingModel_deriv2_v]
    have := aux_weightingModel_quadratic_pos (x / 10 ^ 6)
    have : 0 < x / (10 ^ 6 : ℝ) ^ 2 := by positivity
    nlinarith
  have hpos : ∀ x : ℝ, x < 0 → 0 < deriv (deriv aux_weightingModel_v) x := by
    intro x hx
    rw [aux_weightingModel_deriv2_v]
    have := aux_weightingModel_quadratic_pos (x / 10 ^ 6)
    have : x / (10 ^ 6 : ℝ) ^ 2 < 0 := div_neg_of_neg_of_pos hx (by positivity)
    nlinarith
  refine ⟨⟨?_, hd.differentiableOn, hd'.differentiableOn, hneg⟩,
    ⟨?_, hd.differentiableOn, hd'.differentiableOn, hpos⟩, ?_⟩
  · refine (strictConcaveOn_of_deriv2_neg (convex_Ioi 0) hd.continuous.continuousOn
      fun x hx => ?_).concaveOn
    rw [interior_Ioi] at hx
    rw [Function.iterate_succ_apply, Function.iterate_one]
    exact hneg x hx
  · refine (strictConvexOn_of_deriv2_pos (convex_Iio 0) hd.continuous.continuousOn
      fun x hx => ?_).convexOn
    rw [interior_Iio] at hx
    rw [Function.iterate_succ_apply, Function.iterate_one]
    exact hpos x hx
  · intro x y hxy hy
    have key : aux_weightingModel_v (-y) - aux_weightingModel_v (-x)
        - (aux_weightingModel_v x - aux_weightingModel_v y)
        = (x ^ 4 - y ^ 4) / (6 * (10 ^ 6 : ℝ) ^ 3) := by
      unfold aux_weightingModel_v; field_simp; ring
    have h4 : y ^ 4 < x ^ 4 := pow_lt_pow_left₀ hxy hy (by norm_num)
    have : 0 < (x ^ 4 - y ^ 4) / (6 * (10 ^ 6 : ℝ) ^ 3) := div_pos (by linarith) (by positivity)
    linarith

/-- (Internal helper, not a book item.) **`aux_weightingModel_V` ranks the prospects of
Problems 8, 8′, 7 and 7′ as their prevalent preferences do.** -/
private theorem aux_weightingModel_preferences :
    aux_weightingModel_V Problem8.C > aux_weightingModel_V Problem8.D ∧
      aux_weightingModel_V Problem8'.D > aux_weightingModel_V Problem8'.C ∧
        aux_weightingModel_V Problem7.B > aux_weightingModel_V Problem7.A ∧
          aux_weightingModel_V Problem7'.A > aux_weightingModel_V Problem7'.B := by
  simp only [Problem8.C, Problem8.D, Problem8'.C, Problem8'.D, Problem7.A, Problem7.B,
    Problem7'.A, Problem7'.B, aux_weightingModel_V_withNull]
  norm_num [aux_weightingModel_w, aux_weightingModel_v]

/-- **The preferences in Problems 8 and 8′ suggest that `π` is subadditive for small values of
`p`** (catalogue item `KT79-11`).

The printed text this renders is named at one host: the entry `KT79-11` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The elections this statement makes are disclosed in full at that host.** Written out in full:
*suggest* is rendered as the theory admitting both the preferences and the property — some `V`,
`π`, `v` and preference meet equation (1), the link `∀ P Q, prefers P Q → V P > V Q`,
`IncreasingNormalized π`, `ProposedValueFunction v` of the entry `KT79-10`, the prevalent
preferences of Problems 8 and 8′, and subadditivity over `{p | 0 < p < ε}` for some `ε > 0`. -/
theorem problem8_problem8'_subadditive_small :
    ∃ (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ) (v : ℝ → ℝ)
      (prefers : Prospect ℝ → Prospect ℝ → Prop),
      Equation1 V π v ∧ (∀ P Q : Prospect ℝ, prefers P Q → V P > V Q) ∧
        IncreasingNormalized π ∧ ProposedValueFunction v ∧ prefers Problem8.C Problem8.D ∧
          prefers Problem8'.D Problem8'.C ∧
            ∃ ε : ℝ, 0 < ε ∧ SubadditiveOn π {p | 0 < (p : ℝ) ∧ (p : ℝ) < ε} :=
  ⟨aux_weightingModel_V, fun q => aux_weightingModel_w q, aux_weightingModel_v,
    fun P Q => aux_weightingModel_V P > aux_weightingModel_V Q, aux_weightingModel_equation1,
    fun _ _ h => h, aux_weightingModel_increasing, aux_weightingModel_proposed,
    aux_weightingModel_preferences.1, aux_weightingModel_preferences.2.1, 1 / 2, by norm_num,
    aux_weightingModel_subadditive_small⟩

/-- **The preferences in Problems 7 and 7′ suggest that subadditivity need not hold for large
values of `p`** (catalogue item `KT79-11`).

The printed text this renders is transcribed at one host: the entry `KT79-11` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The elections this statement makes are disclosed in full at that host.** Written out in full:
*suggests that subadditivity need not hold* is rendered as the theory admitting a weighting
function that is subadditive for small values of `p` and not for large ones — some `V`, `π`, `v`
and preference meet equation (1), the link `∀ P Q, prefers P Q → V P > V Q`,
`IncreasingNormalized π`, `ProposedValueFunction v` of the entry `KT79-10`, the prevalent
preferences of Problems 7 and 7′, and subadditivity over `{p | 0 < p < ε}` for some `ε > 0`, while
no `ε > 0` makes `π` subadditive over `{p | 1 - ε < p < 1}`. -/
theorem problem7_problem7'_subadditivity_need_not_hold :
    ∃ (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ) (v : ℝ → ℝ)
      (prefers : Prospect ℝ → Prospect ℝ → Prop),
      Equation1 V π v ∧ (∀ P Q : Prospect ℝ, prefers P Q → V P > V Q) ∧
        IncreasingNormalized π ∧ ProposedValueFunction v ∧ prefers Problem7.B Problem7.A ∧
          prefers Problem7'.A Problem7'.B ∧
            (∃ ε : ℝ, 0 < ε ∧ SubadditiveOn π {p | 0 < (p : ℝ) ∧ (p : ℝ) < ε}) ∧
              ¬ ∃ ε : ℝ, 0 < ε ∧ SubadditiveOn π {p | 1 - ε < (p : ℝ) ∧ (p : ℝ) < 1} :=
  ⟨aux_weightingModel_V, fun q => aux_weightingModel_w q, aux_weightingModel_v,
    fun P Q => aux_weightingModel_V P > aux_weightingModel_V Q, aux_weightingModel_equation1,
    fun _ _ h => h, aux_weightingModel_increasing, aux_weightingModel_proposed,
    aux_weightingModel_preferences.2.2.1, aux_weightingModel_preferences.2.2.2,
    ⟨1 / 2, by norm_num, aux_weightingModel_subadditive_small⟩,
    aux_weightingModel_not_subadditive_large⟩

/-! ### Problems 8 and 8′ -/

/-- (Internal helper, not a book item.) **With `IncreasingNormalized π`: `0 < π p` at every `p`
with `0 < (p : ℝ)`.** -/
theorem aux_weightingFunction_pos_of_increasingNormalized {π : unitInterval → ℝ}
    (hinc : IncreasingNormalized π) {p : unitInterval} (hp : 0 < (p : ℝ)) : 0 < π p :=
  hinc.2.1.symm.trans_lt (hinc.1 (unitInterval.coe_pos.mp hp))

/-- (Internal helper, not a book item.) **With `f` concave on `Set.Ioi 0` and nonnegative at
every `t > 0`: `s * f y ≤ y * f s` for `0 < s ≤ y`.** -/
theorem aux_weightingFunction_chord_gains {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ioi 0) f)
    (hpos : ∀ t : ℝ, 0 < t → 0 ≤ f t) {s y : ℝ} (hs : 0 < s) (hsy : s ≤ y) :
    s * f y ≤ y * f s := by
  rcases hsy.eq_or_lt with rfl | hsy
  · exact le_rfl
  have hg : ∀ ε ∈ Set.Ioo 0 s, 0 ≤ (y - ε) * f s - (s - ε) * f y := by
    rintro ε ⟨hε0, hεs⟩
    have h := hf.neg.secant_mono_aux1 (Set.mem_Ioi.mpr hε0) (Set.mem_Ioi.mpr (hs.trans hsy))
      hεs hsy
    simp only [Pi.neg_apply] at h
    have := mul_nonneg (sub_nonneg.mpr hsy.le) (hpos ε hε0)
    linarith
  have hlim : Filter.Tendsto (fun ε : ℝ => (y - ε) * f s - (s - ε) * f y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((y - 0) * f s - (s - 0) * f y)) :=
    ((by fun_prop : Continuous fun ε : ℝ => (y - ε) * f s - (s - ε) * f y).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have := ge_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT hs) hg)
  linarith

/-- (Internal helper, not a book item.) **With `f` convex on `Set.Iio 0` and nonpositive at every
`t < 0`: `-y * f s ≤ -s * f y` for `y ≤ s < 0`.** -/
theorem aux_weightingFunction_chord_losses {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Iio 0) f)
    (hneg : ∀ t : ℝ, t < 0 → f t ≤ 0) {s y : ℝ} (hs : s < 0) (hys : y ≤ s) :
    -y * f s ≤ -s * f y := by
  rcases hys.eq_or_lt with rfl | hys
  · exact le_rfl
  have hg : ∀ ε ∈ Set.Ioo s 0, 0 ≤ (ε - s) * f y - (ε - y) * f s := by
    rintro ε ⟨hsε, hε0⟩
    have h := hf.secant_mono_aux1 (Set.mem_Iio.mpr (hys.trans hs)) (Set.mem_Iio.mpr hε0) hys hsε
    have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hys.le) (hneg ε hε0)
    linarith
  have hlim : Filter.Tendsto (fun ε : ℝ => (ε - s) * f y - (ε - y) * f s)
      (nhdsWithin 0 (Set.Iio 0)) (nhds ((0 - s) * f y - (0 - y) * f s)) :=
    ((by fun_prop : Continuous fun ε : ℝ => (ε - s) * f y - (ε - y) * f s).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have := ge_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsLT hs) hg)
  linarith

/-- **What the preference of Problem 8 implies for `π(.001)/π(.002)` and `v(3,000)/v(6,000)`,
with `IncreasingNormalized π` and `v` positive at every gain** (catalogue item `KT79-11`, entry
`KT79-11(W1)`).

The printed text this renders is named at one host: the entry `KT79-11(W1)` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `problem8_weight_ratio` `— (conclusion) —`
row, which transcribes it (CLAUDE.md §2.10, the durable-prose contract, rule 1). The rows of
`hinc` and `hgain` are the rows of those binders of `problem8_weight_ratio` in that entry.

**The elections this statement makes are disclosed in full at that entry** — its `hpref` row,
filed under precedent key `P-81`, its `hconc` row, filed under precedent key `P-186`, and its
`hgain` row, filed under precedent key `P-1111`, of `ledger/book-reference/_precedents.md`.
Written out in full: a preference for `P` over `Q` gives `V Q < V P`, no converse imposed; *the
concavity of v* is `StrictConcaveOn ℝ (Set.Ioi 0) v`; the value of a gain is positive,
`0 < v t` at every `t > 0`. The readings not taken are separated from this one by the instances
written at those rows. -/
theorem problem8_weight_ratio (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ) (v : ℝ → ℝ)
    (prefers : Prospect ℝ → Prospect ℝ → Prop) (h1 : Equation1 V π v)
    (hpref : ∀ P Q : Prospect ℝ, prefers P Q → V P > V Q)
    (hconc : StrictConcaveOn ℝ (Set.Ioi 0) v) (hinc : IncreasingNormalized π)
    (hgain : ∀ t : ℝ, 0 < t → 0 < v t) :
    prefers Problem8.C Problem8.D →
      π ⟨0.001, by norm_num, by norm_num⟩ / π ⟨0.002, by norm_num, by norm_num⟩ >
          v 3000 / v 6000 ∧
        v 3000 / v 6000 > 1 / 2 := by
  intro hCD
  have hV := hpref _ _ hCD
  rw [Problem8.C, Problem8.D, aux_valueFunction_value_withNull h1,
    aux_valueFunction_value_withNull h1] at hV
  have hπ : 0 < π ⟨0.002, by norm_num, by norm_num⟩ :=
    aux_weightingFunction_pos_of_increasingNormalized hinc (by norm_num)
  have hv : 0 < v 6000 := hgain 6000 (by norm_num)
  have a1 := aux_weightingFunction_chord_gains hconc.concaveOn (fun t ht => (hgain t ht).le)
    (by norm_num : (0 : ℝ) < 1000) (by norm_num : (1000 : ℝ) ≤ 6000)
  have a2 := hconc.2 (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1000))
    (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 6000)) (by norm_num)
    (by norm_num : (0 : ℝ) < 3 / 5) (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num)
  simp only [smul_eq_mul] at a2
  rw [show (3 / 5 : ℝ) * 1000 + 2 / 5 * 6000 = 3000 by norm_num] at a2
  have h3 : 1 / 2 * v 6000 < v 3000 := by linarith
  exact ⟨(div_lt_div_iff₀ hv hπ).mpr (by linarith), (lt_div_iff₀ hv).mpr h3⟩

/-- **What the preference of Problem 8′ implies for `π(.001)/π(.002)` and
`v(−3,000)/v(−6,000)`, with `ConvexForLosses v`, `IncreasingNormalized π` and `v` negative at
every loss** (catalogue item `KT79-11`, entry `KT79-11(W1)`).

The printed text this renders is named at one host: the entry `KT79-11(W1)` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `problem8'_weight_ratio`
`— (conclusion) —` row, which transcribes it (CLAUDE.md §2.10, the durable-prose contract,
rule 1). The rows of `hconv`, `hinc` and `hlosses` are the rows of those binders of
`problem8'_weight_ratio` in that entry.

**The elections this statement makes are disclosed in full at that entry** — its `hpref` row,
filed under precedent key `P-81`, its `hlosses` row, filed under precedent key `P-1111`, and its
`problem8'_weight_ratio` `— (conclusion) —` row, filed under precedent key `P-187`, of
`ledger/book-reference/_precedents.md`. Written out in full: a preference for `P` over `Q` gives
`V Q < V P`, no converse imposed; the value of a loss is negative, `v t < 0` at every `t < 0`;
*the same conclusion* is the chain printed for Problem 8 with `3,000` and `6,000` replaced by
`-3,000` and `-6,000`. The readings not taken are separated from this one by the instances written
at those rows. -/
theorem problem8'_weight_ratio (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ) (v : ℝ → ℝ)
    (prefers : Prospect ℝ → Prospect ℝ → Prop) (h1 : Equation1 V π v)
    (hpref : ∀ P Q : Prospect ℝ, prefers P Q → V P > V Q)
    (hconv : ConvexForLosses v) (hinc : IncreasingNormalized π)
    (hlosses : ∀ t : ℝ, t < 0 → v t < 0) :
    prefers Problem8'.D Problem8'.C →
      π ⟨0.001, by norm_num, by norm_num⟩ / π ⟨0.002, by norm_num, by norm_num⟩ >
          v (-3000) / v (-6000) ∧
        v (-3000) / v (-6000) > 1 / 2 := by
  intro hDC
  have hV := hpref _ _ hDC
  rw [Problem8'.D, Problem8'.C, aux_valueFunction_value_withNull h1,
    aux_valueFunction_value_withNull h1] at hV
  have hπ : 0 < π ⟨0.002, by norm_num, by norm_num⟩ :=
    aux_weightingFunction_pos_of_increasingNormalized hinc (by norm_num)
  have hv : v (-6000) < 0 := hlosses (-6000) (by norm_num)
  have hsc : StrictConvexOn ℝ (Set.Iio 0) v :=
    strictConvexOn_of_deriv2_pos' (convex_Iio 0) hconv.2.1.continuousOn
      fun x hx => hconv.2.2.2 x hx
  have a1 := aux_weightingFunction_chord_losses hconv.1 (fun t ht => (hlosses t ht).le)
    (by norm_num : (-1000 : ℝ) < 0) (by norm_num : (-6000 : ℝ) ≤ -1000)
  have a2 := hsc.2 (Set.mem_Iio.mpr (by norm_num : (-1000 : ℝ) < 0))
    (Set.mem_Iio.mpr (by norm_num : (-6000 : ℝ) < 0)) (by norm_num)
    (by norm_num : (0 : ℝ) < 3 / 5) (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num)
  simp only [smul_eq_mul] at a2
  rw [show (3 / 5 : ℝ) * -1000 + 2 / 5 * -6000 = -3000 by norm_num] at a2
  have h4 : v (-3000) < 1 / 2 * v (-6000) := by linarith
  refine ⟨(div_lt_iff_of_neg hv).mpr ?_, (lt_div_iff_of_neg hv).mpr h4⟩
  rw [div_mul_eq_mul_div, div_lt_iff₀ hπ]
  linarith

end Papers.KahnemanTversky1979
