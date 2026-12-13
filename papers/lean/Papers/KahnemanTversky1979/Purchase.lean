/-
Kahneman & Tversky (1979), "Prospect Theory: An Analysis of Decision under Risk" — full
reference in `papers/README.md`. Section 4 ("Discussion"), subsection *Shifts of Reference*,
printed p. 288: the purchase of a prospect for a price — the purchase hypothesis, and its two
consequences (catalogue item `KT79-20`).
-/

import Papers.KahnemanTversky1979.Evaluation
import Papers.KahnemanTversky1979.Subcertainty
import Papers.KahnemanTversky1979.ValueFunction
import Mathlib.Analysis.Convex.Function

namespace Papers.KahnemanTversky1979

/-! ### The purchase hypothesis -/

/-- **The purchase hypothesis: the gamble and its cost are evaluated separately, and the gamble
is purchased exactly when the combined value is positive** (catalogue item `KT79-20`).
`purchases G c` reads *the prospect `G` is purchased for the price `c`*.

The printed text this renders is transcribed at one host: the entry `KT79-20` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `PurchaseHypothesis` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The elections this rendering makes are disclosed in full at that host.** Written out in full:
the printed *if* is read as the rule's own biconditional; the rule is stated at every prospect
`G` and every price `c`, with no condition for the printed *usually*; and the domain of `v` is
typed `ℝ`, amounts of money, under precedent key `P-51` of `ledger/book-reference/_precedents.md`,
at that entry's row of the binder `(v : ℝ → ℝ)`. The readings not taken are separated from these
by the instances written at those rows. -/
def PurchaseHypothesis (purchases : Prospect ℝ → ℝ → Prop) (V : Prospect ℝ → ℝ) (v : ℝ → ℝ) :
    Prop :=
  ∀ (G : Prospect ℝ) (c : ℝ), purchases G c ↔ V G + v (-c) > 0

/-! ### Auxiliary lemmas: values under equation (1) -/

/-- (Internal helper, not a book item.) **Under `Equation1` and `SureProspectsCoincide`,
`V (Prospect.sure 0) = 0`.** -/
theorem aux_purchase_value_sure_zero {V : Prospect ℝ → ℝ} {π : unitInterval → ℝ} {v : ℝ → ℝ}
    (h1 : Equation1 V π v) (hsure : SureProspectsCoincide V v) : V (Prospect.sure 0) = 0 :=
  (hsure 0).2.trans h1.1

/-! ### Its first consequence: purchase and acceptance are no longer equivalent -/

/-- (Internal helper, not a book item.) **A weight on `ℝ`: `0` at `0`, `1` at `1`, and
`4 / 5 * t + 1 / 100` elsewhere.** -/
private noncomputable def aux_purchaseModel_weight (t : ℝ) : ℝ :=
  if t = 0 then 0 else if t = 1 then 1 else 4 / 5 * t + 1 / 100

/-- (Internal helper, not a book item.) **A value on `ℝ`: `y` at `0 ≤ y`, and `2 * y`
elsewhere.** -/
private noncomputable def aux_purchaseModel_v (y : ℝ) : ℝ := if 0 ≤ y then y else 2 * y

/-- (Internal helper, not a book item.) **The sum over a prospect's pairs `(z, r)` of
`aux_purchaseModel_weight r * aux_purchaseModel_v z`.** -/
private noncomputable def aux_purchaseModel_V (P : Prospect ℝ) : ℝ :=
  (P.pairs.map fun r => aux_purchaseModel_weight r.2 * aux_purchaseModel_v r.1).sum

/-- (Internal helper, not a book item.) **`aux_purchaseModel_v 0 = 0`.** -/
private theorem aux_purchaseModel_v_zero : aux_purchaseModel_v 0 = 0 := by
  simp [aux_purchaseModel_v]

/-- (Internal helper, not a book item.) **`aux_purchaseModel_V`, the weight restricted to
`unitInterval` and `aux_purchaseModel_v` meet `Equation1`.** -/
private theorem aux_purchaseModel_equation1 :
    Equation1 aux_purchaseModel_V (fun q => aux_purchaseModel_weight q) aux_purchaseModel_v := by
  refine ⟨aux_purchaseModel_v_zero, by simp [aux_purchaseModel_weight],
    by simp [aux_purchaseModel_weight], fun x p y q hpq _ => ?_⟩
  unfold aux_purchaseModel_V Prospect.simple
  split_ifs <;> simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, aux_purchaseModel_v_zero, mul_zero, add_zero]

/-- (Internal helper, not a book item.) **`aux_purchaseModel_V` and `aux_purchaseModel_v` meet
`SureProspectsCoincide`.** -/
private theorem aux_purchaseModel_sure :
    SureProspectsCoincide aux_purchaseModel_V aux_purchaseModel_v := by
  intro x
  simp [aux_purchaseModel_V, Prospect.withNull, Prospect.sure, aux_purchaseModel_weight]

/-- **Under the purchase hypothesis, the decision to pay `10` for `(1,000, .01)` is no longer
equivalent to the decision to accept `(990, .01; −10, .99)`** (catalogue item `KT79-20`).

The printed text this renders is transcribed at one host: the entry `KT79-20` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The elections this statement makes are disclosed in full at that host.** Written out in full:
*no longer equivalent* is read as the negation of the equivalence at every decision maker the
theory and the hypothesis admit — `V`, `π` and `v` meeting `Equation1` and
`SureProspectsCoincide`, and the purchase decision meeting `PurchaseHypothesis`; and *the decision
to accept the gamble* is its choice in the choice between it and `(0)` under the choice rule
`IsProspectOfHighestValue`, registered at the entry `KT79-09`. The reading not taken of *no
longer equivalent* is separated from this one by the instances written at that row. -/
theorem purchase_not_equivalent_acceptance :
    ¬ ∀ (purchases : Prospect ℝ → ℝ → Prop) (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ)
        (v : ℝ → ℝ), Equation1 V π v → SureProspectsCoincide V v →
        PurchaseHypothesis purchases V v →
        (purchases (Prospect.withNull 1000 0.01 (by norm_num) (by norm_num)) 10 ↔
          IsProspectOfHighestValue V
            {Prospect.simple 990 ⟨0.01, by norm_num, by norm_num⟩ (-10)
                ⟨0.99, by norm_num, by norm_num⟩ (by norm_num),
              Prospect.sure 0}
            (Prospect.simple 990 ⟨0.01, by norm_num, by norm_num⟩ (-10)
              ⟨0.99, by norm_num, by norm_num⟩ (by norm_num))) := by
  intro h
  have key := h (fun G c => aux_purchaseModel_V G + aux_purchaseModel_v (-c) > 0)
    aux_purchaseModel_V (fun q => aux_purchaseModel_weight q) aux_purchaseModel_v
    aux_purchaseModel_equation1 aux_purchaseModel_sure (fun _ _ => Iff.rfl)
  have hM : aux_purchaseModel_V (Prospect.simple 990 ⟨0.01, by norm_num, by norm_num⟩ (-10)
      ⟨0.99, by norm_num, by norm_num⟩ (by norm_num)) = 89 / 50 := by
    rw [aux_purchaseModel_equation1.2.2.2 990 ⟨0.01, by norm_num, by norm_num⟩ (-10)
      ⟨0.99, by norm_num, by norm_num⟩ (by norm_num) ((isRegularProspect_iff 990
        ⟨0.01, by norm_num, by norm_num⟩ (-10) ⟨0.99, by norm_num, by norm_num⟩
        (by norm_num)).mpr (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩)))]
    norm_num [aux_purchaseModel_weight, aux_purchaseModel_v]
  have hacc : IsProspectOfHighestValue aux_purchaseModel_V
      {Prospect.simple 990 ⟨0.01, by norm_num, by norm_num⟩ (-10)
          ⟨0.99, by norm_num, by norm_num⟩ (by norm_num), Prospect.sure 0}
      (Prospect.simple 990 ⟨0.01, by norm_num, by norm_num⟩ (-10)
        ⟨0.99, by norm_num, by norm_num⟩ (by norm_num)) := by
    refine ⟨Set.mem_insert _ _, fun P hP hne => ?_⟩
    rcases hP with rfl | hP
    · exact absurd rfl hne
    · rw [Set.mem_singleton_iff.mp hP, (aux_purchaseModel_sure 0).2, aux_purchaseModel_v_zero, hM]
      norm_num
  have hbuy := key.mpr hacc
  simp only [aux_purchaseModel_V, Prospect.withNull] at hbuy
  norm_num [aux_purchaseModel_weight, aux_purchaseModel_v] at hbuy

/-! ### Its second consequence: indifference to the mixed prospect, and no purchase -/

/-- (Internal helper, not a book item.) **If `v` is concave on `Set.Ioi 0`, `v 0 = 0` and
`0 ≤ v y` for every `y > 0`, then `t * v z ≤ v (t * z)` for `0 ≤ t ≤ 1` and `0 ≤ z`.** -/
theorem aux_purchase_concave_chord {v : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ioi 0) v)
    (h0 : v 0 = 0) (hpos : ∀ y : ℝ, 0 < y → 0 ≤ v y) {t z : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hz : 0 ≤ z) : t * v z ≤ v (t * z) := by
  rcases ht0.eq_or_lt with rfl | ht0
  · simp [h0]
  rcases hz.eq_or_lt with rfl | hz
  · simp [h0]
  refine sub_nonneg.mp (aux_nonneg_of_affine_nonneg_on_Ioo (b := t * v z) fun s hs0 hs1 => ?_)
  have hts : 0 < t * s := mul_pos ht0 hs0
  have hw : 0 < 1 - t + t * s := by linarith
  have hb : 0 ≤ t - t * s := by linarith [mul_le_mul_of_nonneg_left hs1.le ht0.le]
  have hε : 0 < t * s * z / (1 - t + t * s) := div_pos (mul_pos hts hz) hw
  have h := hconc.2 hε hz hw.le hb (by ring)
  simp only [smul_eq_mul] at h
  rw [mul_div_cancel₀ _ hw.ne', show t * s * z + (t - t * s) * z = t * z by ring] at h
  linarith [mul_nonneg hw.le (hpos _ hε)]

/-- (Internal helper, not a book item.) **Real arithmetic: under the listed inequalities,
`a * X + L ≤ 0`.** -/
theorem aux_purchase_real_core (a b p X W Y L : ℝ) (hp0 : 0 ≤ p) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpY : p * X ≤ Y) (hqW : (1 - p) * X ≤ W) (hL : L ≤ -Y) (hind : a * W + b * L = 0)
    (hsub : p < a → p < 1 ∧ a + b < 1) : a * X + L ≤ 0 := by
  rcases le_or_gt a p with h | h
  · nlinarith [mul_le_mul_of_nonneg_right h hX]
  · obtain ⟨hp1, hab⟩ := hsub h
    nlinarith [mul_le_mul_of_nonneg_left hqW (le_of_lt (lt_of_le_of_lt hp0 h)),
      mul_nonneg hX hY, mul_nonneg (sub_nonneg.mpr hp1.le)
        (neg_nonneg.mpr (le_trans hL (neg_nonpos.mpr hY)))]

/-- (Internal helper, not a book item.) **If `π 0 = 0`, `π 1 = 1`, `Subcertainty π` and
`p < π p`, then `p < 1` and `π p + π (unitInterval.symm p) < 1`.** -/
theorem aux_purchase_weight {π : unitInterval → ℝ} (h0 : π 0 = 0) (h1 : π 1 = 1)
    (hsub : Subcertainty π) (p : unitInterval) (h : (p : ℝ) < π p) :
    (p : ℝ) < 1 ∧ π p + π (unitInterval.symm p) < 1 := by
  have hp0 : (p : ℝ) ≠ 0 := by
    intro hp
    rw [Set.Icc.coe_eq_zero.mp hp, h0] at h
    simp at h
  have hp1 : (p : ℝ) ≠ 1 := by
    intro hp
    rw [Set.Icc.coe_eq_one.mp hp, h1] at h
    simp at h
  have hlt : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 hp1
  exact ⟨hlt, hsub p (lt_of_le_of_ne p.2.1 (Ne.symm hp0)) hlt⟩


/-- **If one is indifferent between `(x(1 − p), p; −px, 1 − p)` and `(0)`, then one will not pay
`px` to purchase `(x, p)`** (catalogue item `KT79-20`, entry `KT79-20(C1)`).

The printed sentence this renders is transcribed at one host: the entry `KT79-20(C1)` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `— (conclusion) —` row (CLAUDE.md §2.10, the
durable-prose contract, rule 1). The rows of `hconc`, `hloss`, `hsub`, `hgain` and `hpay` are the
rows of those binders in that entry.

**The elections this statement makes are disclosed in full at the entry `KT79-20(C1)`** — its
rows of the binders `hpurch`, `hind`, `hgain` and `hpay`. Written out in full: the purchase is
the purchase hypothesis's; *indifferent* is equality of the overall value `V`; the sign of `v`
at the gains is `0 < v y` at every `y > 0` (precedent key `P-1111`); and *pay px* is
`0 ≤ p * x`, the price not negative. The readings not taken are separated from these by the
instances written at those rows. The outcomes are amounts of money typed `ℝ`, under precedent key
`P-51` of `ledger/book-reference/_precedents.md`, as at the entry `KT79-20`'s row of the binder
`(v : ℝ → ℝ)`. -/
theorem not_purchases_of_indifferent_mixed (purchases : Prospect ℝ → ℝ → Prop)
    (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ) (v : ℝ → ℝ)
    (h1 : Equation1 V π v) (hsure : SureProspectsCoincide V v)
    (hpurch : PurchaseHypothesis purchases V v)
    (hconc : ConcaveForGains v) (hloss : ∀ y : ℝ, 0 < y → v y < -v (-y))
    (hsub : Subcertainty π)
    (hgain : ∀ y : ℝ, 0 < y → 0 < v y)
    (x : ℝ) (p : unitInterval) (hpay : 0 ≤ (p : ℝ) * x)
    (hind : V (Prospect.simple (x * (1 - p)) p (-(p * x)) (unitInterval.symm p)
        (by rw [unitInterval.coe_symm_eq]; linarith)) = V (Prospect.sure 0)) :
    ¬ purchases (Prospect.withNull x p p.2.1 p.2.2) (p * x) := by
  have hv0 : v 0 = 0 := h1.1
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hV : V (Prospect.withNull x p p.2.1 p.2.2) = π p * v x :=
    aux_valueFunction_value_withNull h1 x p p.2.1 p.2.2
  rw [hpurch, hV, not_lt]
  rcases hp0.eq_or_lt with hpz | hpp
  · rw [show π p = 0 by rw [Set.Icc.coe_eq_zero.mp hpz.symm, h1.2.1], ← hpz, zero_mul,
      zero_mul, neg_zero, hv0, add_zero]
  have hx : 0 ≤ x := nonneg_of_mul_nonneg_right hpay hpp
  have hpos : ∀ y : ℝ, 0 < y → 0 ≤ v y := fun y hy => (hgain y hy).le
  have hgain' : ∀ z : ℝ, 0 ≤ z → 0 ≤ v z := by
    intro z hz
    rcases hz.lt_or_eq with hz | hz
    · exact hpos z hz
    · rw [← hz, hv0]
  have hloss' : ∀ z : ℝ, 0 ≤ z → v (-z) ≤ -v z := by
    intro z hz
    rcases hz.lt_or_eq with hz | hz
    · linarith [hloss z hz]
    · rw [← hz, neg_zero, hv0, neg_zero]
  rw [aux_evaluation_value_simple_of_nonneg_of_nonpos h1 (mul_nonneg hx (sub_nonneg.mpr hp1))
    (neg_nonpos.mpr hpay), aux_purchase_value_sure_zero h1 hsure] at hind
  have hqW : (1 - (p : ℝ)) * v x ≤ v (x * (1 - p)) := by
    rw [mul_comm x]
    exact aux_purchase_concave_chord hconc.1 hv0 hpos (sub_nonneg.mpr hp1) (by linarith) hx
  exact aux_purchase_real_core (π p) (π (unitInterval.symm p)) p (v x) (v (x * (1 - p)))
    (v (p * x)) (v (-(p * x))) hp0 (hgain' x hx) (hgain' _ hpay)
    (aux_purchase_concave_chord hconc.1 hv0 hpos hp0 hp1 hx) hqW (hloss' _ hpay) hind
    (aux_purchase_weight h1.2.1 h1.2.2.1 hsub p)

end Papers.KahnemanTversky1979
