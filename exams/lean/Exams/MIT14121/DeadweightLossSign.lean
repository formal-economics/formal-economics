/-
`exams/pdf/mit-14121/MIT14121-PS5.pdf` (sha256 `2404d780…`) — MIT 14.121 Problem Set 5,
Question 1: a pointer to Mas-Colell, Whinston and Green, *Microeconomic Theory*,
Exercise 3.I.2, its second sentence — the derivatives in the tax of the deadweight
loss measures at a zero tax, and their sign at a positive tax. Externally authored problem set; not
a Rubinstein book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS5.md`, entries
`MIT5-P1-T2`, `MIT5-P1-T2-dwl` and `MIT5-P1-T2-book`.
-/

import Exams.MIT14121.DeadweightLoss
import Exams.MIT14121.FisherDemand
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace Exams.MIT14121.PS5

/-- **The derivative of the deficit measure at a zero tax, and its sign at a positive tax** — the
deficit half of sub-target `T2` of `MIT5-P1`, our corrected self-set target: at a zero tax `t`,
every derivative at `t` of the deficit display's last member at the level `u0` is `0`; and at a
tax `t > 0`, if the good-1 coordinate of `h0` is strictly decreasing on the good-1 prices from
`p0 0` on at which `h0` is a Hicksian demand bundle at the level `u0`, the other prices fixed at
their `p0` prices, and it has a negative derivative at the good-1 price `p0 0 + t`, then every
derivative at `t` of that member is positive.

**Added condition, stated openly:** the good-1 coordinate of `h0` has a negative derivative at the
good-1 price `p0 0 + t` — a condition the printed sentence does not carry; without it the
statement is false — entry `MIT5-P1-T2`, its `BOOK-ISSUE` row. The printed sentence stays registered
untouched as `deadweightLoss_measures_deriv_book` below (entry `MIT5-P1-T2-book`).

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS5.md`, entry
`MIT5-P1-T2`; the elections of this rendering are disclosed at that entry's `n`, `t`, `h0`, `hh0`
and `— (conclusion) —` rows and at its row for the printed hypothesis. -/
theorem deadweightLoss_deriv_zero_and_pos {n : ℕ}
    (u : ↥(Rubinstein.Lecture04.nonnegOrthant (n + 1)) → ℝ)
    (w : ℝ) (hw : 0 < w)
    (p0 : Fin (n + 1) → ℝ) (hp0 : ∀ k, 0 < p0 k)
    (t : ℝ) (ht : 0 < p0 0 + t)
    (u0 : ℝ) (hu0 : IsGreatest (u '' Rubinstein.Lecture05.budgetSet p0 w) u0)
    (hu0z : u ⟨0, fun _ => le_refl 0⟩ < u0)
    (h0 : ℝ → ↥(Rubinstein.Lecture04.nonnegOrthant (n + 1)))
    (hh0 : ∃ δ > 0, ∀ s, |s - t| < δ → ∀ r ∈ Set.uIcc (p0 0) (p0 0 + s),
      IsHicksianDemand u (Function.update p0 0 r) u0 (h0 r)) :
    (t = 0 →
      ∀ D, HasDerivAt (fun s => deadweightLoss (fun r => (h0 r).val 0) (p0 0) s) D t → D = 0) ∧
    (0 < t →
      StrictAntiOn (fun r => (h0 r).val 0)
        {r | p0 0 ≤ r ∧ IsHicksianDemand u (Function.update p0 0 r) u0 (h0 r)} →
      (∃ k, HasDerivAt (fun r => (h0 r).val 0) k (p0 0 + t) ∧ k < 0) →
      ∀ D, HasDerivAt (fun s => deadweightLoss (fun r => (h0 r).val 0) (p0 0) s) D t → 0 < D) := by
  constructor
  · intro ht0 D hD
    rcases (hasDerivAt_deadweightLoss_iff u w hw p0 hp0 t ht u0 hu0 hu0z h0 hh0 D).1 hD with
      ⟨-, hD0⟩ | ⟨k, -, hDk⟩
    · exact hD0
    · rw [hDk, ht0, zero_mul, neg_zero]
  · rintro htpos - ⟨k, hk, hkneg⟩ D hD
    rcases (hasDerivAt_deadweightLoss_iff u w hw p0 hp0 t ht u0 hu0 hu0z h0 hh0 D).1 hD with
      ⟨ht0, -⟩ | ⟨k', hk', hDk'⟩
    · exact absurd ht0 htpos.ne'
    · rw [hDk', hk'.unique hk]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg htpos hkneg)

/-- (Internal helper, not a book item.) -/
theorem aux_dwlsign_coord_le_euclid {L : ℕ} (y x : Fin L → ℝ) (k : Fin L) :
    |y k - x k| ≤ Real.sqrt (∑ j, (y j - x j) ^ 2) :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => (y j - x j) ^ 2)
    (fun j _ => sq_nonneg (y j - x j)) (Finset.mem_univ k))

/-- (Internal helper, not a book item.) -/
theorem aux_dwlsign_cost_move_le {L : ℕ} (p y x : Fin L → ℝ) (hp : ∀ k, 0 ≤ p k) (ε : ℝ)
    (hd : Real.sqrt (∑ j, (y j - x j) ^ 2) ≤ ε) :
    ∑ k, p k * y k ≤ ∑ k, p k * x k + ε * ∑ k, p k := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 : y k - x k ≤ ε :=
    (le_abs_self _).trans ((aux_dwlsign_coord_le_euclid y x k).trans hd)
  nlinarith [hp k]

/-- (Internal helper, not a book item.) -/
theorem aux_dwlsign_wealth_le_expenditure {n : ℕ}
    (u : ↥(Rubinstein.Lecture04.nonnegOrthant (n + 1)) → ℝ) (p : Fin (n + 1) → ℝ)
    (hp : ∀ k, 0 ≤ p k) (w : ℝ)
    (hlns : Exams.MIT14121.PS3.IsLocallyNonsatiated u)
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant (n + 1))) (hx : IsWalrasianDemand u p w x)
    (e : ℝ)
    (he : IsLeast
      ((fun y : ↥(Rubinstein.Lecture04.nonnegOrthant (n + 1)) => ∑ k, p k * y.val k) ''
        {y | u x ≤ u y}) e) :
    w ≤ e := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x₀, hx₀, hx₀e⟩ := he.1
  have hx₀u : u x ≤ u x₀ := hx₀
  have hx₀c : ∑ k, p k * x₀.val k = e := hx₀e
  have hS0 : 0 ≤ ∑ k, p k := Finset.sum_nonneg fun k _ => hp k
  have hε : 0 < (w - e) / (∑ k, p k + 1) := div_pos (sub_pos.mpr hlt) (by linarith)
  obtain ⟨y, hyd, hyu⟩ := hlns x₀ _ hε
  have hcost := aux_dwlsign_cost_move_le p y.val x₀.val hp _ hyd
  have hlt2 : (w - e) / (∑ k, p k + 1) * ∑ k, p k < w - e := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith [sub_pos.mpr hlt]
  have hyB : y ∈ Rubinstein.Lecture05.budgetSet p w := by
    change ∑ k, p k * y.val k ≤ w
    linarith
  have h1 : u y ≤ u x := (isMaxOn_iff.mp hx.2) y hyB
  linarith

/-- **The derivative of the deadweight loss of the tax at a zero tax** — the deadweight-loss half of
sub-target `T2` of `MIT5-P1`: at a zero tax `t`, every derivative at `t` of the deadweight loss of
the tax, `w - s * (X s).val 0 - E s` at each tax `s`, is `0`.

**Clause not registered here:** the printed sentence's clause on this measure at a positive tax;
the printed sentence stays registered untouched as `deadweightLoss_measures_deriv_book` below
(entry `MIT5-P1-T2-book`).

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS5.md`, entry
`MIT5-P1-T2-dwl`; the elections of this rendering are disclosed at that entry's `n`, `t`, `X`, `hX`
and `— (conclusion) —` rows. -/
theorem taxDeadweightLoss_deriv_zero {n : ℕ}
    (u : ↥(Rubinstein.Lecture04.nonnegOrthant (n + 1)) → ℝ)
    (w : ℝ) (hw : 0 < w)
    (p0 : Fin (n + 1) → ℝ) (hp0 : ∀ k, 0 < p0 k)
    (t : ℝ) (ht : 0 < p0 0 + t)
    (X : ℝ → ↥(Rubinstein.Lecture04.nonnegOrthant (n + 1)))
    (hX : ∃ δ > 0, ∀ s, |s - t| < δ →
      IsWalrasianDemand u (Function.update p0 0 (p0 0 + s)) w (X s))
    (hXz : ∃ δ > 0, ∀ s, |s - t| < δ → u ⟨0, fun _ => le_refl 0⟩ < u (X s))
    (E : ℝ → ℝ)
    (hE : ∃ δ > 0, ∀ s, |s - t| < δ →
      IsLeast ((fun x : ↥(Rubinstein.Lecture04.nonnegOrthant (n + 1)) => ∑ k, p0 k * x.val k) ''
        {x | u (X s) ≤ u x}) (E s))
    (hlns : Exams.MIT14121.PS3.IsLocallyNonsatiated u) :
    t = 0 → ∀ D, HasDerivAt (fun s => w - s * (X s).val 0 - E s) D t → D = 0 := by
  intro ht0 D hD
  subst ht0
  obtain ⟨δX, hδX, hXd⟩ := hX
  obtain ⟨δE, hδE, hEd⟩ := hE
  have hX0 : IsWalrasianDemand u p0 w (X 0) := by
    have h := hXd 0 (by simpa using hδX)
    rwa [add_zero, Function.update_eq_self] at h
  have hwE : w ≤ E 0 :=
    aux_dwlsign_wealth_le_expenditure u p0 (fun k => (hp0 k).le) w hlns (X 0) hX0 (E 0)
      (hEd 0 (by simpa using hδE))
  have hmin : IsLocalMin (fun s => w - s * (X s).val 0 - E s) 0 := by
    refine Metric.eventually_nhds_iff.mpr ⟨min δX δE, lt_min hδX hδE, fun s hs => ?_⟩
    rw [Real.dist_eq] at hs
    have h1 : ∑ k, Function.update p0 0 (p0 0 + s) k * (X s).val k ≤ w :=
      (hXd s (lt_of_lt_of_le hs (min_le_left _ _))).1
    rw [aux_dwl_sum_update_zero p0 (p0 0) (p0 0 + s), Function.update_eq_self,
      add_sub_cancel_left] at h1
    have h2 : E s ≤ ∑ k, p0 k * (X s).val k :=
      (hEd s (lt_of_lt_of_le hs (min_le_right _ _))).2
        (Set.mem_image_of_mem _ (le_refl (u (X s))))
    change w - 0 * (X 0).val 0 - E 0 ≤ w - s * (X s).val 0 - E s
    linarith
  exact hmin.hasDerivAt_eq_zero hD

/-- **The exercise's second sentence, as printed** — the exercise the file header names: the
book-literal record, both measures. It is false as registered: at two commodities, the utility
function `x₁x₂/(x₁ + x₂)`, `p0 = (1, 1)`, `w = 1` and `t = 24`, with `u0 = 1/4`, every hypothesis
holds, so does the hypothesis of its second conjunct, and the deadweight loss of the tax has the
derivative `-1/3375` at `24`.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS5.md`, entry
`MIT5-P1-T2-book`; our corrected target is `deadweightLoss_deriv_zero_and_pos` above. -/
theorem deadweightLoss_measures_deriv_book {n : ℕ}
    (u : ↥(Rubinstein.Lecture04.nonnegOrthant (n + 1)) → ℝ)
    (w : ℝ) (hw : 0 < w)
    (p0 : Fin (n + 1) → ℝ) (hp0 : ∀ k, 0 < p0 k)
    (t : ℝ) (ht : 0 < p0 0 + t)
    (u0 : ℝ) (hu0 : IsGreatest (u '' Rubinstein.Lecture05.budgetSet p0 w) u0)
    (hu0z : u ⟨0, fun _ => le_refl 0⟩ < u0)
    (h0 : ℝ → ↥(Rubinstein.Lecture04.nonnegOrthant (n + 1)))
    (hh0 : ∃ δ > 0, ∀ s, |s - t| < δ → ∀ r ∈ Set.uIcc (p0 0) (p0 0 + s),
      IsHicksianDemand u (Function.update p0 0 r) u0 (h0 r))
    (X : ℝ → ↥(Rubinstein.Lecture04.nonnegOrthant (n + 1)))
    (hX : ∃ δ > 0, ∀ s, |s - t| < δ →
      IsWalrasianDemand u (Function.update p0 0 (p0 0 + s)) w (X s))
    (hXz : ∃ δ > 0, ∀ s, |s - t| < δ → u ⟨0, fun _ => le_refl 0⟩ < u (X s))
    (E : ℝ → ℝ)
    (hE : ∃ δ > 0, ∀ s, |s - t| < δ →
      IsLeast ((fun x : ↥(Rubinstein.Lecture04.nonnegOrthant (n + 1)) => ∑ k, p0 k * x.val k) ''
        {x | u (X s) ≤ u x}) (E s)) :
    (t = 0 →
      (∀ D, HasDerivAt (fun s => deadweightLoss (fun r => (h0 r).val 0) (p0 0) s) D t → D = 0) ∧
      (∀ D, HasDerivAt (fun s => w - s * (X s).val 0 - E s) D t → D = 0)) ∧
    (0 < t →
      StrictAntiOn (fun r => (h0 r).val 0)
        {r | p0 0 ≤ r ∧ IsHicksianDemand u (Function.update p0 0 r) u0 (h0 r)} →
      (∀ D, HasDerivAt (fun s => deadweightLoss (fun r => (h0 r).val 0) (p0 0) s) D t → 0 < D) ∧
      (∀ D, HasDerivAt (fun s => w - s * (X s).val 0 - E s) D t → 0 < D)) := by
  sorry

end Exams.MIT14121.PS5
