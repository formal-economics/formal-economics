/-
`exams/pdf/mit-14121/MIT14121-PS5.pdf` (sha256 `2404d780…`) — MIT 14.121 Problem Set 5,
Question 1: a pointer to Mas-Colell, Whinston and Green, *Microeconomic Theory*,
Exercise 3.I.2 — the derivative, in the tax on good 1, of the deadweight loss
measures. Externally authored problem set; not a Rubinstein book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS5.md`, entries
`MIT5-P1-T1` and `MIT5-P1-T1-dwl`.
-/

import Rubinstein.Lecture05.ConsumerProblem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Order.Filter.Extr

namespace Exams.MIT14121.PS5

/-- **The solutions of the expenditure minimization problem**: `h` solves the problem at prices
`p` and utility level `ū` when `ū ≤ u h` and `h` minimizes the expenditure
`∑ k, p k * x.val k` over the bundles `x` with `ū ≤ u x` (Mathlib's `IsMinOn`). Printed text:
`ledger/exam-reference/MIT14121-PS5.md`, entry `MIT5-P1-T1`, the `— (definiens) —` row for
`IsHicksianDemand`. -/
def IsHicksianDemand {L : ℕ} (u : ↥(Rubinstein.Lecture04.nonnegOrthant L) → ℝ)
    (p : Fin L → ℝ) (ū : ℝ) (h : ↥(Rubinstein.Lecture04.nonnegOrthant L)) : Prop :=
  ū ≤ u h ∧
    IsMinOn (fun x : ↥(Rubinstein.Lecture04.nonnegOrthant L) => ∑ k, p k * x.val k)
      {x | ū ≤ u x} h

/-- **The last member of the deadweight loss and deficit displays**: the interval integral
`∫ r in a..(a + t), (H r - H (a + t))`, at the good-1 Hicksian demand `H` as a function of the
good-1 price, the initial good-1 price `a` and the tax `t`. Printed text:
`ledger/exam-reference/MIT14121-PS5.md`, entry `MIT5-P1-T1`, the `— (definiens) —` row for
`deadweightLoss`. -/
noncomputable def deadweightLoss (H : ℝ → ℝ) (a t : ℝ) : ℝ :=
  ∫ r in a..(a + t), (H r - H (a + t))

/-- **The answer form `F`**, at the good-1 Hicksian demand `H`, the initial good-1 price `a`, the
tax `t` and the real `D`: `t = 0` and `D = 0`, or `H` has a derivative `k` at `a + t` and
`D = -(t * k)`.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the source's.

Printed text: `ledger/exam-reference/MIT14121-PS5.md`, entry `MIT5-P1-T1`, the
`— (answer form F) —` row. -/
def IsDeadweightLossDerivative (H : ℝ → ℝ) (a t D : ℝ) : Prop :=
  (t = 0 ∧ D = 0) ∨ ∃ k : ℝ, HasDerivAt H k (a + t) ∧ D = -(t * k)

/-- (Internal helper, not a book item.) -/
theorem aux_dwl_sum_update_zero {n : ℕ} (p0 : Fin (n + 1) → ℝ) (r r' : ℝ)
    (x : Fin (n + 1) → ℝ) :
    ∑ k, Function.update p0 0 r' k * x k =
      ∑ k, Function.update p0 0 r k * x k + (r' - r) * x 0 := by
  have h : ∀ i : Fin n, Function.update p0 0 r' i.succ = Function.update p0 0 r i.succ := by
    intro i
    rw [Function.update_of_ne (Fin.succ_ne_zero i), Function.update_of_ne (Fin.succ_ne_zero i)]
  simp only [Fin.sum_univ_succ, Function.update_self, h]
  ring

/-- (Internal helper, not a book item.) -/
theorem aux_dwl_antitoneOn_hicksian {n : ℕ}
    (u : ↥(Rubinstein.Lecture04.nonnegOrthant (n + 1)) → ℝ) (p0 : Fin (n + 1) → ℝ) (ū : ℝ)
    (g : ℝ → ↥(Rubinstein.Lecture04.nonnegOrthant (n + 1))) (S : Set ℝ)
    (hg : ∀ r ∈ S, IsHicksianDemand u (Function.update p0 0 r) ū (g r)) :
    AntitoneOn (fun r => (g r).val 0) S := by
  intro r hr r' hr' hle
  obtain ⟨hu, hmin⟩ := hg r hr
  obtain ⟨hu', hmin'⟩ := hg r' hr'
  have h1 : ∑ k, Function.update p0 0 r k * (g r).val k ≤
      ∑ k, Function.update p0 0 r k * (g r').val k := (isMinOn_iff.mp hmin) (g r') hu'
  have h2 : ∑ k, Function.update p0 0 r' k * (g r').val k ≤
      ∑ k, Function.update p0 0 r' k * (g r).val k := (isMinOn_iff.mp hmin') (g r) hu
  have e1 := aux_dwl_sum_update_zero p0 r r' (g r).val
  have e2 := aux_dwl_sum_update_zero p0 r r' (g r').val
  have key : 0 ≤ (r' - r) * ((g r).val 0 - (g r').val 0) := by nlinarith
  rcases hle.lt_or_eq with hlt | heq
  · change (g r').val 0 ≤ (g r).val 0
    have hpos : 0 < r' - r := sub_pos.mpr hlt
    nlinarith
  · subst heq
    exact le_refl _

open MeasureTheory in
/-- (Internal helper, not a book item.) -/
theorem aux_dwl_integral_bounds {H : ℝ → ℝ} {x y : ℝ} (hH : AntitoneOn H (Set.uIcc x y)) :
    (y - x) * H y ≤ ∫ r in x..y, H r ∧ ∫ r in x..y, H r ≤ (y - x) * H x := by
  have hint : IntervalIntegrable H volume x y := hH.intervalIntegrable
  rcases le_total x y with hxy | hyx
  · have hxm : x ∈ Set.uIcc x y := Set.left_mem_uIcc
    have hym : y ∈ Set.uIcc x y := Set.right_mem_uIcc
    have hlo : ∫ _ in x..y, H y ≤ ∫ r in x..y, H r :=
      intervalIntegral.integral_mono_on hxy intervalIntegrable_const hint fun r hr =>
        hH (Set.Icc_subset_uIcc hr) hym hr.2
    have hhi : ∫ r in x..y, H r ≤ ∫ _ in x..y, H x :=
      intervalIntegral.integral_mono_on hxy hint intervalIntegrable_const fun r hr =>
        hH hxm (Set.Icc_subset_uIcc hr) hr.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
    exact ⟨hlo, hhi⟩
  · have hxm : x ∈ Set.uIcc x y := Set.left_mem_uIcc
    have hym : y ∈ Set.uIcc x y := Set.right_mem_uIcc
    have hint' : IntervalIntegrable H volume y x := hint.symm
    have hlo : ∫ _ in y..x, H x ≤ ∫ r in y..x, H r :=
      intervalIntegral.integral_mono_on hyx intervalIntegrable_const hint' fun r hr =>
        hH (Set.Icc_subset_uIcc' hr) hxm hr.2
    have hhi : ∫ r in y..x, H r ≤ ∫ _ in y..x, H y :=
      intervalIntegral.integral_mono_on hyx hint' intervalIntegrable_const fun r hr =>
        hH hym (Set.Icc_subset_uIcc' hr) hr.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
    rw [intervalIntegral.integral_symm]
    constructor <;> linarith

open MeasureTheory in
/-- (Internal helper, not a book item.) -/
theorem aux_dwl_deadweightLoss_eq {H : ℝ → ℝ} {a s : ℝ}
    (hint : IntervalIntegrable H volume a (a + s)) :
    deadweightLoss H a s = (∫ r in a..(a + s), H r) - s * H (a + s) := by
  unfold deadweightLoss
  rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

open MeasureTheory in
/-- (Internal helper, not a book item.) -/
theorem aux_dwl_deadweightLoss_sub_bounds {H : ℝ → ℝ} {S : Set ℝ} (hanti : AntitoneOn H S)
    {a s t : ℝ} (hs : Set.uIcc a (a + s) ⊆ S) (ht : Set.uIcc a (a + t) ⊆ S) :
    -t * (H (a + s) - H (a + t)) ≤ deadweightLoss H a s - deadweightLoss H a t ∧
      deadweightLoss H a s - deadweightLoss H a t ≤ -s * (H (a + s) - H (a + t)) := by
  have hints : IntervalIntegrable H volume a (a + s) := (hanti.mono hs).intervalIntegrable
  have hintt : IntervalIntegrable H volume a (a + t) := (hanti.mono ht).intervalIntegrable
  have hcover : Set.uIcc (a + t) (a + s) ⊆ S := by
    intro r hr
    have h := Set.uIcc_subset_uIcc_union_uIcc (a := a + t) (b := a) (c := a + s) hr
    rw [Set.uIcc_comm (a + t) a] at h
    rcases h with h | h
    · exact ht h
    · exact hs h
  obtain ⟨hlo, hhi⟩ := aux_dwl_integral_bounds (hanti.mono hcover)
  have hsub := intervalIntegral.integral_interval_sub_left hints hintt
  rw [aux_dwl_deadweightLoss_eq hints, aux_dwl_deadweightLoss_eq hintt]
  constructor <;> nlinarith

/-- (Internal helper, not a book item.) -/
theorem aux_dwl_abs_increment_le {H : ℝ → ℝ} {S : Set ℝ} (hanti : AntitoneOn H S)
    {a s t : ℝ} (hs : Set.uIcc a (a + s) ⊆ S) (ht : Set.uIcc a (a + t) ⊆ S) :
    |deadweightLoss H a s - deadweightLoss H a t + t * (H (a + s) - H (a + t))| ≤
      |s - t| * |H (a + s) - H (a + t)| := by
  obtain ⟨hlo, hhi⟩ := aux_dwl_deadweightLoss_sub_bounds hanti hs ht
  have h0 : 0 ≤ deadweightLoss H a s - deadweightLoss H a t + t * (H (a + s) - H (a + t)) := by
    linarith
  rw [abs_of_nonneg h0, ← abs_mul]
  calc deadweightLoss H a s - deadweightLoss H a t + t * (H (a + s) - H (a + t))
      ≤ -((s - t) * (H (a + s) - H (a + t))) := by linarith
    _ ≤ |(s - t) * (H (a + s) - H (a + t))| := neg_le_abs _

/-- (Internal helper, not a book item.) -/
theorem aux_dwl_abs_slope_add_le {H : ℝ → ℝ} {S : Set ℝ} (hanti : AntitoneOn H S)
    {a s t : ℝ} (hst : s ≠ t) (hs : Set.uIcc a (a + s) ⊆ S) (ht : Set.uIcc a (a + t) ⊆ S) :
    |slope (fun s => deadweightLoss H a s) t s + t * slope (fun s => H (a + s)) t s| ≤
      |H (a + s) - H (a + t)| := by
  have hne : s - t ≠ 0 := sub_ne_zero.mpr hst
  have key : slope (fun s => deadweightLoss H a s) t s + t * slope (fun s => H (a + s)) t s =
      (deadweightLoss H a s - deadweightLoss H a t + t * (H (a + s) - H (a + t))) / (s - t) := by
    rw [slope_def_field, slope_def_field]
    field_simp
  rw [key, abs_div, div_le_iff₀ (abs_pos.mpr hne)]
  have h := aux_dwl_abs_increment_le hanti hs ht
  linarith [mul_comm |s - t| |H (a + s) - H (a + t)|]

/-- (Internal helper, not a book item.) -/
theorem aux_dwl_hasDerivAt_shift_iff (H : ℝ → ℝ) (a t k : ℝ) :
    HasDerivAt (fun s => H (a + s)) k t ↔ HasDerivAt H k (a + t) :=
  hasFDerivAt_comp_add_left a

open Filter Topology in
/-- (Internal helper, not a book item.) -/
theorem aux_dwl_eventually_subset {S : Set ℝ} {a t : ℝ}
    (hS : ∃ δ > 0, ∀ s, |s - t| < δ → Set.uIcc a (a + s) ⊆ S) :
    ∀ᶠ s in 𝓝 t, Set.uIcc a (a + s) ⊆ S := by
  obtain ⟨δ, hδ, h⟩ := hS
  filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
  exact h s (by rwa [Metric.mem_ball, Real.dist_eq] at hs)

open Filter Topology in
/-- (Internal helper, not a book item.) -/
theorem aux_dwl_hasDerivAt_of_hasDerivAt {H : ℝ → ℝ} {S : Set ℝ} (hanti : AntitoneOn H S)
    {a t k : ℝ} (hS : ∀ᶠ s in 𝓝 t, Set.uIcc a (a + s) ⊆ S) (hk : HasDerivAt H k (a + t)) :
    HasDerivAt (fun s => deadweightLoss H a s) (-(t * k)) t := by
  have hkS : HasDerivAt (fun s => H (a + s)) k t := (aux_dwl_hasDerivAt_shift_iff H a t k).2 hk
  have ht : Set.uIcc a (a + t) ⊆ S := hS.self_of_nhds
  have hd : Tendsto (fun s => |H (a + s) - H (a + t)|) (𝓝[≠] t) (𝓝 0) := by
    have h : Tendsto (fun s => |H (a + s) - H (a + t)|) (𝓝 t) (𝓝 |H (a + t) - H (a + t)|) :=
      (hkS.continuousAt.tendsto.sub tendsto_const_nhds).abs
    rw [sub_self, abs_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have he : Tendsto (fun s => slope (fun s => deadweightLoss H a s) t s +
      t * slope (fun s => H (a + s)) t s) (𝓝[≠] t) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hd
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hS, self_mem_nhdsWithin]
      with s hs (hst : s ≠ t)
    rw [Real.norm_eq_abs]
    exact aux_dwl_abs_slope_add_le hanti hst hs ht
  have hsl := (hasDerivAt_iff_tendsto_slope.1 hkS).const_mul t
  rw [hasDerivAt_iff_tendsto_slope]
  have h := he.sub hsl
  rw [zero_sub] at h
  refine h.congr' ?_
  filter_upwards with s
  ring

open Filter Topology in
/-- (Internal helper, not a book item.) -/
theorem aux_dwl_hasDerivAt_demand_of_hasDerivAt {H : ℝ → ℝ} {S : Set ℝ}
    (hanti : AntitoneOn H S) {a t D : ℝ} (ht0 : t ≠ 0)
    (hS : ∀ᶠ s in 𝓝 t, Set.uIcc a (a + s) ⊆ S)
    (hD : HasDerivAt (fun s => deadweightLoss H a s) D t) :
    HasDerivAt H (-D / t) (a + t) := by
  have ht : Set.uIcc a (a + t) ⊆ S := hS.self_of_nhds
  have htpos : 0 < |t| := abs_pos.mpr ht0
  have hnear : ∀ᶠ s in 𝓝 t, |s - t| < |t| / 2 := by
    filter_upwards [Metric.ball_mem_nhds t (half_pos htpos)] with s hs
    rwa [Metric.mem_ball, Real.dist_eq] at hs
  have hM : Tendsto (fun s => |deadweightLoss H a s - deadweightLoss H a t|) (𝓝[≠] t)
      (𝓝 0) := by
    have h : Tendsto (fun s => |deadweightLoss H a s - deadweightLoss H a t|) (𝓝 t)
        (𝓝 |deadweightLoss H a t - deadweightLoss H a t|) :=
      (hD.continuousAt.tendsto.sub tendsto_const_nhds).abs
    rw [sub_self, abs_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hd : Tendsto (fun s => |H (a + s) - H (a + t)|) (𝓝[≠] t) (𝓝 0) := by
    have h2 := hM.const_mul (2 / |t|)
    rw [mul_zero] at h2
    refine squeeze_zero' (Eventually.of_forall fun s => abs_nonneg _) ?_ h2
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hS,
      eventually_nhdsWithin_of_eventually_nhds hnear] with s hs hst
    have hb := aux_dwl_abs_increment_le hanti hs ht
    have htri := abs_sub
      (deadweightLoss H a s - deadweightLoss H a t + t * (H (a + s) - H (a + t)))
      (deadweightLoss H a s - deadweightLoss H a t)
    have e : deadweightLoss H a s - deadweightLoss H a t + t * (H (a + s) - H (a + t)) -
        (deadweightLoss H a s - deadweightLoss H a t) = t * (H (a + s) - H (a + t)) := by ring
    rw [e, abs_mul] at htri
    have hmul : |s - t| * |H (a + s) - H (a + t)| ≤ |t| / 2 * |H (a + s) - H (a + t)| :=
      mul_le_mul_of_nonneg_right hst.le (abs_nonneg _)
    rw [div_mul_eq_mul_div, le_div_iff₀ htpos]
    nlinarith
  have he : Tendsto (fun s => slope (fun s => deadweightLoss H a s) t s +
      t * slope (fun s => H (a + s)) t s) (𝓝[≠] t) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hd
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hS, self_mem_nhdsWithin]
      with s hs (hst : s ≠ t)
    rw [Real.norm_eq_abs]
    exact aux_dwl_abs_slope_add_le hanti hst hs ht
  have hsl := hasDerivAt_iff_tendsto_slope.1 hD
  have h := (he.sub hsl).div_const t
  have hkS : HasDerivAt (fun s => H (a + s)) ((0 - D) / t) t := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine h.congr' ?_
    filter_upwards with s
    field_simp
    ring
  rw [zero_sub] at hkS
  exact (aux_dwl_hasDerivAt_shift_iff H a t _).1 hkS

open Filter Topology in
/-- (Internal helper, not a book item.) -/
theorem aux_dwl_tendsto_add_nhdsGT (a : ℝ) :
    Tendsto (fun s : ℝ => a + s) (𝓝[>] 0) (𝓝[>] a) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun s : ℝ => a + s) (𝓝 0) (𝓝 (a + 0)) := tendsto_id.const_add a
    rw [add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    change a < a + s
    linarith

open Filter Topology in
/-- (Internal helper, not a book item.) -/
theorem aux_dwl_tendsto_add_nhdsLT (a : ℝ) :
    Tendsto (fun s : ℝ => a + s) (𝓝[<] 0) (𝓝[<] a) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun s : ℝ => a + s) (𝓝 0) (𝓝 (a + 0)) := tendsto_id.const_add a
    rw [add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
    change a + s < a
    linarith

open MeasureTheory in
/-- (Internal helper, not a book item.) -/
theorem aux_dwl_deadweightLoss_bounds_pos {H : ℝ → ℝ} {a s L : ℝ} (hs : 0 < s)
    (hanti : AntitoneOn H (Set.uIcc a (a + s))) (hL : ∀ r ∈ Set.Ioo a (a + s), H r ≤ L) :
    0 ≤ deadweightLoss H a s ∧ deadweightLoss H a s ≤ s * (L - H (a + s)) := by
  have hle : a ≤ a + s := by linarith
  have hint : IntervalIntegrable (fun r => H r - H (a + s)) volume a (a + s) :=
    hanti.intervalIntegrable.sub intervalIntegrable_const
  unfold deadweightLoss
  constructor
  · refine intervalIntegral.integral_nonneg hle fun r hr => ?_
    exact sub_nonneg.2 (hanti (Set.Icc_subset_uIcc hr) Set.right_mem_uIcc hr.2)
  · have h := intervalIntegral.integral_mono_on_of_le_Ioo hle hint
      (intervalIntegrable_const (c := L - H (a + s))) fun r hr => sub_le_sub_right (hL r hr) _
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h
    exact h

open MeasureTheory in
/-- (Internal helper, not a book item.) -/
theorem aux_dwl_deadweightLoss_bounds_neg {H : ℝ → ℝ} {a s L : ℝ} (hs : s < 0)
    (hanti : AntitoneOn H (Set.uIcc a (a + s))) (hL : ∀ r ∈ Set.Ioo (a + s) a, L ≤ H r) :
    0 ≤ deadweightLoss H a s ∧ deadweightLoss H a s ≤ s * (L - H (a + s)) := by
  have hle : a + s ≤ a := by linarith
  have hint : IntervalIntegrable (fun r => H r - H (a + s)) volume (a + s) a :=
    (hanti.intervalIntegrable.sub intervalIntegrable_const).symm
  unfold deadweightLoss
  rw [intervalIntegral.integral_symm]
  constructor
  · have h := intervalIntegral.integral_mono_on hle hint
      (intervalIntegrable_const (c := (0 : ℝ))) fun r hr =>
        sub_nonpos.2 (hanti Set.right_mem_uIcc (Set.Icc_subset_uIcc' hr) hr.1)
    rw [intervalIntegral.integral_const, smul_zero] at h
    linarith
  · have h := intervalIntegral.integral_mono_on_of_le_Ioo hle
      (intervalIntegrable_const (c := L - H (a + s))) hint fun r hr =>
        sub_le_sub_right (hL r hr) _
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    nlinarith

open Filter Topology in
/-- (Internal helper, not a book item.) -/
theorem aux_dwl_hasDerivAt_zero {H : ℝ → ℝ} {S : Set ℝ} (hanti : AntitoneOn H S) {a δ : ℝ}
    (hδ : 0 < δ) (hS : Set.Ioo (a - δ) (a + δ) ⊆ S) :
    HasDerivAt (fun s => deadweightLoss H a s) 0 0 := by
  have hA : AntitoneOn H (Set.Ioo (a - δ) (a + δ)) := hanti.mono hS
  have ha : a ∈ Set.Ioo (a - δ) (a + δ) := ⟨by linarith, by linarith⟩
  have hsub : ∀ s, -δ < s → s < δ → Set.uIcc a (a + s) ⊆ Set.Ioo (a - δ) (a + δ) := by
    intro s hs1 hs2 r hr
    rcases Set.mem_uIcc.1 hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hM0 : deadweightLoss H a 0 = 0 := by
    unfold deadweightLoss
    rw [add_zero, intervalIntegral.integral_same]
  have hslope : ∀ s, slope (fun s => deadweightLoss H a s) 0 s = deadweightLoss H a s / s := by
    intro s
    rw [slope_def_field]
    simp only [hM0, sub_zero]
  have hbddA : BddAbove (H '' Set.Ioo a (a + δ)) := by
    refine ⟨H a, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact hA ha ⟨by linarith [hr.1], hr.2⟩ hr.1.le
  have hR : Tendsto H (𝓝[>] a) (𝓝 (sSup (H '' Set.Ioo a (a + δ)))) :=
    (hA.mono (Set.Ioo_subset_Ioo_left (by linarith))).tendsto_nhdsWithin_Ioo_right
      (Set.nonempty_Ioo.2 (by linarith)) hbddA
  have hbddB : BddBelow (H '' Set.Ioo (a - δ) a) := by
    refine ⟨H a, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact hA ⟨hr.1, by linarith [hr.2]⟩ ha hr.2.le
  have hL : Tendsto H (𝓝[<] a) (𝓝 (sInf (H '' Set.Ioo (a - δ) a))) :=
    (hA.mono (Set.Ioo_subset_Ioo_right (by linarith))).tendsto_nhdsWithin_Ioo_left
      (Set.nonempty_Ioo.2 (by linarith)) hbddB
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · have hb : ∀ s ∈ Set.Ioo (-δ) 0, 0 ≤ deadweightLoss H a s ∧
        deadweightLoss H a s ≤ s * (sInf (H '' Set.Ioo (a - δ) a) - H (a + s)) := fun s hs =>
      aux_dwl_deadweightLoss_bounds_neg hs.2 (hA.mono (hsub s hs.1 (by linarith [hs.2])))
        fun r hr => csInf_le hbddB (Set.mem_image_of_mem H ⟨by linarith [hr.1, hs.1], hr.2⟩)
    have hlim : Tendsto (fun s => sInf (H '' Set.Ioo (a - δ) a) - H (a + s)) (𝓝[<] 0)
        (𝓝 0) := by
      have h := (tendsto_const_nhds (x := sInf (H '' Set.Ioo (a - δ) a))).sub
        (hL.comp (aux_dwl_tendsto_add_nhdsLT a))
      rw [sub_self] at h
      exact h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT (show -δ < 0 by linarith)] with s hs
      rw [hslope, le_div_iff_of_neg hs.2]
      linarith [(hb s hs).2]
    · filter_upwards [Ioo_mem_nhdsLT (show -δ < 0 by linarith)] with s hs
      rw [hslope]
      exact div_nonpos_of_nonneg_of_nonpos (hb s hs).1 hs.2.le
  · have hb : ∀ s ∈ Set.Ioo 0 δ, 0 ≤ deadweightLoss H a s ∧
        deadweightLoss H a s ≤ s * (sSup (H '' Set.Ioo a (a + δ)) - H (a + s)) := fun s hs =>
      aux_dwl_deadweightLoss_bounds_pos hs.1 (hA.mono (hsub s (by linarith [hs.1]) hs.2))
        fun r hr => le_csSup hbddA (Set.mem_image_of_mem H ⟨hr.1, by linarith [hr.2, hs.2]⟩)
    have hlim : Tendsto (fun s => sSup (H '' Set.Ioo a (a + δ)) - H (a + s)) (𝓝[>] 0)
        (𝓝 0) := by
      have h := (tendsto_const_nhds (x := sSup (H '' Set.Ioo a (a + δ)))).sub
        (hR.comp (aux_dwl_tendsto_add_nhdsGT a))
      rw [sub_self] at h
      exact h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
      rw [hslope]
      exact div_nonneg (hb s hs).1 hs.1.le
    · filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
      rw [hslope, div_le_iff₀ hs.1]
      linarith [(hb s hs).2]

open Filter Topology in
/-- (Internal helper, not a book item.) -/
theorem aux_dwl_hasDerivAt_deadweightLoss_iff {H : ℝ → ℝ} {S : Set ℝ} (hanti : AntitoneOn H S)
    {a t D : ℝ} (hS : ∃ δ > 0, ∀ s, |s - t| < δ → Set.uIcc a (a + s) ⊆ S) :
    HasDerivAt (fun s => deadweightLoss H a s) D t ↔ IsDeadweightLossDerivative H a t D := by
  have hSe := aux_dwl_eventually_subset hS
  by_cases ht : t = 0
  · subst ht
    obtain ⟨δ, hδ, h⟩ := hS
    have hIoo : Set.Ioo (a - δ) (a + δ) ⊆ S := by
      intro r hr
      have hr' : |(r - a) - 0| < δ := by
        rw [sub_zero, abs_lt]
        constructor <;> linarith [hr.1, hr.2]
      have hmem : r ∈ Set.uIcc a (a + (r - a)) := by
        rw [add_sub_cancel]
        exact Set.right_mem_uIcc
      exact h (r - a) hr' hmem
    have h0 := aux_dwl_hasDerivAt_zero hanti hδ hIoo
    constructor
    · intro hD
      exact Or.inl ⟨rfl, hD.unique h0⟩
    · rintro (⟨-, rfl⟩ | ⟨k, -, rfl⟩)
      · exact h0
      · rw [zero_mul, neg_zero]
        exact h0
  · constructor
    · intro hD
      refine Or.inr ⟨-D / t, aux_dwl_hasDerivAt_demand_of_hasDerivAt hanti ht hSe hD, ?_⟩
      field_simp
    · rintro (⟨rfl, -⟩ | ⟨k, hk, rfl⟩)
      · exact absurd rfl ht
      · exact aux_dwl_hasDerivAt_of_hasDerivAt hanti hSe hk

/-- **The derivative of the deficit measure in the tax** — the deficit half of sub-target `T1`
of `MIT5-P1`: the real `D` is the derivative at the tax `t` of the deficit display's last member,
at the level `u0`, exactly when the answer form `IsDeadweightLossDerivative` holds.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS5.md`, entry
`MIT5-P1-T1`; the elections of this rendering are disclosed at that entry's `n`, `t`, `h0`,
`hh0` and `— (conclusion) —` rows. -/
theorem hasDerivAt_deadweightLoss_iff {n : ℕ}
    (u : ↥(Rubinstein.Lecture04.nonnegOrthant (n + 1)) → ℝ)
    (w : ℝ) (hw : 0 < w)
    (p0 : Fin (n + 1) → ℝ) (hp0 : ∀ k, 0 < p0 k)
    (t : ℝ) (ht : 0 < p0 0 + t)
    (u0 : ℝ) (hu0 : IsGreatest (u '' Rubinstein.Lecture05.budgetSet p0 w) u0)
    (hu0z : u ⟨0, fun _ => le_refl 0⟩ < u0)
    (h0 : ℝ → ↥(Rubinstein.Lecture04.nonnegOrthant (n + 1)))
    (hh0 : ∃ δ > 0, ∀ s, |s - t| < δ → ∀ r ∈ Set.uIcc (p0 0) (p0 0 + s),
      IsHicksianDemand u (Function.update p0 0 r) u0 (h0 r))
    (D : ℝ) :
    HasDerivAt (fun s => deadweightLoss (fun r => (h0 r).val 0) (p0 0) s) D t ↔
      IsDeadweightLossDerivative (fun r => (h0 r).val 0) (p0 0) t D := by
  exact aux_dwl_hasDerivAt_deadweightLoss_iff
    (aux_dwl_antitoneOn_hicksian u p0 u0 h0
      {r | IsHicksianDemand u (Function.update p0 0 r) u0 (h0 r)} fun _ hr => hr) hh0

/-- **The solutions of the utility maximization problem**: `x` solves the problem at prices `p`
and wealth `w` when `x` lies in the budget set `Rubinstein.Lecture05.budgetSet p w` and `u x` is
the greatest value of `u` on that set (Mathlib's `IsMaxOn`). Printed text:
`ledger/exam-reference/MIT14121-PS5.md`, entry `MIT5-P1-T1-dwl`, the `— (definiens) —` row for
`IsWalrasianDemand`. -/
def IsWalrasianDemand {L : ℕ} (u : ↥(Rubinstein.Lecture04.nonnegOrthant L) → ℝ)
    (p : Fin L → ℝ) (w : ℝ) (x : ↥(Rubinstein.Lecture04.nonnegOrthant L)) : Prop :=
  x ∈ Rubinstein.Lecture05.budgetSet p w ∧ IsMaxOn u (Rubinstein.Lecture05.budgetSet p w) x

/-- **The answer form `F` of the deadweight loss of the tax**, at the good-1 coordinate `X₁` of
the Walrasian bundle and the expenditure `E`, each a function of the tax, the tax `t` and the real
`D`: `E` has a derivative `b` at `t`, and either `X₁` has a derivative `k` at `t` and
`D = -X₁ t - t * k - b`, or `t = 0`, `X₁` tends to `ℓ` at `0` along the nonzero taxes and
`D = -ℓ - b`.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the source's.

Printed text: `ledger/exam-reference/MIT14121-PS5.md`, entry `MIT5-P1-T1-dwl`, the
`— (answer form F) —` row. -/
def IsTaxDeadweightLossDerivative (X₁ E : ℝ → ℝ) (t D : ℝ) : Prop :=
  ∃ b : ℝ, HasDerivAt E b t ∧
    ((∃ k : ℝ, HasDerivAt X₁ k t ∧ D = -X₁ t - t * k - b) ∨
      (t = 0 ∧ ∃ ℓ : ℝ, Filter.Tendsto X₁ (nhdsWithin 0 {0}ᶜ) (nhds ℓ) ∧ D = -ℓ - b))

open Filter Topology in
/-- (Internal helper, not a book item.) -/
theorem aux_dwl_hasDerivAt_mul_self_zero_iff (f : ℝ → ℝ) (ℓ : ℝ) :
    HasDerivAt (fun s => s * f s) ℓ 0 ↔ Tendsto f (𝓝[≠] 0) (𝓝 ℓ) := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine tendsto_congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
  rw [slope_def_field]
  field_simp
  ring

open Filter Topology in
/-- (Internal helper, not a book item.) -/
theorem aux_dwl_hasDerivAt_mul_self_iff (f : ℝ → ℝ) {t : ℝ} (ht : t ≠ 0) (c : ℝ) :
    HasDerivAt (fun s => s * f s) c t ↔ ∃ k : ℝ, HasDerivAt f k t ∧ c = f t + t * k := by
  constructor
  · intro hT
    have hd : DifferentiableAt ℝ f t := by
      have h1 : DifferentiableAt ℝ (fun s => s * f s * s⁻¹) t :=
        hT.differentiableAt.mul (differentiableAt_inv ht)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [eventually_ne_nhds ht] with s hs
      field_simp
    have hk : HasDerivAt f (deriv f t) t := hd.hasDerivAt
    have hT' : HasDerivAt (fun s => s * f s) (1 * f t + t * deriv f t) t :=
      (hasDerivAt_id t).mul hk
    refine ⟨deriv f t, hk, ?_⟩
    rw [hT.unique hT', one_mul]
  · rintro ⟨k, hk, rfl⟩
    have hT' : HasDerivAt (fun s => s * f s) (1 * f t + t * k) t := (hasDerivAt_id t).mul hk
    rwa [one_mul] at hT'

open Filter Topology in
/-- (Internal helper, not a book item.) -/
theorem aux_dwl_hasDerivAt_tax_iff_of_differentiableAt (X₁ E : ℝ → ℝ) (w t D : ℝ)
    (hEd : DifferentiableAt ℝ E t) :
    HasDerivAt (fun s => w - s * X₁ s - E s) D t ↔ IsTaxDeadweightLossDerivative X₁ E t D := by
  have hE : HasDerivAt E (deriv E t) t := hEd.hasDerivAt
  have hsplit : HasDerivAt (fun s => w - s * X₁ s - E s) D t ↔
      HasDerivAt (fun s => s * X₁ s) (-D - deriv E t) t := by
    constructor
    · intro hP
      have h1 : HasDerivAt (fun s => w - (w - s * X₁ s - E s) - E s) (0 - D - deriv E t) t :=
        ((hasDerivAt_const t w).sub hP).sub hE
      have h2 : (fun s => w - (w - s * X₁ s - E s) - E s) = fun s => s * X₁ s := by
        funext s
        ring
      rw [h2, zero_sub] at h1
      exact h1
    · intro hT
      have h1 : HasDerivAt (fun s => w - s * X₁ s - E s) (0 - (-D - deriv E t) - deriv E t) t :=
        ((hasDerivAt_const t w).sub hT).sub hE
      exact h1.congr_deriv (by ring)
  rw [hsplit]
  constructor
  · intro hT
    refine ⟨deriv E t, hE, ?_⟩
    by_cases ht : t = 0
    · subst ht
      exact Or.inr ⟨rfl, -D - deriv E 0, (aux_dwl_hasDerivAt_mul_self_zero_iff X₁ _).1 hT,
        by ring⟩
    · obtain ⟨k, hk, hc⟩ := (aux_dwl_hasDerivAt_mul_self_iff X₁ ht _).1 hT
      exact Or.inl ⟨k, hk, by linarith⟩
  · rintro ⟨b, hb, h | ⟨rfl, ℓ, hl, hD⟩⟩
    · obtain ⟨k, hk, hD⟩ := h
      have hbE : b = deriv E t := hb.unique hE
      by_cases ht : t = 0
      · subst ht
        have hT : HasDerivAt (fun s => s * X₁ s) (1 * X₁ 0 + 0 * k) 0 := (hasDerivAt_id 0).mul hk
        exact hT.congr_deriv (by rw [hD, hbE]; ring)
      · exact (aux_dwl_hasDerivAt_mul_self_iff X₁ ht _).2 ⟨k, hk, by rw [hD, hbE]; ring⟩
    · have hbE : b = deriv E 0 := hb.unique hE
      exact ((aux_dwl_hasDerivAt_mul_self_zero_iff X₁ _).2 hl).congr_deriv
        (by rw [hD, hbE]; ring)

open Filter Topology in
/-- (Internal helper, not a book item.) -/
theorem aux_dwl_differentiableAt_expenditure {n : ℕ}
    (u : ↥(Rubinstein.Lecture04.nonnegOrthant (n + 1)) → ℝ)
    (p0 : Fin (n + 1) → ℝ) (t : ℝ) (X : ℝ → ↥(Rubinstein.Lecture04.nonnegOrthant (n + 1)))
    (hvDiff : DifferentiableAt ℝ (fun s => u (X s)) t) (E : ℝ → ℝ)
    (hE : ∃ δ > 0, ∀ s, |s - t| < δ →
      IsLeast ((fun x : ↥(Rubinstein.Lecture04.nonnegOrthant (n + 1)) => ∑ k, p0 k * x.val k) ''
        {x | u (X s) ≤ u x}) (E s))
    (heDiff : ∃ e0 : ℝ → ℝ, (∃ δ > 0, ∀ ū, |ū - u (X t)| < δ →
      IsLeast ((fun x : ↥(Rubinstein.Lecture04.nonnegOrthant (n + 1)) => ∑ k, p0 k * x.val k) ''
        {x | ū ≤ u x}) (e0 ū)) ∧ DifferentiableAt ℝ e0 (u (X t))) :
    DifferentiableAt ℝ E t := by
  obtain ⟨δ₂, hδ₂, hE'⟩ := hE
  obtain ⟨e0, ⟨δ₃, hδ₃, he0⟩, he0d⟩ := heDiff
  have h1 : ∀ᶠ s in 𝓝 t, |u (X s) - u (X t)| < δ₃ := by
    filter_upwards [hvDiff.continuousAt.eventually (Metric.ball_mem_nhds (u (X t)) hδ₃)]
      with s hs
    rwa [Real.dist_eq] at hs
  have h2 : ∀ᶠ s in 𝓝 t, |s - t| < δ₂ := by
    filter_upwards [Metric.ball_mem_nhds t hδ₂] with s hs
    rwa [Metric.mem_ball, Real.dist_eq] at hs
  have hev : E =ᶠ[𝓝 t] fun s => e0 (u (X s)) := by
    filter_upwards [h1, h2] with s hs1 hs2
    exact (hE' s hs2).unique (he0 _ hs1)
  exact (DifferentiableAt.comp t he0d hvDiff).congr_of_eventuallyEq hev

/-- **The derivative of the deadweight loss of the tax** — the deadweight-loss half of sub-target
`T1` of `MIT5-P1`: the real `D` is the derivative at the tax `t` of the deadweight loss of the
tax, `w - s * (X s).val 0 - E s` at each tax `s`, exactly when the answer form
`IsTaxDeadweightLossDerivative` holds.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS5.md`, entry
`MIT5-P1-T1-dwl`; the elections of this rendering are disclosed at that entry's `n`, `t`, `X`,
`hX`, `hvDiff` and `heDiff` rows. -/
theorem hasDerivAt_taxDeadweightLoss_iff {n : ℕ}
    (u : ↥(Rubinstein.Lecture04.nonnegOrthant (n + 1)) → ℝ)
    (w : ℝ) (hw : 0 < w)
    (p0 : Fin (n + 1) → ℝ) (hp0 : ∀ k, 0 < p0 k)
    (t : ℝ) (ht : 0 < p0 0 + t)
    (X : ℝ → ↥(Rubinstein.Lecture04.nonnegOrthant (n + 1)))
    (hX : ∃ δ > 0, ∀ s, |s - t| < δ →
      IsWalrasianDemand u (Function.update p0 0 (p0 0 + s)) w (X s))
    (hXz : ∃ δ > 0, ∀ s, |s - t| < δ → u ⟨0, fun _ => le_refl 0⟩ < u (X s))
    (hvDiff : DifferentiableAt ℝ (fun s => u (X s)) t)
    (E : ℝ → ℝ)
    (hE : ∃ δ > 0, ∀ s, |s - t| < δ →
      IsLeast ((fun x : ↥(Rubinstein.Lecture04.nonnegOrthant (n + 1)) => ∑ k, p0 k * x.val k) ''
        {x | u (X s) ≤ u x}) (E s))
    (heDiff : ∃ e0 : ℝ → ℝ, (∃ δ > 0, ∀ ū, |ū - u (X t)| < δ →
      IsLeast ((fun x : ↥(Rubinstein.Lecture04.nonnegOrthant (n + 1)) => ∑ k, p0 k * x.val k) ''
        {x | ū ≤ u x}) (e0 ū)) ∧ DifferentiableAt ℝ e0 (u (X t)))
    (D : ℝ) :
    HasDerivAt (fun s => w - s * (X s).val 0 - E s) D t ↔
      IsTaxDeadweightLossDerivative (fun s => (X s).val 0) E t D := by
  exact aux_dwl_hasDerivAt_tax_iff_of_differentiableAt (fun s => (X s).val 0) E w t D
    (aux_dwl_differentiableAt_expenditure u p0 t X hvDiff E hE heDiff)

end Exams.MIT14121.PS5
