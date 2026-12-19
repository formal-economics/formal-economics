import Papers.Myerson1981.Order

/-! Sharp loss, a finite failure horizon and the exact sign criterion. -/
namespace Papers.Myerson1981.Grid
noncomputable section
open Finset
variable (g : Grid)
variable {w d : Row}

theorem scoreLe (B : g.Block 0 w d) (i : ℕ) (hi : i ≤ g.m) : w i ≤ g.v i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases (B.pos i (Nat.zero_le _) hi).eq_or_lt with z|l
    · have e := B.eqn i (Nat.zero_le _) hi
      rw [← z] at e
      have bound : (1-g.F (i+1))*g.v i ≤ g.R (i+1)+d (i+1) := by
        rcases hi.eq_or_lt with rfl|a
        · simp [R,g.right,B.stop]
        · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
            (g.strict i (i+1) (by omega) a).le (sub_nonneg.mpr (g.cdf _ (by omega)).2))
            (B.pos _ (Nat.zero_le _) a)
      apply le_of_mul_le_mul_left _ (g.mass i hi)
      rw [e,p,R]; linarith
    · cases i with
      | zero => simp [B.start] at l
      | succ i =>
        rw [← B.flat i (Nat.zero_le _) hi l]
        exact (ih _ (by omega : i < i+1) (by omega)).trans (g.strict i (i+1) (by omega) hi).le

theorem topScore (B : g.Block 0 w d) : w g.m = g.v g.m := by
  apply le_antisymm (g.scoreLe B _ le_rfl)
  apply le_of_mul_le_mul_left _ (g.mass g.m le_rfl)
  rw [B.eqn _ (Nat.zero_le _) le_rfl,p,R,R,B.stop,g.right]
  linarith [B.pos g.m (Nat.zero_le _) le_rfl]

def gap (n : ℕ) (s : Row) := g.spa n - g.value n s
def rent (n : ℕ) (s : Row) := g.high n g.v - g.high n (fun i => max 0 (s i))

theorem gapIdentity (n : ℕ) (s : Row) :
    g.gap n s = g.rent n s - g.exposure n := by
  unfold gap rent value
  rw [g.runnerUp,g.maximum n (fun i => max 0 (s i))]; ring

theorem failure (n : ℕ) (s : Row) :
    g.spa n < g.value n s ↔ g.rent n s < g.exposure n := by
  rw [← sub_neg,← gap,g.gapIdentity,sub_neg]

theorem rentBounds (n : ℕ) (B : g.Block 0 w d) (k : ℕ) (hm : g.m = k + 1) :
    0 ≤ g.rent n w ∧ g.rent n w ≤ g.v k*g.F g.m^n := by
  unfold rent
  rw [← g.maximum,← g.maximum,← g.E_sub,← g.topCDF n g.m (by omega) (by omega),← g.E_mul]
  have h (b : Profile) (hb : g.good n b) :
      0 ≤ g.v (top n b)-max 0 (w (top n b)) ∧
      g.v (top n b)-max 0 (w (top n b)) ≤ g.v k*below g.m (top n b) := by
    have l := g.bounded hb
    have nn := g.base.trans (g.valMono _ _ (Nat.zero_le _) l)
    constructor
    · exact sub_nonneg.mpr (max_le nn (g.scoreLe B _ l))
    · rcases l.eq_or_lt with e|a
      · rw [e,g.topScore B,below,if_neg (lt_irrefl _)]
        rw [e] at nn
        simp [max_eq_right nn]
      · rw [below,if_pos a,mul_one]
        exact sub_le_self _ (le_max_left _ _) |>.trans (g.valMono _ _ (by omega) (by omega))
  constructor
  · exact (g.E_const n 0).symm.le.trans (g.E_mono n (fun b hb => (h b hb).1))
  · exact g.E_mono n (fun b hb => (h b hb).2)

def mode (n : ℕ) : ℝ := n / (n+1 : ℝ)

theorem taxPeak (n : ℕ) (hn : 0 < n) (z : ℝ) (hz : 0 ≤ z) :
    tax n z ≤ mode n^(n+1) := by
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have mp : 0 < mode n := by unfold mode; positivity
  rcases hz.eq_or_lt with e|l
  · rw [← e,tax,zero_pow hn.ne',mul_zero]; positivity
  have a := one_add_mul_le_pow (show -2 ≤ mode n/z-1 by
    linarith [div_pos mp l]) n
  rw [add_sub_cancel,div_pow,le_div_iff₀ (pow_pos l n)] at a
  have id : ((n : ℝ)+1)*mode n = n := mul_div_cancel₀ _ (by positivity)
  have c : (n : ℝ)*(1-z) ≤ (1+n*(mode n/z-1))*mode n := by
    apply le_of_mul_le_mul_right _ l
    field_simp
    nlinarith only [mul_nonneg np.le (sq_nonneg (z-mode n)),congrArg (· * z) id]
  rw [tax,pow_succ]
  exact (mul_le_mul_of_nonneg_right c (pow_nonneg l.le n)).trans
    (by convert mul_le_mul_of_nonneg_right a mp.le using 1; ring)

theorem exposureBound (n : ℕ) (hn : 0 < n) :
    g.exposure n ≤ (g.v g.m-g.v 0)*mode n^(n+1) := by
  rw [← sum_range_sub g.v g.m,sum_mul]
  apply sum_le_sum
  intro i hi
  have l := mem_range.mp hi
  exact mul_le_mul_of_nonneg_left (taxPeak n hn _ (g.cdf _ (by omega)).1)
    (sub_nonneg.mpr (g.strict _ _ (by omega) l).le)

theorem sharpBound (n : ℕ) (hn : 0 < n) (B : g.Block 0 w d) :
    -(g.v g.m-g.v 0)*mode n^(n+1) ≤ g.gap n w := by
  rw [g.gapIdentity]
  have nn : 0 ≤ g.rent n w := by
    cases h : g.m with
    | zero =>
      have e := g.topScore B
      rw [h] at e
      simp [rent,high,h,e,max_eq_right g.base]
    | succ k => exact (g.rentBounds n B k h).1
  linarith [g.exposureBound n hn]

theorem upper (n : ℕ) (B : g.Block 0 w d) (k : ℕ) (hm : g.m = k + 1) :
    g.gap n w ≤ (g.v k - (n : ℝ)*(1-g.F g.m)*(g.v g.m-g.v k))*g.F g.m^n := by
  have e : (g.v (k+1)-g.v k)*tax n (g.F (k+1)) ≤ g.exposure n := by
    apply single_le_sum _ (show k ∈ range g.m by simp [hm])
    intro i hi
    have l := mem_range.mp hi
    have c := g.cdf (i+1) (by omega)
    exact mul_nonneg (sub_nonneg.mpr (g.strict i (i+1) (by omega) l).le)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr c.2)) (pow_nonneg c.1 _))
  rw [tax,← hm] at e
  rw [g.gapIdentity]
  linarith [(g.rentBounds n B k hm).2]

theorem eventual (n : ℕ) (B : g.Block 0 w d) (k : ℕ) (hm : g.m = k + 1)
    (h : g.v k < (n : ℝ) * (1 - g.F g.m) * (g.v g.m - g.v k)) : g.spa n < g.value n w := by
  have pos : 0 < g.F g.m := by rw [← g.left]; exact g.full _ _ (by omega) (by omega)
  exact sub_neg.mp ((g.upper n B k hm).trans_lt (mul_neg_of_neg_of_pos
    (sub_neg.mpr h) (pow_pos pos n)))

end

end Papers.Myerson1981.Grid
