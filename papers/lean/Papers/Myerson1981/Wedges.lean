import Papers.Myerson1981.Competition

/-! Distinguishing grid price slack from the return to pooling. -/
namespace Papers.Myerson1981.Grid
noncomputable section
open Finset
variable (g : Grid)
def slope : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | r+1, a, b => b^r + a*slope r a b

theorem secant (r : ℕ) (a b : ℝ) : (b-a)*slope r a b = b^r-a^r := by
  induction r with
  | zero => simp [slope]
  | succ r ih =>
    rw [slope,pow_succ,pow_succ]
    linarith only [congrArg (a * ·) ih]

theorem ends (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (h : a ≤ b) :
    (n+1 : ℝ)*a^n ≤ slope (n+1) a b ∧ slope (n+1) a b ≤ (n+1 : ℝ)*b^n := by
  induction n with
  | zero => simp [slope]
  | succ n ih =>
    have p : 0 ≤ (n+1 : ℝ)*b^n := by have := ha.trans h; positivity
    have u := mul_le_mul_of_nonneg_left ih.1 ha
    have v := (mul_le_mul_of_nonneg_left ih.2 ha).trans (mul_le_mul_of_nonneg_right h p)
    rw [slope]
    push_cast
    have lt := pow_le_pow_left₀ ha h (n+1)
    rw [pow_succ,pow_succ] at lt ⊢
    constructor <;> linarith

def weight (n i : ℕ) := slope (n+1) (g.F i) (g.F (i+1))

theorem weights (n : ℕ) (i : ℕ) (hi : i ≤ g.m) :
    (n+1 : ℝ)*g.F i^n ≤ g.weight n i ∧ g.weight n i ≤ (n+1 : ℝ)*g.F (i+1)^n :=
  ends _ _ _ (g.cdf i (by omega)).1 (g.full i (i+1) (by omega) (by omega)).le

theorem density (n : ℕ) (x : Row) :
    g.high (n+1) x = g.avg (fun i => x i*g.weight n i) := by
  have e : g.avg (fun i => x i*g.weight n i) =
      ∑ i ∈ range (g.m+1), (-g.F i^(n+1) - -g.F (i+1)^(n+1))*x i := by
    apply sum_congr rfl; intro i _
    dsimp only [weight,p]
    rw [mul_comm (x i),← mul_assoc,secant]; ring
  rw [e,parts (fun i => -g.F i^(n+1))]
  simp [high,g.left,g.right,sum_neg_distrib,mul_comm]; ring

theorem poolingGain (n : ℕ) {w d : Row} (B : g.Block 0 w d) :
    g.high (n+1) w - g.high (n+1) g.raw = g.pool d (g.weight n) ∧
    0 ≤ g.pool d (g.weight n) := by
  constructor
  · rw [density,density]
    linarith [g.account B (g.weight n) (fun _ => 0),g.payment (g.weight n) (fun _ => 0)]
  · apply sum_nonneg
    intro i hi
    have l := mem_range.mp hi
    exact mul_nonneg (B.pos _ (Nat.zero_le _) l)
      (sub_nonneg.mpr ((g.weights n i (by omega)).2.trans (g.weights n (i+1) l).1))

def priceLoss (n : ℕ) := ∑ i ∈ range g.m, (g.v (i+1)-g.v i)*(1-g.F (i+1))*
    ((n+1 : ℝ)*g.F (i+1)^n-g.weight n i)

theorem rawGap (n : ℕ) :
    g.high (n+1) g.v - g.high (n+1) g.raw =
    ∑ i ∈ range g.m, (g.v (i+1)-g.v i)*(1-g.F (i+1))*g.weight n i := by
  rw [density,density,avg,avg,← sum_sub_distrib,sum_range_succ]
  have eq (i : ℕ) (hi : i ≤ g.m) :
      g.p i*(g.v i*g.weight n i) - g.p i*(g.raw i*g.weight n i) =
      (g.v (i+1)-g.v i)*(1-g.F (i+1))*g.weight n i := by
    rw [← mul_assoc,← mul_assoc,raw,mul_div_cancel₀ _ (g.mass i hi).ne',R,R,p]; ring
  rw [eq g.m le_rfl,g.right,sub_self,mul_zero,zero_mul,add_zero]
  exact sum_congr rfl fun i hi => eq i (mem_range.mp hi).le

theorem gridSlack (n : ℕ) :
    g.high (n+1) g.raw - g.spa n = g.priceLoss n ∧ 0 ≤ g.priceLoss n := by
  constructor
  · have e : g.high (n+1) g.v - g.high n g.v + g.exposure n =
        g.priceLoss n + (g.high (n+1) g.v - g.high (n+1) g.raw) := by
      rw [g.rawGap]
      unfold high exposure priceLoss
      rw [sub_sub_sub_cancel_left,← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl; intro i _
      unfold tax; ring
    rw [g.runnerUp]; linarith
  · apply sum_nonneg
    intro i hi
    have l := mem_range.mp hi
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (g.strict i (i+1) (by omega) l).le)
      (sub_nonneg.mpr (g.cdf _ (by omega)).2)) (sub_nonneg.mpr (g.weights n i (by omega)).2)

theorem separation (n : ℕ) {w d : Row} (B : g.Block 0 w d) :
    g.gap n w = (g.high (n+1) w - g.value n w) -
      g.priceLoss n - g.pool d (g.weight n) ∧
    (g.spa n < g.value n w ↔ g.high (n+1) w - g.value n w <
      g.priceLoss n + g.pool d (g.weight n)) := by
  unfold gap
  have a := (g.gridSlack n).1
  have b := (g.poolingGain n B).1
  refine ⟨by linarith,?_⟩
  constructor <;> intro <;> linarith


/-- The intermediate term charges the smallest winning value for the highest-bid
allocation, even when the raw score does not preserve the value order. -/
theorem highestBid {n : ℕ} (hn : 0 < n) :
    g.feasible n (give n g.v) ∧ g.DSIC n (give n g.v) (g.charge n g.v) ∧
    g.revenue n (g.charge n g.v) = g.high n g.raw := by
  have H : g.Ranking g.v (fun _ => 0) g.v :=
    ⟨g.valMono,fun _ _ => Iff.rfl,fun _ _ _ _ h => h,by simp⟩
  have one (b : Profile) (hb : g.good n b) : (∑ j ∈ range n, give n g.v b j) = 1 := by
    rw [(g.allocation hn H b hb).1,if_pos (g.base.trans
      (g.valMono 0 _ (Nat.zero_le _) (g.bounded hb)))]
  refine ⟨?_,?_,?_⟩
  · intro b hb
    refine ⟨?_,(one b hb).le⟩
    intro j _; unfold give; split <;> norm_num
  · intro j _ b _
    exact ⟨(g.criticalMenu n g.valMono b j).1,(g.criticalMenu n g.valMono b j).2.1⟩
  · calc
      _ = g.surplus n (give n g.v) g.raw := by
        rw [expected,scores]
        apply sum_congr rfl
        intro j _
        unfold interim
        simp only [← E_mul]
        rw [← commute,← commute]
        exact g.E_eq n fun b _ => g.equivalence (g.criticalMenu n g.valMono b j).2.2
      _ = g.high n g.raw := by
        rw [← g.maximum]
        apply g.E_eq
        intro b hb
        calc
          _ = ∑ j ∈ range n, g.raw (top n b)*give n g.v b j := by
            apply sum_congr rfl
            intro j hj
            by_cases h : wins n g.v b j
            · obtain ⟨a,ha,ea⟩ := attained n b hn
              have eq := h.2.1 a ha
              rw [ea] at eq
              have same := (dominates n b j (mem_range.mp hj)).eq_or_lt.resolve_right
                (fun l => (not_lt.mpr eq) (g.strict _ _ l (g.bounded hb)))
              rw [same]
            · simp [give,h]
          _ = _ := by rw [← mul_sum,one b hb,mul_one]

end

end Papers.Myerson1981.Grid
