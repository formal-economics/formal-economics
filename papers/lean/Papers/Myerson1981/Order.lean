import Papers.Myerson1981.Auction

/-! Exact order-statistic distributions with ties, via insertion. -/
namespace Papers.Myerson1981.Grid
noncomputable section
open Finset
variable (g : Grid)
open Function

def second : ℕ → Profile → ℕ
  | 0, _ => 0
  | n+1, b => max (second n b) (min (top n b) (b n))

theorem unchanged (n : ℕ) (b : Profile) (j i : ℕ) (h : n ≤ j) :
    top n (update b j i) = top n b ∧ second n (update b j i) = second n b := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,c⟩ := ih (by omega)
    simp [top,second,a,c,update_of_ne (by omega : n ≠ j)]

theorem ordered (n : ℕ) (b : Profile) : second n b ≤ top n b := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [second,top]
    exact max_le (le_max_of_le_left ih) (le_max_of_le_right (min_le_right _ _))

def below (k i : ℕ) : ℝ := if i < k then 1 else 0

theorem cumulative (k : ℕ) (hk : k ≤ g.m + 1) : g.avg (below k) = g.F k := by
  unfold avg below
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  have eq : (range (g.m+1)).filter (fun i => i < k) = range k := by
    ext; simp; omega
  rw [eq,show g.p = (fun i => g.F (i+1)-g.F i) from rfl,
    sum_range_sub,left,sub_zero]

theorem avgCases (k : ℕ) (hk : k ≤ g.m + 1) (a b : ℝ) :
    g.avg (fun i => if i < k then a else b) = g.F k*a + (1-g.F k)*b := by
  rw [← g.cumulative k hk]
  have helper : g.avg (fun i => if i < k then a else b) =
      g.avg (below k)*(a-b)+g.avg (fun _ => b) := by
    unfold avg
    rw [sum_mul,← sum_add_distrib]
    apply sum_congr rfl; intro i _
    dsimp only [below]; split <;> ring
  rw [helper,avg_const]; ring

theorem topCDF (n k : ℕ) (kp : 0 < k) (hk : k ≤ g.m + 1) :
    g.E n (fun b => below k (top n b)) = g.F k ^ n := by
  induction n with
  | zero => simp [E,top,below,kp]
  | succ n ih =>
    have e (i : ℕ) (b : Profile) :
        below k (top (n+1) (update b n i)) = if i < k then below k (top n b) else 0 := by
      rw [top,(unchanged n b n i le_rfl).1,update_self]
      by_cases h : i < k <;> simp [below,h]
    rw [E]
    simp only [e]
    have a (i : ℕ) : g.E n (fun b => if i < k then below k (top n b) else 0) =
        if i < k then g.F k^n else 0 := by
      by_cases h : i < k <;> simp [h,ih,E_const]
    simp only [a,avgCases _ _ hk,pow_succ]; ring

theorem secondCDF (n k : ℕ) (kp : 0 < k) (hk : k ≤ g.m + 1) :
    g.E (n+1) (fun b => below k (second (n+1) b)) =
      g.F k^(n+1) + (n+1 : ℝ)*(1-g.F k)*g.F k^n := by
  have recStep (r : ℕ) :
      g.E (r+1) (fun b => below k (second (r+1) b)) =
      g.F k*g.E r (fun b => below k (second r b)) + (1-g.F k)*g.F k^r := by
    rw [E,← g.avgCases k hk]
    apply congrArg g.avg; funext i
    by_cases h : i < k
    · rw [if_pos h]
      apply g.E_eq
      intro b _
      rw [second,(unchanged r b r i le_rfl).1,(unchanged r b r i le_rfl).2,update_self]
      simp [below,h]
    · rw [if_neg h,← g.topCDF r k kp hk]
      apply g.E_eq
      intro b _
      rw [second,(unchanged r b r i le_rfl).1,(unchanged r b r i le_rfl).2,update_self]
      simp [below,h,and_iff_right_of_imp
        (fun l : top r b < k => (ordered r b).trans_lt l)]
  induction n with
  | zero => rw [recStep]; simp [E,second,below,kp]
  | succ n ih => rw [recStep,ih]; push_cast; ring

theorem expand (x : Row) (m j : ℕ) (hj : j ≤ m) :
    x j = x m - ∑ i ∈ range m, (x (i+1)-x i)*below (i+1) j := by
  induction m with
  | zero => simp [show j = 0 by omega]
  | succ m ih =>
    by_cases h : j ≤ m
    · rw [sum_range_succ,ih h,below,if_pos (by omega : j < m+1)]; ring
    · have l : j = m+1 := by omega
      rw [sum_eq_zero (fun i hi => by
        have a := mem_range.mp hi
        rw [below,if_neg (by omega : ¬j < i+1),mul_zero]),l,sub_zero]

theorem integral (n : ℕ) (x : Row) (f : Profile → ℕ) (h : ∀ b, g.good n b → f b ≤ g.m) :
    g.E n (fun b => x (f b)) = x g.m -
      ∑ i ∈ range g.m, (x (i+1)-x i)*g.E n (fun b => below (i+1) (f b)) := by
  refine (g.E_eq n (fun b hb => expand x g.m (f b) (h b hb))).trans ?_
  simp only [E_sub,E_const,E_sum,E_mul]

def high (n : ℕ) (x : Row) := x g.m -
  ∑ i ∈ range g.m, (x (i+1)-x i)*g.F (i+1)^n

theorem maximum (n : ℕ) (x : Row) : g.E n (fun b => x (top n b)) = g.high n x := by
  rw [g.integral n x (top n) (fun _ hb => g.bounded hb)]
  unfold high
  congr 1; apply sum_congr rfl; intro i hi
  have l := mem_range.mp hi
  rw [g.topCDF n _ (by omega) (by omega)]

def spa (n : ℕ) := g.E (n+1) fun b => g.v (second (n+1) b)
def tax (n : ℕ) (z : ℝ) := (n : ℝ)*(1-z)*z^n
def exposure (n : ℕ) := ∑ i ∈ range g.m, (g.v (i+1)-g.v i)*tax n (g.F (i+1))

theorem runnerUp (n : ℕ) : g.spa n = g.high n g.v - g.exposure n := by
  rw [spa,g.integral _ _ _ (fun b hb => (ordered _ b).trans (g.bounded hb))]
  unfold high exposure
  rw [sub_sub,← sum_add_distrib]
  congr 1; apply sum_congr rfl; intro i hi
  have l := mem_range.mp hi
  rw [g.secondCDF n _ (by omega) (by omega),tax]; ring

end

end Papers.Myerson1981.Grid
