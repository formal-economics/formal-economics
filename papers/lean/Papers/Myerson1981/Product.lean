import Papers.Myerson1981.Iron

/-! Independent draws, interim reports and the feasible BIC upper bound. -/
namespace Papers.Myerson1981.Grid
noncomputable section
open Finset
variable (g : Grid)
open Function
abbrev Profile := ℕ → ℕ
abbrev Rule := Profile → Row
def good (n : ℕ) (b : Profile) := ∀ j, j < n → b j ≤ g.m
def E : ℕ → (Profile → ℝ) → ℝ
  | 0, f => f (fun _ => 0)
  | n+1, f => g.avg fun i => E n fun b => f (update b n i)

theorem E_const (n : ℕ) (r : ℝ) : g.E n (fun _ => r) = r := by
  induction n with
  | zero => rfl
  | succ n ih => simp [E,ih,avg_const]

theorem E_mono (n : ℕ) {f k : Profile → ℝ} (h : ∀ b, g.good n b → f b ≤ k b) :
    g.E n f ≤ g.E n k := by
  induction n generalizing f k with
  | zero => exact h _ (by simp [good])
  | succ n ih =>
    apply g.avg_mono
    intro i hi
    apply ih
    intro b hb
    apply h
    intro j hj
    by_cases e : j = n
    · simpa [e]
    · rw [update_of_ne e]; exact hb j (by omega)

theorem E_eq (n : ℕ) {f k : Profile → ℝ} (h : ∀ b, g.good n b → f b = k b) :
    g.E n f = g.E n k :=
  le_antisymm (g.E_mono n fun b hb => (h b hb).le) (g.E_mono n fun b hb => (h b hb).ge)

theorem E_add (n : ℕ) (f k : Profile → ℝ) :
    g.E n (fun b => f b+k b) = g.E n f + g.E n k := by
  induction n generalizing f k with
  | zero => rfl
  | succ n ih => simp only [E,ih,avg,mul_add,sum_add_distrib]

theorem E_mul (n : ℕ) (a : ℝ) (f : Profile → ℝ) :
    g.E n (fun b => a*f b) = a*g.E n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [E,ih,avg,mul_sum]
    apply sum_congr rfl; intros; ring

theorem E_sub (n : ℕ) (f k : Profile → ℝ) :
    g.E n (fun b => f b-k b) = g.E n f - g.E n k := by
  simpa [sub_eq_add_neg,E_mul] using g.E_add n f (fun b => -1*k b) |>.trans
    (congrArg (g.E n f + ·) (g.E_mul n (-1) k))

theorem E_sum (n m : ℕ) (f : Profile → Row) :
    g.E n (fun b => ∑ j ∈ range m, f b j) = ∑ j ∈ range m, g.E n (fun b => f b j) := by
  induction m with
  | zero => simp [E_const]
  | succ m ih => simp only [sum_range_succ,E_add,ih]

theorem commute (n : ℕ) (f : Profile → Row) :
    g.E n (fun b => g.avg (f b)) = g.avg (fun i => g.E n (fun b => f b i)) := by
  simp only [avg,E_sum,E_mul]

theorem resample (n j : ℕ) (hj : j < n) (f : Profile → ℝ) :
    g.avg (fun i => g.E n (fun b => f (update b j i))) = g.E n f := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    by_cases e : j = n
    · subst j
      simp only [E,update_idem,avg_const]
    · have swap (u : ℕ → Row) :
          g.avg (fun i => g.avg (u i)) = g.avg (fun k => g.avg fun i => u i k) := by
        unfold avg
        simp only [mul_sum]
        rw [sum_comm]; apply sum_congr rfl; intros; apply sum_congr rfl; intros; ring
      simp only [E,update_comm (Ne.symm e)]
      rw [swap]
      exact congrArg g.avg (funext fun k => ih (by omega) (fun b => f (update b n k)))

def interim (n : ℕ) (A : Rule) (j : ℕ) : Row :=
  fun i => g.E n (fun b => A (update b j i) j)
def BIC (n : ℕ) (A P : Rule) := ∀ j, j < n →
  g.IC (g.interim n A j) (g.interim n P j) ∧ g.IR (g.interim n A j) (g.interim n P j)
def DSIC (n : ℕ) (A P : Rule) := ∀ j, j < n → ∀ b, g.good n b →
  g.IC (fun i => A (update b j i) j) (fun i => P (update b j i) j) ∧
  g.IR (fun i => A (update b j i) j) (fun i => P (update b j i) j)
def feasible (n : ℕ) (A : Rule) := ∀ b, g.good n b →
  (∀ j, j < n → 0 ≤ A b j) ∧ ∑ j ∈ range n, A b j ≤ 1
def revenue (n : ℕ) (P : Rule) := g.E n fun b => ∑ j ∈ range n, P b j
def surplus (n : ℕ) (A : Rule) (w : Row) := g.E n fun b => ∑ j ∈ range n, w (b j)*A b j

theorem bayes {n : ℕ} {A P : Rule} (h : g.DSIC n A P) : g.BIC n A P := by
  intro j hj
  constructor
  · intro i k hi hk
    unfold interim
    rw [← E_mul,← E_mul,← E_sub,← E_sub]
    exact g.E_mono _ fun b hb => (h j hj b hb).1 i k hi hk
  · intro i hi
    unfold interim
    rw [← E_mul]
    exact g.E_mono _ fun b hb => (h j hj b hb).2 i hi

theorem expected {n : ℕ} (P : Rule) :
    g.revenue n P = ∑ j ∈ range n, g.avg (g.interim n P j) := by
  rw [revenue,E_sum]
  exact sum_congr rfl fun j hj => (g.resample n j (mem_range.mp hj) (fun b => P b j)).symm

theorem scores {n : ℕ} (A : Rule) (w : Row) :
    g.surplus n A w = ∑ j ∈ range n, g.avg (fun i => w i*g.interim n A j i) := by
  unfold surplus
  rw [E_sum]
  apply sum_congr rfl
  intro j hj
  rw [← g.resample n j (mem_range.mp hj)]
  simp only [update_self,E_mul,interim]

theorem total {n : ℕ} (A P : Rule) {w d : Row} (B : g.Block 0 w d) :
    g.revenue n P + (∑ j ∈ range n, g.loss (g.interim n A j) (g.interim n P j)) +
      (∑ j ∈ range n, g.pool d (g.interim n A j)) = g.surplus n A w := by
  rw [expected,scores,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => g.account B _ _

theorem revenueBound {n : ℕ} {A P : Rule} {w d : Row} (B : g.Block 0 w d)
    (h : g.BIC n A P) : g.revenue n P ≤ g.surplus n A w := by
  rw [expected,scores]
  exact sum_le_sum fun j hj => g.ceiling B (h j (mem_range.mp hj)).1 (h j (mem_range.mp hj)).2

end

end Papers.Myerson1981.Grid
