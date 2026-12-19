import Papers.Myerson1981.Gap

/-! Forced sale with critical grid prices restores the competition guarantee. -/
namespace Papers.Myerson1981.Grid
noncomputable section
open Finset
variable (g : Grid)
variable {w d : Row}

theorem mean (B : g.Block 0 w d) : g.avg w = g.v 0 := by
  have e : g.avg w = ∑ i ∈ range (g.m+1), ((g.R i+d i)-(g.R (i+1)+d (i+1))) :=
    sum_congr rfl fun i hi => B.eqn i (Nat.zero_le _) (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [e,sum_range_sub' (fun i => g.R i+d i)]
  simp [B.start,B.stop,R,g.left,g.right]

theorem competition (n : ℕ) (B : g.Block 0 w d) : g.value n w ≤ g.high (n+1) w := by
  rw [← g.maximum,E]
  have swap : g.avg (fun i => g.E n (fun b => w (top (n+1) (Function.update b n i)))) =
      g.E n (fun b => g.avg (fun i => w (max (top n b) i))) := by
    rw [commute]
    simp only [top,Function.update_self,fun b i => (unchanged n b n i le_rfl).1]
  rw [swap]
  apply g.E_mono
  intro b hb
  apply max_le
  · refine g.base.trans ((g.mean B).ge.trans (g.avg_mono ?_))
    intro i hi
    exact B.order _ _ (Nat.zero_le _) (le_max_right _ _) (max_le (g.bounded hb) hi)
  · refine (g.avg_const (w (top n b))).ge.trans (g.avg_mono ?_)
    intro i hi
    exact B.order _ _ (Nat.zero_le _) (le_max_left _ _) (max_le (g.bounded hb) hi)

def shift (w : Row) : Row := fun i => w i-w 0

theorem forced {n : ℕ} (hn : 0 < n) (B : g.Block 0 w d) :
    g.feasible n (give n (shift w)) ∧ g.DSIC n (give n (shift w)) (g.charge n (shift w)) ∧
    (∀ b, g.good n b → (∑ j ∈ range n, give n (shift w) b j) = 1) ∧
    g.revenue n (g.charge n (shift w)) = g.high n w := by
  have H : g.Ranking (shift w) d (shift w) := by
    refine ⟨?_,fun _ _ => Iff.rfl,fun _ _ _ _ h => h,?_⟩
    · intro i j ij hj
      exact sub_le_sub (B.order i j (Nat.zero_le _) ij hj) (le_refl _)
    · intro i hi hd
      simp [shift,B.flat i (Nat.zero_le _) hi hd]
  have nn (b : Profile) (hb : g.good n b) : 0 ≤ shift w (top n b) :=
    sub_nonneg.mpr (B.order 0 _ le_rfl (Nat.zero_le _) (g.bounded hb))
  have one (b : Profile) (hb : g.good n b) :
      (∑ j ∈ range n, give n (shift w) b j) = 1 := by
    rw [(g.allocation hn H b hb).1,if_pos (nn b hb)]
  refine ⟨?_,?_,one,?_⟩
  · intro b hb
    refine ⟨?_,(one b hb).le⟩
    intro j _; unfold give; split <;> norm_num
  · intro j _ b _
    exact ⟨(g.critical n B H.mono H.pooled b j).1,(g.critical n B H.mono H.pooled b j).2.1⟩
  · calc
      _ = g.surplus n (give n (shift w)) w := by
        rw [expected,scores]
        apply sum_congr rfl
        intro j _
        unfold interim
        simp only [← E_mul]
        rw [← commute,← commute]
        exact g.E_eq n fun b _ => (g.critical n B H.mono H.pooled b j).2.2
      _ = g.high n w := by
        rw [← g.maximum]
        apply g.E_eq
        intro b hb
        have e := (g.allocation hn H b hb).2
        rw [max_eq_right (nn b hb)] at e
        simp only [shift,sub_mul,sum_sub_distrib,← mul_sum] at e
        rw [one b hb] at e
        linarith

theorem correctedBK (n : ℕ) (B : g.Block 0 w d) (A P : Rule)
    (f : g.feasible n A) (h : g.BIC n A P) :
    g.revenue n P ≤ g.revenue (n+1) (g.charge (n+1) (shift w)) := by
  rw [(g.forced (Nat.succ_pos n) B).2.2.2]
  exact (g.revenueBound B h).trans ((g.scoreBound
    (fun i j => B.order i j (Nat.zero_le _)) f).trans (g.competition n B))

end

end Papers.Myerson1981.Grid
