import Papers.Myerson1981.Binary

/-! Joint finite-grid comparison against all feasible BIC mechanisms. -/
namespace Papers.BulowKlemperer1996
open Papers.Myerson1981 Grid
noncomputable section

theorem finiteComparison (g : Grid) (n : ℕ) (hn : 0 < n) :
    ∃ w d, g.Block 0 w d ∧
    g.Optimal n (give n w) (g.charge n w) (g.value n w) ∧
    g.DSIC (n+1) (give (n+1) (shift w)) (g.charge (n+1) (shift w)) ∧
    g.value n w ≤ g.revenue (n+1) (g.charge (n+1) (shift w)) ∧
    -(g.v g.m-g.v 0)*mode n^(n+1) ≤ g.spa n - g.value n w ∧
    (g.spa n < g.value n w ↔ g.high (n+1) w - g.value n w <
      g.priceLoss n + g.pool d (g.weight n)) := by
  obtain ⟨w,d,B⟩ := g.ironing
  have F := g.forced (Nat.succ_pos n) B
  exact ⟨w,d,B,g.myerson hn B,F.2.1,(g.competition n B).trans F.2.2.2.ge,
    g.sharpBound n hn B,(g.separation n B).2⟩

theorem regularCounterexample (n : ℕ) (hn : 0 < n) :
    ∃ g : Grid, g.inc g.raw ∧
      g.Optimal n (give n g.reserveScore) (g.charge n g.reserveScore) (g.value n g.raw) ∧
      g.spa n < g.value n g.raw := by
  obtain ⟨g,h,_,_,e⟩ := attainedBound n hn
  have hp : 0 < mode n := by unfold mode; positivity
  exact ⟨g,h,g.reserveOptimal hn h,sub_neg.mp (e.trans_lt (neg_neg_of_pos (pow_pos hp _)))⟩

def exampleLaw : Grid where
  m := 2
  v i := i+1
  F i := if i = 0 then 0 else if i = 1 then 5/8 else if i = 2 then 3/4 else 1
  base := by norm_num
  strict := by intro i j h _; exact add_lt_add_left (by exact_mod_cast h) _
  left := rfl
  right := rfl
  full := by
    intro i j h k
    split_ifs <;> first | omega | norm_num

def exampleScore (i : ℕ) : ℝ := if i = 2 then 3 else 1/3
def exampleLift (i : ℕ) : ℝ := if i = 1 then 1/24 else 0

theorem threeValues :
    let g := exampleLaw
    let w := exampleScore
    ¬ g.inc g.raw ∧ g.Block 0 w exampleLift ∧
    g.gap 1 w = 13/64 ∧ g.gap 2 w = -7/256 ∧
    g.priceLoss 2 = 23/64 ∧ g.pool exampleLift (g.weight 2) = 11/256 := by
  intro g w
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro h
    have e := h 0 1 (by decide) (by decide)
    norm_num [g,exampleLaw,raw,R,p] at e
  · refine ⟨rfl,rfl,?_,?_,?_,?_⟩
    · intro i _ _
      unfold exampleLift; split <;> norm_num
    · intro i _ hi
      change i ≤ 2 at hi
      have l : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases l with rfl|rfl|rfl <;> norm_num [w,g,exampleLaw,exampleScore,exampleLift,R,p]
    · intro i j _ ij hj
      change j ≤ 2 at hj
      unfold w exampleScore
      split_ifs <;> first | omega | norm_num
    · intro i _ hi hd
      change i < 2 at hi
      have l : i = 0 ∨ i = 1 := by omega
      rcases l with rfl|rfl
      · rfl
      · norm_num [exampleLift] at hd
  · rw [gapIdentity]
    norm_num [g,w,exampleLaw,exampleScore,rent,high,exposure,tax,Finset.sum_range_succ,max_def]
  · rw [gapIdentity]
    norm_num [g,w,exampleLaw,exampleScore,rent,high,exposure,tax,Finset.sum_range_succ,max_def]
  · norm_num [g,exampleLaw,priceLoss,weight,slope,Finset.sum_range_succ]
  · norm_num [g,exampleLaw,exampleLift,pool,weight,slope,Finset.sum_range_succ]

end

end Papers.BulowKlemperer1996
