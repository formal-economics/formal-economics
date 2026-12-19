import Papers.Myerson1981.Wedges

/-! Two-point distributions give the exact constant and separate reserve conventions. -/
namespace Papers.Myerson1981.Grid
noncomputable section
open Finset
variable (g : Grid)

def binary (a h z : ℝ) (ha : 0 ≤ a) (ah : a < h) (hz : 0 < z) (zl : z < 1) : Grid where
  m := 1
  v := fun i => if i = 0 then a else h
  F := fun i => if i = 0 then 0 else if i = 1 then z else 1
  base := ha
  strict := by
    intro i j ij hj
    simp [show i = 0 by omega,show j = 1 by omega,ah]
  left := rfl
  right := rfl
  full := by
    intro i j ij hj
    split_ifs <;> first | omega | linarith

variable {a h z : ℝ} {ha : 0 ≤ a} {ah : a < h} {hz : 0 < z} {zl : z < 1}

theorem twoScores (e : g = binary a h z ha ah hz zl) :
    g.raw 0 = (a-(1-z)*h)/z ∧ g.raw 1 = h ∧ g.inc g.raw := by
  have l : g.raw 0 = (a-(1-z)*h)/z := by simp [e,raw,p,R,binary]
  have r : g.raw 1 = h := by
    simpa [e, raw, p, R, binary] using mul_div_cancel_left₀ h (sub_pos.mpr zl).ne'
  refine ⟨l,r,?_⟩
  intro i j ij hj
  have hm : g.m = 1 := by rw [e]; rfl
  rcases ij.eq_or_lt with u|u
  · rw [u]
  rw [show i = 0 by omega,show j = 1 by omega,l,r,div_le_iff₀ hz]; linarith

theorem binaryGap (e : g = binary a h z ha ah hz zl) (n : ℕ) :
    g.gap n g.raw =
    (min a ((1-z)*(h-a)/z) - (n : ℝ)*(1-z)*(h-a))*z^n := by
  obtain ⟨l,r,_⟩ := g.twoScores e
  have hm : g.m = 1 := by rw [e]; rfl
  have f : g.F 1 = z := by rw [e]; rfl
  have x : g.v 0 = a := by rw [e]; rfl
  have y : g.v 1 = h := by rw [e]; rfl
  have m : (a-max 0 ((a-(1-z)*h)/z)) = min a ((1-z)*(h-a)/z) := by
    by_cases t : a ≤ (1-z)*h
    · rw [min_eq_left ((le_div_iff₀ hz).mpr (by linarith)),
        max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr t) hz.le)]
      ring
    · have ge := le_of_not_ge t
      rw [min_eq_right ((div_le_iff₀ hz).mpr (by linarith)),
        max_eq_right (div_nonneg (sub_nonneg.mpr ge) hz.le)]
      field_simp
      ring
  rw [gapIdentity]
  simp only [rent,high,exposure,hm,sum_range_one,Nat.zero_add,f,x,y,l,r,
    max_eq_right (ha.trans ah.le),tax]
  linarith only [congrArg (· * z^n) m]

theorem attainedBound (n : ℕ) (hn : 0 < n) :
    ∃ G : Grid, G.inc G.raw ∧ G.v 0 = 0 ∧ G.v G.m = 1 ∧
      G.gap n G.raw = -(mode n^(n+1)) := by
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have h : 0 < mode n := by unfold mode; positivity
  have l : mode n < 1 := by unfold mode; rw [div_lt_iff₀ (by positivity)]; linarith
  let G := binary 0 1 (mode n) le_rfl zero_lt_one h l
  refine ⟨G,(G.twoScores (a:=0) (h:=1) (z:=mode n) (ha:=le_rfl) (ah:=zero_lt_one)
    (hz:=h) (zl:=l) rfl).2.2,rfl,rfl,?_⟩
  rw [G.binaryGap (a:=0) (h:=1) (z:=mode n) (ha:=le_rfl) (ah:=zero_lt_one)
    (hz:=h) (zl:=l) rfl n,min_eq_left (div_nonneg (by linarith) h.le),pow_succ]
  have eq : (n : ℝ)*(1-mode n) = mode n := by unfold mode; field_simp; ring
  rw [eq]; ring

def reserveBid (r x y : ℝ) := if r ≤ max x y then max r (min x y) else 0

theorem ordinaryFails (r : ℝ) :
    let G := binary 2 3 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    G.inc G.raw ∧ G.value 2 G.raw = 5/2 ∧
      G.E 2 (fun b => reserveBid r (G.v (b 0)) (G.v (b 1))) ≤ 9/4 := by
  intro G
  refine ⟨(G.twoScores (a:=2) (h:=3) (z:=1/2) (ha:=by norm_num) (ah:=by norm_num)
    (hz:=by norm_num) (zl:=by norm_num) rfl).2.2,?_,?_⟩
  · rw [value,G.maximum 2 (fun i => max 0 (G.raw i))]
    norm_num [high,G,binary,raw,p,R,max_def]
  · norm_num [E,avg,p,G,binary,sum_range_succ,reserveBid,Function.update_apply]
    rcases le_or_gt r 2 with l|l
    · simp [l,show r ≤ 3 by linarith]
      norm_num
    · rcases le_or_gt r 3 with a|a
      · simp [not_le.mpr l,a,max_eq_left l.le]; linarith
      · simp [not_le.mpr l,not_le.mpr a]; norm_num

end

end Papers.Myerson1981.Grid
