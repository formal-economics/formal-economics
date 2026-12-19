import Papers.Myerson1981.Grid

/-! Minimum chord recursion constructs a complementary ironing certificate. -/
namespace Papers.Myerson1981.Grid
noncomputable section
open Finset
variable (g : Grid)

structure Block (a : ℕ) (w d : Row) : Prop where
  start : d a = 0
  stop : d (g.m+1) = 0
  pos : ∀ i, a ≤ i → i ≤ g.m → 0 ≤ d i
  eqn : ∀ i, a ≤ i → i ≤ g.m →
    g.p i*w i = (g.R i+d i)-(g.R (i+1)+d (i+1))
  order : ∀ i j, a ≤ i → i ≤ j → j ≤ g.m → w i ≤ w j
  flat : ∀ i, a ≤ i → i < g.m → 0 < d (i+1) → w i = w (i+1)

def chord (a j : ℕ) := (g.R a-g.R j)/(g.F j-g.F a)

theorem construct (a : ℕ) (ha : a ≤ g.m + 1) (b : ℝ)
    (hb : ∀ j, a < j → j ≤ g.m + 1 → (g.F j - g.F a) * b ≤ g.R a - g.R j) :
    ∃ w d, g.Block a w d ∧ ∀ i, a ≤ i → i ≤ g.m → b ≤ w i := by
  by_cases endpt : a = g.m+1
  · exact ⟨fun _ => b,fun _ => 0,⟨rfl,rfl,by simp,by intros; omega,
      by intros; exact le_rfl,by intros; rfl⟩,by intros; exact le_rfl⟩
  let S := (range (g.m+2)).filter fun i => a < i
  have mem (i : ℕ) : i ∈ S ↔ a < i ∧ i ≤ g.m+1 := by simp [S]; omega
  obtain ⟨j,hj,hm⟩ := exists_min_image S (g.chord a)
    ⟨a+1,(mem _).mpr (by omega)⟩
  obtain ⟨aj,je⟩ := (mem j).mp hj
  let c := g.chord a j
  have pc := sub_pos.mpr (g.full a j aj je)
  have bc : b ≤ c := (le_div_iff₀' pc).mpr (hb j aj je)
  have eq : (g.F j-g.F a)*c = g.R a-g.R j := mul_div_cancel₀ _ pc.ne'
  have le (i : ℕ) (ai : a < i) (hi : i ≤ g.m+1) :
      (g.F i-g.F a)*c ≤ g.R a-g.R i :=
    (le_div_iff₀' (sub_pos.mpr (g.full _ _ ai hi))).mp (hm i ((mem i).mpr ⟨ai,hi⟩))
  obtain ⟨w,d,h,low⟩ := construct j je c (by
    intro i ji hi
    linarith only [eq,le i (by omega) hi])
  let D := fun i => if i < j then g.R a-g.R i-(g.F i-g.F a)*c else d i
  have formula (i : ℕ) (ij : i ≤ j) : D i = g.R a-g.R i-(g.F i-g.F a)*c := by
    rcases ij.eq_or_lt with rfl|l
    · simp [D,h.start,eq]
    · simp [D,l]
  refine ⟨fun i => if i < j then c else w i,D,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [formula a aj.le]
  · simp [D,not_lt.mpr je,h.stop]
  · intro i ai hi
    by_cases l : i < j
    · rw [formula i l.le]
      rcases ai.eq_or_lt with rfl|lt
      · simp
      · exact sub_nonneg.mpr (le i lt (by omega))
    · simpa [D,l] using h.pos i (by omega) hi
  · intro i ai hi
    by_cases l : i < j
    · rw [if_pos l,formula i l.le,formula (i+1) l,p]; ring
    · simpa [D,l,show ¬i+1 < j by omega] using h.eqn i (by omega) hi
  · intro i k ai ik hk
    split_ifs <;> first | exact le_rfl | apply low <;> omega | apply h.order <;> omega | omega
  · intro i ai hi hd
    by_cases l : i < j
    · have e : i+1 ≠ j := by
        intro e; rw [e] at hd; simp [D,h.start] at hd
      simp [l,show i+1 < j by omega]
    · have k : ¬i+1 < j := by omega
      simp [D,k] at hd
      simp [l,k,h.flat i (by omega) hi hd]
  · intro i ai hi
    dsimp only; split
    · exact bc
    · exact bc.trans (low i (by omega) hi)
termination_by g.m+1-a

theorem ironing : ∃ w d, g.Block 0 w d := by
  let S := range (g.m+2)
  obtain ⟨i,_,h⟩ := exists_min_image S (g.chord 0) ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨w,d,hb,_⟩ := g.construct 0 (Nat.zero_le _) (g.chord 0 i) (by
    intro j hj he
    exact (le_div_iff₀' (sub_pos.mpr (g.full _ _ hj he))).mp
      (h j (mem_range.mpr (by omega))))
  exact ⟨w,d,hb⟩

theorem regular (h : g.inc g.raw) : g.Block 0 g.raw (fun _ => 0) := by
  refine ⟨rfl,rfl,by simp,?_,fun i j _ => h i j,by simp⟩
  intro i _ hi
  simp [raw,mul_div_cancel₀ _ (g.mass i hi).ne']

def pool (d x : Row) := ∑ i ∈ range g.m, d (i+1)*(x (i+1)-x i)

theorem account {w d : Row} (B : g.Block 0 w d) (x t : Row) :
    g.avg t + g.loss x t + g.pool d x = g.avg (fun i => w i*x i) := by
  have h : g.avg (fun i => w i*x i) = g.avg (fun i => g.raw i*x i) +
      ∑ i ∈ range (g.m+1), (d i-d (i+1))*x i := by
    unfold avg
    rw [← sum_add_distrib]; apply sum_congr rfl
    intro i hi
    have l := Nat.le_of_lt_succ (mem_range.mp hi)
    dsimp only
    rw [← mul_assoc,B.eqn i (Nat.zero_le _) l,← mul_assoc,raw,
      mul_div_cancel₀ _ (g.mass i l).ne']
    ring
  rw [h,g.payment,parts,B.start,B.stop]; simp [pool]

theorem ceiling {w d x t : Row} (B : g.Block 0 w d) (h : g.IC x t) (r : g.IR x t) :
    g.avg t ≤ g.avg (fun i => w i*x i) := by
  rw [← g.account B x t]
  have a : 0 ≤ g.pool d x := by
    apply sum_nonneg
    intro i hi
    have l := mem_range.mp hi
    exact mul_nonneg (B.pos _ (Nat.zero_le _) l)
      (sub_nonneg.mpr (g.sorting h _ _ (by omega) l))
  linarith [g.slack h r]

end

end Papers.Myerson1981.Grid
