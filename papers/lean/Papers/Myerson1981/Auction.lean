import Papers.Myerson1981.Product

/-! Allocation by priority among score maximizers and critical report prices. -/
namespace Papers.Myerson1981.Grid
noncomputable section
open Finset
variable (g : Grid)
open Function

def top : ℕ → Profile → ℕ
  | 0, _ => 0
  | n+1, b => max (top n b) (b n)

theorem dominates (n : ℕ) (b : Profile) (j : ℕ) (hj : j < n) : b j ≤ top n b := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [top]
    by_cases e : j = n
    · rw [e]; exact le_max_right _ _
    · exact le_max_of_le_left (ih (by omega))

theorem attained (n : ℕ) (b : Profile) (hn : 0 < n) :
    ∃ j, j < n ∧ b j = top n b := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [top]
    by_cases h : top n b ≤ b n
    · exact ⟨n,by omega,(max_eq_right h).symm⟩
    · have hn' : 0 < n := by
        by_contra! k; have : n = 0 := by omega
        simp [this,top] at h
      obtain ⟨j,hj,e⟩ := ih hn'
      exact ⟨j,by omega,e.trans (max_eq_left (le_of_not_ge h)).symm⟩

theorem bounded {n : ℕ} {b : Profile} (h : g.good n b) : top n b ≤ g.m := by
  by_cases l : 0 < n
  · obtain ⟨j,hj,e⟩ := attained n b l
    rw [← e]; exact h j hj
  · simp [show n = 0 by omega,top]

def wins (n : ℕ) (w : Row) (b : Profile) (j : ℕ) : Prop :=
  0 ≤ w (b j) ∧ (∀ k, k < n → w (b k) ≤ w (b j)) ∧ (∀ k, k < j → w (b k) < w (b j))

open scoped Classical in
def give (n : ℕ) (w : Row) : Rule := fun b j => if wins n w b j then 1 else 0

theorem stable {n j : ℕ} {w : Row} (b : Profile) {i k : ℕ} (h : w i ≤ w k)
    (hi : wins n w (update b j i) j) : wins n w (update b j k) j := by
  unfold wins at *
  simp only [update_self] at *
  refine ⟨hi.1.trans h,?_,?_⟩
  · intro a ha
    by_cases e : a = j
    · simp [e]
    · simpa [update_of_ne e] using (hi.2.1 a ha).trans h
  · intro a ha
    simpa [update_of_ne ha.ne] using (hi.2.2 a ha).trans_le h

theorem unique {n : ℕ} {w : Row} {b : Profile} {j : ℕ} (hj : j < n)
    (h : wins n w b j) : ∀ k, k < n → k ≠ j → ¬wins n w b k := by
  intro k hk e ha
  rcases lt_or_gt_of_ne e with l|l
  · exact (not_lt.mpr (ha.2.1 j hj)) (h.2.2 k l)
  · exact (not_lt.mpr (h.2.1 k hk)) (ha.2.2 j l)

structure Ranking (w d s : Row) : Prop where
  mono : g.inc s
  positive : ∀ i, i ≤ g.m → (0 ≤ s i ↔ 0 ≤ w i)
  refines : ∀ i k, i ≤ g.m → k ≤ g.m → s i ≤ s k → w i ≤ w k
  pooled : ∀ i, i < g.m → 0 < d (i+1) → s i = s (i+1)

theorem allocation {n : ℕ} (hn : 0 < n) {w d s : Row} (H : g.Ranking w d s)
    (b : Profile) (hb : g.good n b) :
    (∑ j ∈ range n, give n s b j) = (if 0 ≤ s (top n b) then 1 else 0) ∧
    (∑ j ∈ range n, w (b j)*give n s b j) = max 0 (w (top n b)) := by
  classical
  have ub (j : ℕ) (hj : j < n) := H.mono _ _ (dominates n b j hj) (g.bounded hb)
  by_cases e : 0 ≤ s (top n b)
  · let S := (range n).filter fun j => s (b j) = s (top n b)
    obtain ⟨a,ha,ea⟩ := attained n b hn
    have ne : S.Nonempty := ⟨a,mem_filter.mpr ⟨mem_range.mpr ha,congrArg s ea⟩⟩
    let j := S.min' ne
    obtain ⟨hj,ej⟩ := mem_filter.mp (show j ∈ S from min'_mem _ _)
    have l := mem_range.mp hj
    have win : wins n s b j := by
      unfold wins
      rw [ej]
      refine ⟨e,ub,fun k hk => lt_of_le_of_ne (ub k (by omega)) ?_⟩
      exact fun eq => (not_le.mpr hk) (min'_le S k
        (mem_filter.mpr ⟨mem_range.mpr (by omega),eq⟩))
    have z (k : ℕ) (hk : k ∈ range n) (ne : k ≠ j) : give n s b k = 0 := by
      simp [give,unique l win k (mem_range.mp hk) ne]
    rw [sum_eq_single_of_mem j hj z,sum_eq_single_of_mem j hj
      (fun k hk hk' => by rw [z k hk hk',mul_zero])]
    have we := (H.positive _ (g.bounded hb)).mp e
    have eq := le_antisymm (H.refines _ _ (hb j l) (g.bounded hb) ej.le)
      (H.refines _ _ (g.bounded hb) (hb j l) ej.ge)
    simp [give,win,eq,e,max_eq_right we]
  · have z (j : ℕ) (hj : j ∈ range n) : give n s b j = 0 := by
      have a : ¬wins n s b j := fun a => e (a.1.trans (ub j (mem_range.mp hj)))
      simp [give,a]
    rw [sum_eq_zero z,sum_eq_zero (fun j hj => by rw [z j hj,mul_zero])]
    have neg := mt (H.positive _ (g.bounded hb)).mpr e
    simp [e,max_eq_left (le_of_not_ge neg)]

open scoped Classical in
def eligible (n : ℕ) (w : Row) (b : Profile) (j : ℕ) :=
  (range (g.m+1)).filter fun i => wins n w (update b j i) j

def cutoff (n : ℕ) (w : Row) (b : Profile) (j : ℕ) :=
  if h : (g.eligible n w b j).Nonempty then (g.eligible n w b j).min' h else g.m+1

def charge (n : ℕ) (w : Row) : Rule := fun b j => g.v (g.cutoff n w b j)*give n w b j

theorem threshold (n : ℕ) {w : Row} (h : g.inc w) (b : Profile) (j i : ℕ) (hi : i ≤ g.m) :
    wins n w (update b j i) j ↔ g.cutoff n w b j ≤ i := by
  classical
  have a : wins n w (update b j i) j ↔ i ∈ g.eligible n w b j := by
    simp [eligible,show i < g.m+1 by omega]
  unfold cutoff
  split
  · rename_i ne
    refine ⟨fun u => min'_le _ _ (a.mp u),fun l => ?_⟩
    exact stable b (h _ _ l hi) (mem_filter.mp (min'_mem _ ne)).2
  · rename_i ne
    exact ⟨fun u => (ne ⟨i,a.mp u⟩).elim,fun _ => by omega⟩

theorem criticalMenu (n : ℕ) {s : Row} (M : g.inc s) (b : Profile) (j : ℕ) :
    let x := fun i => give n s (update b j i) j
    let t := fun i => g.charge n s (update b j i) j
    g.IC x t ∧ g.IR x t ∧ g.tight x t := by
  classical
  intro x t
  let c := g.cutoff n s b j
  have xt (i : ℕ) (hi : i ≤ g.m) : x i = if c ≤ i then 1 else 0 := by
    simp [x,give,g.threshold n M b j i hi,c]
  have tx (i : ℕ) : t i = g.v c*x i := by
    have e : g.eligible n s (update b j i) j = g.eligible n s b j := by
      simp [eligible]
    simp [t,charge,x,c,cutoff,e]
  have ic : g.IC x t := by
    intro i k hi hk
    rw [tx,tx,xt i hi,xt k hk]
    split_ifs <;> first | ring_nf; exact le_rfl | linarith [g.valMono c i (by omega) hi] |
      linarith [g.valMono i c (by omega) (by omega)]
  have ir : g.IR x t := by
    intro i hi
    rw [tx,xt i hi]
    split
    · rename_i l; simpa using g.valMono _ _ l hi
    · simp
  have tight' : g.tight x t := by
    constructor
    · rw [tx,xt 0 (Nat.zero_le _)]
      split
      · rename_i l; rw [show c = 0 by omega]
      · simp
    · intro i hi
      rw [tx,tx,xt i (by omega),xt (i+1) hi]
      split_ifs <;> first | omega | rw [show c = i+1 by omega]; ring | ring
  exact ⟨ic,ir,tight'⟩

theorem critical (n : ℕ) {w d s : Row} (B : g.Block 0 w d)
    (M : g.inc s) (L : ∀ i, i < g.m → 0 < d (i + 1) → s i = s (i + 1))
    (b : Profile) (j : ℕ) :
    let x := fun i => give n s (update b j i) j
    let t := fun i => g.charge n s (update b j i) j
    g.IC x t ∧ g.IR x t ∧ g.avg t = g.avg (fun i => w i*x i) := by
  classical
  intro x t
  obtain ⟨ic,ir,tight'⟩ := g.criticalMenu n M b j
  change g.tight x t at tight'
  have z : g.pool d x = 0 := by
    apply sum_eq_zero
    intro i hi
    have l := mem_range.mp hi
    rcases (B.pos (i+1) (Nat.zero_le _) l).eq_or_lt with e|lt
    · rw [← e,zero_mul]
    · have eq := L i l lt
      have same : wins n s (update b j i) j ↔ wins n s (update b j (i+1)) j :=
        ⟨stable b eq.le,stable b eq.ge⟩
      simp [x,give,same]
  exact ⟨ic,ir,by linarith [g.account B x t,g.payment x t,g.equivalence tight']⟩


def value (n : ℕ) (w : Row) := g.E n fun b => max 0 (w (top n b))

def Optimal (n : ℕ) (A P : Rule) (V : ℝ) :=
  g.feasible n A ∧ g.DSIC n A P ∧ g.revenue n P = V ∧
  ∀ X T, g.feasible n X → g.BIC n X T → g.revenue n T ≤ V

theorem scoreBound {n : ℕ} {A : Rule} {w : Row} (h : g.inc w) (f : g.feasible n A) :
    g.surplus n A w ≤ g.value n w := by
  apply g.E_mono
  intro b hb
  let M := max 0 (w (top n b))
  have a : 0 ≤ M := le_max_left _ _
  calc
    _ ≤ ∑ j ∈ range n, M*A b j := sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      (le_max_of_le_right (h _ _ (dominates n b j (mem_range.mp hj)) (g.bounded hb)))
      ((f b hb).1 _ (mem_range.mp hj))
    _ ≤ M := by rw [← mul_sum]; exact mul_le_of_le_one_right a (f b hb).2

theorem design {n : ℕ} (hn : 0 < n) {w d s : Row} (B : g.Block 0 w d)
    (H : g.Ranking w d s) :
    g.Optimal n (give n s) (g.charge n s) (g.value n w) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro b hb
    refine ⟨?_,by rw [(g.allocation hn H b hb).1]; split <;> norm_num⟩
    intro j _
    unfold give; split <;> norm_num
  · intro j _ b _
    exact ⟨(g.critical n B H.mono H.pooled b j).1,(g.critical n B H.mono H.pooled b j).2.1⟩
  · calc
      _ = g.surplus n (give n s) w := by
        rw [expected,scores]
        apply sum_congr rfl
        intro j _
        unfold interim
        simp only [← E_mul]
        rw [← commute,← commute]
        exact g.E_eq n fun b _ => (g.critical n B H.mono H.pooled b j).2.2
      _ = g.value n w := g.E_eq n fun b hb => (g.allocation hn H b hb).2
  · intro X T hf ht
    exact (g.revenueBound B ht).trans
      (g.scoreBound (fun i j => B.order i j (Nat.zero_le _)) hf)

theorem myerson {n : ℕ} (hn : 0 < n) {w d : Row} (B : g.Block 0 w d) :
    g.Optimal n (give n w) (g.charge n w) (g.value n w) :=
  g.design hn B ⟨fun i j => B.order i j (Nat.zero_le _),fun _ _ => Iff.rfl,
    fun _ _ _ _ h => h,fun i => B.flat i (Nat.zero_le _)⟩

def reserveScore (i : ℕ) := if 0 ≤ g.raw i then g.v i else g.raw i

theorem reserveRanking (h : g.inc g.raw) : g.Ranking g.raw (fun _ => 0) g.reserveScore := by
  have nn (i : ℕ) (hi : i ≤ g.m) := g.base.trans (g.valMono 0 i (Nat.zero_le _) hi)
  refine ⟨?_,?_,?_,by simp⟩
  · intro i j l hj
    unfold reserveScore
    split_ifs <;> linarith [h i j l hj,g.valMono i j l hj,nn j hj]
  · intro i hi
    unfold reserveScore; split <;> constructor <;> intro <;> linarith [nn i hi]
  · intro i j hi hj l
    by_cases ij : i ≤ j
    · exact h i j ij hj
    · unfold reserveScore at l
      split_ifs at l <;> linarith [nn i hi,g.strict j i (by omega) hi]

theorem reserveOptimal {n : ℕ} (hn : 0 < n) (h : g.inc g.raw) :
    g.Optimal n (give n g.reserveScore) (g.charge n g.reserveScore) (g.value n g.raw) :=
  g.design hn (g.regular h) (g.reserveRanking h)

theorem reserve (h : g.inc g.raw) :
    ∃ r, r ≤ g.m ∧ (∀ i, i ≤ g.m → (0 ≤ g.raw i ↔ r ≤ i)) ∧
      ∀ i, i ≤ g.m → g.R i ≤ g.R r := by
  let S := (range (g.m+1)).filter fun i => 0 ≤ g.raw i
  have ht : 0 ≤ g.raw g.m := by
    apply div_nonneg _ (g.mass _ le_rfl).le
    simp only [R,right,sub_self,zero_mul,sub_zero]
    exact mul_nonneg (sub_nonneg.mpr (g.cdf _ (by omega : g.m ≤ g.m+1)).2)
      (g.base.trans (g.valMono _ _ (Nat.zero_le _) le_rfl))
  have ne : S.Nonempty := ⟨g.m,mem_filter.mpr ⟨mem_range.mpr (by omega),ht⟩⟩
  let r := S.min' ne
  obtain ⟨hr,pr⟩ := mem_filter.mp (show r ∈ S from min'_mem _ _)
  have le := Nat.le_of_lt_succ (mem_range.mp hr)
  have eq (i : ℕ) (hi : i ≤ g.m) : 0 ≤ g.raw i ↔ r ≤ i :=
    ⟨fun l => min'_le _ _ (mem_filter.mpr ⟨mem_range.mpr (by omega),l⟩),
     fun l => pr.trans (h _ _ l hi)⟩
  refine ⟨r,le,eq,?_⟩
  have step (k : ℕ) (hk : k ≤ g.m) : g.R (k+1) ≤ g.R k ↔ r ≤ k := by
    rw [← eq k hk,raw,le_div_iff₀ (g.mass _ hk),zero_mul,sub_nonneg]
  intro i hi
  rcases le_total r i with l|l
  · induction i, l using Nat.le_induction with
    | base => exact le_rfl
    | succ i l ih => exact ((step i (by omega)).mpr l).trans (ih (by omega))
  · suffices ∀ j, i ≤ j → j ≤ r → g.R i ≤ g.R j from this r l le_rfl
    intro j ij
    induction j, ij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j ij ih =>
      intro jr
      exact (ih (by omega)).trans (le_of_not_ge (mt (step j (by omega)).mp (by omega)))

end

end Papers.Myerson1981.Grid
