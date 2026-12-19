import Papers.Shapley1953.Repair

/-!
Lexicographic excess comparisons and individual rationality. See §11.
Only the first excess is bounded. Global existence is outside the scope.
-/

noncomputable section
open Finset
namespace Papers.Shapley1953
variable {I : Type} [Fintype I] [LinearOrder I]

def excess (v : Game I) (x : I → ℝ) (S : Finset I) := v S - ∑ i ∈ S, x i
def IR (v : Game I) (x : I → ℝ) := ∀ i, v {i} ≤ x i
def domain (v : Game I) (protect : Prop) (x : I → ℝ) :=
  (∑ i, x i) = v univ ∧ (protect → IR v x)
def multiplicity (v : Game I) (x : I → ℝ) (r : ℝ) :=
  ((proper I).filter fun S => excess v x S = r).card
def Better (v : Game I) (y x : I → ℝ) :=
  ∃ r, multiplicity v y r < multiplicity v x r ∧
    ∀ u > r, multiplicity v y u = multiplicity v x u
def Nucleolus (v : Game I) (protect : Prop) (x : I → ℝ) :=
  domain v protect x ∧ ∀ y, domain v protect y → ¬ Better v y x
def BoundedAt (v : Game I) (x : I → ℝ) (r : ℝ) := ∀ S ∈ proper I, excess v x S ≤ r

theorem first_stage {v : Game I} {p : Prop} {x y : I → ℝ} {r : ℝ}
    (hx : Nucleolus v p x) (hy : domain v p y) (hr : BoundedAt v y r) : BoundedAt v x r := by
  intro S hs
  by_contra! hg
  obtain ⟨T,ht,hm⟩ := (proper I).exists_max_image (excess v x) ⟨S,hs⟩
  have H := lt_of_lt_of_le hg (hm S hs)
  have zero (z : I → ℝ) (a : ℝ) (h : ∀ U ∈ proper I, excess v z U < a) :
      multiplicity v z a = 0 := by
    exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun _ hu => (h _ hu).ne)
  apply hx.2 y hy
  refine ⟨excess v x T, ?_, fun u hu => ?_⟩
  · rw [zero y _ (fun U h => (hr U h).trans_lt H)]
    exact card_pos.mpr ⟨T,mem_filter.mpr ⟨ht,rfl⟩⟩
  rw [zero y _ (fun U h => (hr U h).trans_lt (H.trans hu)),
    zero x _ (fun U h => (hm U h).trans_lt hu)]

theorem tax_witness {v : Game I} (r : ℝ) :
    Repair v 0 r ↔ ∃ x, (∑ i, x i) = v univ ∧ BoundedAt v x r := by
  simp only [Repair,Feasible,mul_zero,add_zero,BoundedAt,excess,sub_le_iff_le_add]
  simp only [add_comm]

variable [Nonempty I]
theorem pre_bound {v : Game I} {x : I → ℝ} (hx : Nucleolus v False x) (r : ℝ) :
    tax v ≤ r ↔ 0 ≤ r ∧ BoundedAt v x r := by
  rw [tax_iff,tax_witness]
  constructor
  · rintro ⟨hr,y,hy,hb⟩
    exact ⟨hr, first_stage hx ⟨hy,fun h => h.elim⟩ hb⟩
  exact fun ⟨hr,hb⟩ => ⟨hr,x,hx.1.1,hb⟩

theorem floor_adjust (hn : 2 ≤ Fintype.card I) {v : Game I} {x z : I → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hx : (∑ i, x i) = v univ) (hb : BoundedAt v x r)
    (hz : domain v True z) :
    ∃ y, domain v True y ∧ BoundedAt v y ((pop I-1)*r) := by
  let f := fun i => v {i}
  have hi (i : I) : {i} ∈ proper I := by
    refine (mem_proper _).mpr ⟨singleton_nonempty _, fun h => ?_⟩
    have H := congrArg Finset.card h
    rw [card_singleton,card_univ] at H
    omega
  let g := v univ - ∑ i, f i
  have hg : 0 ≤ g := sub_nonneg.mpr ((sum_le_sum (fun i _ => hz.2 trivial i)).trans hz.1.le)
  let u := fun i => x i + r - f i
  have hu (i : I) : 0 ≤ u i := by
    have H := hb _ (hi i)
    simp only [excess,sum_singleton] at H
    unfold u f
    linarith
  have eq : ∑ i, u i = g + pop I*r := by
    simp only [u,sum_sub_distrib,sum_add_distrib,hx,sum_const,nsmul_eq_mul,card_univ,g,pop]
    ring
  let a := g / (g + pop I*r)
  have hnr := mul_nonneg (pop_pos (I:=I)).le hr
  have ha : 0 ≤ a := div_nonneg hg (add_nonneg hg hnr)
  have ha' : a ≤ 1 ∧ a * (g + pop I*r) = g := by
    rcases (add_nonneg hg hnr).eq_or_lt with e | h
    · have he : g = 0 := by linarith
      simp [a,he]
    exact ⟨(div_le_one h).mpr (by linarith),div_mul_cancel₀ _ h.ne'⟩
  let y := fun i => f i + a*u i
  have ir : IR v y := fun i => le_add_of_nonneg_right (mul_nonneg ha (hu i))
  have total : ∑ i, y i = v univ := by
    unfold y
    rw [sum_add_distrib,← mul_sum,eq,ha'.2]
    unfold g
    ring
  have bound (i : I) : y i ≤ x i + r := by
    have H := mul_le_of_le_one_left (hu i) ha'.1
    unfold y
    unfold u at *
    linarith
  refine ⟨y, ⟨total,fun _ => ir⟩, fun S hs => ?_⟩
  rcases eq_or_ne S.card 1 with e | e
  · obtain ⟨i,rfl⟩ := card_eq_one.mp e
    simp only [excess,sum_singleton]
    exact (sub_nonpos.mpr (ir i)).trans (mul_nonneg (sub_nonneg.mpr pop_one) hr)
  have h2 : 2 ≤ S.card := by have := ((mem_proper S).mp hs).1.card_pos; omega
  have le : (Sᶜ.card : ℝ) + 2 ≤ pop I := by
    unfold pop
    exact_mod_cast (show Sᶜ.card + 2 ≤ Fintype.card I by
      rw [card_compl]; have := card_le_univ S; omega)
  have H := sum_le_sum (s:=Sᶜ) (fun i _ => bound i)
  rw [sum_add_distrib (f:=x) (g:=fun _ => r),sum_const,nsmul_eq_mul] at H
  have G := hb S hs
  unfold excess at *
  linarith [sum_add_sum_compl S x,sum_add_sum_compl S y,mul_le_mul_of_nonneg_right le hr]

theorem nucleolus_bound (hn : 2 ≤ Fintype.card I) {v : Game I} {z : I → ℝ}
    (hz : Nucleolus v True z) : BoundedAt v z ((pop I-1)*tax v) := by
  obtain ⟨hr,h⟩ := (tax_iff v _).mp le_rfl
  obtain ⟨x,hx,hb⟩ := (tax_witness _).mp h
  obtain ⟨y,hy,hg⟩ := floor_adjust hn hr hx hb hz.1
  exact first_stage hz hy hg

theorem sharp_floor (hn : 3 ≤ Fintype.card I) :
    ∃ (v : Game I) (S : Finset I), Normal v ∧ S ∈ proper I ∧ tax v = 1 ∧
      Nucleolus v True 0 ∧ excess v 0 S = pop I-1 := by
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq (s:=(univ : Finset I)) (n:=2)
    (by rw [card_univ]; omega)
  have hp : S ∈ proper I := by
    refine (mem_proper S).mpr ⟨card_pos.mp (by omega),fun e => ?_⟩
    rw [e,card_univ] at hs
    omega
  obtain ⟨j,hj⟩ := ((mem_proper S).mp hp).1
  let x := fun i => (if i = j then pop I else 0) - 1
  have eq (T : Finset I) : ∑ i ∈ T, x i = (if j ∈ T then pop I else 0) - T.card := by
    simp [x,sum_sub_distrib]
  let v : Game I := fun T => if T = S then pop I-1 else if T.card = 1 then 0
    else min 0 (∑ i ∈ T, x i)
  have hS := ((mem_proper S).mp hp).2
  have he := ((mem_proper S).mp hp).1.ne_empty
  have hv : Normal v := by simp [Normal,v,Ne.symm he]
  have hn' : 3 ≤ pop I := by unfold pop; exact_mod_cast hn
  have hg : v univ = 0 := by
    have ne : Fintype.card I ≠ 1 := by omega
    simp [v,Ne.symm hS,eq,ne,pop]
  have single (i : I) : v {i} = 0 := by
    have ne : ({i} : Finset I) ≠ S := by
      intro e
      rw [← e,card_singleton] at hs
      contradiction
    simp [v,ne]
  have nu : Nucleolus v True 0 := by
    refine ⟨⟨by simp [hg],fun _ i => by simp [single]⟩,fun y hy H => ?_⟩
    have hz : y = 0 := by
      funext i
      exact (sum_eq_zero_iff_of_nonneg (fun i _ => show 0 ≤ y i by
        simpa only [single] using hy.2 trivial i)).mp (hy.1.trans hg) i (mem_univ _)
    obtain ⟨r,hr,_⟩ := H
    rw [hz] at hr
    exact (lt_irrefl _) hr
  have hx : excess v 0 S = pop I-1 := by simp [excess,v]
  refine ⟨v,S,hv,hp,le_antisymm ?_ ?_,nu,hx⟩
  · refine (tax_iff v _).mpr ⟨one_pos.le,(tax_witness _).mpr
      ⟨x,by simp [hg,eq,pop],fun T _ => ?_⟩⟩
    unfold excess v
    split
    next h =>
      subst T
      rw [eq,if_pos hj,hs]
      norm_num
    split
    next h =>
      rw [eq,h]
      split <;> norm_num
      linarith
    next => exact (sub_nonpos.mpr (min_le_right _ _)).trans one_pos.le
  have H := nucleolus_bound (by omega) nu S hp
  rw [hx] at H
  exact le_of_mul_le_mul_left (by simpa only [mul_one] using H) (by linarith : 0 < pop I-1)

end Papers.Shapley1953
