import Papers.Shapley1953.Balance
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
Prices of joint repairs and two distances to balanced games. See §§7–8.
The subsidy variable is in per capita units. The tax applies once per proper coalition.
-/

noncomputable section
open Finset
namespace Papers.Shapley1953
variable {I : Type} [Fintype I] [LinearOrder I]

def pop (I : Type) [Fintype I] : ℝ := Fintype.card I
def mass (w : Game I) := ∑ S ∈ proper I, w S
def gap (v w : Game I) := dot (proper I) w v - v univ
/-- Per capita budget injection s and one charge t per deviating coalition. -/
def Repair (v : Game I) (s t : ℝ) :=
  Feasible (proper I) (fun S => v S - t) (v univ + pop I * s)

theorem sizes {S : Finset I} (hs : S ∈ proper I) :
    1 ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ pop I - 1 := by
  obtain ⟨h,e⟩ := (mem_proper S).mp hs
  have H := card_lt_card (ssubset_univ_iff.mpr e)
  rw [card_univ] at H
  unfold pop
  exact ⟨by exact_mod_cast h.card_pos, (by
    have : (S.card : ℝ) + 1 ≤ Fintype.card I := by exact_mod_cast H
    linarith)⟩

theorem mass_bounds {w : Game I} (hw : Balanced (proper I) w) :
    mass w ≤ pop I ∧ pop I ≤ (pop I - 1) * mass w := by
  have he := accounts w (fun _ => (1:ℝ)) (A := proper I)
  simp only [sum_const, nsmul_eq_mul, mul_one, hw.2, card_univ] at he
  constructor
  · unfold pop
    rw [← he]
    exact sum_le_sum (fun S hs => le_mul_of_one_le_right (hw.1 S hs) (sizes hs).1)
  unfold mass
  rw [mul_comm, sum_mul]
  exact le_trans (le_of_eq he.symm)
    (sum_le_sum fun S hs => mul_le_mul_of_nonneg_left (sizes hs).2 (hw.1 S hs))

variable [Nonempty I]

omit [LinearOrder I] in
theorem pop_one : 1 ≤ pop I := by
  unfold pop
  exact_mod_cast Fintype.card_pos (α := I)

omit [LinearOrder I] in
theorem pop_pos : 0 < pop I := lt_of_lt_of_le one_pos pop_one

theorem mass_one {w : Game I} (hw : Balanced (proper I) w) : 1 ≤ mass w := by
  have hn : 0 ≤ mass w := sum_nonneg hw.1
  have H := (mass_bounds hw).2
  apply le_of_mul_le_mul_left _ (pop_pos (I := I))
  linarith

theorem repair_iff (v : Game I) (s t : ℝ) :
    Repair v s t ↔ ∀ w, Balanced (proper I) w → gap v w ≤ pop I * s + mass w * t := by
  unfold Repair
  rw [duality _ (fun S h => ((mem_proper S).mp h).1)]
  apply forall_congr'
  intro w
  apply forall_congr'
  intro _
  unfold dot gap mass
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
  unfold dot
  constructor <;> intro h <;> linarith

def quotes (v : Game I) (a b : ℝ) : Set ℝ :=
  insert 0 {q | ∃ w, Balanced (proper I) w ∧ q = gap v w / (pop I * a + mass w * b)}
def price (v : Game I) (a b : ℝ) := sSup (quotes v a b)
def Direction (a b : ℝ) := 0 ≤ a ∧ 0 ≤ b ∧ 1 ≤ a+b

theorem slope {w : Game I} (hw : Balanced (proper I) w) {a b : ℝ} (hd : Direction a b) :
    1 ≤ pop I * a + mass w * b :=
  hd.2.2.trans (add_le_add (le_mul_of_one_le_left hd.1 pop_one)
    (le_mul_of_one_le_left hd.2.1 (mass_one hw)))

theorem upper_iff (v : Game I) {a b : ℝ} (hd : Direction a b) (r : ℝ) :
    r ∈ upperBounds (quotes v a b) ↔ 0 ≤ r ∧ Repair v (a*r) (b*r) := by
  rw [repair_iff]
  constructor
  · intro h
    refine ⟨h (Set.mem_insert _ _), fun w hw => ?_⟩
    have H := (div_le_iff₀ (lt_of_lt_of_le one_pos (slope hw hd))).mp
      (h (Set.mem_insert_of_mem 0 (show _ ∈ {q | ∃ u, Balanced (proper I) u ∧
        q = gap v u / (pop I * a + mass u * b)} from ⟨w,hw,rfl⟩)))
    linarith
  rintro ⟨hr,h⟩ q (rfl | ⟨w,hw,rfl⟩)
  · exact hr
  apply (div_le_iff₀ (lt_of_lt_of_le one_pos (slope hw hd))).mpr
  linarith [h w hw]

theorem quotes_bounded (v : Game I) {a b : ℝ} (hd : Direction a b) :
    BddAbove (quotes v a b) := by
  obtain ⟨S,_,hs⟩ := univ.exists_max_image (fun T => |v T|) univ_nonempty
  let R := pop I * |v S| + |v univ|
  have hr : 0 ≤ R := add_nonneg (mul_nonneg pop_pos.le (abs_nonneg _)) (abs_nonneg _)
  refine ⟨R, ?_⟩
  rintro q (rfl | ⟨w,hw,rfl⟩)
  · exact hr
  apply (div_le_iff₀ (lt_of_lt_of_le one_pos (slope hw hd))).mpr
  apply le_trans _ (le_mul_of_one_le_right hr (slope hw hd))
  have H : dot (proper I) w v ≤ mass w * |v S| := by
    unfold mass
    rw [sum_mul]
    exact sum_le_sum fun T ht => mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (hs T (mem_univ _))) (hw.1 T ht)
  unfold gap R
  linarith [mul_le_mul_of_nonneg_right (mass_bounds hw).1 (abs_nonneg (v S)), neg_le_abs (v univ)]

theorem price_iff (v : Game I) {a b : ℝ} (hd : Direction a b) (r : ℝ) :
    price v a b ≤ r ↔ 0 ≤ r ∧ Repair v (a*r) (b*r) := by
  rw [← upper_iff v hd]
  exact ⟨fun h _ hq => (le_csSup (quotes_bounded v hd) hq).trans h,
    fun h => csSup_le ⟨0,Set.mem_insert _ _⟩ (fun _ hq => h hq)⟩

def subsidy (v : Game I) := price v 1 0
def tax (v : Game I) := price v 0 1
def distance (v : Game I) := price v (1 / pop I) 1

theorem subsidy_iff (v : Game I) (r : ℝ) : subsidy v ≤ r ↔ 0 ≤ r ∧ Repair v r 0 := by
  simpa [subsidy] using price_iff v (a:=1) (b:=0) (by norm_num [Direction]) r

theorem tax_iff (v : Game I) (r : ℝ) : tax v ≤ r ↔ 0 ≤ r ∧ Repair v 0 r := by
  simpa [tax] using price_iff v (a:=0) (b:=1) (by norm_num [Direction]) r

theorem distance_iff (v : Game I) (r : ℝ) :
    distance v ≤ r ↔ 0 ≤ r ∧ Repair v (r / pop I) r := by
  have h := div_nonneg one_pos.le (pop_pos (I:=I)).le
  simpa [distance,div_eq_mul_inv,mul_comm] using
    price_iff v (a:=1 / pop I) (b:=1) ⟨h,one_pos.le,by linarith⟩ r

theorem no_tax {v : Game I} (hv : Normal v) : tax v = 0 ↔ ∃ x, Core v x := by
  have h := ((tax_iff v _).mp le_rfl).1
  rw [show tax v = 0 ↔ tax v ≤ 0 from ⟨fun e => e.le, fun e => le_antisymm e h⟩,
    tax_iff, core_feasible hv]
  simp [Repair]

def Near (v : Game I) (r : ℝ) (fixed : Prop) :=
  ∃ u, Normal u ∧ (∃ x, Core u x) ∧ (fixed → u univ = v univ) ∧ ∀ S, |u S - v S| ≤ r

theorem near_iff {v : Game I} (hv : Normal v) (r d : ℝ) (fixed : Prop)
    (hd : (fixed ∧ d = 0) ∨ (¬fixed ∧ d = r)) :
    Near v r fixed ↔ 0 ≤ r ∧ Repair v (d / pop I) r := by
  have hp : pop I ≠ 0 := pop_pos.ne'
  unfold Repair
  rw [mul_div_cancel₀ _ hp]
  constructor
  · rintro ⟨u,_,⟨x,hx⟩,hf,hu⟩
    have hr := (abs_nonneg _).trans (hu ∅)
    refine ⟨hr, (duality _ (fun S h => ((mem_proper S).mp h).1) _ _).mpr (fun w hw => ?_)⟩
    have H := necessity (A:=proper I) (v:=u) (b:=u univ)
      ⟨x,hx.1,fun S _ => hx.2 S⟩ w hw
    refine le_trans (b := dot (proper I) w u) (sum_le_sum fun S hs =>
      mul_le_mul_of_nonneg_left ?_ (hw.1 S hs)) ?_
    · linarith [(abs_le.mp (hu S)).1]
    rcases hd with ⟨h,rfl⟩ | ⟨_,rfl⟩
    · linarith [hf h]
    linarith [(abs_le.mp (hu univ)).2]
  rintro ⟨hr,h⟩
  let u : Game I := fun S => if S = univ then v univ + d else if S = ∅ then 0 else v S - r
  have hn : Normal u := by simp [Normal,u,univ_nonempty.ne_empty.symm]
  have hu : u univ = v univ + d := by simp [u]
  refine ⟨u,hn,(core_feasible hn).mpr ?_,?_,?_⟩
  · obtain ⟨x,hx,hg⟩ := h
    refine ⟨x,hx.trans hu.symm,fun S hs => ?_⟩
    obtain ⟨hn,he⟩ := (mem_proper S).mp hs
    simpa [u,he,hn.ne_empty] using hg S hs
  · intro hf
    rcases hd with ⟨_,he⟩ | ⟨h,_⟩
    · simp [hu,he]
    exact (h hf).elim
  intro S
  by_cases hs : S = univ
  · subst S
    rcases hd with ⟨_,he⟩ | ⟨_,he⟩ <;> simp [hu,he,abs_of_nonneg hr,hr]
  by_cases he : S = ∅
  · subst S; simp [show u ∅ = 0 from hn,show v ∅ = 0 from hv,hr]
  simp [u,hs,he,abs_of_nonneg hr]

theorem full_distance {v : Game I} (hv : Normal v) (r : ℝ) :
    distance v ≤ r ↔ Near v r False :=
  (distance_iff v r).trans (near_iff hv r r False (.inr ⟨id,rfl⟩)).symm

theorem fixed_distance {v : Game I} (hv : Normal v) (r : ℝ) :
    tax v ≤ r ↔ Near v r True := by
  simpa only [zero_div] using (tax_iff v r).trans
    (by simpa using (near_iff hv r 0 True (.inl ⟨trivial,rfl⟩)).symm :
      (0 ≤ r ∧ Repair v 0 r) ↔ Near v r True)

theorem necessary_pair {v : Game I} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : Repair v s t) : subsidy v ≤ s + t ∧ tax v ≤ t + ((pop I - 1) * s) := by
  have hp : 0 ≤ pop I - 1 := sub_nonneg.mpr pop_one
  constructor
  · refine (subsidy_iff v _).mpr ⟨add_nonneg hs ht, (repair_iff _ _ _).mpr ?_⟩
    intro w hw
    linarith [(repair_iff _ _ _).mp h w hw,mul_le_mul_of_nonneg_right (mass_bounds hw).1 ht]
  refine (tax_iff v _).mpr ⟨add_nonneg ht (mul_nonneg hp hs),(repair_iff _ _ _).mpr ?_⟩
  intro w hw
  linarith [(repair_iff _ _ _).mp h w hw,mul_le_mul_of_nonneg_right (mass_bounds hw).2 hs]

theorem endpoint_bounds (v : Game I) :
    subsidy v ≤ tax v ∧ tax v ≤ (pop I - 1) * subsidy v := by
  obtain ⟨hs,hS⟩ := (subsidy_iff v _).mp le_rfl
  obtain ⟨ht,hT⟩ := (tax_iff v _).mp le_rfl
  simpa using And.intro (necessary_pair le_rfl ht hT).1 (necessary_pair hs le_rfl hS).2

theorem sufficient_pair {v : Game I} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hc : 0 < subsidy v) (h : subsidy v * tax v ≤ s * tax v + t * subsidy v) :
    Repair v s t := by
  have he := hc.trans_le (endpoint_bounds v).1
  apply (repair_iff _ _ _).mpr
  intro w hw
  have H := (repair_iff _ _ _).mp ((subsidy_iff v _).mp le_rfl).2 w hw
  have G := (repair_iff _ _ _).mp ((tax_iff v _).mp le_rfl).2 w hw
  rcases le_total (gap v w) 0 with neg | pos
  · exact neg.trans (add_nonneg (mul_nonneg pop_pos.le hs)
      (mul_nonneg (one_pos.le.trans (mass_one hw)) ht))
  apply le_of_mul_le_mul_right _ (mul_pos hc he)
  linarith [mul_le_mul_of_nonneg_left h pos,
    mul_le_mul_of_nonneg_right H (mul_nonneg hs he.le),
    mul_le_mul_of_nonneg_right G (mul_nonneg ht hc.le)]

theorem distance_bounds {v : Game I} (hc : 0 < subsidy v) :
    pop I * subsidy v / (pop I + 1) ≤ distance v ∧
    pop I * tax v / (2 * pop I - 1) ≤ distance v ∧
    distance v ≤ pop I * subsidy v * tax v / (tax v + pop I * subsidy v) := by
  obtain ⟨hd,hD⟩ := (distance_iff v _).mp le_rfl
  have hp := pop_pos (I:=I)
  obtain ⟨a,b⟩ := necessary_pair (div_nonneg hd hp.le) hd hD
  have h1 := pop_one (I:=I)
  have he := hc.trans_le (endpoint_bounds v).1
  have H := mul_div_cancel₀ (distance v) hp.ne'
  refine ⟨(div_le_iff₀ (by linarith : 0 < pop I + 1)).mpr ?_,
    (div_le_iff₀ (by linarith : 0 < 2 * pop I - 1)).mpr ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left a hp.le]
  · linarith [mul_le_mul_of_nonneg_left b hp.le, congrArg (fun x => pop I * x) H]
  let r := pop I * subsidy v * tax v / (tax v + pop I * subsidy v)
  have hd' : 0 < tax v + pop I * subsidy v := by positivity
  have hr : 0 ≤ r := by unfold r; positivity
  refine (distance_iff v _).mpr ⟨hr, sufficient_pair (div_nonneg hr hp.le) hr hc ?_⟩
  have eq : r * (tax v + pop I * subsidy v) = pop I * subsidy v * tax v :=
    div_mul_cancel₀ _ hd'.ne'
  apply le_of_mul_le_mul_left _ hp
  change _ ≤ pop I * (r / pop I * tax v + r * subsidy v)
  linarith [congrArg (fun x => x * tax v) (mul_div_cancel₀ r hp.ne')]

end Papers.Shapley1953
