import Papers.Shapley1953.Value
import Mathlib.Data.Fin.Tuple.Sort

/-!
Core geometry for convex games. See §§4–5 and Shapley (1971), Cores of Convex Games.
The vertex average counts the number of orders producing each vertex.
-/

noncomputable section
open Finset
namespace Papers.Shapley1953
variable {I : Type} [Fintype I] [LinearOrder I]

def Core (v : Game I) (x : I → ℝ) := (∑ i, x i) = v univ ∧ ∀ S, v S ≤ ∑ i ∈ S, x i
def Super (v : Game I) := ∀ A B, v A + v B ≤ v (A ∪ B) + v (A ∩ B)
def Vertex (v : Game I) (x : I → ℝ) := Core v x ∧
  ∀ y z, Core v y → Core v z → ∀ t : ℝ, 0 < t → t < 1 →
    (∀ i, x i = t * y i + (1-t) * z i) → y = x
def Relative (v : Game I) (x : I → ℝ) := Core v x ∧
  ∀ y, Core v y → ∃ z, Core v z ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    ∀ i, x i = t * y i + (1-t) * z i

omit [Fintype I] in
theorem increasing {v : Game I} (h : Super v) {S T : Finset I} {i : I}
    (hs : S ⊆ T) (hi : i ∉ T) : delta v i S ≤ delta v i T := by
  have a : insert i S ∪ T = insert i T := by rw [insert_union, union_eq_right.mpr hs]
  have b : insert i S ∩ T = S := by
    ext j
    by_cases e : j = i
    · subst j; simp [hi, show i ∉ S from fun hm => hi (hs hm)]
    simp only [mem_inter, mem_insert, e, false_or, and_iff_left_iff_imp]
    exact fun h => hs h
  have H := h (insert i S) T
  rw [a,b] at H
  unfold delta
  linarith

theorem marginal_core {v : Game I} (hv : Normal v) (h : Super v) (p : Equiv.Perm I) :
    Core v (marginal v p) := by
  refine ⟨telescope hv p univ (fun _ _ => subset_univ _), fun S => ?_⟩
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · simp [show v ∅ = 0 from hv]
    obtain ⟨i,hi,hx⟩ := S.exists_max_image p hn
    have H := increasing h (max_erase hx) (show i ∉ pred p i by simp)
    unfold delta at H
    rw [insert_erase hi] at H
    rw [← sum_erase_add S _ hi]
    unfold marginal delta at *
    linarith [ih _ (erase_ssubset hi)]

theorem phi_sum (v : Game I) (S : Finset I) :
    ∑ i ∈ S, phi v i = (∑ p, ∑ i ∈ S, marginal v p i) / count I := by
  unfold phi
  rw [← sum_div, sum_comm]

theorem phi_core {v : Game I} (hv : Normal v) (h : Super v) : Core v (phi v) := by
  refine ⟨phi_efficient _ hv, fun S => ?_⟩
  rw [phi_sum, le_div_iff₀ count_pos, mul_comm]
  simpa only [sum_const, card_univ, nsmul_eq_mul, count] using
    sum_le_sum (s := univ) (fun p _ => (marginal_core hv h p).2 S)

omit [Fintype I] in
theorem sort_rank [Finite I] {B : Type} [LinearOrder B] (f : I → B) :
    ∃ p : Equiv.Perm I, ∀ i j, p i ≤ p j → f i ≤ f j := by
  let := Fintype.ofFinite I
  let e := Fintype.orderIsoFinOfCardEq I rfl
  let q := Tuple.sort (f ∘ e)
  refine ⟨(e.symm.toEquiv.trans q.symm).trans e.toEquiv, fun i j h => ?_⟩
  change e (q.symm (e.symm i)) ≤ e (q.symm (e.symm j)) at h
  have H := Tuple.monotone_sort (f ∘ e) (e.le_iff_le.mp h)
  change f (e (q (q.symm (e.symm i)))) ≤ f (e (q (q.symm (e.symm j)))) at H
  simpa using H

theorem prefix_order (S : Finset I) : ∃ p, Initial p S := by
  obtain ⟨p,h⟩ := sort_rank (fun i => if i ∈ S then 0 else 1 : I → ℕ)
  refine ⟨p, fun i hi j hj => ?_⟩
  by_contra hn
  have := h j i ((pred_mem _ _ _).mp hj).le
  simp [hn,hi] at this

theorem strict_iff {v : Game I} (hv : Normal v) (h : Super v) (S : Finset I) :
    v S < ∑ i ∈ S, phi v i ↔ v S + v Sᶜ < v univ := by
  constructor
  · intro hs
    have H := phi_core hv h
    linarith [H.1, H.2 (Sᶜ), sum_add_sum_compl S (phi v)]
  intro hs
  obtain ⟨p,hp⟩ := prefix_order Sᶜ
  have H : v S < ∑ i ∈ S, marginal v p i := by
    linarith [telescope hv p _ hp, (marginal_core hv h p).1, sum_add_sum_compl S (marginal v p)]
  rw [phi_sum, lt_div_iff₀ count_pos, mul_comm]
  simpa only [sum_const, card_univ, nsmul_eq_mul, count] using
    sum_lt_sum (s := univ) (fun q _ => (marginal_core hv h q).2 S) ⟨p,mem_univ _,H⟩

theorem marginal_vertex {v : Game I} (hv : Normal v) (h : Super v) (p : Equiv.Perm I) :
    Vertex v (marginal v p) := by
  refine ⟨marginal_core hv h p, fun y z hy hz t ht ht' he => ?_⟩
  have tight : ∀ S, Initial p S → ∑ i ∈ S, y i = v S := by
    intro S hs
    have H := telescope hv p S hs
    simp_rw [he, sum_add_distrib, ← mul_sum] at H
    apply le_antisymm _ (hy.2 S)
    by_contra! hg
    nlinarith [mul_pos ht (sub_pos.mpr hg), mul_nonneg (sub_nonneg.mpr ht'.le)
      (sub_nonneg.mpr (hz.2 S))]
  funext i
  have a : Initial p (pred p i) := by
    intro j hj k hk
    simp only [pred_mem] at *
    exact lt_trans hk hj
  have b : Initial p (insert i (pred p i)) := by
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact subset_insert _ _
    exact Subset.trans (a _ hj) (subset_insert _ _)
  have H := tight _ b
  rw [sum_insert (by simp), tight _ a] at H
  unfold marginal delta
  linarith

omit [LinearOrder I] in
theorem extend_segment {v : Game I} {x y : I → ℝ} (hx : Core v x) (hy : Core v y)
    (h : ∀ S, (∑ i ∈ S, x i) = v S → (∑ i ∈ S, y i) = v S) :
    ∃ z, Core v z ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ i, x i = t * y i + (1-t) * z i := by
  let d := fun S : Finset I => (∑ i ∈ S, x i) - v S
  let e := fun S : Finset I => (∑ i ∈ S, y i) - v S
  let r := fun S => if 0 < e S then d S / e S else 1
  have hr : ∀ S, 0 < r S := by
    intro S
    unfold r
    split
    next he =>
      apply div_pos _ he
      apply lt_of_le_of_ne (sub_nonneg.mpr (hx.2 S))
      intro eq
      exact he.ne (sub_eq_zero.mpr (h S (sub_eq_zero.mp eq.symm))).symm
    next => exact one_pos
  obtain ⟨S,_,hs⟩ := univ.exists_min_image r univ_nonempty
  let t := min (r S) (1/2)
  have ht : 0 < t := lt_min (hr S) (by norm_num)
  have ht' : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hp := sub_pos.mpr ht'
  let z := fun i => (x i - t * y i) / (1-t)
  refine ⟨z, ⟨?_, ?_⟩, t, ht, ht', fun i => ?_⟩
  · unfold z
    rw [← sum_div, sum_sub_distrib, ← mul_sum, hx.1, hy.1, div_eq_iff hp.ne']
    ring
  · intro T
    have bound : t * e T ≤ d T := by
      by_cases he : 0 < e T
      · apply (le_div_iff₀ he).mp
        have H := (min_le_left (r S) (1/2 : ℝ)).trans (hs T (mem_univ _))
        simpa only [r, if_pos he] using H
      exact (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt he)).trans (sub_nonneg.mpr (hx.2 T))
    unfold z
    rw [← sum_div, sum_sub_distrib, ← mul_sum, le_div_iff₀ hp]
    unfold d e at bound
    linarith
  · unfold z
    rw [mul_div_cancel₀ _ hp.ne']
    ring

theorem phi_relative {v : Game I} (hv : Normal v) (h : Super v) : Relative v (phi v) := by
  refine ⟨phi_core hv h, fun y hy => extend_segment (phi_core hv h) hy ?_⟩
  intro S ht
  have hn := mt (strict_iff hv h S).mpr (not_lt_of_ge ht.le)
  linarith [hy.1, hy.2 S, hy.2 Sᶜ, sum_add_sum_compl S y]

theorem greedy {v : Game I} (hv : Normal v) {x : I → ℝ} (hx : Core v x)
    (w : I → ℝ) (p : Equiv.Perm I) (hp : ∀ i j, p i ≤ p j → w j ≤ w i)
    (S : Finset I) (hs : Initial p S) (hn : ∀ i ∈ S, 0 ≤ w i) :
    ∑ i ∈ S, w i * marginal v p i ≤ ∑ i ∈ S, w i * x i := by
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | H
    · simp
    obtain ⟨j,hj,hm⟩ := S.exists_max_image p H
    have hi : Initial p (S.erase j) := by
      intro i hI k hK
      refine mem_erase.mpr ⟨?_,hs i (mem_of_mem_erase hI) hK⟩
      rintro rfl
      exact (not_lt_of_ge (hm i (mem_of_mem_erase hI))) ((pred_mem _ _ _).mp hK)
    have ih' := ih _ (erase_ssubset hj) (fun i => w i - w j)
      (fun i k h => sub_le_sub (hp i k h) le_rfl) hi
      (fun i h => sub_nonneg.mpr (hp i j (hm i (mem_of_mem_erase h))))
    have aux (u : I → ℝ) : (∑ i ∈ S.erase j, (w i - w j) * u i) =
        (∑ i ∈ S, w i * u i) - w j * ∑ i ∈ S, u i := by
      rw [← sum_erase_add S (fun i => w i * u i) hj, ← sum_erase_add S u hj]
      simp_rw [sub_mul, sum_sub_distrib, ← mul_sum]
      ring
    rw [aux, aux, telescope hv p S hs] at ih'
    linarith [mul_le_mul_of_nonneg_left (hx.2 S) (hn j hj)]

theorem vertex_order {v : Game I} (hv : Normal v) (h : Super v) {x : I → ℝ}
    (hx : Vertex v x) : ∃ p, marginal v p = x := by
  let A := univ.filter (fun S : Finset I => ∑ i ∈ S, x i = v S)
  let w := fun i => ∑ S ∈ A, if i ∈ S then (1:ℝ) else 0
  have eq (u : I → ℝ) : (∑ i, w i * u i) = ∑ S ∈ A, ∑ i ∈ S, u i := by
    unfold w
    simp_rw [sum_mul, ite_mul, one_mul, zero_mul]
    rw [sum_comm]
    simp [sum_ite_mem]
  obtain ⟨p,hp⟩ := sort_rank (fun i => -w i)
  have H := greedy hv hx.1 w p (fun i j h => neg_le_neg_iff.mp (hp i j h))
    univ (fun _ _ => subset_univ _) (fun i _ => sum_nonneg fun _ _ => by split <;> simp)
  rw [eq,eq] at H
  have hm := marginal_core hv h p
  have tight : ∀ S, (∑ i ∈ S, x i) = v S → (∑ i ∈ S, marginal v p i) = v S := by
    intro S he
    apply le_antisymm _ (hm.2 S)
    by_contra! hg
    apply (not_lt_of_ge H)
    refine sum_lt_sum (fun T ht => ?_) ⟨S, mem_filter.mpr ⟨mem_univ _, he⟩, he.trans_lt hg⟩
    rw [(mem_filter.mp ht).2]
    exact hm.2 T
  obtain ⟨z,hz,t,ht,ht',he⟩ := extend_segment hx.1 hm tight
  exact ⟨p,hx.2 _ _ hm hz t ht ht' he⟩

theorem vertex_iff {v : Game I} (hv : Normal v) (h : Super v) (x : I → ℝ) :
    Vertex v x ↔ ∃ p, marginal v p = x := by
  refine ⟨vertex_order hv h, ?_⟩
  rintro ⟨p,rfl⟩
  exact marginal_vertex hv h p

open scoped Classical in
theorem vertex_barycenter {v : Game I} (hv : Normal v) (h : Super v) (i : I) :
    ∃ V : Finset (I → ℝ), (∀ x, x ∈ V ↔ Vertex v x) ∧
      phi v i = (∑ x ∈ V, ((univ.filter fun p => marginal v p = x).card : ℝ) * x i) / count I := by
  let V := univ.image (marginal v)
  refine ⟨V,fun x => by simp [V,vertex_iff hv h],?_⟩
  unfold phi
  have H := sum_fiberwise_of_maps_to (s:=univ) (t:=V) (g:=marginal v)
    (fun p hp => mem_image_of_mem _ hp) (fun p => marginal v p i)
  rw [← H]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro p hp
  rw [(mem_filter.mp hp).2]

end Papers.Shapley1953
