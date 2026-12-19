import Papers.Shapley1953.Elimination
import Papers.Shapley1953.Convex

/-!
Balancedness for real transfers. See §6, Bondareva (1963) and Shapley (1967).
Budget equality is encoded by two inequalities in the elimination proof.
-/

noncomputable section
open Finset
namespace Papers.Shapley1953
variable {I : Type} [Fintype I] [LinearOrder I]

def proper (I : Type) [Fintype I] [LinearOrder I] : Finset (Finset I) :=
  univ.filter fun S => S.Nonempty ∧ S ≠ univ

@[simp] theorem mem_proper (S : Finset I) : S ∈ proper I ↔ S.Nonempty ∧ S ≠ univ := by
  simp [proper]

def inc (S : Finset I) (i : I) : ℝ := if i ∈ S then 1 else 0
def dot (A : Finset (Finset I)) (w v : Game I) := ∑ S ∈ A, w S * v S
def cover (A : Finset (Finset I)) (w : Game I) (i : I) := dot A w (fun S => inc S i)
def Balanced (A : Finset (Finset I)) (w : Game I) :=
  (∀ S ∈ A, 0 ≤ w S) ∧ ∀ i, cover A w i = 1
def Feasible (A : Finset (Finset I)) (v : Game I) (b : ℝ) :=
  ∃ x : I → ℝ, (∑ i, x i) = b ∧ ∀ S ∈ A, v S ≤ ∑ i ∈ S, x i

theorem incidence (S : Finset I) (x : I → ℝ) :
    ∑ i, inc S i * x i = ∑ i ∈ S, x i := by
  simp [inc, ite_mul, sum_ite_mem]

theorem accounts (A : Finset (Finset I)) (w : Game I) (x : I → ℝ) :
    ∑ S ∈ A, w S * ∑ i ∈ S, x i = ∑ i, cover A w i * x i := by
  simp_rw [← incidence _ x, mul_sum, cover, dot, sum_mul, mul_assoc]
  exact sum_comm

theorem necessity {A : Finset (Finset I)} {v : Game I} {b : ℝ}
    (hf : Feasible A v b) (w : Game I) (hw : Balanced A w) : dot A w v ≤ b := by
  obtain ⟨x,hx,hs⟩ := hf
  calc
    _ ≤ ∑ S ∈ A, w S * ∑ i ∈ S, x i :=
      sum_le_sum fun S h => mul_le_mul_of_nonneg_left (hs S h) (hw.1 S h)
    _ = b := by simp [accounts, hw.2, hx]

def Certified (A : Finset (Finset I)) (v : Game I) (b : ℝ) (r : Row I) :=
  ∃ (w : Game I) (k : ℝ), (∀ S ∈ A, 0 ≤ w S) ∧
    (∀ i, r.1 i = cover A w i - k) ∧ r.2 = dot A w v - k * b

omit [Fintype I] [LinearOrder I] in
theorem dot_blend (A : Finset (Finset I)) (w u v : Game I) (a b : ℝ) :
    dot A (fun S => a * w S + b * u S) v = a * dot A w v + b * dot A u v := by
  simp only [dot, add_mul, mul_assoc, sum_add_distrib, mul_sum]

omit [Fintype I] in
theorem cert_blend {A : Finset (Finset I)} {v : Game I} {b : ℝ}
    (r s : Row I) (hr : Certified A v b r) (hs : Certified A v b s)
    (a d : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d) : Certified A v b (blend a d r s) := by
  obtain ⟨w,k,hw,hr,hr'⟩ := hr
  obtain ⟨u,l,hu,hs,hs'⟩ := hs
  refine ⟨fun S => a*w S + d*u S, a*k + d*l,
    fun S h => add_nonneg (mul_nonneg ha (hw S h)) (mul_nonneg hd (hu S h)), ?_, ?_⟩
  · intro i
    simp only [blend,hr,hs,cover,dot_blend]
    ring
  simp only [blend,hr',hs',dot_blend]
  ring

variable [Nonempty I]
omit [Fintype I] in
theorem zero_cert {A : Finset (Finset I)} {v : Game I} {b : ℝ}
    (ha : ∀ S ∈ A, S.Nonempty) (h : ∀ w, Balanced A w → dot A w v ≤ b)
    (r : Row I) (hr : Certified A v b r) (hz : ∀ i, r.1 i = 0) : r.2 ≤ 0 := by
  obtain ⟨w,k,hw,hr,hr'⟩ := hr
  have eq (i : I) : cover A w i = k := sub_eq_zero.mp ((hr i).symm.trans (hz i))
  rw [hr',sub_nonpos]
  by_cases pos : 0 < k
  · have hb : Balanced A (fun S => w S / k) := by
      refine ⟨fun S hs => div_nonneg (hw S hs) pos.le, fun i => ?_⟩
      unfold cover dot
      simp_rw [div_mul_eq_mul_div, ← sum_div]
      exact (div_eq_iff pos.ne').mpr (by rw [one_mul]; exact eq i)
    have H := h _ hb
    unfold dot at *
    simp_rw [div_mul_eq_mul_div, ← sum_div] at H
    rw [mul_comm k]
    exact (div_le_iff₀ pos).mp H
  have hn (i : I) (S : Finset I) (hs : S ∈ A) : 0 ≤ w S * inc S i :=
    mul_nonneg (hw S hs) (by unfold inc; split <;> simp)
  obtain ⟨i⟩ := ‹Nonempty I›
  have zero : k = 0 := le_antisymm (le_of_not_gt pos) ((eq i) ▸
    (show 0 ≤ cover A w i from sum_nonneg (hn i)))
  rw [zero,zero_mul]
  apply le_of_eq
  apply sum_eq_zero
  intro S hs
  obtain ⟨j,hj⟩ := ha S hs
  have H := (sum_eq_zero_iff_of_nonneg (hn j)).mp ((eq j).trans zero) S hs
  simp only [inc,if_pos hj,mul_one] at H
  rw [H,zero_mul]

theorem duality (A : Finset (Finset I)) (ha : ∀ S ∈ A, S.Nonempty) (v : Game I) (b : ℝ) :
    Feasible A v b ↔ ∀ w, Balanced A w → dot A w v ≤ b := by
  classical
  refine ⟨necessity, fun h => ?_⟩
  let row := fun S => (inc S, v S)
  let budget := fun k : ℝ => ((fun _ : I => -k), -k*b)
  let R := insert (budget 1) (insert (budget (-1)) (A.image row))
  have base (k : ℝ) : Certified A v b (budget k) := by
    refine ⟨0,k,by simp,?_,?_⟩ <;> simp [budget, cover, dot]
  have cert : ∀ r ∈ R, Certified A v b r := by
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · exact base _
    rcases mem_insert.mp hr with rfl | hr
    · exact base _
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hr
    refine ⟨fun T => if S = T then 1 else 0,0,fun _ _ => by dsimp; split <;> simp, ?_, ?_⟩ <;>
      simp [row,cover,dot,ite_mul,hs]
  obtain ⟨x,hx⟩ := eliminate _ cert_blend (zero_cert ha h) univ R cert (by simp)
  refine ⟨x,?_,fun S hs => ?_⟩
  · have H := hx (budget 1) (by simp [R])
    have G := hx (budget (-1)) (by simp [R])
    exact le_antisymm (by simpa [budget,sum_neg_distrib] using H) (by simpa [budget] using G)
  have H := hx (row S) (by
    simp only [R]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hs)))
  simpa only [row,incidence] using H

omit [Nonempty I] in
theorem core_feasible {v : Game I} (hv : Normal v) :
    (∃ x, Core v x) ↔ Feasible (proper I) v (v univ) := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,hx.1,fun S _ => hx.2 S⟩
  rintro ⟨x,hx,hs⟩
  refine ⟨x,hx,fun S => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hn
  · simp [show v ∅ = 0 from hv]
  by_cases e : S = univ
  · exact e.symm ▸ hx.ge
  exact hs S ((mem_proper S).mpr ⟨hn,e⟩)

theorem bondareva_shapley {v : Game I} (hv : Normal v) :
    (∃ x, Core v x) ↔ ∀ w, Balanced (proper I) w → dot (proper I) w v ≤ v univ :=
  (core_feasible hv).trans (duality _ (fun S h => ((mem_proper S).mp h).1) _ _)

end Papers.Shapley1953
