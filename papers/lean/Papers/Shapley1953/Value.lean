import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Permutation ranks, telescoping and axioms. See §2 of the accompanying paper.
-/

noncomputable section
open Finset
namespace Papers.Shapley1953
variable {I : Type} [Fintype I] [LinearOrder I]
abbrev Game (I : Type) := Finset I → ℝ
abbrev Rule (I : Type) := Game I → I → ℝ

def Normal (v : Game I) := v ∅ = 0
def delta (v : Game I) (i : I) (S : Finset I) := v (insert i S) - v S
def pred (p : Equiv.Perm I) (i : I) := univ.filter fun j => p j < p i
def marginal (v : Game I) (p : Equiv.Perm I) (i : I) := delta v i (pred p i)
def count (I : Type) [Fintype I] [LinearOrder I] : ℝ := Fintype.card (Equiv.Perm I)
def phi (v : Game I) (i : I) := (∑ p, marginal v p i) / count I
def Efficient (f : Rule I) := ∀ v, Normal v → ∑ i, f v i = v univ
def Twins (v : Game I) (i j : I) := ∀ S : Finset I,
  i ∉ S → j ∉ S → v (insert i S) = v (insert j S)
def SymmetricRule (f : Rule I) := ∀ v, Normal v → ∀ i j, Twins v i j → f v i = f v j
def NullRule (f : Rule I) := ∀ v, Normal v → ∀ i, (∀ S, i ∉ S → delta v i S = 0) → f v i = 0
def AddRule (f : Rule I) := ∀ v w, Normal v → Normal w → ∀ i, f (v+w) i = f v i + f w i
def StrongMono (f : Rule I) := ∀ v w, Normal v → Normal w → ∀ i,
  (∀ S, i ∉ S → delta v i S ≤ delta w i S) → f v i ≤ f w i
def LocalRule (f : Rule I) := ∀ v w, Normal v → Normal w → ∀ i,
  (∀ S, i ∉ S → delta v i S = delta w i S) → f v i = f w i

theorem count_pos : 0 < count I := by unfold count; positivity

@[simp] theorem pred_mem (p : Equiv.Perm I) (i j : I) : j ∈ pred p i ↔ p j < p i := by
  simp [pred]

theorem max_erase {p : Equiv.Perm I} {S : Finset I} {i : I}
    (h : ∀ j ∈ S, p j ≤ p i) : S.erase i ⊆ pred p i := by
  intro j hj
  obtain ⟨hne, hm⟩ := mem_erase.mp hj
  exact (pred_mem _ _ _).mpr ((h j hm).lt_of_ne (p.injective.ne hne))

def Initial (p : Equiv.Perm I) (S : Finset I) := ∀ i ∈ S, pred p i ⊆ S

theorem telescope {v : Game I} (hv : Normal v) (p : Equiv.Perm I) (S : Finset I)
    (hs : Initial p S) : ∑ i ∈ S, marginal v p i = v S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · exact (sum_empty).trans hv.symm
    obtain ⟨i, hi, hx⟩ := S.exists_max_image p hn
    have he : S.erase i = pred p i := by
      refine Subset.antisymm (max_erase hx) fun j hj => mem_erase.mpr ⟨?_, hs i hi hj⟩
      rintro rfl
      simp at hj
    have hd : Initial p (S.erase i) := by
      rw [he]
      intro j hj k hk
      exact (pred_mem _ _ _).mpr (lt_trans ((pred_mem _ _ _).mp hk) ((pred_mem _ _ _).mp hj))
    rw [← sum_erase_add S _ hi, ih _ (erase_ssubset hi) hd]
    unfold marginal delta
    rw [← he, insert_erase hi]
    ring

theorem phi_efficient : Efficient (phi (I := I)) := by
  intro v hv
  unfold phi
  rw [← sum_div, sum_comm]
  simp only [telescope hv _ univ (fun _ _ => subset_univ _), sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ count_pos.ne'

theorem phi_strong : StrongMono (phi (I := I)) := by
  intro v w _ _ i h
  exact div_le_div_of_nonneg_right (sum_le_sum fun p _ => h (pred p i) (by simp)) count_pos.le

theorem phi_null : NullRule (phi (I := I)) := by
  intro v _ i h
  unfold phi marginal
  rw [sum_eq_zero (fun p _ => h _ (by simp)), zero_div]

omit [Fintype I] in
theorem delta_add (v w : Game I) (i : I) (S : Finset I) :
    delta (v+w) i S = delta v i S + delta w i S := by
  simp only [delta, Pi.add_apply]
  ring

theorem phi_add : AddRule (phi (I := I)) := by
  intro v w _ _ i
  simp only [phi, marginal, delta_add, sum_add_distrib, add_div]

theorem swap_marginal (v : Game I) (i j : I) (h : Twins v i j) (p : Equiv.Perm I) :
    marginal v p i = marginal v (p * Equiv.swap i j) j := by
  by_cases e : i = j
  · subst j; simp; rfl
  let S := (pred p i).erase j
  have hi : i ∉ S := by simp [S]
  have hj : j ∉ S := by simp [S]
  have aux : ∀ k, k ≠ i → k ≠ j →
      (k ∈ pred (p * Equiv.swap i j) j ↔ k ∈ S) := by
    intro k a b
    simp [S, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne a b, b]
  unfold marginal delta
  by_cases hjp : j ∈ pred p i
  · have eq : pred (p * Equiv.swap i j) j = insert i S := by
      ext k
      by_cases a : k = i
      · subst k; simpa [Equiv.Perm.mul_apply] using hjp
      by_cases b : k = j
      · subst k; simp [Ne.symm e, hj]
      simp [aux k a b, a]
    have hp : pred p i = insert j S := (insert_erase hjp).symm
    rw [eq, hp, insert_comm, h S hi hj]
  · have eq : pred (p * Equiv.swap i j) j = S := by
      ext k
      by_cases a : k = i
      · subst k; simpa [Equiv.Perm.mul_apply, hi] using hjp
      by_cases b : k = j
      · subst k; simp [hj]
      exact aux k a b
    have hp : pred p i = S := (erase_eq_of_notMem hjp).symm
    rw [eq, hp, h S hi hj]

theorem phi_symmetric : SymmetricRule (phi (I := I)) := by
  intro v _ i j h
  unfold phi
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ (swap_marginal v i j h)

end Papers.Shapley1953
