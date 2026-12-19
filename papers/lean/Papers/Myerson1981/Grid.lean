import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite interim menus and the exact discrete payment identity. -/
namespace Papers.Myerson1981
noncomputable section
open Finset
abbrev Row := ℕ → ℝ

structure Grid where
  m : ℕ
  v : Row
  F : Row
  base : 0 ≤ v 0
  strict : ∀ i j, i < j → j ≤ m → v i < v j
  left : F 0 = 0
  right : F (m+1) = 1
  full : ∀ i j, i < j → j ≤ m+1 → F i < F j

namespace Grid
variable (g : Grid)
def p (i : ℕ) := g.F (i+1) - g.F i
def R (i : ℕ) := (1 - g.F i) * g.v i
def raw (i : ℕ) := (g.R i - g.R (i+1)) / g.p i
def avg (x : Row) := ∑ i ∈ range (g.m+1), g.p i * x i
def inc (x : Row) := ∀ i j, i ≤ j → j ≤ g.m → x i ≤ x j
def IC (x t : Row) := ∀ i j, i ≤ g.m → j ≤ g.m →
    g.v i*x j - t j ≤ g.v i*x i - t i
def IR (x t : Row) := ∀ i, i ≤ g.m → t i ≤ g.v i*x i
def tight (x t : Row) := t 0 = g.v 0*x 0 ∧
    ∀ i, i < g.m → t (i+1)-t i = g.v (i+1)*(x (i+1)-x i)
def loss (x t : Row) := g.v 0*x 0-t 0 + ∑ i ∈ range g.m,
    (1-g.F (i+1))*(g.v (i+1)*(x (i+1)-x i)-(t (i+1)-t i))

theorem mass (i : ℕ) (h : i ≤ g.m) : 0 < g.p i :=
  sub_pos.mpr (g.full i (i+1) (by omega) (by omega))

theorem cdf (i : ℕ) (h : i ≤ g.m + 1) : 0 ≤ g.F i ∧ g.F i ≤ 1 := by
  constructor
  · rw [← g.left]; exact (Nat.zero_le i).eq_or_lt.elim (fun e => by rw [e]) fun l =>
      (g.full _ _ l h).le
  · rw [← g.right]; exact h.eq_or_lt.elim (fun e => by rw [e]) fun l =>
      (g.full _ _ l le_rfl).le

theorem valMono : g.inc g.v := by
  intro i j h k
  exact h.eq_or_lt.elim (fun e => by rw [e]) fun l => (g.strict _ _ l k).le

theorem avg_mono {x y : Row} (h : ∀ i, i ≤ g.m → x i ≤ y i) : g.avg x ≤ g.avg y :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i (Nat.le_of_lt_succ (mem_range.mp hi)))
    (g.mass i (Nat.le_of_lt_succ (mem_range.mp hi))).le

theorem parts (S x : Row) (m : ℕ) :
    (∑ i ∈ range (m+1), (S i-S (i+1))*x i) =
    S 0*x 0 + (∑ i ∈ range m, S (i+1)*(x (i+1)-x i)) - S (m+1)*x m := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ _ m]
    ring

theorem layers (x : Row) : g.avg x =
    x 0 + ∑ i ∈ range g.m, (1-g.F (i+1))*(x (i+1)-x i) := by
  simpa [avg,p,g.left,g.right] using parts (fun i => 1-g.F i) x g.m

theorem avg_const (a : ℝ) : g.avg (fun _ => a) = a := by simp [layers]

theorem sorting {x t : Row} (h : g.IC x t) : g.inc x := by
  intro i j l k
  rcases l.eq_or_lt with e|e
  · rw [e]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (g.strict i j e k))
  linarith [h i j (by omega) k,h j i k (by omega)]

theorem payment (x t : Row) :
    g.avg t + g.loss x t = g.avg (fun i => g.raw i*x i) := by
  have e : g.avg (fun i => g.raw i*x i) =
      ∑ i ∈ range (g.m+1), (g.R i-g.R (i+1))*x i := by
    apply sum_congr rfl
    intro i hi
    dsimp only
    rw [raw, ← mul_assoc,
      mul_div_cancel₀ _ (g.mass i (Nat.le_of_lt_succ (mem_range.mp hi))).ne']
  rw [e,parts,g.layers]
  unfold R loss
  rw [g.left,g.right]
  have eq : (∑ i ∈ range g.m, (1-g.F (i+1))*(g.v (i+1)*(x (i+1)-x i)-(t (i+1)-t i))) =
      (∑ i ∈ range g.m, (1-g.F (i+1))*g.v (i+1)*(x (i+1)-x i)) -
      ∑ i ∈ range g.m, (1-g.F (i+1))*(t (i+1)-t i) := by
    rw [← sum_sub_distrib]; apply sum_congr rfl; intros; ring
  rw [eq]; ring

theorem slack {x t : Row} (h : g.IC x t) (r : g.IR x t) : 0 ≤ g.loss x t := by
  refine add_nonneg (sub_nonneg.mpr (r 0 (Nat.zero_le _))) (sum_nonneg ?_)
  intro i hi
  have l := mem_range.mp hi
  apply mul_nonneg (sub_nonneg.mpr (g.cdf _ (by omega : i+1 ≤ g.m+1)).2)
  linarith [h (i+1) i l (by omega)]

theorem equivalence {x t : Row} (h : g.tight x t) :
    g.avg t = g.avg (fun i => g.raw i*x i) := by
  have z : g.loss x t = 0 := by
    unfold loss
    rw [h.1,sub_self,zero_add]
    apply sum_eq_zero
    intro i hi
    rw [h.2 i (mem_range.mp hi),sub_self,mul_zero]
  simpa [z] using g.payment x t

theorem slackExample :
    let x := fun i : ℕ => if i = 0 then (0 : ℝ) else 1
    let v := x
    ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
    (∀ i j, v i*x j - a*x j ≤ v i*x i - a*x i) ∧
    (∀ i, a*x i ≤ v i*x i) ∧ (a*x 0+a*x 1)/2 = a/2 := by
  dsimp
  intro a ha hb
  refine ⟨?_,?_,by simp⟩ <;> intros <;> split_ifs <;> nlinarith


theorem equalityTest {x t : Row} (h : g.IC x t) (r : g.IR x t) :
    g.avg t = g.avg (fun i => g.raw i*x i) ↔ g.tight x t := by
  refine ⟨fun eq => ?_,g.equivalence⟩
  let z := fun i => (1-g.F (i+1))*(g.v (i+1)*(x (i+1)-x i)-(t (i+1)-t i))
  have nn (i : ℕ) (hi : i ∈ range g.m) : 0 ≤ z i := by
    have l := mem_range.mp hi
    apply mul_nonneg (sub_nonneg.mpr (g.cdf _ (by omega : i+1 ≤ g.m+1)).2)
    linarith [h (i+1) i l (by omega)]
  have l : g.v 0*x 0-t 0 + ∑ i ∈ range g.m, z i = 0 := by
    change g.loss x t = 0
    linarith [g.payment x t]
  have a := r 0 (Nat.zero_le _)
  refine ⟨by linarith [sum_nonneg nn],?_⟩
  intro i hi
  have zi : z i = 0 := by
    linarith [nn i (mem_range.mpr hi),single_le_sum nn (mem_range.mpr hi)]
  have pos : 0 < 1-g.F (i+1) := by
    rw [← g.right]; exact sub_pos.mpr (g.full _ _ (by omega) le_rfl)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp zi).resolve_left pos.ne')).symm

end Grid

end

end Papers.Myerson1981
