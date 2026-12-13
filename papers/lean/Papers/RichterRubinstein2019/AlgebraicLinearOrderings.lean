/-
Richter and Rubinstein (2019), "Convex preferences: A new definition" — full reference in
`papers/README.md`. Section 2, printed p. 1172: Example 2 and the Observation that follows it
(catalogue item `RR19-E2`); Section 1, printed p. 1169: the canonical definition of convex
preferences.
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Basic
import Rubinstein.Lecture02.Continuity
import Papers.RichterRubinstein2019.LambdaConvexity

namespace Papers.RichterRubinstein2019

open Rubinstein.Lecture01

variable {N : ℕ}

/-- **The algebraic linear ordering `≥_v`** (Richter and Rubinstein 2019, Example 2, printed
p. 1172; catalogue item `RR19-E2`).

The printed sentence this renders is transcribed at one host: the entry `RR19-E2` of
`ledger/paper-reference/RichterRubinstein2019.md`, its row for this definition. -/
def algebraicLinearOrdering (X : Set (EuclideanSpace ℝ (Fin N)))
    (v : {v : EuclideanSpace ℝ (Fin N) // v ≠ 0}) : WeakPreference ↥X where
  rel x y := inner ℝ (v : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) ≥
    inner ℝ (v : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin N))
  refl _ := le_rfl
  complete _ _ _ := le_total _ _
  trans _ _ _ hxy hyz := le_trans hyz hxy

/-- **Ψ, the set of all algebraic linear orderings** (Richter and Rubinstein 2019, Example 2,
printed p. 1172; catalogue item `RR19-E2`).

The printed sentence this renders is transcribed at one host: the entry `RR19-E2` of
`ledger/paper-reference/RichterRubinstein2019.md`, its row for this definition. -/
def algebraicLinearOrderings (X : Set (EuclideanSpace ℝ (Fin N))) : Set (WeakPreference ↥X) :=
  Set.range (algebraicLinearOrdering X)

/-- **Convexity by the standard definition** (Richter and Rubinstein 2019, the canonical
definition of convex preferences, printed p. 1169; catalogue item `RR19-E2`).

The printed sentence this renders is transcribed at one host: the entry `RR19-E2` of
`ledger/paper-reference/RichterRubinstein2019.md`, its row for this definition.

**The election this rendering makes is disclosed in full at that host**, that row. The
election, written out: the paper's word *preferred* is read as the weak relation `w.rel` at both
of its occurrences. The readings not taken are the strict relation at both occurrences, the weak
relation in the premise with the strict one in the conclusion, and the strict relation in the
premise with the weak one in the conclusion. -/
def IsStandardConvex {X : Set (EuclideanSpace ℝ (Fin N))} (hX : Convex ℝ X)
    (w : WeakPreference ↥X) : Prop :=
  ∀ a b : ↥X, w.rel a b → ∀ (α : ℝ) (h₀ : 0 ≤ α) (h₁ : α ≤ 1),
    w.rel ⟨α • (a : EuclideanSpace ℝ (Fin N)) + (1 - α) • (b : EuclideanSpace ℝ (Fin N)),
      hX a.2 b.2 h₀ (sub_nonneg.2 h₁) (add_sub_cancel α 1)⟩ b

-- (Internal helper, not a book item.)
theorem aux_rel_total {Z : Type*} (w : WeakPreference Z) (x y : Z) : w.rel x y ∨ w.rel y x := by
  by_cases h : x = y
  · exact Or.inl (h ▸ w.refl x)
  · exact w.complete x y h

-- (Internal helper, not a book item.)
theorem aux_le_convexCombination_or {α : ℝ} (h₀ : 0 ≤ α) (h₁ : α ≤ 1) (p q : ℝ) :
    p ≤ α * p + (1 - α) * q ∨ q ≤ α * p + (1 - α) * q := by
  rcases le_total p q with h | h
  · left; nlinarith
  · right; nlinarith

-- (Internal helper, not a book item.)
theorem aux_exists_separating_vector {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {K : Set F} (hK : Convex ℝ K) (hKc : IsClosed K) (hne : K.Nonempty)
    {x : F} (hx : x ∉ K) : ∃ v : F, v ≠ 0 ∧ ∀ y ∈ K, inner ℝ v x < inner ℝ v y := by
  obtain ⟨p, hpK, hp⟩ := exists_norm_eq_iInf_of_complete_convex hne hKc.isComplete hK x
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero hK hpK).1 hp
  have hpx : p - x ≠ 0 := sub_ne_zero.2 (fun h => hx (h ▸ hpK))
  have hpos := real_inner_self_pos.2 hpx
  refine ⟨p - x, hpx, fun y hy => ?_⟩
  have h1 := hvar y hy
  have e1 : inner ℝ (x - p) (y - p) = -(inner ℝ (p - x) y - inner ℝ (p - x) p) := by
    rw [← neg_sub p x, inner_neg_left, inner_sub_right]
  have e2 : inner ℝ (p - x) (p - x) = inner ℝ (p - x) p - inner ℝ (p - x) x :=
    inner_sub_right _ _ _
  linarith

-- (Internal helper, not a book item.)
theorem isStandardConvex_of_isLambdaConvex {X : Set (EuclideanSpace ℝ (Fin N))}
    (hX : Convex ℝ X) (w : WeakPreference ↥X)
    (h : IsLambdaConvex w (algebraicLinearOrderings X)) : IsStandardConvex hX w := by
  intro a b hab α h₀ h₁
  refine h b _ (Set.forall_mem_range.2 fun v => ?_)
  change ∃ y : ↥X, inner ℝ (v : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin N)) ≤
      inner ℝ (v : EuclideanSpace ℝ (Fin N))
        (α • (a : EuclideanSpace ℝ (Fin N)) + (1 - α) • (b : EuclideanSpace ℝ (Fin N))) ∧
      w.rel y b
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rcases aux_le_convexCombination_or h₀ h₁ (inner ℝ (v : EuclideanSpace ℝ (Fin N)) a)
      (inner ℝ (v : EuclideanSpace ℝ (Fin N)) b) with hle | hle
  · exact ⟨a, hle, hab⟩
  · exact ⟨b, hle, w.refl b⟩

-- (Internal helper, not a book item.)
theorem aux_isClosed_upperContour {X : Set (EuclideanSpace ℝ (Fin N))} (w : WeakPreference ↥X)
    (hw : w.Continuous) (a : ↥X) : IsClosed {y : ↥X | w.rel y a} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro y₀ hy₀
  obtain ⟨ra, hra, rb, hrb, h⟩ := hw a y₀ hy₀
  exact ⟨rb, hrb, fun y hy => h a (Metric.mem_ball_self hra) y hy⟩

-- (Internal helper, not a book item.)
theorem aux_convex_image_upperContour {X : Set (EuclideanSpace ℝ (Fin N))} (hX : Convex ℝ X)
    (w : WeakPreference ↥X) (hs : IsStandardConvex hX w) (a : ↥X) :
    Convex ℝ (Subtype.val '' {y : ↥X | w.rel y a}) := by
  rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ s t hs0 ht0 hst
  have hs1 : s ≤ 1 := by linarith
  have ht1 : t ≤ 1 := by linarith
  rcases aux_rel_total w y₁ y₂ with h12 | h21
  · refine ⟨_, w.trans _ _ _ (hs y₁ y₂ h12 s hs0 hs1) hy₂, ?_⟩
    change s • (y₁ : EuclideanSpace ℝ (Fin N)) + (1 - s) • (y₂ : EuclideanSpace ℝ (Fin N)) = _
    rw [show 1 - s = t by linarith]
  · refine ⟨_, w.trans _ _ _ (hs y₂ y₁ h21 t ht0 ht1) hy₁, ?_⟩
    change t • (y₂ : EuclideanSpace ℝ (Fin N)) + (1 - t) • (y₁ : EuclideanSpace ℝ (Fin N)) = _
    rw [show 1 - t = s by linarith, add_comm]

-- (Internal helper, not a book item.)
theorem isLambdaConvex_of_isStandardConvex {X : Set (EuclideanSpace ℝ (Fin N))}
    (hX : Convex ℝ X) (hXc : IsClosed X) (w : WeakPreference ↥X) (hw : w.Continuous)
    (hs : IsStandardConvex hX w) : IsLambdaConvex w (algebraicLinearOrderings X) := by
  intro a b hprem
  by_contra hba
  have hK : Convex ℝ (Subtype.val '' {y : ↥X | w.rel y a}) :=
    aux_convex_image_upperContour hX w hs a
  have hKc : IsClosed (Subtype.val '' {y : ↥X | w.rel y a}) :=
    (aux_isClosed_upperContour w hw a).trans hXc
  have hne : (Subtype.val '' {y : ↥X | w.rel y a}).Nonempty := ⟨a, a, w.refl a, rfl⟩
  have hb : (b : EuclideanSpace ℝ (Fin N)) ∉ Subtype.val '' {y : ↥X | w.rel y a} := by
    rintro ⟨y, hy, hyb⟩
    exact hba (Subtype.ext hyb ▸ hy)
  obtain ⟨v, hv, hsep⟩ := aux_exists_separating_vector hK hKc hne hb
  obtain ⟨y, hby, hya⟩ :=
    hprem _ (Set.mem_range_self (⟨v, hv⟩ : {v : EuclideanSpace ℝ (Fin N) // v ≠ 0}))
  have h1 := hsep y ⟨y, hya, rfl⟩
  have h2 : inner ℝ v (y : EuclideanSpace ℝ (Fin N)) ≤
      inner ℝ v (b : EuclideanSpace ℝ (Fin N)) := hby
  linarith

/-- **Observation** (Richter and Rubinstein 2019, Example 2, printed p. 1172; catalogue item
`RR19-E2`).

The printed Example and Observation this renders are transcribed at one host: the entry
`RR19-E2` of `ledger/paper-reference/RichterRubinstein2019.md`. The election this statement
inherits from `RR19-D1` is disclosed at that host, its `w` row. -/
theorem isStandardConvex_iff_isLambdaConvex {X : Set (EuclideanSpace ℝ (Fin N))}
    (hX : Convex ℝ X) (hXc : IsClosed X) (w : WeakPreference ↥X) (hw : w.Continuous) :
    IsStandardConvex hX w ↔ IsLambdaConvex w (algebraicLinearOrderings X) := by
  exact ⟨isLambdaConvex_of_isStandardConvex hX hXc w hw, isStandardConvex_of_isLambdaConvex hX w⟩

end Papers.RichterRubinstein2019
