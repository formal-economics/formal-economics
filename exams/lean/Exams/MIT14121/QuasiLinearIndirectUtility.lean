/-
`exams/pdf/mit-14121/MIT14121-PS3.pdf` — MIT 14.121 Problem Set 3, Question 3: the indirect
utility function under quasi-linear preferences. Externally authored problem set; not a Rubinstein
book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P3-T3`.
-/

import Exams.MIT14121.QuasiLinearHicksianDemand

namespace Exams.MIT14121.PS3

/-- **`v` is an indirect utility function** of the relation `r` at the prices in `P`: for all prices
`p, p'` in `P`, all wealths `w, w'`, and all Marshallian demands `x` at `(p, w)` and `x'` at
`(p', w')`, `r x x'` holds exactly when `v p' w' ≤ v p w`. Printed text:
`ledger/exam-reference/MIT14121-PS3.md`, entry `MIT3-P3-T3`, the `— (definiens) —` row for
`IsIndirectUtility`. -/
def IsIndirectUtility {n : ℕ} (r : ↥(consumptionSet n) → ↥(consumptionSet n) → Prop)
    (P : Set (Fin n → ℝ)) (v : (Fin n → ℝ) → ℝ → ℝ) : Prop :=
  ∀ p ∈ P, ∀ p' ∈ P, ∀ (w w' : ℝ) (x x' : ↥(consumptionSet n)),
    IsMarshallianDemand r p w x → IsMarshallianDemand r p' w' x' → (r x x' ↔ v p' w' ≤ v p w)

/-- (Internal helper, not a book item.) -/
theorem shiftFirst_le_shiftFirst_of_le {n : ℕ}
    {r : ↥(consumptionSet n) → ↥(consumptionSet n) → Prop} (hql : IsQuasiLinearInFirstGood r)
    {u : ↥(consumptionSet n) → ℝ} (hu : ∀ x y, r x y ↔ u x ≥ u y)
    {x y : ↥(consumptionSet n)} (hxy : u x ≤ u y) (t : ℝ) :
    u (shiftFirst t x) ≤ u (shiftFirst t y) :=
  (hu _ _).mp (hql y x t ((hu y x).mpr hxy))

/-- (Internal helper, not a book item.) -/
theorem shiftFirst_eq_shiftFirst_of_eq {n : ℕ}
    {r : ↥(consumptionSet n) → ↥(consumptionSet n) → Prop} (hql : IsQuasiLinearInFirstGood r)
    {u : ↥(consumptionSet n) → ℝ} (hu : ∀ x y, r x y ↔ u x ≥ u y)
    {x y : ↥(consumptionSet n)} (hxy : u x = u y) (t : ℝ) :
    u (shiftFirst t x) = u (shiftFirst t y) :=
  le_antisymm (shiftFirst_le_shiftFirst_of_le hql hu hxy.le t)
    (shiftFirst_le_shiftFirst_of_le hql hu hxy.ge t)

/-- (Internal helper, not a book item.) -/
theorem exists_shiftFirst_lt_of_lt {n : ℕ}
    {r : ↥(consumptionSet n) → ↥(consumptionSet n) → Prop} (hql : IsQuasiLinearInFirstGood r)
    {u : ↥(consumptionSet n) → ℝ} (hu : ∀ x y, r x y ↔ u x ≥ u y)
    {x y : ↥(consumptionSet n)} (hyx : u y < u x) :
    ∃ η : ℝ, 0 < η ∧ u (shiftFirst η y) < u x := by
  by_contra hne
  have hA : ∀ t : ℝ, u (shiftFirst t y) < (u (shiftFirst t y) + u (shiftFirst t x)) / 2 :=
    fun t => by
      have h := shiftFirst_lt_shiftFirst_of_lt hql hu hyx t
      linarith
  have hB : ∀ s t : ℝ, s < t →
      (u (shiftFirst s y) + u (shiftFirst s x)) / 2 < u (shiftFirst t y) := by
    intro s t hst
    have h1 := shiftFirst_lt_shiftFirst_of_lt hql hu hyx s
    have h2 : u x ≤ u (shiftFirst (t - s) y) :=
      not_lt.mp fun hlt => hne ⟨t - s, sub_pos.mpr hst, hlt⟩
    have h3 := shiftFirst_le_shiftFirst_of_le hql hu h2 s
    rw [shiftFirst_shiftFirst, sub_add_cancel] at h3
    linarith
  exact false_of_ordered_intervals (fun t => u (shiftFirst t y))
    (fun t => (u (shiftFirst t y) + u (shiftFirst t x)) / 2) hA hB

/-- (Internal helper, not a book item.) -/
theorem strictMono_shiftFirst_of_isMarshallianDemand {n : ℕ}
    {r : ↥(consumptionSet n) → ↥(consumptionSet n) → Prop} (hsc : IsStrictlyConvex r)
    (hql : IsQuasiLinearInFirstGood r) {u : ↥(consumptionSet n) → ℝ}
    (hu : ∀ x y, r x y ↔ u x ≥ u y) {p : Fin n → ℝ} {i0 : Fin n} (hi0 : i0.val = 0)
    (hp0 : p i0 = 1) {w : ℝ} {x : ↥(consumptionSet n)} (hx : IsMarshallianDemand r p w x) :
    StrictMono (fun t => u (shiftFirst t x)) := by
  intro a b hab
  change u (shiftFirst a x) < u (shiftFirst b x)
  have hb : IsMarshallianDemand r p (w + b) (shiftFirst b x) :=
    isMarshallianDemand_shiftFirst hql hi0 (by rw [hp0, one_mul, add_sub_cancel_left]) hx
  have ha : shiftFirst a x ∈ budgetSet p (w + b) := by
    have h1 : ∑ k, p k * x.val k ≤ w := hx.1
    change ∑ k, p k * (shiftFirst a x).val k ≤ w + b
    rw [sum_mul_shiftFirst p a x hi0, hp0, one_mul]
    linarith
  have hle : u (shiftFirst a x) ≤ u (shiftFirst b x) := (hu _ _).mp (hb.2 _ ha)
  refine lt_of_le_of_ne hle fun heq => ?_
  have ha' : IsMarshallianDemand r p (w + b) (shiftFirst a x) :=
    ⟨ha, fun y hy => (hu _ _).mpr (by rw [heq]; exact (hu _ _).mp (hb.2 y hy))⟩
  have h := congrFun (congrArg Subtype.val (eq_of_isMarshallianDemand hsc ha' hb)) i0
  rw [shiftFirst_val, shiftFirst_val, if_pos hi0, if_pos hi0] at h
  linarith

/-- (Internal helper, not a book item.) -/
theorem exists_eq_shiftFirst_of_isMarshallianDemand {n : ℕ}
    {r : ↥(consumptionSet n) → ↥(consumptionSet n) → Prop} (hsc : IsStrictlyConvex r)
    (hql : IsQuasiLinearInFirstGood r) {u : ↥(consumptionSet n) → ℝ}
    (hu : ∀ x y, r x y ↔ u x ≥ u y) {i0 : Fin n} (hi0 : i0.val = 0) {p₀ p : Fin n → ℝ}
    (hp₀ : p₀ i0 = 1) (hp : p i0 = 1) {x₀ x : ↥(consumptionSet n)}
    (hx₀ : IsMarshallianDemand r p₀ 0 x₀) (hx : IsMarshallianDemand r p 0 x) :
    ∃ τ : ℝ, u x = u (shiftFirst τ x₀) := by
  have hmono₀ := strictMono_shiftFirst_of_isMarshallianDemand hsc hql hu hi0 hp₀ hx₀
  set A : Set ℝ := {s | u x ≤ u (shiftFirst s x₀)}
  have hs₀ : (∑ k, p₀ k * x.val k) ∈ A := by
    have hd := isMarshallianDemand_shiftFirst hql hi0
      (by rw [hp₀, one_mul, sub_zero] :
        p₀ i0 * (∑ k, p₀ k * x.val k) = (∑ k, p₀ k * x.val k) - 0) hx₀
    exact (hu _ _).mp (hd.2 x (le_refl (∑ k, p₀ k * x.val k)))
  have hbdd : BddBelow A := by
    refine ⟨-(∑ k, p k * x₀.val k), fun s hs => ?_⟩
    have hd := isMarshallianDemand_shiftFirst hql hi0
      (by rw [hp, one_mul, sub_zero] :
        p i0 * (∑ k, p k * x₀.val k) = (∑ k, p k * x₀.val k) - 0) hx
    have h1 : u x₀ ≤ u (shiftFirst (∑ k, p k * x₀.val k) x) :=
      (hu _ _).mp (hd.2 x₀ (le_refl (∑ k, p k * x₀.val k)))
    have h2 := shiftFirst_le_shiftFirst_of_le hql hu h1 (-(∑ k, p k * x₀.val k))
    rw [shiftFirst_shiftFirst, add_neg_cancel, shiftFirst_zero] at h2
    have hs' : u x ≤ u (shiftFirst s x₀) := hs
    exact hmono₀.le_iff_le.mp (h2.trans hs')
  have hne : A.Nonempty := ⟨_, hs₀⟩
  refine ⟨sInf A, ?_⟩
  rcases lt_trichotomy (u x) (u (shiftFirst (sInf A) x₀)) with hlt | heq | hgt
  · obtain ⟨η, hη, hle⟩ := exists_le_shiftFirst_neg_of_lt hql hu hlt
    rw [shiftFirst_shiftFirst] at hle
    have h := csInf_le hbdd (hle : sInf A + -η ∈ A)
    linarith
  · exact heq
  · obtain ⟨η, hη, hlt⟩ := exists_shiftFirst_lt_of_lt hql hu hgt
    rw [shiftFirst_shiftFirst] at hlt
    obtain ⟨s, hs, hslt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf A) hη)
    have hs' : u x ≤ u (shiftFirst s x₀) := hs
    have h3 : u (shiftFirst s x₀) < u (shiftFirst (sInf A + η) x₀) := hmono₀ hslt
    linarith

/-- **`exams/pdf/mit-14121/MIT14121-PS3.pdf` — MIT 14.121 Problem Set 3, Question 3(c), first
sentence.** For a strictly convex relation that is quasi-linear in the first good and represented by
a utility function, some function `φ` of the prices makes `(p, w) ↦ w + φ p` an indirect utility
function at the prices whose first entry is `1`.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P3-T3`. -/
theorem exists_isIndirectUtility_wealth_add {n : ℕ} (hn : 0 < n)
    {r : ↥(consumptionSet n) → ↥(consumptionSet n) → Prop}
    (hsc : IsStrictlyConvex r) (hql : IsQuasiLinearInFirstGood r)
    {u : ↥(consumptionSet n) → ℝ} (hu : ∀ x y, r x y ↔ u x ≥ u y) :
    ∃ φ : (Fin n → ℝ) → ℝ,
      IsIndirectUtility r {p | ∀ k : Fin n, k.val = 0 → p k = 1} (fun p w => w + φ p) := by
  have hi0 : (⟨0, hn⟩ : Fin n).val = 0 := rfl
  have hzero : ∀ {p : Fin n → ℝ} {w : ℝ} {x : ↥(consumptionSet n)}, p ⟨0, hn⟩ = 1 →
      IsMarshallianDemand r p w x → IsMarshallianDemand r p 0 (shiftFirst (-w) x) :=
    fun hp0 hx => isMarshallianDemand_shiftFirst hql hi0 (by rw [hp0, one_mul, zero_sub]) hx
  by_cases hD : ∃ p₀ : Fin n → ℝ, p₀ ⟨0, hn⟩ = 1 ∧ ∃ x₀, IsMarshallianDemand r p₀ 0 x₀
  · obtain ⟨p₀, hp₀, x₀, hx₀⟩ := hD
    have hmono₀ := strictMono_shiftFirst_of_isMarshallianDemand hsc hql hu hi0 hp₀ hx₀
    have hφ : ∀ p : Fin n → ℝ, ∃ τ : ℝ, p ⟨0, hn⟩ = 1 → ∀ z : ↥(consumptionSet n),
        IsMarshallianDemand r p 0 z → u z = u (shiftFirst τ x₀) := by
      intro p
      by_cases hpz : p ⟨0, hn⟩ = 1 ∧ ∃ z, IsMarshallianDemand r p 0 z
      · obtain ⟨hp0, z, hz⟩ := hpz
        obtain ⟨τ, hτ⟩ :=
          exists_eq_shiftFirst_of_isMarshallianDemand hsc hql hu hi0 hp₀ hp0 hx₀ hz
        refine ⟨τ, fun _ z' hz' => ?_⟩
        rw [eq_of_isMarshallianDemand hsc hz' hz]
        exact hτ
      · exact ⟨0, fun hp0 z hz => absurd ⟨hp0, z, hz⟩ hpz⟩
    choose φ hφ using hφ
    refine ⟨φ, fun p hp p' hp' w w' x x' hx hx' => ?_⟩
    have hp0 : p ⟨0, hn⟩ = 1 := hp _ hi0
    have hp0' : p' ⟨0, hn⟩ = 1 := hp' _ hi0
    have hux : u x = u (shiftFirst (φ p + w) x₀) := by
      have h := shiftFirst_eq_shiftFirst_of_eq hql hu (hφ p hp0 _ (hzero hp0 hx)) w
      rwa [shiftFirst_shiftFirst_neg, shiftFirst_shiftFirst] at h
    have hux' : u x' = u (shiftFirst (φ p' + w') x₀) := by
      have h := shiftFirst_eq_shiftFirst_of_eq hql hu (hφ p' hp0' _ (hzero hp0' hx')) w'
      rwa [shiftFirst_shiftFirst_neg, shiftFirst_shiftFirst] at h
    have key : u (shiftFirst (φ p' + w') x₀) ≤ u (shiftFirst (φ p + w) x₀) ↔
        φ p' + w' ≤ φ p + w :=
      hmono₀.le_iff_le
    change r x x' ↔ w' + φ p' ≤ w + φ p
    rw [hu x x', ge_iff_le, hux, hux', key, add_comm (φ p'), add_comm (φ p)]
  · refine ⟨fun _ => 0, fun p hp p' hp' w w' x x' hx hx' => ?_⟩
    exact absurd ⟨p, hp _ hi0, _, hzero (hp _ hi0) hx⟩ hD

end Exams.MIT14121.PS3
