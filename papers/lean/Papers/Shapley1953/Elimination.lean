import Papers.Shapley1953.Value

/-!
Finite elimination for the alternative used in §6. A certificate invariant tracks each row.
-/

noncomputable section
open Finset
namespace Papers.Shapley1953
variable {I : Type} [LinearOrder I]

abbrev Row (I : Type) := (I → ℝ) × ℝ
def blend (a b : ℝ) (r s : Row I) : Row I :=
  (fun i => a * r.1 i + b * s.1 i, a * r.2 + b * s.2)
def rhs (J : Finset I) (x : I → ℝ) (r : Row I) := r.2 - ∑ j ∈ J, r.1 j * x j

omit [LinearOrder I] in
theorem rhs_blend (J : Finset I) (x : I → ℝ) (r s : Row I) (a b : ℝ) :
    rhs J x (blend a b r s) = a * rhs J x r + b * rhs J x s := by
  simp only [rhs, blend, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  ring

omit [LinearOrder I] in
theorem interval {R : Type} (A : Finset R) (a b : R → ℝ)
    (hz : ∀ r ∈ A, a r = 0 → b r ≤ 0)
    (hp : ∀ r ∈ A, ∀ s ∈ A, 0 < a r → a s < 0 → b r / a r ≤ b s / a s) :
    ∃ t : ℝ, ∀ r ∈ A, b r ≤ a r * t := by
  let L := A.filter fun r => 0 < a r
  let U := A.filter fun r => a r < 0
  have ex : ∃ t, (∀ r ∈ L, b r / a r ≤ t) ∧ ∀ s ∈ U, t ≤ b s / a s := by
    rcases L.eq_empty_or_nonempty with he | hn
    · rcases U.eq_empty_or_nonempty with he' | hn
      · exact ⟨0, by simp [he, he']⟩
      obtain ⟨s,_,hs⟩ := U.exists_min_image (fun r => b r / a r) hn
      exact ⟨_, by simp [he], hs⟩
    obtain ⟨r,hr,hm⟩ := L.exists_max_image (fun s => b s / a s) hn
    obtain ⟨hr,hr'⟩ := mem_filter.mp hr
    exact ⟨_,hm,fun s hs => hp r hr s (mem_filter.mp hs).1 hr' (mem_filter.mp hs).2⟩
  obtain ⟨t,hl,hu⟩ := ex
  refine ⟨t, fun r hr => ?_⟩
  rw [mul_comm]
  rcases lt_trichotomy (a r) 0 with hn | he | hpos
  · exact (le_div_iff_of_neg hn).mp (hu r (mem_filter.mpr ⟨hr,hn⟩))
  · simpa [he] using hz r hr he
  exact (div_le_iff₀ hpos).mp (hl r (mem_filter.mpr ⟨hr,hpos⟩))

/-- Finite Fourier–Motzkin elimination with an invariant on generated rows. -/
theorem eliminate (P : Row I → Prop)
    (hc : ∀ r s, P r → P s → ∀ a b, 0 ≤ a → 0 ≤ b → P (blend a b r s))
    (hz : ∀ r, P r → (∀ i, r.1 i = 0) → r.2 ≤ 0)
    (J : Finset I) (A : Finset (Row I)) (ha : ∀ r ∈ A, P r)
    (hs : ∀ r ∈ A, ∀ i ∉ J, r.1 i = 0) :
    ∃ x : I → ℝ, ∀ r ∈ A, r.2 ≤ ∑ j ∈ J, r.1 j * x j := by
  classical
  induction J using Finset.induction_on generalizing A with
  | empty =>
    refine ⟨0, fun r hr => ?_⟩
    rw [sum_empty]
    exact hz r (ha r hr) (fun i => hs r hr i (by simp))
  | @insert i J hi ih =>
    let Z := A.filter (fun r => r.1 i = 0)
    let L := A.filter (fun r => 0 < r.1 i)
    let U := A.filter (fun r => r.1 i < 0)
    let pair := fun rs : Row I × Row I => blend (-rs.2.1 i) (rs.1.1 i) rs.1 rs.2
    let B := Z ∪ (L ×ˢ U).image pair
    have inv : ∀ r ∈ B, P r ∧ ∀ j ∉ J, r.1 j = 0 := by
      intro r hr
      rcases mem_union.mp hr with h | h
      · obtain ⟨h,z⟩ := mem_filter.mp h
        refine ⟨ha _ h, fun j hj => ?_⟩
        by_cases e : j = i
        · simpa [e] using z
        exact hs _ h j (by simp [e,hj])
      obtain ⟨⟨s,t⟩,hst,rfl⟩ := mem_image.mp h
      obtain ⟨hs',ht'⟩ := mem_product.mp hst
      obtain ⟨hs',pos⟩ := mem_filter.mp hs'
      obtain ⟨ht',neg⟩ := mem_filter.mp ht'
      refine ⟨hc s t (ha _ hs') (ha _ ht') _ _ (neg_nonneg.mpr neg.le) pos.le, fun j hj => ?_⟩
      by_cases e : j = i
      · subst j; simp only [pair, blend]; ring
      have hn : j ∉ insert i J := by simp [e,hj]
      simp [pair, blend, hs s hs' j hn, hs t ht' j hn]
    obtain ⟨x,hx⟩ := ih B (fun r hr => (inv _ hr).1) (fun r hr => (inv _ hr).2)
    have hn : ∀ r ∈ B, rhs J x r ≤ 0 := fun r hr => sub_nonpos.mpr (hx r hr)
    have ex : ∃ t, ∀ r ∈ A, rhs J x r ≤ r.1 i * t := by
      apply interval A (fun r => r.1 i) (rhs J x)
      · exact fun r hr z => hn _ (mem_union_left _ (mem_filter.mpr ⟨hr,z⟩))
      intro r hr s hs' pos neg
      have hp : pair (r,s) ∈ B := mem_union_right _ (mem_image.mpr
        ⟨(r,s), mem_product.mpr ⟨mem_filter.mpr ⟨hr,pos⟩,mem_filter.mpr ⟨hs',neg⟩⟩,rfl⟩)
      have H := hn _ hp
      unfold pair at H
      rw [rhs_blend] at H
      rw [le_div_iff_of_neg neg, div_mul_eq_mul_div, le_div_iff₀ pos]
      linarith
    obtain ⟨t,ht⟩ := ex
    refine ⟨Function.update x i t, fun r hr => ?_⟩
    rw [sum_insert hi, Function.update_self]
    have eq : (∑ j ∈ J, r.1 j * Function.update x i t j) = ∑ j ∈ J, r.1 j * x j := by
      apply sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
    rw [eq]
    exact sub_le_iff_le_add.mp (ht r hr)
end Papers.Shapley1953
