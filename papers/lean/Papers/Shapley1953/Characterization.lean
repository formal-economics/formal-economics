import Papers.Shapley1953.Value

/-!
Unanimity expansion and value characterizations. See §3 and Shapley (1953),
A Value for n-Person Games, and Young (1985), Monotonic Solutions of Cooperative Games.
-/

noncomputable section
open Finset
namespace Papers.Shapley1953
variable {I : Type} [Fintype I] [LinearOrder I]

def unitGame (T : Finset I) (a : ℝ) : Game I := fun S => if T ⊆ S then a else 0
def mix (A : Finset (Finset I)) (c : Game I) : Game I :=
  fun S => ∑ T ∈ A, unitGame T (c T) S

omit [Fintype I] in
theorem triangular (v : Game I) (A : Finset (Finset I)) :
    ∃ c, ∀ S ∈ A, mix A c S = v S := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hn
    · exact ⟨v, by simp⟩
    obtain ⟨T,hT,ht⟩ := A.exists_max_image Finset.card hn
    obtain ⟨c,hc⟩ := ih _ (erase_ssubset hT)
    let d := Function.update c T (v T - mix (A.erase T) c T)
    refine ⟨d, fun S hS => ?_⟩
    unfold mix
    rw [← sum_erase_add A _ hT]
    have aux : (∑ U ∈ A.erase T, unitGame U (d U) S) = mix (A.erase T) c S := by
      apply sum_congr rfl
      intro U hu
      simp [d, (mem_erase.mp hu).1]
    rw [aux]
    by_cases e : S = T
    · subst S; simp [unitGame, d]
    have h : ¬ T ⊆ S := fun h => e (eq_of_subset_of_card_le h (ht S hS)).symm
    rw [hc S (mem_erase.mpr ⟨e,hS⟩)]
    simp [unitGame, h]

omit [Fintype I] in
theorem expansion [Finite I] (v : Game I) (hv : Normal v) :
    ∃ A c, (∀ T ∈ A, (T : Finset I).Nonempty) ∧ v = mix A c := by
  let := Fintype.ofFinite I
  obtain ⟨c,hc⟩ := triangular v (univ.erase ∅)
  refine ⟨univ.erase ∅, c, fun T h => nonempty_iff_ne_empty.mpr (mem_erase.mp h).1, ?_⟩
  funext S
  by_cases e : S = ∅
  · subst S
    rw [show v ∅ = 0 from hv]
    symm
    apply sum_eq_zero
    intro T h
    simp [unitGame, (mem_erase.mp h).1]
  exact (hc S (mem_erase.mpr ⟨e,mem_univ _⟩)).symm

omit [Fintype I] in
theorem normal_mix {A : Finset (Finset I)} (c : Game I)
    (h : ∀ T ∈ A, T.Nonempty) : Normal (mix A c) := by
  apply sum_eq_zero
  intro T ht
  simp [unitGame, (h T ht).ne_empty]

omit [Fintype I] in
theorem split_mix {A : Finset (Finset I)} {T : Finset I} (h : T ∈ A) (c : Game I) :
    mix A c = mix (A.erase T) c + unitGame T (c T) := by
  funext S
  exact (sum_erase_add A (fun U => unitGame U (c U) S) h).symm

omit [Fintype I] in
theorem outsider {T : Finset I} {i : I} (hi : i ∉ T) (a : ℝ) (S : Finset I) :
    delta (unitGame T a) i S = 0 := by
  have e : T ⊆ insert i S ↔ T ⊆ S := by
    refine ⟨fun h j hj => (mem_insert.mp (h hj)).resolve_left ?_,
      fun h => Subset.trans h (subset_insert _ _)⟩
    rintro rfl
    exact hi hj
  simp [unitGame, delta, e]

omit [Fintype I] in
theorem local_of_add {f : Rule I} (ha : AddRule f) (hn : NullRule f) : LocalRule f := by
  intro v w hv hw i h
  have hz : Normal (v-w) := by simp [Normal, show v ∅ = 0 from hv, show w ∅ = 0 from hw]
  have he := ha (v-w) w hz hw i
  have h0 := hn (v-w) hz i (by
    intro S hi
    have := h S hi
    simp only [delta, Pi.sub_apply] at *
    linarith)
  simpa [h0] using he

omit [Fintype I] in
theorem local_of_mono {f : Rule I} (h : StrongMono f) : LocalRule f := by
  intro v w hv hw i e
  exact le_antisymm (h v w hv hw i (fun S hs => (e S hs).le))
    (h w v hw hv i (fun S hs => (e S hs).ge))

theorem marginality_unique {f : Rule I} (he : Efficient f) (hs : SymmetricRule f)
    (hl : LocalRule f) (v : Game I) (hv : Normal v) : f v = phi v := by
  obtain ⟨A,c,hA,rfl⟩ := expansion v hv
  clear hv
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    let V := mix A c
    let veto := fun i : I => ∀ T ∈ A, i ∈ T
    have hV := normal_mix c hA
    have agree : ∀ i, ¬ veto i → f V i = phi V i := by
      intro i hn
      unfold veto at hn
      push Not at hn
      obtain ⟨T,ht,hi⟩ := hn
      have hB : ∀ U ∈ A.erase T, U.Nonempty := fun U hu => hA U (mem_of_mem_erase hu)
      have hD : ∀ S, i ∉ S → delta V i S = delta (mix (A.erase T) c) i S := by
        intro S _
        unfold V
        rw [split_mix ht, delta_add, outsider hi, add_zero]
      rw [hl _ _ hV (normal_mix c hB) i hD, ih _ (erase_ssubset ht) hB,
        (local_of_mono phi_strong) _ _ hV (normal_mix c hB) i hD]
    have zero : ∀ i, veto i → ∀ S, i ∉ S → V S = 0 := by
      intro i hi S hiS
      apply sum_eq_zero
      intro T ht
      exact if_neg (fun h : T ⊆ S => hiS (h (hi T ht)))
    have twins : ∀ i j, veto i → veto j → Twins V i j := by
      intro i j hi hj S a b
      by_cases e : i = j
      · rw [e]
      rw [zero j hj _ (by simp [Ne.symm e, b]), zero i hi _ (by simp [e, a])]
    have total : ∑ i, f V i = ∑ i, phi V i := (he V hV).trans (phi_efficient V hV).symm
    funext i
    change f V i = phi V i
    by_cases hi : veto i
    · have d : ∀ j, veto j → f V j - phi V j = f V i - phi V i := by
        intro j hj
        rw [hs V hV j i (twins j i hj hi), phi_symmetric V hV j i (twins j i hj hi)]
      by_contra ne
      rcases lt_or_gt_of_ne ne with lt | gt
      · apply (ne_of_lt (sum_lt_sum _ ⟨i,mem_univ _,lt⟩)) total
        intro j _
        by_cases hj : veto j
        · linarith [d j hj]
        exact (agree j hj).le
      · apply (ne_of_lt (sum_lt_sum _ ⟨i,mem_univ _,gt⟩)) total.symm
        intro j _
        by_cases hj : veto j
        · linarith [d j hj]
        exact (agree j hj).ge
    exact agree i hi

theorem shapley1953 (f : Rule I) :
    (Efficient f ∧ SymmetricRule f ∧ NullRule f ∧ AddRule f) ↔ ∀ v, Normal v → f v = phi v := by
  refine ⟨fun ⟨he,hs,hn,ha⟩ => marginality_unique he hs (local_of_add ha hn), fun h => ?_⟩
  refine ⟨fun v hv => by rw [h v hv]; exact phi_efficient v hv,
    fun v hv i j t => by rw [h v hv]; exact phi_symmetric v hv i j t,
    fun v hv i t => by rw [h v hv]; exact phi_null v hv i t, ?_⟩
  intro v w hv hw i
  have hsum : Normal (v+w) := by simp [Normal, show v ∅ = 0 from hv, show w ∅ = 0 from hw]
  rw [h _ hsum, h _ hv, h _ hw, phi_add v w hv hw]

theorem young1985 (f : Rule I) :
    (Efficient f ∧ SymmetricRule f ∧ StrongMono f) ↔ ∀ v, Normal v → f v = phi v := by
  refine ⟨fun ⟨he,hs,hm⟩ => marginality_unique he hs (local_of_mono hm), fun h => ?_⟩
  exact ⟨fun v hv => by rw [h v hv]; exact phi_efficient v hv,
    fun v hv i j t => by rw [h v hv]; exact phi_symmetric v hv i j t,
    fun v w hv hw i t => by rw [h v hv, h w hw]; exact phi_strong v w hv hw i t⟩

theorem unit_share {T : Finset I} (ht : T.Nonempty) (a : ℝ) (i : I) :
    phi (unitGame T a) i = if i ∈ T then a / T.card else 0 := by
  have hv : Normal (unitGame T a) := by simp [Normal, unitGame, ht.ne_empty]
  have out : ∀ j, j ∉ T → phi (unitGame T a) j = 0 :=
    fun j hj => phi_null _ hv j (fun S _ => outsider hj a S)
  split
  next hi =>
    have eq : ∀ j ∈ T, phi (unitGame T a) j = phi (unitGame T a) i := by
      intro j hj
      apply phi_symmetric _ hv
      intro S h1 h2
      by_cases e : j = i
      · rw [e]
      have A : ¬ T ⊆ insert j S := fun h => h2 ((mem_insert.mp (h hi)).resolve_left (Ne.symm e))
      have B : ¬ T ⊆ insert i S := fun h => h1 ((mem_insert.mp (h hj)).resolve_left e)
      simp [unitGame, A, B]
    have he := phi_efficient _ hv
    rw [← sum_subset (subset_univ T) (fun j _ hj => out j hj),
      sum_congr rfl eq, sum_const, nsmul_eq_mul] at he
    rw [eq_div_iff (by exact_mod_cast ht.card_pos.ne' : (T.card : ℝ) ≠ 0), mul_comm]
    simpa only [unitGame, subset_univ, if_true] using he
  next hi => exact out i hi

theorem dividend_formula (A : Finset (Finset I)) (c : Game I)
    (ha : ∀ T ∈ A, T.Nonempty) (i : I) :
    phi (mix A c) i = ∑ T ∈ A, if i ∈ T then c T / T.card else 0 := by
  induction A using Finset.induction_on with
  | empty => simp [phi, marginal, delta, mix]
  | @insert T A h ih =>
    have ht := ha T (mem_insert_self _ _)
    have hb : ∀ U ∈ A, U.Nonempty := fun U hu => ha U (mem_insert_of_mem hu)
    have hv : Normal (unitGame T (c T)) := by simp [Normal, unitGame, ht.ne_empty]
    rw [split_mix (mem_insert_self T A), erase_insert h, phi_add _ _ (normal_mix c hb) hv,
      unit_share ht, ih hb, sum_insert h, add_comm]
end Papers.Shapley1953
