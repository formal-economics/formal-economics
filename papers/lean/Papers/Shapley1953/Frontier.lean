import Papers.Shapley1953.Repair

/-!
Identification with given endpoints. See §§9–10. The cap construction realizes every
admissible distance and the upper policy envelope under anonymity.
-/

noncomputable section
open Finset
namespace Papers.Shapley1953
variable {I : Type} [Fintype I] [LinearOrder I]

def Anonymous (v : Game I) := ∀ S T, S.card = T.card → v S = v T

omit [Fintype I] in
theorem cheap_subset (x : I → ℝ) (b : ℝ) (S : Finset I) (k : ℕ) (hk : k ≤ S.card)
    (h : ∑ i ∈ S, x i ≤ S.card * b) :
    ∃ T : Finset I, T.card = k ∧ ∑ i ∈ T, x i ≤ T.card * b := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases hk.eq_or_lt with he | hl
    · exact ⟨S,he.symm,h⟩
    obtain ⟨j,hj,hm⟩ := S.exists_max_image x (card_pos.mp (Nat.zero_le k |>.trans_lt hl))
    have he : ((S.erase j).card : ℝ) + 1 = S.card := by
      exact_mod_cast card_erase_add_one hj
    apply ih _ (erase_ssubset hj) (by have := card_erase_add_one hj; omega)
    rcases le_total (x j) b with a | a
    · have H := sum_le_card_nsmul (S.erase j) x b (fun i hi => (hm i (mem_of_mem_erase hi)).trans a)
      simpa only [nsmul_eq_mul] using H
    linarith [sum_erase_add S x hj,congrArg (fun y => y*b) he]

variable [Nonempty I]

theorem anonymous_iff {v : Game I} (ha : Anonymous v) (s t : ℝ) :
    Repair v s t ↔ ∀ S ∈ proper I, v S - S.card * (v univ / pop I) ≤ t + S.card * s := by
  let b := v univ / pop I + s
  have hb : pop I * b = v univ + pop I * s := by
    unfold b
    rw [mul_add,mul_div_cancel₀ _ pop_pos.ne']
  constructor
  · rintro ⟨x,hx,hg⟩ S hs
    obtain ⟨T,he,ht⟩ := cheap_subset x b univ S.card (card_le_card (subset_univ S))
      (by rw [card_univ,hx]; exact hb.ge)
    have hp : T ∈ proper I := by
      rw [mem_proper,← card_pos,he,← ssubset_univ_iff]
      have H := (mem_proper S).mp hs
      refine ⟨H.1.card_pos, (Finset.ssubset_iff_subset_ne).mpr ⟨subset_univ _, fun e => ?_⟩⟩
      exact H.2 (eq_of_subset_of_card_le (subset_univ S) (by rw [← he,e]))
    have H : v T - t ≤ ∑ i ∈ T, x i := hg T hp
    rw [ha T S he] at H
    rw [he] at ht
    unfold b at ht
    linarith
  intro h
  refine ⟨fun _ => b, ?_, fun S hs => ?_⟩
  · simpa [pop] using (show (∑ _ : I, b) = v univ + pop I * s by
      rw [sum_const,card_univ,nsmul_eq_mul]; exact hb)
  rw [sum_const,nsmul_eq_mul]
  unfold b
  linarith [h S hs]

def Cap (I : Type) [Fintype I] (c e s t : ℝ) : Game I :=
  fun S => if S.card = Fintype.card I then 0
    else min (min (S.card * c) e) (t + S.card * s)

def Endpoints (I : Type) [Fintype I] (c e : ℝ) :=
  0 ≤ c ∧ c ≤ e ∧ e ≤ (pop I - 1) * c

omit [Nonempty I] [LinearOrder I] in
theorem cap_anon (c e s t : ℝ) : Anonymous (Cap I c e s t) := by
  intro S T he
  simp [Cap,he]

omit [Nonempty I] [LinearOrder I] in
theorem cap_normal {c e s t : ℝ} (h : Endpoints I c e) (ht : 0 ≤ t) :
    Normal (Cap I c e s t) := by
  simp [Normal,Cap,min_eq_left (h.1.trans h.2.1),min_eq_left ht]

omit [Nonempty I] in
theorem cap_eval (c e s t : ℝ) {S : Finset I} (hs : S ∈ proper I) :
    Cap I c e s t S = min (min (S.card*c) e) (t + S.card*s) := by
  have H := card_lt_card (ssubset_univ_iff.mpr ((mem_proper S).mp hs).2)
  rw [card_univ] at H
  simp [Cap,H.ne]

theorem cap_iff (c e s t a b : ℝ) :
    Repair (Cap I c e s t) a b ↔ ∀ S ∈ proper I,
      min (min (S.card*c) e) (t + S.card*s) ≤ b + S.card*a := by
  rw [anonymous_iff (cap_anon _ _ _ _)]
  have hz : Cap I c e s t univ = 0 := by simp [Cap]
  exact forall_congr' fun S => forall_congr' fun hs => by simp [hz,cap_eval c e s t hs]

omit [Nonempty I] in
theorem proper_size {k : ℕ} (hk : 0 < k) (hn : k < Fintype.card I) :
    ∃ S ∈ proper I, S.card = k := by
  obtain ⟨S,_,he⟩ := exists_subset_card_eq (n:=k) (s:= (univ : Finset I))
    (by rw [card_univ]; exact hn.le)
  refine ⟨S,(mem_proper S).mpr ⟨card_pos.mp (he.symm ▸ hk),fun e => ?_⟩,he⟩
  rw [e,card_univ] at he
  exact hn.ne he.symm

theorem cap_endpoints (hn : 2 ≤ Fintype.card I) {c e s t : ℝ} (h : Endpoints I c e)
    (hc : c ≤ s + t) (he : e ≤ t + (pop I - 1) * s) :
    subsidy (Cap I c e s t) = c ∧ tax (Cap I c e s t) = e ∧ Repair (Cap I c e s t) s t := by
  let v := Cap I c e s t
  obtain ⟨S,hs,hs'⟩ := proper_size (I:=I) (k:=1) (by decide) hn
  obtain ⟨T,ht,ht'⟩ := proper_size (I:=I) (k:=Fintype.card I-1) (by omega) (by omega)
  have ht'' : (T.card : ℝ) = pop I-1 := by
    rw [ht',Nat.cast_sub (by omega),Nat.cast_one]; rfl
  refine ⟨le_antisymm ?_ ?_,le_antisymm ?_ ?_,(cap_iff _ _ _ _ _ _).mpr
    (fun _ _ => min_le_right _ _)⟩
  · refine (subsidy_iff v c).mpr ⟨h.1,(cap_iff _ _ _ _ _ _).mpr ?_⟩
    intro U _
    rw [zero_add]
    exact (min_le_left _ _).trans (min_le_left _ _)
  · have H := (cap_iff _ _ _ _ _ _).mp ((subsidy_iff v _).mp le_rfl).2 S hs
    simpa only [hs',Nat.cast_one,one_mul,zero_add,min_eq_left h.2.1,
      min_eq_left (show c ≤ t+s by linarith)] using H
  · refine (tax_iff v e).mpr ⟨h.1.trans h.2.1,(cap_iff _ _ _ _ _ _).mpr ?_⟩
    intro U _
    rw [mul_zero,add_zero]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have H := (cap_iff _ _ _ _ _ _).mp ((tax_iff v _).mp le_rfl).2 T ht
  simpa only [ht'',mul_zero,add_zero,min_eq_right h.2.2,min_eq_left he] using H

theorem possible_pair (hn : 2 ≤ Fintype.card I) {c e s t : ℝ} (h : Endpoints I c e)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∃ v : Game I, Normal v ∧ Anonymous v ∧ subsidy v = c ∧ tax v = e ∧ Repair v s t) ↔
    c ≤ s+t ∧ e ≤ t+(pop I-1)*s := by
  constructor
  · rintro ⟨v,_,_,rfl,rfl,hv⟩
    exact necessary_pair hs ht hv
  rintro ⟨hc,he⟩
  exact ⟨_,cap_normal h ht,cap_anon _ _ _ _,cap_endpoints hn h hc he⟩

theorem anonymous_limit {v : Game I} (ha : Anonymous v) (S : Finset I) (hs : S ∈ proper I) :
    v S - S.card * (v univ / pop I) ≤ min (S.card * subsidy v) (tax v) := by
  apply le_min
  · simpa using (anonymous_iff ha _ _).mp ((subsidy_iff v _).mp le_rfl).2 S hs
  simpa using (anonymous_iff ha _ _).mp ((tax_iff v _).mp le_rfl).2 S hs

theorem guaranteed_pair (hn : 2 ≤ Fintype.card I) {c e : ℝ} (h : Endpoints I c e)
    (s t : ℝ) :
    (∀ v : Game I, Normal v → Anonymous v → subsidy v = c → tax v = e → Repair v s t) ↔
    ∀ S ∈ proper I, min (S.card*c) e ≤ t+S.card*s := by
  constructor
  · intro H S hs
    obtain ⟨a,b,_⟩ := cap_endpoints hn h (s:=c) (t:=0) (by simp) (by simpa using h.2.2)
    have G := H _ (cap_normal h le_rfl) (cap_anon _ _ _ _) a b
    simpa [min_eq_left (min_le_left _ _ : min ((S.card:ℝ)*c) e ≤ _)] using
      (cap_iff _ _ _ _ _ _).mp G S hs
  intro H v _ ha hc he
  apply (anonymous_iff ha _ _).mpr
  intro S hs
  have B := anonymous_limit ha S hs
  rw [hc,he] at B
  exact B.trans (H S hs)

theorem attainable_distance (hn : 2 ≤ Fintype.card I) {c e d : ℝ} (h : Endpoints I c e) :
    (∃ v : Game I, Normal v ∧ Anonymous v ∧ subsidy v = c ∧ tax v = e ∧ distance v = d) ↔
    0 ≤ d ∧ c ≤ d / pop I + d ∧ e ≤ d + (pop I-1)*(d / pop I) ∧
    ∃ S ∈ proper I, d + S.card * (d / pop I) ≤ min (S.card*c) e := by
  have hp := pop_pos (I:=I)
  constructor
  · rintro ⟨v,hv,ha,hc,he,rfl⟩
    obtain ⟨hd,hD⟩ := (distance_iff v _).mp le_rfl
    obtain ⟨a,b⟩ := necessary_pair (div_nonneg hd hp.le) hd hD
    rw [hc] at a
    rw [he] at b
    refine ⟨hd,a,b,?_⟩
    let q := fun S : Finset I => min (S.card*c) e / (1 + S.card / pop I)
    have pos (S : Finset I) : 0 < 1 + S.card / pop I := by positivity
    obtain ⟨T,ht,_⟩ := proper_size (I:=I) (k:=1) (by decide) hn
    obtain ⟨S,hs,hm⟩ := (proper I).exists_max_image q ⟨T,ht⟩
    have hq : 0 ≤ q S := div_nonneg (le_min (mul_nonneg (by positivity) h.1)
      (h.1.trans h.2.1)) (pos S).le
    have G : distance v ≤ q S := by
      refine (distance_iff v _).mpr ⟨hq, (guaranteed_pair hn h _ _).mpr ?_ v hv ha hc he⟩
      intro U hu
      have H := (div_le_iff₀ (pos U)).mp (hm U hu)
      simpa only [add_mul, one_mul, mul_add, mul_one, div_eq_mul_inv,
        mul_assoc, mul_comm, mul_left_comm] using H
    refine ⟨S,hs,?_⟩
    have H := (le_div_iff₀ (pos S)).mp G
    simpa only [add_mul, one_mul, mul_add, mul_one, div_eq_mul_inv,
        mul_assoc, mul_comm, mul_left_comm] using H
  rintro ⟨hd,hc,he,S,hs,hk⟩
  let v := Cap I c e (d / pop I) d
  obtain ⟨a,b,H⟩ := cap_endpoints hn h hc he
  refine ⟨v,cap_normal h hd,cap_anon _ _ _ _,a,b,le_antisymm
    ((distance_iff v d).mpr ⟨hd,H⟩) ?_⟩
  have B := (cap_iff _ _ _ _ _ _).mp ((distance_iff v _).mp le_rfl).2 S hs
  rw [min_eq_right hk] at B
  by_contra! hlt
  have H' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlt.le hp.le)
    (Nat.cast_nonneg (α:=ℝ) S.card)
  exact (not_lt_of_ge B) (add_lt_add_of_lt_of_le hlt H')
end Papers.Shapley1953
