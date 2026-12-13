/-
Lecture 9 — Social Choice: the Gibbard–Satterthwaite companion.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 9 "Social Choice", printed p. 133 (PDF p. 143),
§ "Related Issues", result 2.

This file registers the corrected self-set target paired with the declaration-free
book-literal record `L09-C3(GS)`; its rows are in ledger `L09-C3(GS)-companion`
(`ledger/book-reference/Lecture09.md`).

It reuses `SCF` and `Straightforward` (`RelatedIssues.lean`), `Profile` and
`LinearPreference` (`SocialChoice.lean`) and the Lecture-3 `WeakPreference.IsBestIn`
(`Lecture03/Choice.lean`).
-/

import Rubinstein.Lecture09.RelatedIssues
import Rubinstein.Lecture09.Arrow

namespace Rubinstein.Lecture09

open Rubinstein.Lecture01

section GSMachinery

variable {X N : Type*}

/-- (Internal helper, not a book item.) -/
def aux_gsLift (w : LinearPreference X) (S : Set X) : LinearPreference X where
  toWeakPreference :=
    { rel := fun a b => (a ∈ S ∧ b ∉ S) ∨ ((a ∈ S ↔ b ∈ S) ∧ w.toWeakPreference.rel a b)
      refl := fun a => Or.inr ⟨Iff.rfl, w.refl a⟩
      complete := by
        intro a b hab
        by_cases ha : a ∈ S
        · by_cases hb : b ∈ S
          · rcases w.complete a b hab with h | h
            · exact Or.inl (Or.inr ⟨iff_of_true ha hb, h⟩)
            · exact Or.inr (Or.inr ⟨iff_of_true hb ha, h⟩)
          · exact Or.inl (Or.inl ⟨ha, hb⟩)
        · by_cases hb : b ∈ S
          · exact Or.inr (Or.inl ⟨hb, ha⟩)
          · rcases w.complete a b hab with h | h
            · exact Or.inl (Or.inr ⟨iff_of_false ha hb, h⟩)
            · exact Or.inr (Or.inr ⟨iff_of_false hb ha, h⟩)
      trans := by
        rintro a b c (⟨ha, hb⟩ | ⟨hab, h1⟩) (⟨hb', hc⟩ | ⟨hbc, h2⟩)
        · exact absurd hb' hb
        · exact Or.inl ⟨ha, fun hc => hb (hbc.mpr hc)⟩
        · exact Or.inl ⟨hab.mpr hb', hc⟩
        · exact Or.inr ⟨hab.trans hbc, w.trans a b c h1 h2⟩ }
  no_indiff := by
    intro a b hab h
    obtain ⟨h1, h2⟩ : ((a ∈ S ∧ b ∉ S) ∨ ((a ∈ S ↔ b ∈ S) ∧ w.toWeakPreference.rel a b)) ∧
        ((b ∈ S ∧ a ∉ S) ∨ ((b ∈ S ↔ a ∈ S) ∧ w.toWeakPreference.rel b a)) := h
    rcases h1 with ⟨ha, hb⟩ | ⟨hab', r1⟩
    · rcases h2 with ⟨hb', _⟩ | ⟨hba', _⟩
      · exact hb hb'
      · exact hb (hba'.mpr ha)
    · rcases h2 with ⟨hb', ha'⟩ | ⟨_, r2⟩
      · exact ha' (hab'.mpr hb')
      · exact w.no_indiff a b hab ⟨r1, r2⟩

/-- (Internal helper, not a book item.) -/
theorem aux_gsLift_strict_of_mem_of_not_mem (w : LinearPreference X) {S : Set X} {a b : X}
    (ha : a ∈ S) (hb : b ∉ S) : (aux_gsLift w S).toWeakPreference.Strict a b := by
  refine ⟨Or.inl ⟨ha, hb⟩, ?_⟩
  rintro (⟨hb', _⟩ | ⟨hba, _⟩)
  · exact hb hb'
  · exact hb (hba.mpr ha)

/-- (Internal helper, not a book item.) -/
theorem aux_gsLift_strict_iff_of_iff (w : LinearPreference X) {S : Set X} {a b : X}
    (h : a ∈ S ↔ b ∈ S) :
    (aux_gsLift w S).toWeakPreference.Strict a b ↔ w.toWeakPreference.Strict a b := by
  constructor
  · rintro ⟨⟨ha, hb⟩ | ⟨_, rab⟩, nr⟩
    · exact absurd (h.mp ha) hb
    · exact ⟨rab, fun hba => nr (Or.inr ⟨h.symm, hba⟩)⟩
  · rintro ⟨rab, nba⟩
    refine ⟨Or.inr ⟨h, rab⟩, ?_⟩
    rintro (⟨hb, ha⟩ | ⟨_, hba⟩)
    · exact ha (h.mpr hb)
    · exact nba hba

/-- (Internal helper, not a book item.) -/
theorem aux_gsLift_strict_iff_of_mem (w : LinearPreference X) {S : Set X} {a b : X}
    (ha : a ∈ S) :
    (aux_gsLift w S).toWeakPreference.Strict a b ↔ (b ∉ S ∨ w.toWeakPreference.Strict a b) := by
  by_cases hb : b ∈ S
  · rw [aux_gsLift_strict_iff_of_iff w (iff_of_true ha hb)]
    exact ⟨Or.inr, fun h => h.resolve_left (not_not.mpr hb)⟩
  · exact ⟨fun _ => Or.inl hb, fun _ => aux_gsLift_strict_of_mem_of_not_mem w ha hb⟩

/-- (Internal helper, not a book item.) -/
def aux_gsLiftProfile (p : Profile X N) (S : Set X) : Profile X N :=
  fun i => aux_gsLift (p i) S

/-- (Internal helper, not a book item.) -/
theorem aux_gs_unilateral {C : SCF X N} (hC : Straightforward C) {p q : Profile X N} {i : N}
    (hpq : ∀ j, j ≠ i → q j = p j) {x : X} (hp : C p = x)
    (hup : ∀ y, (p i).toWeakPreference.Strict x y → (q i).toWeakPreference.Strict x y) :
    C q = x := by
  by_contra hne
  have h1 : ¬ (p i).toWeakPreference.Strict (C q) (C p) := hC p q i hpq
  rw [hp] at h1
  have h2 : (p i).toWeakPreference.Strict x (C q) := (p i).strict_of_not_strict hne h1
  have h3 : ¬ (q i).toWeakPreference.Strict (C p) (C q) :=
    hC q p i (fun j hj => (hpq j hj).symm)
  rw [hp] at h3
  exact h3 (hup _ h2)

/-- (Internal helper, not a book item.) -/
theorem aux_gs_mono [Finite N] {C : SCF X N} (hC : Straightforward C) {p q : Profile X N}
    {x : X} (hp : C p = x)
    (hup : ∀ i y, (p i).toWeakPreference.Strict x y → (q i).toWeakPreference.Strict x y) :
    C q = x := by
  classical
  haveI : Fintype N := Fintype.ofFinite N
  have key : ∀ s : Finset N, ∀ q' : Profile X N, (∀ j, j ∉ s → q' j = p j) →
      (∀ i y, (p i).toWeakPreference.Strict x y → (q' i).toWeakPreference.Strict x y) →
      C q' = x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro q' hq' _
      have hq'p : q' = p := funext fun j => hq' j (Finset.notMem_empty j)
      rw [hq'p]
      exact hp
    | insert a s ha ih =>
      intro q' hq' hup'
      let q'' : Profile X N := fun j => if j = a then p j else q' j
      have hq''a : q'' a = p a := if_pos rfl
      have hq''ne : ∀ j, j ≠ a → q'' j = q' j := fun j hj => if_neg hj
      have h1 : C q'' = x := by
        apply ih q''
        · intro j hj
          by_cases hja : j = a
          · rw [hja]
            exact hq''a
          · rw [hq''ne j hja]
            exact hq' j (fun hm => (Finset.mem_insert.mp hm).elim hja hj)
        · intro i y hxy
          by_cases hia : i = a
          · rw [hia, hq''a]
            rw [hia] at hxy
            exact hxy
          · rw [hq''ne i hia]
            exact hup' i y hxy
      refine aux_gs_unilateral hC (i := a) (fun j hj => (hq''ne j hj).symm) h1 ?_
      intro y hxy
      rw [hq''a] at hxy
      exact hup' a y hxy
  exact key Finset.univ q (fun j hj => absurd (Finset.mem_univ j) hj) hup

/-- (Internal helper, not a book item.) -/
theorem aux_gs_nonempty {C : SCF X N} (hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hsurj : Function.Surjective C) : Nonempty N := by
  rcases isEmpty_or_nonempty N with hN | hN
  · obtain ⟨a, b, _, hab, _, _⟩ := hX
    obtain ⟨pa, hpa⟩ := hsurj a
    obtain ⟨pb, hpb⟩ := hsurj b
    exact absurd (hpa.symm.trans ((congrArg C (Subsingleton.elim pa pb)).trans hpb)) hab
  · exact hN

/-- (Internal helper, not a book item.) -/
theorem aux_gs_unanimity [Finite N] {C : SCF X N} (hC : Straightforward C)
    (hsurj : Function.Surjective C) {p : Profile X N} {x : X}
    (h : ∀ i z, z ≠ x → (p i).toWeakPreference.Strict x z) : C p = x := by
  obtain ⟨p₀, hp₀⟩ := hsurj x
  refine aux_gs_mono hC hp₀ (fun i y hxy => h i y ?_)
  rintro rfl
  exact WeakPreference.Strict.irrefl _ _ hxy

/-- (Internal helper, not a book item.) -/
theorem aux_gs_lift_keep [Finite N] {C : SCF X N} (hC : Straightforward C) {p : Profile X N}
    {x : X} {S : Set X} (hp : C p = x) (hx : x ∈ S) : C (aux_gsLiftProfile p S) = x :=
  aux_gs_mono hC hp (fun i _ hxy => (aux_gsLift_strict_iff_of_mem (p i) hx).mpr (Or.inr hxy))

/-- (Internal helper, not a book item.) -/
theorem aux_gs_weakPareto [Finite N] {C : SCF X N} (hC : Straightforward C)
    (hsurj : Function.Surjective C) {p : Profile X N} {x y : X} (hxy : x ≠ y)
    (h : ∀ i, (p i).toWeakPreference.Strict x y) : C p ≠ y := by
  intro hpy
  have h1 : C (aux_gsLiftProfile p {x, y}) = y :=
    aux_gs_lift_keep hC hpy (Set.mem_insert_of_mem x rfl)
  have h2 : C (aux_gsLiftProfile p {x, y}) = x := by
    apply aux_gs_unanimity hC hsurj
    intro i z hzx
    refine (aux_gsLift_strict_iff_of_mem (p i) (Set.mem_insert x {y})).mpr ?_
    by_cases hz : z ∈ ({x, y} : Set X)
    · rcases hz with hz | hz
      · exact absurd hz hzx
      · have hzy : z = y := hz
        rw [hzy]
        exact Or.inr (h i)
    · exact Or.inl hz
  exact hxy (h2.symm.trans h1)

/-- (Internal helper, not a book item.) -/
theorem aux_gs_mem_lift [Finite N] {C : SCF X N} (hC : Straightforward C)
    (hsurj : Function.Surjective C) (p : Profile X N) {S : Set X} {a : X} (ha : a ∈ S) :
    C (aux_gsLiftProfile p S) ∈ S := by
  by_contra hz
  have haz : a ≠ C (aux_gsLiftProfile p S) := fun h => hz (h ▸ ha)
  exact aux_gs_weakPareto hC hsurj haz
    (fun i => aux_gsLift_strict_of_mem_of_not_mem (p i) ha hz) rfl

/-- (Internal helper, not a book item.) -/
theorem aux_gs_shrink [Finite N] {C : SCF X N} (hC : Straightforward C) {p : Profile X N}
    {S T : Set X} (hST : S ⊆ T) {x : X} (hx : x ∈ S) (hT : C (aux_gsLiftProfile p T) = x) :
    C (aux_gsLiftProfile p S) = x := by
  refine aux_gs_mono hC hT (fun i w hw => ?_)
  rcases (aux_gsLift_strict_iff_of_mem (p i) (hST hx)).mp hw with hwT | hxw
  · exact (aux_gsLift_strict_iff_of_mem (p i) hx).mpr (Or.inl fun hwS => hwT (hST hwS))
  · exact (aux_gsLift_strict_iff_of_mem (p i) hx).mpr (Or.inr hxw)

/-- (Internal helper, not a book item.) -/
theorem aux_gs_pair_indep [Finite N] {C : SCF X N} (hC : Straightforward C)
    {p p' : Profile X N} {S : Set X} {x : X} (hx : x ∈ S)
    (hp : C (aux_gsLiftProfile p S) = x)
    (h : ∀ i, ∀ z ∈ S, (p i).toWeakPreference.Strict x z → (p' i).toWeakPreference.Strict x z) :
    C (aux_gsLiftProfile p' S) = x := by
  refine aux_gs_mono hC hp (fun i w hw => ?_)
  rcases (aux_gsLift_strict_iff_of_mem (p i) hx).mp hw with hwS | hxw
  · exact (aux_gsLift_strict_iff_of_mem (p' i) hx).mpr (Or.inl hwS)
  · by_cases hwS : w ∈ S
    · exact (aux_gsLift_strict_iff_of_mem (p' i) hx).mpr (Or.inr (h i w hwS hxw))
    · exact (aux_gsLift_strict_iff_of_mem (p' i) hx).mpr (Or.inl hwS)

/-- (Internal helper, not a book item.) -/
def aux_gsSWF [Finite N] (C : SCF X N) (hC : Straightforward C)
    (hsurj : Function.Surjective C) : SWF X N := fun p =>
  { rel := fun x y => C (aux_gsLiftProfile p {x, y}) = x
    refl := fun x => by
      rcases aux_gs_mem_lift hC hsurj p (Set.mem_insert x {x}) with h | h
      · exact h
      · exact h
    complete := by
      intro x y _
      rcases aux_gs_mem_lift hC hsurj p (Set.mem_insert x {y}) with h | h
      · exact Or.inl h
      · right
        rw [Set.pair_comm]
        exact h
    trans := by
      intro x y z hxy hyz
      rcases aux_gs_mem_lift hC hsurj p (Set.mem_insert x {y, z}) with hT | hT | hT
      · exact aux_gs_shrink hC
          (Set.pair_subset (Set.mem_insert x _)
            (Set.mem_insert_of_mem x (Set.mem_insert_of_mem y (Set.mem_singleton z))))
          (Set.mem_insert x {z}) hT
      · have h1 : C (aux_gsLiftProfile p {x, y}) = y :=
          aux_gs_shrink hC
            (Set.pair_subset (Set.mem_insert x _) (Set.mem_insert_of_mem x (Set.mem_insert y _)))
            (Set.mem_insert_of_mem x rfl) hT
        have hxy' : x = y := hxy.symm.trans h1
        subst hxy'
        exact hyz
      · have h1 : C (aux_gsLiftProfile p {y, z}) = z :=
          aux_gs_shrink hC (Set.subset_insert x {y, z}) (Set.mem_insert_of_mem y rfl) hT
        have hyz' : y = z := hyz.symm.trans h1
        subst hyz'
        exact hxy }

/-- (Internal helper, not a book item.) -/
theorem aux_gsSWF_par [Finite N] {C : SCF X N} (hC : Straightforward C)
    (hsurj : Function.Surjective C) (hN : Nonempty N) : Par (aux_gsSWF C hC hsurj) := by
  intro x y p hall
  obtain ⟨i₀⟩ := hN
  have hxy : x ≠ y := by
    rintro rfl
    exact WeakPreference.Strict.irrefl _ _ (hall i₀)
  have hrel : C (aux_gsLiftProfile p {x, y}) = x := by
    rcases aux_gs_mem_lift hC hsurj p (Set.mem_insert x {y}) with h | h
    · exact h
    · have hy : C (aux_gsLiftProfile p {x, y}) = y := h
      exact absurd hy (aux_gs_weakPareto hC hsurj hxy (fun i =>
        (aux_gsLift_strict_iff_of_iff (p i)
          (iff_of_true (Set.mem_insert x {y}) (Set.mem_insert_of_mem x rfl))).mpr (hall i)))
  refine ⟨hrel, fun hyx => hxy ?_⟩
  have hyx' : C (aux_gsLiftProfile p {y, x}) = y := hyx
  rw [Set.pair_comm] at hyx'
  exact hrel.symm.trans hyx'

/-- (Internal helper, not a book item.) -/
theorem aux_gsSWF_iia [Finite N] {C : SCF X N} (hC : Straightforward C)
    (hsurj : Function.Surjective C) : IIA (aux_gsSWF C hC hsurj) := by
  intro x y p p' h
  have key : ∀ q q' : Profile X N,
      (∀ i, (q i).toWeakPreference.Strict x y → (q' i).toWeakPreference.Strict x y) →
      C (aux_gsLiftProfile q {x, y}) = x → C (aux_gsLiftProfile q' {x, y}) = x := by
    intro q q' hqq' hq
    refine aux_gs_pair_indep hC (Set.mem_insert x {y}) hq (fun i z hz hxz => ?_)
    rcases hz with hz | hz
    · rw [hz] at hxz
      exact absurd hxz (WeakPreference.Strict.irrefl _ _)
    · have hzy : z = y := hz
      rw [hzy] at hxz ⊢
      exact hqq' i hxz
  exact ⟨key p p' (fun i => (h i).mp), key p' p (fun i => (h i).mpr)⟩

/-- (Internal helper, not a book item.) -/
theorem aux_gs_transfer [Finite N] {C : SCF X N} (hC : Straightforward C)
    (hsurj : Function.Surjective C) {i : N}
    (hi : ∀ (p : Profile X N) (x y : X),
      (aux_gsSWF C hC hsurj p).Strict x y ↔ (p i).toWeakPreference.Strict x y)
    (p : Profile X N) (y : X) : (p i).toWeakPreference.rel (C p) y := by
  by_contra hn
  have hne : C p ≠ y := fun h => hn (by rw [h]; exact (p i).refl y)
  have hyx : (p i).toWeakPreference.Strict y (C p) := by
    refine ⟨?_, hn⟩
    rcases (p i).complete (C p) y hne with h | h
    · exact absurd h hn
    · exact h
  have h1 : C (aux_gsLiftProfile p {y, C p}) = y := ((hi p y (C p)).mpr hyx).1
  have h2 : C (aux_gsLiftProfile p {y, C p}) = C p :=
    aux_gs_lift_keep hC rfl (Set.mem_insert_of_mem y rfl)
  exact hne (h2.symm.trans h1)

end GSMachinery

/-- With finitely many individuals and three distinct alternatives, a straightforward SCF
that is onto `X` has one individual `i` such that at every profile `p` the pick `C p` is
best in all of `X` by `i`'s ordering `p i`. The corrected self-set target paired with the
book-literal record `L09-C3(GS)`. Rows: ledger `L09-C3(GS)-companion`.

**Added conditions, stated openly:** `hX` — three distinct alternatives; `hsurj` — `C` is
onto `X`. The printed sentence transcribed in ledger `L09-C3(GS)-companion` carries
neither; each is filed BOOK-ISSUE there, paired with the book-literal record `L09-C3(GS)`. -/
theorem gibbard_satterthwaite {X N : Type*} [Finite N] (C : SCF X N)
    (hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c) (hC : Straightforward C)
    (hsurj : Function.Surjective C) :
    ∃ i : N, ∀ p : Profile X N, (p i).toWeakPreference.IsBestIn Set.univ (C p) := by
  obtain ⟨i, hi⟩ := arrow_impossibility (aux_gsSWF C hC hsurj) hX
    (aux_gsSWF_par hC hsurj (aux_gs_nonempty hX hsurj)) (aux_gsSWF_iia hC hsurj)
  exact ⟨i, fun p => ⟨Set.mem_univ _, fun y _ => aux_gs_transfer hC hsurj hi p y⟩⟩

end Rubinstein.Lecture09
