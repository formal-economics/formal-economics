/-
Lecture 9 — Social Choice: refutations of the "Related Issues" cited theorems.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 9 "Social Choice", printed p. 133 (PDF p. 143),
§ "Related Issues", results 1 (Muller–Satterthwaite) and 2 (Gibbard–Satterthwaite).

This file registers the refutation that the declaration-free book-literal record
`L09-C3(MS)` claims for result 1's printed sentence; its rows and readings are in
ledger `L09-C3(MS)-refute` (`ledger/book-reference/Lecture09.md`). It registers
likewise the refutation that the declaration-free book-literal record `L09-C3(GS)`
claims for result 2's printed sentence; its rows and readings are in ledger
`L09-C3(GS)-refute` (`ledger/book-reference/Lecture09.md`).

It reuses `SWF`, `Profile`, `LinearPreference`, `Par` and `IIA` (`SocialChoice.lean`),
`Dictatorial` (`Arrow.lean`), `majorityRel` (`Independence.lean`) and the Lecture-1
`WeakPreference.Strict` (`Lecture01/Indifference.lean`); for result 2, `SCF` and
`Straightforward` (`RelatedIssues.lean`) and the Lecture-3 `WeakPreference.IsBestIn`
(`Lecture03/Choice.lean`).
-/

import Rubinstein.Lecture09.Independence
import Rubinstein.Lecture09.RelatedIssues

namespace Rubinstein.Lecture09

open Rubinstein.Lecture01

/-!
## Muller–Satterthwaite (result 1) — the refutation `L09-C3(MS)` claims

The printed sentence is transcribed, and each reading below classified, in ledger
`L09-C3(MS)-refute`.
-/

/-- (Internal helper, not a book item.) -/
theorem aux_fin_two_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

/-- (Internal helper, not a book item.) -/
theorem aux_fin_two_eq_or_eq_of_ne {a b : Fin 2} (hab : a ≠ b) (c : Fin 2) :
    c = a ∨ c = b := by
  revert a b c
  decide

/-- (Internal helper, not a book item.) -/
theorem aux_fin_two_strict_of_swap (w w' : WeakPreference (Fin 2)) {a b : Fin 2}
    (hba : w.Strict b a) (hab : w'.Strict a b) (c : Fin 2) :
    (w.Strict a c → w'.Strict a c) ∧ (w.rel a c → w'.rel a c) ∧
      (w'.Strict c a → w.Strict c a) := by
  have hne : a ≠ b := by
    intro h
    subst h
    exact WeakPreference.Strict.irrefl w _ hba
  rcases aux_fin_two_eq_or_eq_of_ne hne c with h | h <;> subst h
  · exact ⟨fun h => absurd h (WeakPreference.Strict.irrefl _ _), fun _ => w'.refl _,
      fun h => absurd h (WeakPreference.Strict.irrefl _ _)⟩
  · exact ⟨fun h => absurd h (WeakPreference.Strict.asymm _ hba), fun _ => hab.1,
      fun h => absurd h (WeakPreference.Strict.asymm _ hab)⟩

/-- (Internal helper, not a book item.) -/
theorem aux_majorityRel_of_vote_subsets {X N : Type*} [Finite N] {p p' : Profile X N}
    {a c : X}
    (hwin : {j : N | (p j).toWeakPreference.Strict a c} ⊆
      {j : N | (p' j).toWeakPreference.Strict a c})
    (hlose : {j : N | (p' j).toWeakPreference.Strict c a} ⊆
      {j : N | (p j).toWeakPreference.Strict c a}) :
    (majorityRel p a c → majorityRel p' a c) ∧
      (¬ majorityRel p c a → ¬ majorityRel p' c a) := by
  have hw := Set.ncard_le_ncard hwin
  have hl := Set.ncard_le_ncard hlose
  unfold majorityRel
  exact ⟨fun h => hl.trans (h.trans hw), fun h h' => h (hw.trans (h'.trans hl))⟩

/-- (Internal helper, not a book item.) -/
theorem aux_majoritySWF_par {X N : Type*} [Finite N] [Nonempty N] {a b : X}
    (ha2 : ∀ x : X, x = a ∨ x = b) : Par (majoritySWF (N := N) ha2) := by
  intro x y p hall
  have hempty : {i : N | (p i).toWeakPreference.Strict y x} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    exact fun i hi => WeakPreference.Strict.asymm _ (hall i) hi
  have huniv : {i : N | (p i).toWeakPreference.Strict x y} = Set.univ :=
    Set.eq_univ_of_forall hall
  refine ⟨?_, ?_⟩
  · change majorityRel p x y
    unfold majorityRel
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le _
  · change ¬ majorityRel p y x
    unfold majorityRel
    rw [huniv, hempty, Set.ncard_empty, Set.ncard_univ]
    exact Nat.not_le.mpr Nat.card_pos

/-- (Internal helper, not a book item.) -/
theorem aux_majoritySWF_not_dictatorial {X N : Type*} [Finite N] {a b : X} (hab : a ≠ b)
    (ha2 : ∀ x : X, x = a ∨ x = b) (hN2 : ∃ i j : N, i ≠ j) :
    ¬ Dictatorial (majoritySWF (N := N) ha2) := by
  classical
  obtain ⟨i0, j0, hij0⟩ := hN2
  obtain ⟨w₀⟩ := exists_linearPreference (X := X)
  rintro ⟨i, hi⟩
  obtain ⟨j, hji⟩ : ∃ j : N, j ≠ i := by
    by_cases hi0 : i = i0
    · exact ⟨j0, fun h => hij0 (h.trans hi0).symm⟩
    · exact ⟨i0, fun h => hi0 h.symm⟩
  have hwab : (w₀.moveToTop a).toWeakPreference.Strict a b :=
    w₀.moveToTop_strict_top (Ne.symm hab)
  have hwba : (w₀.moveToTop b).toWeakPreference.Strict b a :=
    w₀.moveToTop_strict_top hab
  obtain ⟨pI, hpI_i, hpI_k⟩ : ∃ pI : Profile X N, pI i = w₀.moveToTop a ∧
      ∀ k, k ≠ i → pI k = w₀.moveToTop b :=
    ⟨fun k => if k = i then w₀.moveToTop a else w₀.moveToTop b, if_pos rfl,
      fun _ hk => if_neg hk⟩
  have hset_ab : {k : N | (pI k).toWeakPreference.Strict a b} = {i} := by
    ext k
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro hk
      by_contra hki
      rw [hpI_k k hki] at hk
      exact WeakPreference.Strict.asymm _ hwba hk
    · rintro rfl
      rw [hpI_i]
      exact hwab
  have hj_mem : j ∈ {k : N | (pI k).toWeakPreference.Strict b a} := by
    simp only [Set.mem_setOf_eq]
    rw [hpI_k j hji]
    exact hwba
  have hmaj_ba : majorityRel pI b a := by
    unfold majorityRel
    rw [hset_ab, Set.ncard_singleton]
    exact (Set.ncard_pos).mpr ⟨j, hj_mem⟩
  have hpii : (pI i).toWeakPreference.Strict a b := by
    rw [hpI_i]
    exact hwab
  exact ((hi pI a b).mpr hpii).2 hmaj_ba

/-- At two alternatives and three individuals, some SWF satisfies `Par` and the
dominating reading of the printed monotonicity gloss and is not `Dictatorial`: the
earning artifact named on `L09-C3(MS)`'s falsity line. Rows: ledger
`L09-C3(MS)-refute`. -/
theorem ms_counterexample_full :
    ∃ F : SWF (Fin 2) (Fin 3), Par F ∧
      (∀ (p p' : Profile (Fin 2) (Fin 3)) (i : Fin 3) (a b : Fin 2),
        (p i).toWeakPreference.Strict b a → (p' i).toWeakPreference.Strict a b →
        (∀ j, j ≠ i → p' j = p j) →
        ∀ c : Fin 2, ((F p).Strict a c → (F p').Strict a c) ∧
          ((F p).rel a c → (F p').rel a c)) ∧
      ¬ Dictatorial F := by
  refine ⟨majoritySWF (N := Fin 3) aux_fin_two_eq_zero_or_one,
    aux_majoritySWF_par aux_fin_two_eq_zero_or_one, ?_,
    aux_majoritySWF_not_dictatorial (by decide) aux_fin_two_eq_zero_or_one ⟨0, 1, by decide⟩⟩
  intro p p' i a b hba hab hoth c
  have hwin : {j : Fin 3 | (p j).toWeakPreference.Strict a c} ⊆
      {j : Fin 3 | (p' j).toWeakPreference.Strict a c} := by
    intro j hj
    by_cases hji : j = i
    · subst hji
      exact (aux_fin_two_strict_of_swap _ _ hba hab c).1 hj
    · change (p' j).toWeakPreference.Strict a c
      rw [hoth j hji]
      exact hj
  have hlose : {j : Fin 3 | (p' j).toWeakPreference.Strict c a} ⊆
      {j : Fin 3 | (p j).toWeakPreference.Strict c a} := by
    intro j hj
    by_cases hji : j = i
    · subst hji
      exact (aux_fin_two_strict_of_swap _ _ hba hab c).2.2 hj
    · change (p j).toWeakPreference.Strict c a
      rw [← hoth j hji]
      exact hj
  obtain ⟨hrel, hnot⟩ := aux_majorityRel_of_vote_subsets hwin hlose
  exact ⟨fun h => ⟨hrel h.1, hnot h.2⟩, hrel⟩

/-- The reading-free schema named on `L09-C3(MS)`'s falsity line, at two alternatives
and three individuals.

**Added condition, stated openly:** `hM` — every SWF satisfying `Par` and `IIA`
satisfies the reading `M`. The printed sentence transcribed in ledger
`L09-C3(MS)-refute` carries no such condition; `hM` is filed BOOK-ISSUE there, paired
with the book-literal record `L09-C3(MS)`. -/
theorem ms_refuted_for_any_gloss (M : SWF (Fin 2) (Fin 3) → Prop)
    (hM : ∀ F : SWF (Fin 2) (Fin 3), Par F → IIA F → M F) :
    ¬ ∀ F : SWF (Fin 2) (Fin 3), Par F → M F → Dictatorial F := by
  intro H
  obtain ⟨F, hP, hI, hnd⟩ := exists_nondictatorial_SWF_of_card_two (X := Fin 2) (N := Fin 3)
    ⟨0, 1, by decide, aux_fin_two_eq_zero_or_one⟩ ⟨0, 1, by decide⟩
  exact hnd (H F hP (hM F hP hI))

/-- The refutation in the subclass form of `L09-C3(MS)`'s domination note, at two
alternatives and three individuals: at every reading whose change class `Chg` lies
within the free change class (`hChg`) and whose sense `Drop` of "lowers" flags only a
strictly downward move of `a` against `c` (`hDrop`), the lowered ranking being the
social one. Rows: ledger `L09-C3(MS)-refute`. -/
theorem ms_refuted_under_dominated_reading
    (Chg : Profile (Fin 2) (Fin 3) → Profile (Fin 2) (Fin 3) →
      Fin 3 → Fin 2 → Fin 2 → Prop)
    (hChg : ∀ p p' i a b, Chg p p' i a b →
      (p i).toWeakPreference.Strict b a ∧ (p' i).toWeakPreference.Strict a b ∧
        ∀ j, j ≠ i → p' j = p j)
    (Drop : WeakPreference (Fin 2) → WeakPreference (Fin 2) → Fin 2 → Fin 2 → Prop)
    (hDrop : ∀ w w' a c, Drop w w' a c →
      ¬ ((w.Strict a c → w'.Strict a c) ∧ (w.rel a c → w'.rel a c))) :
    ¬ ∀ F : SWF (Fin 2) (Fin 3), Par F →
      (∀ p p' i a b, Chg p p' i a b → ¬ ∃ c, Drop (F p) (F p') a c) →
      Dictatorial F := by
  intro H
  obtain ⟨F, hP, hR, hnd⟩ := ms_counterexample_full
  refine hnd (H F hP ?_)
  rintro p p' i a b hc ⟨c, hd⟩
  obtain ⟨hba, hab, hoth⟩ := hChg p p' i a b hc
  exact hDrop _ _ _ _ hd (hR p p' i a b hba hab hoth c)

/-- Clause (iii) of `L09-C3(MS)`'s falsity line, over the change classes and senses of
`ms_refuted_under_dominated_reading`, at two alternatives and three individuals: with
the lowered ranking read as individual `i`'s own, the requirement holds whatever the
SWF, and the printed sentence is refuted. Rows: ledger `L09-C3(MS)-refute`. -/
theorem ms_refuted_under_own_ranking_reading
    (Chg : Profile (Fin 2) (Fin 3) → Profile (Fin 2) (Fin 3) →
      Fin 3 → Fin 2 → Fin 2 → Prop)
    (hChg : ∀ p p' i a b, Chg p p' i a b →
      (p i).toWeakPreference.Strict b a ∧ (p' i).toWeakPreference.Strict a b ∧
        ∀ j, j ≠ i → p' j = p j)
    (Drop : WeakPreference (Fin 2) → WeakPreference (Fin 2) → Fin 2 → Fin 2 → Prop)
    (hDrop : ∀ w w' a c, Drop w w' a c →
      ¬ ((w.Strict a c → w'.Strict a c) ∧ (w.rel a c → w'.rel a c))) :
    (∀ _F : SWF (Fin 2) (Fin 3), ∀ p p' i a b, Chg p p' i a b →
        ¬ ∃ c, Drop (p i).toWeakPreference (p' i).toWeakPreference a c) ∧
      ¬ ∀ F : SWF (Fin 2) (Fin 3), Par F →
        (∀ p p' i a b, Chg p p' i a b →
          ¬ ∃ c, Drop (p i).toWeakPreference (p' i).toWeakPreference a c) →
        Dictatorial F := by
  have hown : ∀ p p' i a b, Chg p p' i a b →
      ¬ ∃ c, Drop (p i).toWeakPreference (p' i).toWeakPreference a c := by
    rintro p p' i a b hc ⟨c, hd⟩
    obtain ⟨hba, hab, -⟩ := hChg p p' i a b hc
    obtain ⟨h1, h2, -⟩ := aux_fin_two_strict_of_swap _ _ hba hab c
    exact hDrop _ _ _ _ hd ⟨h1, h2⟩
  refine ⟨fun _ => hown, fun H => ?_⟩
  exact aux_majoritySWF_not_dictatorial (N := Fin 3) (by decide) aux_fin_two_eq_zero_or_one
    ⟨0, 1, by decide⟩ (H _ (aux_majoritySWF_par aux_fin_two_eq_zero_or_one) hown)

/-- The refutation at every reading the pairwise majority rule (`majorityRel`, ledger
`L09-C2`) satisfies, at two alternatives and three individuals, as the result-1 bullet
of `RelatedIssues.lean`'s header states it.

**Added condition, stated openly:** `hM` — every SWF whose social relation is
`majorityRel` satisfies the reading `M`. The printed sentence transcribed in ledger
`L09-C3(MS)-refute` carries no such condition; `hM` is filed BOOK-ISSUE there, paired
with the book-literal record `L09-C3(MS)`. -/
theorem ms_refuted_at_every_reading_majority_satisfies (M : SWF (Fin 2) (Fin 3) → Prop)
    (hM : ∀ F : SWF (Fin 2) (Fin 3),
      (∀ p x y, (F p).rel x y ↔ majorityRel p x y) → M F) :
    ¬ ∀ F : SWF (Fin 2) (Fin 3), Par F → M F → Dictatorial F := by
  intro H
  exact aux_majoritySWF_not_dictatorial (N := Fin 3) (by decide) aux_fin_two_eq_zero_or_one
    ⟨0, 1, by decide⟩ (H _ (aux_majoritySWF_par aux_fin_two_eq_zero_or_one)
      (hM _ fun _ _ _ => Iff.rfl))

/-!
## Gibbard–Satterthwaite (result 2) — the refutation `L09-C3(GS)` claims

The printed sentence is transcribed, and each reading below classified, in ledger
`L09-C3(GS)-refute`.
-/

/-- (Internal helper, not a book item.) -/
theorem aux_exists_linearPreference_strict {X : Type*} {a b : X} (hab : a ≠ b) :
    ∃ w : LinearPreference X, w.toWeakPreference.Strict a b := by
  obtain ⟨w₀⟩ := exists_linearPreference (X := X)
  exact ⟨w₀.moveToTop a, w₀.moveToTop_strict_top (Ne.symm hab)⟩

/-- (Internal helper, not a book item.) -/
noncomputable def aux_switchIfUnanimousSCF {X N : Type*} (a b : X) : SCF X N := by
  classical
  exact fun p => if ∀ k : N, (p k).toWeakPreference.Strict b a then b else a

/-- (Internal helper, not a book item.) -/
theorem aux_switchIfUnanimousSCF_of_all {X N : Type*} {a b : X} {p : Profile X N}
    (h : ∀ k : N, (p k).toWeakPreference.Strict b a) :
    aux_switchIfUnanimousSCF a b p = b := by
  unfold aux_switchIfUnanimousSCF
  exact if_pos h

/-- (Internal helper, not a book item.) -/
theorem aux_switchIfUnanimousSCF_of_not_all {X N : Type*} {a b : X} {p : Profile X N}
    (h : ¬ ∀ k : N, (p k).toWeakPreference.Strict b a) :
    aux_switchIfUnanimousSCF a b p = a := by
  unfold aux_switchIfUnanimousSCF
  exact if_neg h

/-- (Internal helper, not a book item.) -/
theorem aux_switchIfUnanimousSCF_straightforward {X N : Type*} (a b : X) :
    Straightforward (aux_switchIfUnanimousSCF (N := N) a b) := by
  intro p p' i hagree hgain
  by_cases hp : ∀ k : N, (p k).toWeakPreference.Strict b a
  · rw [aux_switchIfUnanimousSCF_of_all hp] at hgain
    by_cases hp' : ∀ k : N, (p' k).toWeakPreference.Strict b a
    · rw [aux_switchIfUnanimousSCF_of_all hp'] at hgain
      exact WeakPreference.Strict.irrefl _ _ hgain
    · rw [aux_switchIfUnanimousSCF_of_not_all hp'] at hgain
      exact WeakPreference.Strict.asymm _ hgain (hp i)
  · rw [aux_switchIfUnanimousSCF_of_not_all hp] at hgain
    by_cases hp' : ∀ k : N, (p' k).toWeakPreference.Strict b a
    · rw [aux_switchIfUnanimousSCF_of_all hp'] at hgain
      refine hp fun k => ?_
      by_cases hki : k = i
      · subst hki
        exact hgain
      · rw [← hagree k hki]
        exact hp' k
    · rw [aux_switchIfUnanimousSCF_of_not_all hp'] at hgain
      exact WeakPreference.Strict.irrefl _ _ hgain

/-- (Internal helper, not a book item.) -/
theorem aux_switchIfUnanimousSCF_not_best_in_range {X N : Type*} {a b : X} (hab : a ≠ b)
    {i₀ i₁ : N} (hi : i₀ ≠ i₁) :
    ¬ ∃ i : N, ∀ p : Profile X N,
      (p i).toWeakPreference.IsBestIn (Set.range (aux_switchIfUnanimousSCF (N := N) a b))
        (aux_switchIfUnanimousSCF a b p) := by
  classical
  rintro ⟨i, hi'⟩
  obtain ⟨j, hji⟩ : ∃ j : N, j ≠ i := by
    rcases Ne.ne_or_ne i hi with h | h
    · exact ⟨i₀, h⟩
    · exact ⟨i₁, h⟩
  obtain ⟨wb, hwb⟩ := aux_exists_linearPreference_strict hab.symm
  obtain ⟨wa, hwa⟩ := aux_exists_linearPreference_strict hab
  have hbr : b ∈ Set.range (aux_switchIfUnanimousSCF (N := N) a b) :=
    ⟨fun _ => wb, aux_switchIfUnanimousSCF_of_all fun _ => hwb⟩
  obtain ⟨q, hq_i, hq_k⟩ : ∃ q : Profile X N, q i = wb ∧ ∀ k, k ≠ i → q k = wa :=
    ⟨fun k => if k = i then wb else wa, if_pos rfl, fun _ hk => if_neg hk⟩
  have hqa : aux_switchIfUnanimousSCF a b q = a := by
    refine aux_switchIfUnanimousSCF_of_not_all fun hall => ?_
    have hj := hall j
    rw [hq_k j hji] at hj
    exact WeakPreference.Strict.asymm _ hj hwa
  have hrel := (hi' q).2 b hbr
  rw [hqa, hq_i] at hrel
  exact hwb.2 hrel

/-- At every carrier `X` with two distinct alternatives and every `N` with two distinct
individuals, the printed sentence of result 2, read one-way as `L09-C3(GS)` reads it,
fails at every reading `P` of its conclusion obeying the bound of `L09-C3(GS)`'s
falsity line (`hP`). Rows: ledger `L09-C3(GS)-refute`.

**Added conditions, stated openly:** `hX` — two distinct alternatives; `hN` — two
distinct individuals. The printed sentence transcribed in ledger `L09-C3(GS)-refute`
carries neither; each is filed BOOK-ISSUE there, paired with the book-literal record
`L09-C3(GS)`. -/
theorem gs_refuted_at_every_bounded_reading {X N : Type*}
    (hX : ∃ a b : X, a ≠ b) (hN : ∃ i j : N, i ≠ j) (P : SCF X N → Prop)
    (hP : ∀ C : SCF X N, P C →
      ∃ i : N, ∀ p : Profile X N, (p i).toWeakPreference.IsBestIn (Set.range C) (C p)) :
    ¬ ∀ C : SCF X N, Straightforward C → P C := by
  obtain ⟨a, b, hab⟩ := hX
  obtain ⟨i₀, i₁, hi⟩ := hN
  intro H
  exact aux_switchIfUnanimousSCF_not_best_in_range hab hi
    (hP _ (H _ (aux_switchIfUnanimousSCF_straightforward a b)))

/-- Each reading of result 2's appositive whose comparison set contains the alternatives
the rule `C` attains — the set `Set.range C ∪ B` — implies the bound of `L09-C3(GS)`'s
falsity line. Rows: ledger `L09-C3(GS)-refute`. -/
theorem gs_bound_is_a_bound {X N : Type*} (C : SCF X N) (B : Set X) :
    (∃ i : N, ∀ p : Profile X N,
        (p i).toWeakPreference.IsBestIn (Set.range C ∪ B) (C p)) →
      ∃ i : N, ∀ p : Profile X N, (p i).toWeakPreference.IsBestIn (Set.range C) (C p) := by
  rintro ⟨i, hi⟩
  exact ⟨i, fun p => ⟨Set.mem_range_self p, fun x hx => (hi p).2 x (Set.mem_union_left B hx)⟩⟩

/-- At every carrier `X` with two distinct alternatives and every `N` with two distinct
individuals, the printed sentence of result 2, read one-way as `L09-C3(GS)` reads it,
fails at the reading of its appositive whose comparison set is the rule's range, which
`L09-C3(GS)`'s falsity line names. Rows: ledger `L09-C3(GS)-refute`.

**Added conditions, stated openly:** `hX` — two distinct alternatives; `hN` — two
distinct individuals. The printed sentence transcribed in ledger `L09-C3(GS)-refute`
carries neither; each is filed BOOK-ISSUE there, paired with the book-literal record
`L09-C3(GS)`. -/
theorem gs_refuted_at_range {X N : Type*} (hX : ∃ a b : X, a ≠ b) (hN : ∃ i j : N, i ≠ j) :
    ¬ ∀ C : SCF X N, Straightforward C →
      ∃ i : N, ∀ p : Profile X N, (p i).toWeakPreference.IsBestIn (Set.range C) (C p) := by
  exact gs_refuted_at_every_bounded_reading hX hN _ fun _ h => h

/-- At every carrier `X` with two distinct alternatives and every `N`, the printed
sentence of result 2, read one-way as `L09-C3(GS)` reads it, fails at the reading of its
appositive whose comparison set is all of `X`, which `L09-C3(GS)`'s falsity line names.
Rows: ledger `L09-C3(GS)-refute`.

**Added condition, stated openly:** `hX` — two distinct alternatives. The printed
sentence transcribed in ledger `L09-C3(GS)-refute` carries no such condition; `hX` is
filed BOOK-ISSUE there, paired with the book-literal record `L09-C3(GS)`. -/
theorem gs_refuted_at_univ {X N : Type*} (hX : ∃ a b : X, a ≠ b) :
    ¬ ∀ C : SCF X N, Straightforward C →
      ∃ i : N, ∀ p : Profile X N, (p i).toWeakPreference.IsBestIn Set.univ (C p) := by
  intro H
  by_cases hN : ∃ i j : N, i ≠ j
  · refine gs_refuted_at_range hX hN fun C hC => gs_bound_is_a_bound C Set.univ ?_
    rw [Set.union_univ]
    exact H C hC
  · obtain ⟨a, b, hab⟩ := hX
    obtain ⟨wb, hwb⟩ := aux_exists_linearPreference_strict hab.symm
    obtain ⟨i, hi⟩ := H (fun _ => a) fun _ _ _ _ h => WeakPreference.Strict.irrefl _ _ h
    exact hwb.2 ((hi fun _ => wb).2 b (Set.mem_univ b))

/-- At every carrier `X` with two distinct alternatives and every nonempty `N`, some SCF
is not `Straightforward`: the non-degeneracy `L09-C3(GS)`'s falsity line records of the
printed hypothesis. Rows: ledger `L09-C3(GS)-refute`.

**Added conditions, stated openly:** `hX` — two distinct alternatives; `hN` — `N`
nonempty. The printed sentence transcribed in ledger `L09-C3(GS)-refute` carries
neither; each is filed BOOK-ISSUE there, paired with the book-literal record
`L09-C3(GS)`. -/
theorem gs_exists_not_straightforward {X N : Type*} (hX : ∃ a b : X, a ≠ b)
    (hN : Nonempty N) :
    ∃ C : SCF X N, ¬ Straightforward C := by
  classical
  obtain ⟨a, b, hab⟩ := hX
  obtain ⟨i₀⟩ := hN
  obtain ⟨wa, hwa⟩ := aux_exists_linearPreference_strict hab
  obtain ⟨wb, hwb⟩ := aux_exists_linearPreference_strict hab.symm
  refine ⟨fun p => if (p i₀).toWeakPreference.Strict a b then b else a, fun hsf => ?_⟩
  obtain ⟨q, hq_i, hq_k⟩ : ∃ q : Profile X N, q i₀ = wb ∧ ∀ k, k ≠ i₀ → q k = wa :=
    ⟨fun k => if k = i₀ then wb else wa, if_pos rfl, fun _ hk => if_neg hk⟩
  have hgain := hsf (fun _ => wa) q i₀ hq_k
  have htrue : (if ((fun _ : N => wa) i₀).toWeakPreference.Strict a b then b else a) = b :=
    if_pos hwa
  have hmis : (if (q i₀).toWeakPreference.Strict a b then b else a) = a := by
    rw [hq_i]
    exact if_neg (WeakPreference.Strict.asymm _ hwb)
  dsimp only at hgain
  rw [htrue, hmis] at hgain
  exact hgain hwa

end Rubinstein.Lecture09
