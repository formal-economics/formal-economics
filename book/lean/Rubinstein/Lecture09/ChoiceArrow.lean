/-
Lecture 9 — Social Choice: the choice-theoretic Arrow companion of the
Dutta–Jackson–Le Breton sentence.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 9 "Social Choice", printed p. 134 (PDF p. 144),
§ "Related Issues", result 3.

This file registers the corrected self-set target paired with the declaration-free
book-literal record `L09-C3(DJL)`; its rows are in ledger `L09-C3(DJL)-companion`
(`ledger/book-reference/Lecture09.md`).

It reuses `Unanimity` and `InvariantToProcedure` (`RelatedIssues.lean`), `Profile` and
`LinearPreference` (`SocialChoice.lean`), the Lecture-1 `WeakPreference.Strict`
(`Lecture01/Indifference.lean`) and the Lecture-3 `Context`, `ChoiceFunction` and
`WeakPreference.IsBestIn` (`Lecture03/Choice.lean`).
-/

import Rubinstein.Lecture09.RelatedIssues
import Rubinstein.Lecture09.Arrow

namespace Rubinstein.Lecture09

open Rubinstein.Lecture01
open Rubinstein.Lecture03

/-- **Independence of infeasible alternatives** of a map `Ch` assigning a choice function
to every profile: whenever two profiles `p` and `p'` rank the alternatives of an admissible
menu `A` alike — for every individual `i` and all `x, y ∈ A`, `x` is strictly above `y` in
`p i` iff in `p' i` — the pick from `A` is the same at both profiles.

This condition is **ours, not Rubinstein's**. It is the hypothesis `hIIA` of
`choice_arrow`, recorded as a BOOK-ISSUE row of the ledger entry `L09-C3(DJL)-companion`,
whose paired book-literal record is `L09-C3(DJL)`. -/
def IIAChoice {X N : Type*} {ctx : Context X} (Ch : Profile X N → ChoiceFunction ctx) :
    Prop :=
  ∀ (p p' : Profile X N) (A : Set X) (hA : A ∈ ctx.domain),
    (∀ (i : N) (x y : X), x ∈ A → y ∈ A →
      ((p i).toWeakPreference.Strict x y ↔ (p' i).toWeakPreference.Strict x y)) →
    (Ch p).choose A hA = (Ch p').choose A hA

-- (Internal helper, not a book item.)
theorem aux_choiceArrow_pairAgree {X : Type*} (w w' : LinearPreference X) {x y : X}
    (h : w.toWeakPreference.Strict x y ↔ w'.toWeakPreference.Strict x y) (u v : X)
    (hu : u ∈ ({x, y} : Set X)) (hv : v ∈ ({x, y} : Set X)) :
    w.toWeakPreference.Strict u v ↔ w'.toWeakPreference.Strict u v := by
  have hdiag : ∀ a : X, w.toWeakPreference.Strict a a ↔ w'.toWeakPreference.Strict a a :=
    fun a => iff_of_false (WeakPreference.Strict.irrefl _ a) (WeakPreference.Strict.irrefl _ a)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv]
  · exact hdiag x
  · exact h
  · by_cases hxy : x = y
    · rw [hxy]; exact hdiag y
    · rw [w.strict_iff_not_strict hxy, w'.strict_iff_not_strict hxy]
      exact not_congr h
  · exact hdiag y

-- (Internal helper, not a book item.)
theorem aux_choiceArrow_exists_noBest {X : Type*} {A : Set X} (hinf : A.Infinite) :
    ∃ w : LinearPreference X, ∀ c ∈ A, ∃ y ∈ A, w.toWeakPreference.Strict y c := by
  classical
  letI : LinearOrder X := IsWellOrder.linearOrder (WellOrderingRel (α := X))
  let e' : ℕ ↪ A := hinf.natEmbedding
  let e : ℕ → X := fun n => (e' n : X)
  have he : Function.Injective e := fun a b h => e'.injective (Subtype.ext h)
  let key : X → X ⊕ₗ ℕ := fun x =>
    if h : ∃ n, e n = x then toLex (Sum.inr (Classical.choose h)) else toLex (Sum.inl x)
  have key_e : ∀ m, key (e m) = toLex (Sum.inr m) := by
    intro m
    have h : ∃ n, e n = e m := ⟨m, rfl⟩
    simp only [key, dif_pos h]
    congr 2
    exact he (Classical.choose_spec h)
  have key_inj : Function.Injective key := by
    intro x y hxy
    by_cases hx : ∃ n, e n = x
    · by_cases hy : ∃ n, e n = y
      · obtain ⟨n, rfl⟩ := hx
        obtain ⟨m, rfl⟩ := hy
        rw [key_e, key_e] at hxy
        have : n = m := by simpa using hxy
        rw [this]
      · simp only [key, dif_pos hx, dif_neg hy] at hxy
        exact absurd hxy (by simp)
    · by_cases hy : ∃ n, e n = y
      · simp only [key, dif_neg hx, dif_pos hy] at hxy
        exact absurd hxy (by simp)
      · simp only [key, dif_neg hx, dif_neg hy] at hxy
        simpa using hxy
  let w : LinearPreference X :=
    { toWeakPreference :=
        { rel := fun x y => key y ≤ key x
          refl := fun x => le_refl _
          complete := fun x y _ => le_total _ _
          trans := fun _ _ _ h1 h2 => le_trans h2 h1 }
      no_indiff := fun _ _ hxy h => hxy (key_inj (le_antisymm h.2 h.1)) }
  refine ⟨w, fun c _ => ?_⟩
  have hlt : ∃ n, key c < key (e n) := by
    by_cases hc : ∃ n, e n = c
    · obtain ⟨n, rfl⟩ := hc
      exact ⟨n + 1, by rw [key_e, key_e]; exact Sum.Lex.inr_lt_inr_iff.mpr (Nat.lt_succ_self n)⟩
    · refine ⟨0, ?_⟩
      rw [key_e]
      simp only [key, dif_neg hc]
      exact Sum.Lex.inl_lt_inr _ _
  obtain ⟨n, hn⟩ := hlt
  exact ⟨e n, (e' n).2, le_of_lt hn, not_le_of_gt hn⟩

-- (Internal helper, not a book item.)
theorem aux_choiceArrow_menu_finite {X N : Type*} {ctx : Context X}
    (Ch : Profile X N → ChoiceFunction ctx) (hU : Unanimity Ch) {A : Set X}
    (hA : A ∈ ctx.domain) : A.Finite := by
  by_contra hinf
  obtain ⟨w, hw⟩ := aux_choiceArrow_exists_noBest hinf
  obtain ⟨y, hy, hyc⟩ := hw _ ((Ch fun _ => w).choose_mem A hA)
  exact hU (fun _ => w) A hA _ y ((Ch fun _ => w).choose_mem A hA) hy (fun _ => hyc) rfl

-- (Internal helper, not a book item.)
theorem aux_choiceArrow_alpha {X : Type*} {ctx : Context X} (C : ChoiceFunction ctx)
    (hfin : ∀ A : Set X, A.Nonempty → A.Finite → A ∈ ctx.domain)
    (hdf : ∀ A : Set X, A ∈ ctx.domain → A.Finite)
    (hPI : C.SatisfiesPathIndependence) : C.SatisfiesConditionAlpha := by
  intro A B hA hB hAB hmem
  obtain ⟨e, heB, heA⟩ := Set.exists_of_ssubset hAB
  have hBmA_ne : (B \ A).Nonempty := ⟨e, heB, heA⟩
  have hBmA : (B \ A) ∈ ctx.domain :=
    hfin (B \ A) hBmA_ne ((hdf B hB).subset Set.sdiff_subset)
  have hAne : A.Nonempty := ⟨C.choose B hB, hmem⟩
  have hP : ({C.choose A hA, C.choose (B \ A) hBmA} : Set X) ∈ ctx.domain :=
    hfin _ (Set.insert_nonempty _ _) ((Set.finite_singleton _).insert _)
  have hBeq : B = A ∪ (B \ A) := (Set.union_sdiff_cancel hAB.subset).symm
  have hdisj : A ∩ (B \ A) = ∅ := Set.inter_sdiff_self A B
  have pi_eq := hPI B A (B \ A) hB hA hBmA hP hAne hBmA_ne hBeq hdisj
  have hmem_pair : C.choose ({C.choose A hA, C.choose (B \ A) hBmA} : Set X) hP
      ∈ ({C.choose A hA, C.choose (B \ A) hBmA} : Set X) := C.choose_mem _ hP
  rw [← pi_eq] at hmem_pair
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem_pair
  rcases hmem_pair with h | h
  · exact h.symm
  · rw [h] at hmem
    exact absurd hmem (C.choose_mem (B \ A) hBmA).2

-- (Internal helper, not a book item.)
theorem aux_choiceArrow_dom3 {X : Type*} {ctx : Context X}
    (hfin : ∀ A : Set X, A.Nonempty → A.Finite → A ∈ ctx.domain) :
    ∀ A : Set X, A.Nonempty → A.encard ≤ 3 → A ∈ ctx.domain :=
  fun A hA h3 => hfin A hA (Set.finite_of_encard_le_coe h3)

-- (Internal helper, not a book item.)
def aux_choiceArrowSWF {X N : Type*} {ctx : Context X} (Ch : Profile X N → ChoiceFunction ctx)
    (hfin : ∀ A : Set X, A.Nonempty → A.Finite → A ∈ ctx.domain) (hU : Unanimity Ch)
    (hI : InvariantToProcedure Ch) : SWF X N := fun p =>
  ⟨revealedRel (Ch p) (aux_choiceArrow_dom3 hfin), revealedRel_refl _ _,
    revealedRel_complete _ _,
    revealedRel_trans _ _ (aux_choiceArrow_alpha (Ch p) hfin
      (fun _ hA => aux_choiceArrow_menu_finite Ch hU hA) (hI p))⟩

-- (Internal helper, not a book item.)
theorem aux_choiceArrowSWF_par {X N : Type*} {ctx : Context X}
    (Ch : Profile X N → ChoiceFunction ctx)
    (hfin : ∀ A : Set X, A.Nonempty → A.Finite → A ∈ ctx.domain) (hU : Unanimity Ch)
    (hI : InvariantToProcedure Ch) : Par (aux_choiceArrowSWF Ch hfin hU hI) := by
  intro x y p hp
  have hpair : ({x, y} : Set X) ∈ ctx.domain :=
    hfin _ (Set.insert_nonempty x {y}) ((Set.finite_singleton y).insert x)
  have hne : y ≠ (Ch p).choose {x, y} hpair :=
    hU p {x, y} hpair y x (Set.mem_insert_of_mem x (Set.mem_singleton y))
      (Set.mem_insert x {y}) hp
  have hmem := (Ch p).choose_mem {x, y} hpair
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  have hcx : (Ch p).choose {x, y} hpair = x := hmem.resolve_right (fun h => hne h.symm)
  constructor
  · change x = (Ch p).choose {x, y} _
    exact hcx.symm
  · change ¬ (y = (Ch p).choose {y, x} _)
    rw [choose_congr (Ch p) (Set.pair_comm y x) _ hpair]
    exact hne

-- (Internal helper, not a book item.)
theorem aux_choiceArrowSWF_iia {X N : Type*} {ctx : Context X}
    (Ch : Profile X N → ChoiceFunction ctx)
    (hfin : ∀ A : Set X, A.Nonempty → A.Finite → A ∈ ctx.domain) (hU : Unanimity Ch)
    (hI : InvariantToProcedure Ch) (hIIA : IIAChoice Ch) :
    IIA (aux_choiceArrowSWF Ch hfin hU hI) := by
  intro x y p p' h
  have hpair : ({x, y} : Set X) ∈ ctx.domain :=
    hfin _ (Set.insert_nonempty x {y}) ((Set.finite_singleton y).insert x)
  have heq : (Ch p).choose {x, y} hpair = (Ch p').choose {x, y} hpair :=
    hIIA p p' {x, y} hpair (fun i => aux_choiceArrow_pairAgree (p i) (p' i) (h i))
  change x = (Ch p).choose {x, y} _ ↔ x = (Ch p').choose {x, y} _
  exact ⟨fun hx => hx.trans heq, fun hx => hx.trans heq.symm⟩

/-- With finitely many individuals and three distinct alternatives, let `Ch` assign to every
profile a choice function on a context whose domain contains every nonempty finite subset of
`X`. If `Ch` satisfies `Unanimity`, `InvariantToProcedure` and `IIAChoice`, then there is one
individual `d` such that at every profile `p` the pick from every admissible menu `A` is a
best element of `A` by `d`'s ordering `p d`. The corrected self-set target paired with the
book-literal record `L09-C3(DJL)`. Rows: ledger `L09-C3(DJL)-companion`.

**Added conditions, stated openly:** `hX` — three distinct alternatives; `hfin` — every
nonempty finite subset of `X` is an admissible menu; `hIIA` — `IIAChoice Ch`. The printed
sentence transcribed in ledger `L09-C3(DJL)-companion` carries none of them; each is filed
BOOK-ISSUE there, paired with the book-literal record `L09-C3(DJL)`. The reading of the
conclusion is an election, disclosed at that entry's conclusion row. -/
theorem choice_arrow {X N : Type*} [Finite N] {ctx : Context X}
    (Ch : Profile X N → ChoiceFunction ctx)
    (hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hfin : ∀ A : Set X, A.Nonempty → A.Finite → A ∈ ctx.domain)
    (hU : Unanimity Ch) (hI : InvariantToProcedure Ch) (hIIA : IIAChoice Ch) :
    ∃ d : N, ∀ (p : Profile X N) (A : Set X) (hA : A ∈ ctx.domain),
      (p d).toWeakPreference.IsBestIn A ((Ch p).choose A hA) := by
  obtain ⟨d, hd⟩ := arrow_impossibility (aux_choiceArrowSWF Ch hfin hU hI) hX
    (aux_choiceArrowSWF_par Ch hfin hU hI) (aux_choiceArrowSWF_iia Ch hfin hU hI hIIA)
  refine ⟨d, fun p A hA => ⟨(Ch p).choose_mem A hA, fun x hx => ?_⟩⟩
  apply aux_rel_of_not_strict (p d).toWeakPreference
  intro hstrict
  exact ((hd p x _).mpr hstrict).2
    (revealedRel_choose_of_mem (Ch p) (aux_choiceArrow_dom3 hfin)
      (aux_choiceArrow_alpha (Ch p) hfin (fun _ hB => aux_choiceArrow_menu_finite Ch hU hB)
        (hI p)) hA hx)

end Rubinstein.Lecture09
