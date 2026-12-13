/-
Lecture 9 — Social Choice: the refutation of the "Related Issues" cited theorem 3.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 9 "Social Choice", printed p. 134 (PDF p. 144),
§ "Related Issues", result 3 (Dutta–Jackson–Le Breton).

This file registers the refutation that the declaration-free book-literal record
`L09-C3(DJL)` claims for result 3's printed sentence; its rows and readings are in
ledger `L09-C3(DJL)-refute` (`ledger/book-reference/Lecture09.md`).

It reuses `Unanimity` and `InvariantToProcedure` (`RelatedIssues.lean`), `Profile`
(`SocialChoice.lean`), the Lecture-3 `Context`, `ChoiceFunction` and
`WeakPreference.IsBestIn` (`Lecture03/Choice.lean`),
`ChoiceFunction.SatisfiesPathIndependence` (`Lecture03/Choice.lean`) and
`fullContext` (`Lecture03/Choice.lean`).
-/

import Rubinstein.Lecture09.Independence
import Rubinstein.Lecture09.RelatedIssues
import Rubinstein.Lecture09.RelatedIssuesRefutations
import Rubinstein.Lecture03.Choice

namespace Rubinstein.Lecture09

open Rubinstein.Lecture01
open Rubinstein.Lecture03

/-!
## Dutta–Jackson–Le Breton (result 3) — the refutation `L09-C3(DJL)` claims

The printed sentence is transcribed, and each component below classified, in ledger
`L09-C3(DJL)-refute`.
-/

/-- (Internal helper, not a book item.) -/
theorem aux_djl_pathIndep_fin_two (C : ChoiceFunction (fullContext (Fin 2))) :
    C.SatisfiesPathIndependence := by
  intro A A₁ A₂ hA hA₁ hA₂ hU _ _ hunion hinter
  have m₁ := C.choose_mem A₁ hA₁
  have m₂ := C.choose_mem A₂ hA₂
  have hne : C.choose A₁ hA₁ ≠ C.choose A₂ hA₂ := by
    intro h
    have hmem : C.choose A₁ hA₁ ∈ A₁ ∩ A₂ := ⟨m₁, h ▸ m₂⟩
    rw [hinter] at hmem
    exact hmem
  have key : ({C.choose A₁ hA₁, C.choose A₂ hA₂} : Set (Fin 2)) = A := by
    apply Set.Subset.antisymm
    · rintro z (rfl | rfl)
      · rw [hunion]
        exact Or.inl m₁
      · rw [hunion]
        exact Or.inr m₂
    · intro z _
      exact aux_fin_two_eq_or_eq_of_ne hne z
  exact choose_congr C key.symm hA hU

/-- (Internal helper, not a book item.) -/
noncomputable def aux_djl_switchCh (p : Profile (Fin 2) (Fin 3)) :
    ChoiceFunction (fullContext (Fin 2)) := by
  classical
  exact
    { choose := fun A _ =>
        if (0 : Fin 2) ∈ A ∧ ¬ ((1 : Fin 2) ∈ A ∧ ∀ i, (p i).toWeakPreference.Strict 1 0)
        then 0 else 1
      choose_mem := by
        intro A hA
        obtain ⟨a, ha⟩ := (hA : A.Nonempty)
        by_cases h : (0 : Fin 2) ∈ A ∧
            ¬ ((1 : Fin 2) ∈ A ∧ ∀ i, (p i).toWeakPreference.Strict 1 0)
        · rw [if_pos h]
          exact h.1
        · rw [if_neg h]
          by_cases h0 : (0 : Fin 2) ∈ A
          · by_contra h1
            exact h ⟨h0, fun h' => h1 h'.1⟩
          · rcases aux_fin_two_eq_or_eq_of_ne (by decide : (0 : Fin 2) ≠ 1) a with
              rfl | rfl
            · exact absurd ha h0
            · exact ha }

/-- (Internal helper, not a book item.) -/
theorem aux_djl_switchCh_of_all {p : Profile (Fin 2) (Fin 3)} {A : Set (Fin 2)}
    (hA : A ∈ (fullContext (Fin 2)).domain) (h1 : (1 : Fin 2) ∈ A)
    (hall : ∀ i, (p i).toWeakPreference.Strict 1 0) :
    (aux_djl_switchCh p).choose A hA = 1 :=
  if_neg fun h => h.2 ⟨h1, hall⟩

/-- (Internal helper, not a book item.) -/
theorem aux_djl_switchCh_of_not_all {p : Profile (Fin 2) (Fin 3)} {A : Set (Fin 2)}
    (hA : A ∈ (fullContext (Fin 2)).domain) (h0 : (0 : Fin 2) ∈ A)
    (hall : ¬ ∀ i, (p i).toWeakPreference.Strict 1 0) :
    (aux_djl_switchCh p).choose A hA = 0 :=
  if_pos ⟨h0, fun h => hall h.2⟩

/-- (Internal helper, not a book item.) -/
theorem aux_djl_switchCh_unanimity : Unanimity aux_djl_switchCh := by
  intro p A hA x y hx hy hall hpick
  have hxy : x ≠ y := by
    rintro rfl
    exact WeakPreference.Strict.irrefl _ _ (hall 0)
  rcases aux_fin_two_eq_or_eq_of_ne (by decide : (0 : Fin 2) ≠ 1) x with rfl | rfl <;>
    rcases aux_fin_two_eq_or_eq_of_ne (by decide : (0 : Fin 2) ≠ 1) y with rfl | rfl
  · exact hxy rfl
  · rw [aux_djl_switchCh_of_all hA hy hall] at hpick
    exact absurd hpick (by decide)
  · have hnot : ¬ ∀ i, (p i).toWeakPreference.Strict 1 0 := fun h =>
      WeakPreference.Strict.asymm _ (hall 0) (h 0)
    rw [aux_djl_switchCh_of_not_all hA hy hnot] at hpick
    exact absurd hpick (by decide)
  · exact hxy rfl

/-- At two alternatives and three individuals, on the context of all nonempty subsets,
some map assigning a choice function to every profile satisfies `Unanimity` and
`InvariantToProcedure`, and no individual `d` is such that, at every profile, the pick
from every admissible menu is a best element of that menu under `d`'s ordering: the
counterexample `L09-C3(DJL)`'s falsity line claims, at the candidate reading of the
conclusion that record names. Rows: ledger `L09-C3(DJL)-refute`. -/
theorem djl_refuted_at_menu_relative_reading :
    ∃ Ch : Profile (Fin 2) (Fin 3) → ChoiceFunction (fullContext (Fin 2)),
      Unanimity Ch ∧ InvariantToProcedure Ch ∧
        ¬ ∃ d : Fin 3, ∀ (p : Profile (Fin 2) (Fin 3)) (A : Set (Fin 2))
          (hA : A ∈ (fullContext (Fin 2)).domain),
          (p d).toWeakPreference.IsBestIn A ((Ch p).choose A hA) := by
  refine ⟨aux_djl_switchCh, aux_djl_switchCh_unanimity,
    fun p => aux_djl_pathIndep_fin_two _, ?_⟩
  rintro ⟨d, hd⟩
  obtain ⟨w₀⟩ := exists_linearPreference (X := Fin 2)
  let p : Profile (Fin 2) (Fin 3) := fun k =>
    if k = d then w₀.moveToTop 1 else w₀.moveToTop 0
  have hpd : p d = w₀.moveToTop 1 := if_pos rfl
  obtain ⟨k, hk⟩ := exists_ne d
  have hpk : p k = w₀.moveToTop 0 := if_neg hk
  have hnot : ¬ ∀ i, (p i).toWeakPreference.Strict 1 0 := by
    intro h
    have h10 := h k
    rw [hpk] at h10
    exact WeakPreference.Strict.asymm _ (w₀.moveToTop_strict_top (by decide)) h10
  have hb := (hd p Set.univ Set.univ_nonempty).2 1 (Set.mem_univ _)
  rw [aux_djl_switchCh_of_not_all Set.univ_nonempty (Set.mem_univ _) hnot, hpd] at hb
  exact (w₀.moveToTop_strict_top (c := 1) (y := 0) (by decide)).2 hb

/-- At two alternatives and three individuals, on the context of all nonempty subsets,
some map assigning a choice function to every profile satisfies `Unanimity`, and no
individual `d` is such that, at every profile, the pick from every admissible menu is a
best element of that menu under `d`'s ordering: the refutation of the vacuity-stripped
sentence `L09-C3(DJL)`'s falsity line names — the printed sentence with its hypothesis
invariance to the procedure struck — at the same candidate reading. Rows: ledger
`L09-C3(DJL)-refute`. -/
theorem djl_unanimity_alone_refuted_at_menu_relative_reading :
    ∃ Ch : Profile (Fin 2) (Fin 3) → ChoiceFunction (fullContext (Fin 2)),
      Unanimity Ch ∧
        ¬ ∃ d : Fin 3, ∀ (p : Profile (Fin 2) (Fin 3)) (A : Set (Fin 2))
          (hA : A ∈ (fullContext (Fin 2)).domain),
          (p d).toWeakPreference.IsBestIn A ((Ch p).choose A hA) := by
  obtain ⟨Ch, hU, -, hN⟩ := djl_refuted_at_menu_relative_reading
  exact ⟨Ch, hU, hN⟩

/-- On two alternatives, at the context of all nonempty subsets, every choice function
satisfies path independence, and every map assigning such a choice function to every
profile of three individuals is invariant to the procedure: the vacuity of the
invariance conjunct that `L09-C3(DJL)`'s falsity line discloses. Rows: ledger
`L09-C3(DJL)-refute`. -/
theorem djl_invariance_vacuous_on_two_alternatives :
    (∀ C : ChoiceFunction (fullContext (Fin 2)), C.SatisfiesPathIndependence) ∧
      ∀ Ch : Profile (Fin 2) (Fin 3) → ChoiceFunction (fullContext (Fin 2)),
        InvariantToProcedure Ch := by
  exact ⟨aux_djl_pathIndep_fin_two, fun Ch p => aux_djl_pathIndep_fin_two (Ch p)⟩

end Rubinstein.Lecture09
