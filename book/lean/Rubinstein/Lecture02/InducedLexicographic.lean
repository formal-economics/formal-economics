/-
Lecture 2 — The lexicographic preferences induced by a `K`-tuple of preferences.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition), Lecture 2, section *Lexicographic Preferences*, printed p. 15
(PDF p. 25).

The printed definition is transcribed at `ledger/book-reference/Lecture02.md`, entry
`L02-D2`, in the *Book* cell of its `— (definiens) —` row.
-/

import Rubinstein.Lecture01.Indifference

namespace Rubinstein.Lecture02

open Rubinstein.Lecture01

/-- The **lexicographic preferences** `≿_L` induced by a `K`-tuple of preferences `P`
over `X` (Lecture 2, printed p. 15; ledger `L02-D2`). The printed definition is
transcribed in the *Book* cell of that entry's `— (definiens) —` row, and the election
this rendering makes is disclosed in that row's *Reason*. -/
def lexicographicRel {X : Type*} {K : ℕ} (P : Fin K → WeakPreference X) (x y : X) :
    Prop :=
  (∃ kstar : Fin K, (∀ k : Fin K, k < kstar → (P k).Indiff x y) ∧ (P kstar).Strict x y) ∨
    ∀ k : Fin K, (P k).Indiff x y

-- (Internal helper, not a book item.) Indifference of a `WeakPreference` is reflexive.
theorem aux_lex_indiff_refl {X : Type*} (w : WeakPreference X) (x : X) : w.Indiff x x :=
  ⟨w.refl x, w.refl x⟩

-- (Internal helper, not a book item.) Indifference of a `WeakPreference` is symmetric.
theorem aux_lex_indiff_symm {X : Type*} (w : WeakPreference X) {x y : X} (h : w.Indiff x y) :
    w.Indiff y x :=
  ⟨h.2, h.1⟩

-- (Internal helper, not a book item.) Indifference of a `WeakPreference` is transitive.
theorem aux_lex_indiff_trans {X : Type*} (w : WeakPreference X) {x y z : X} (hxy : w.Indiff x y)
    (hyz : w.Indiff y z) : w.Indiff x z :=
  ⟨w.trans x y z hxy.1 hyz.1, w.trans z y x hyz.2 hxy.2⟩

-- (Internal helper, not a book item.) Strict preference followed by indifference is strict.
theorem aux_lex_strict_of_strict_indiff {X : Type*} (w : WeakPreference X) {x y z : X}
    (hxy : w.Strict x y) (hyz : w.Indiff y z) : w.Strict x z :=
  ⟨w.trans x y z hxy.1 hyz.1, fun hzx => hxy.2 (w.trans y z x hyz.1 hzx)⟩

-- (Internal helper, not a book item.) Indifference followed by strict preference is strict.
theorem aux_lex_strict_of_indiff_strict {X : Type*} (w : WeakPreference X) {x y z : X}
    (hxy : w.Indiff x y) (hyz : w.Strict y z) : w.Strict x z :=
  ⟨w.trans x y z hxy.1 hyz.1, fun hzx => hyz.2 (w.trans z x y hzx hxy.1)⟩

-- (Internal helper, not a book item.) A predicate on `Fin K` that does not hold everywhere
-- has a least failing index.
theorem aux_lex_fin_least_failure {K : ℕ} (q : Fin K → Prop) (h : ¬ ∀ k, q k) :
    ∃ k₀, ¬ q k₀ ∧ ∀ k, k < k₀ → q k := by
  refine Classical.byContradiction fun hne => h fun k => ?_
  induction k using (measure Fin.val).wf.induction with
  | _ k ih => exact Classical.byContradiction fun hq => hne ⟨k, hq, ih⟩

/-- **Reflexivity** of the lexicographic preferences `≿_L` induced by `P` (ledger
`L02-L2`, its `— (conclusion, reflexivity) —` row). -/
theorem lexicographicRel_refl {X : Type*} {K : ℕ} (P : Fin K → WeakPreference X) (x : X) :
    lexicographicRel P x x :=
  Or.inr fun k => aux_lex_indiff_refl (P k) x

/-- **Completeness** of the lexicographic preferences `≿_L` induced by `P`, on distinct
pairs (ledger `L02-L2`, its `— (conclusion, completeness) —` row). -/
theorem lexicographicRel_complete {X : Type*} {K : ℕ} (P : Fin K → WeakPreference X)
    (x y : X) (hxy : x ≠ y) : lexicographicRel P x y ∨ lexicographicRel P y x := by
  by_cases h : ∀ k, (P k).Indiff x y
  · exact Or.inl (Or.inr h)
  · obtain ⟨k₀, hk₀, hbelow⟩ := aux_lex_fin_least_failure (fun k => (P k).Indiff x y) h
    rcases (P k₀).complete x y hxy with hxy' | hyx'
    · exact Or.inl (Or.inl ⟨k₀, hbelow, hxy', fun hyx' => hk₀ ⟨hxy', hyx'⟩⟩)
    · exact Or.inr (Or.inl ⟨k₀, fun k hk => aux_lex_indiff_symm (P k) (hbelow k hk),
        hyx', fun hxy' => hk₀ ⟨hxy', hyx'⟩⟩)

/-- **Transitivity** of the lexicographic preferences `≿_L` induced by `P` (ledger
`L02-L2`, its `— (conclusion, transitivity) —` row). -/
theorem lexicographicRel_trans {X : Type*} {K : ℕ} (P : Fin K → WeakPreference X)
    (x y z : X) (hxy : lexicographicRel P x y) (hyz : lexicographicRel P y z) :
    lexicographicRel P x z := by
  rcases hxy with ⟨k₁, hb₁, hs₁⟩ | hall₁ <;> rcases hyz with ⟨k₂, hb₂, hs₂⟩ | hall₂
  · by_cases heq : k₁ = k₂
    · subst heq
      exact Or.inl ⟨k₁, fun k hk => aux_lex_indiff_trans (P k) (hb₁ k hk) (hb₂ k hk),
        WeakPreference.Strict.trans (P k₁) hs₁ hs₂⟩
    · rcases Fin.lt_or_lt_of_ne heq with hlt | hlt
      · exact Or.inl ⟨k₁,
          fun k hk => aux_lex_indiff_trans (P k) (hb₁ k hk) (hb₂ k (Fin.lt_trans hk hlt)),
          aux_lex_strict_of_strict_indiff (P k₁) hs₁ (hb₂ k₁ hlt)⟩
      · exact Or.inl ⟨k₂,
          fun k hk => aux_lex_indiff_trans (P k) (hb₁ k (Fin.lt_trans hk hlt)) (hb₂ k hk),
          aux_lex_strict_of_indiff_strict (P k₂) (hb₁ k₂ hlt) hs₂⟩
  · exact Or.inl ⟨k₁, fun k hk => aux_lex_indiff_trans (P k) (hb₁ k hk) (hall₂ k),
      aux_lex_strict_of_strict_indiff (P k₁) hs₁ (hall₂ k₁)⟩
  · exact Or.inl ⟨k₂, fun k hk => aux_lex_indiff_trans (P k) (hall₁ k) (hb₂ k hk),
      aux_lex_strict_of_indiff_strict (P k₂) (hall₁ k₂) hs₂⟩
  · exact Or.inr fun k => aux_lex_indiff_trans (P k) (hall₁ k) (hall₂ k)

/-- The lexicographic preferences `≿_L` induced by `P`, as a preference relation in the
sense of `WeakPreference` (ledger `L02-L2`, its `— (bundled result) —` row). The
election `lexicographicRel` carries from entry `L02-D2` is disclosed in the *Reason* of
the `— (definiens) —` row of entry `L02-L2`. -/
def lexicographicPref {X : Type*} {K : ℕ} (P : Fin K → WeakPreference X) :
    WeakPreference X where
  rel := lexicographicRel P
  refl := lexicographicRel_refl P
  complete := lexicographicRel_complete P
  trans := lexicographicRel_trans P

end Rubinstein.Lecture02
