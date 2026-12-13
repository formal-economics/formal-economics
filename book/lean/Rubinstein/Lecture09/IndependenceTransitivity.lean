/-
Lecture 9 — Social Choice: transitivity of the social order, an ingredient of Arrow's Claim,
and the majority rule.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 9 "Social Choice", printed p. 131 (PDF p. 141), the bullet
"Transitivity of the Social Order" of the list that follows Arrow's Claim.
-/

import Rubinstein.Lecture09.Independence

namespace Rubinstein.Lecture09

open Rubinstein.Lecture01

variable {X N : Type*}

/-!
## Par, IIA and dictatorship for a rule that assigns a relation to every profile

The book states Par and IIA for an SWF (printed p. 130, `L09-D2`, `L09-D3`) and "dictatorial"
for an SWF (printed p. 131, `L09-C1`). The majority rule `majorityRel` (`L09-C2`) assigns to
every profile a relation on `X`, not a `WeakPreference X`. The three predicates below are
stated for such a rule `R : Profile X N → X → X → Prop`; the strict part of `R p` is written
`R p x y ∧ ¬ R p y x`, as `WeakPreference.Strict` writes the strict part of a weak relation.
-/

/-- **Par, for a rule assigning a relation to every profile** (Lecture 9, printed p. 130,
condition `Par`; ledger `L09-C2(iii)`): for all `x, y` and every profile, if every individual
strictly prefers `x` to `y`, then the rule's relation at that profile ranks `x` strictly above
`y`. -/
def RelPar (R : Profile X N → X → X → Prop) : Prop :=
  ∀ (x y : X) (p : Profile X N),
    (∀ i : N, (p i).toWeakPreference.Strict x y) → R p x y ∧ ¬ R p y x

/-- **IIA, for a rule assigning a relation to every profile** (Lecture 9, printed pp. 130–131,
condition `IIA`; ledger `L09-C2(iii)`): for all `x, y` and any two profiles, if every
individual's strict ranking of `x` against `y` is the same in both, then the rule's relation
at the two profiles agrees on `(x, y)`. -/
def RelIIA (R : Profile X N → X → X → Prop) : Prop :=
  ∀ (x y : X) (p p' : Profile X N),
    (∀ i : N, (p i).toWeakPreference.Strict x y ↔ (p' i).toWeakPreference.Strict x y) →
      (R p x y ↔ R p' x y)

/-- **Dictatorial, for a rule assigning a relation to every profile** (Lecture 9, printed
p. 131; ledger `L09-C2(iii)`): there is an individual `i` such that at every profile the
rule's relation ranks `x` strictly above `y` exactly when `i` does.

**Election, disclosed.** The printed `F(≻₁, …, ≻ₙ) ≡ ≻ᵢ*` is read as the coincidence of the
strict part of `R p` with `i`'s strict ordering, the reading `Dictatorial` (`L09-C1`) takes;
the reading not taken is the coincidence of `R p` itself with `i`'s weak ordering. See ledger
`L09-C2(iii)`, the row of `RelDictatorial`. -/
def RelDictatorial (R : Profile X N → X → X → Prop) : Prop :=
  ∃ i : N, ∀ (p : Profile X N) (x y : X),
    (R p x y ∧ ¬ R p y x) ↔ (p i).toWeakPreference.Strict x y

/-!
## Proof-internal machinery for the two theorems below

Proof-internal scaffolding (the prover's lane, CLAUDE.md §2.10); none is a book item and none
is registered in the ledger.
-/

/-- (Internal helper, not a book item.) For `x ≠ y`, the set of individuals strictly
preferring `x` to `y` is the complement of the set strictly preferring `y` to `x`. -/
theorem majorityRel_voteSet_compl (p : Profile X N) {x y : X} (hxy : x ≠ y) :
    {i : N | (p i).toWeakPreference.Strict x y} =
      {i : N | (p i).toWeakPreference.Strict y x}ᶜ := by
  ext i
  simp only [Set.mem_setOf_eq, Set.mem_compl_iff]
  exact LinearPreference.strict_iff_not_strict (p i) (Ne.symm hxy)

/-- (Internal helper, not a book item.) For `x ≠ y` and finitely many individuals,
`x ≽_soc y` holds exactly when at most half the individuals strictly prefer `y` to `x`. -/
theorem majorityRel_iff_two_mul_le [Finite N] (p : Profile X N) {x y : X} (hxy : x ≠ y) :
    majorityRel p x y ↔
      2 * {i : N | (p i).toWeakPreference.Strict y x}.ncard ≤ Nat.card N := by
  unfold majorityRel
  rw [majorityRel_voteSet_compl p hxy]
  have := Set.ncard_add_ncard_compl {i : N | (p i).toWeakPreference.Strict y x}
  omega

/-- (Internal helper, not a book item.) The majority rule satisfies `RelIIA`: the two vote
sets for a pair `(x, y)` are fixed by the individuals' strict rankings of `x` against `y`. -/
theorem majorityRel_relIIA : RelIIA (X := X) (N := N) majorityRel := by
  intro x y p p' h
  by_cases hxy : x = y
  · subst hxy
    exact iff_of_true (majorityRel_refl p x) (majorityRel_refl p' x)
  · have hrev : ∀ i, (p i).toWeakPreference.Strict y x ↔
        (p' i).toWeakPreference.Strict y x := by
      intro i
      rw [LinearPreference.strict_iff_not_strict (p i) hxy,
        LinearPreference.strict_iff_not_strict (p' i) hxy]
      exact not_congr (h i)
    have hset1 : {i : N | (p i).toWeakPreference.Strict x y} =
        {i : N | (p' i).toWeakPreference.Strict x y} := by
      ext i; exact h i
    have hset2 : {i : N | (p i).toWeakPreference.Strict y x} =
        {i : N | (p' i).toWeakPreference.Strict y x} := by
      ext i; exact hrev i
    unfold majorityRel
    rw [hset1, hset2]

/-- (Internal helper, not a book item.) With finitely many and at least one individual, the
majority rule satisfies `RelPar`: unanimity makes the `x`-side vote set everything and the
`y`-side vote set empty. -/
theorem majorityRel_relPar [Finite N] [Nonempty N] :
    RelPar (X := X) (N := N) majorityRel := by
  intro x y p hall
  have hempty : {i : N | (p i).toWeakPreference.Strict y x} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    exact fun i hi => WeakPreference.Strict.asymm _ (hall i) hi
  have huniv : {i : N | (p i).toWeakPreference.Strict x y} = Set.univ :=
    Set.eq_univ_of_forall hall
  refine ⟨?_, ?_⟩
  · unfold majorityRel
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le _
  · unfold majorityRel
    rw [huniv, hempty, Set.ncard_empty, Set.ncard_univ]
    exact Nat.not_le.mpr Nat.card_pos

/-- (Internal helper, not a book item.) With two distinct alternatives and two distinct
individuals, the majority rule is not `RelDictatorial`: for a candidate dictator `i`, the
profile in which `i` alone ranks `a ≻ b` and everyone else ranks `b ≻ a` gives `b ≽_soc a`,
while `i` strictly prefers `a` to `b`. -/
theorem majorityRel_not_relDictatorial [Finite N] {a b : X} (hab : a ≠ b)
    (hN : ∃ i j : N, i ≠ j) : ¬ RelDictatorial (X := X) (N := N) majorityRel := by
  classical
  obtain ⟨i0, j0, hij0⟩ := hN
  obtain ⟨w₀⟩ := exists_linearPreference (X := X)
  rintro ⟨i, hi⟩
  have hj : ∃ j : N, j ≠ i := by
    by_cases hi0 : i = i0
    · exact ⟨j0, fun h => hij0 (hi0 ▸ h.symm)⟩
    · exact ⟨i0, fun h => hi0 h.symm⟩
  obtain ⟨j, hji⟩ := hj
  have hwab : (w₀.moveToTop a).toWeakPreference.Strict a b :=
    w₀.moveToTop_strict_top (Ne.symm hab)
  have hwba : (w₀.moveToTop b).toWeakPreference.Strict b a :=
    w₀.moveToTop_strict_top hab
  obtain ⟨pI, hpI_i, hpI_k⟩ : ∃ pI : Profile X N, pI i = w₀.moveToTop a ∧
      ∀ k, k ≠ i → pI k = w₀.moveToTop b :=
    ⟨fun k => if k = i then w₀.moveToTop a else w₀.moveToTop b, if_pos rfl,
      fun k hk => if_neg hk⟩
  have hset_ab : {k : N | (pI k).toWeakPreference.Strict a b} = {i} := by
    ext k
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro hk
      by_contra hki
      rw [hpI_k k hki] at hk
      exact (WeakPreference.Strict.asymm _ hwba) hk
    · intro hk
      subst hk
      rw [hpI_i]; exact hwab
  have hj_mem : j ∈ {k : N | (pI k).toWeakPreference.Strict b a} := by
    simp only [Set.mem_setOf_eq]
    rw [hpI_k j hji]; exact hwba
  have hmaj_ba : majorityRel pI b a := by
    unfold majorityRel
    rw [hset_ab, Set.ncard_singleton]
    exact (Set.ncard_pos).mpr ⟨j, hj_mem⟩
  have hpii : (pI i).toWeakPreference.Strict a b := by rw [hpI_i]; exact hwab
  exact ((hi pI a b).mpr hpii).2 hmaj_ba

/-- (Internal helper, not a book item.) A finite type contains two disjoint sets, each with
`⌊|N| / 2⌋` elements. -/
theorem exists_disjoint_pair_ncard_half [Finite N] :
    ∃ S T : Set N, Disjoint S T ∧ S.ncard = Nat.card N / 2 ∧ T.ncard = Nat.card N / 2 := by
  obtain ⟨S, -, hS⟩ := Set.exists_subset_card_eq (s := (Set.univ : Set N))
    (n := Nat.card N / 2) (by rw [Set.ncard_univ]; omega)
  obtain ⟨T, hT, hT'⟩ := Set.exists_subset_card_eq (s := Sᶜ) (n := Nat.card N / 2)
    (by rw [Set.ncard_compl S, hS]; omega)
  exact ⟨S, T, Disjoint.mono_right hT disjoint_compl_right, hS, hT'⟩

/-- (Internal helper, not a book item.) With three distinct alternatives and two distinct
individuals among finitely many, some profile makes the majority relation intransitive. With
`m = ⌊|N| / 2⌋`, a set `S` of `m` individuals ranks `b ≻ c ≻ a`, a disjoint set `T` of `m`
individuals ranks `c ≻ a ≻ b`, and the rest rank `a ≻ b ≻ c`. Then `a ≽_soc b` and
`b ≽_soc c` (each opposed by `m` individuals), but not `a ≽_soc c` (opposed by `2m`). -/
theorem majorityRel_exists_intransitive [Finite N]
    (hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c) (hN : ∃ i j : N, i ≠ j) :
    ∃ p : Profile X N,
      ¬ ∀ x y z : X, majorityRel p x y → majorityRel p y z → majorityRel p x z := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc⟩ := hX
  obtain ⟨i0, j0, hij0⟩ := hN
  obtain ⟨w₀⟩ := exists_linearPreference (X := X)
  obtain ⟨S, T, hST, hS, hT⟩ := exists_disjoint_pair_ncard_half (N := N)
  have hn : 2 ≤ Nat.card N := by
    have h := Set.ncard_le_card ({i0, j0} : Set N)
    rwa [Set.ncard_pair hij0] at h
  obtain ⟨p, pS, pT, pO⟩ : ∃ p : Profile X N, (∀ i ∈ S, p i = topThree w₀ b c a) ∧
      (∀ i ∈ T, p i = topThree w₀ c a b) ∧
      (∀ i, i ∉ S → i ∉ T → p i = topThree w₀ a b c) := by
    refine ⟨fun i => if i ∈ S then topThree w₀ b c a else if i ∈ T then topThree w₀ c a b
      else topThree w₀ a b c, fun i hi => if_pos hi, fun i hi => ?_,
      fun i hiS hiT => by simp only [if_neg hiS, if_neg hiT]⟩
    simp only [if_neg (Set.disjoint_right.mp hST hi), if_pos hi]
  -- The strict rankings each group holds.
  have B_ba := topThree_top_beats_bot w₀ (x := b) (y := c) (z := a) hab
  have B_ca := topThree_mid_beats_bot w₀ (x := b) (y := c) (z := a) (Ne.symm hbc)
    hab hac
  have B_bc := topThree_top_beats_mid w₀ (x := b) (y := c) (z := a) (Ne.symm hbc)
  have C_cb := topThree_top_beats_bot w₀ (x := c) (y := a) (z := b) hbc
  have C_ca := topThree_top_beats_mid w₀ (x := c) (y := a) (z := b) hac
  have C_ab := topThree_mid_beats_bot w₀ (x := c) (y := a) (z := b) hac hbc (Ne.symm hab)
  have A_ab := topThree_top_beats_mid w₀ (x := a) (y := b) (z := c) (Ne.symm hab)
  have A_bc := topThree_mid_beats_bot w₀ (x := a) (y := b) (z := c) (Ne.symm hab)
    (Ne.symm hac) (Ne.symm hbc)
  have A_ac := topThree_top_beats_bot w₀ (x := a) (y := b) (z := c) (Ne.symm hac)
  -- The three vote sets opposing `a ≽ b`, `b ≽ c`, `a ≽ c`.
  have hba : {i : N | (p i).toWeakPreference.Strict b a} = S := by
    ext i
    simp only [Set.mem_setOf_eq]
    by_cases hiS : i ∈ S
    · rw [pS i hiS]; exact iff_of_true B_ba hiS
    · by_cases hiT : i ∈ T
      · rw [pT i hiT]; exact iff_of_false (WeakPreference.Strict.asymm _ C_ab) hiS
      · rw [pO i hiS hiT]; exact iff_of_false (WeakPreference.Strict.asymm _ A_ab) hiS
  have hcb : {i : N | (p i).toWeakPreference.Strict c b} = T := by
    ext i
    simp only [Set.mem_setOf_eq]
    by_cases hiS : i ∈ S
    · rw [pS i hiS]
      exact iff_of_false (WeakPreference.Strict.asymm _ B_bc) (Set.disjoint_left.mp hST hiS)
    · by_cases hiT : i ∈ T
      · rw [pT i hiT]; exact iff_of_true C_cb hiT
      · rw [pO i hiS hiT]; exact iff_of_false (WeakPreference.Strict.asymm _ A_bc) hiT
  have hca : {i : N | (p i).toWeakPreference.Strict c a} = S ∪ T := by
    ext i
    simp only [Set.mem_setOf_eq, Set.mem_union]
    by_cases hiS : i ∈ S
    · rw [pS i hiS]; exact iff_of_true B_ca (Or.inl hiS)
    · by_cases hiT : i ∈ T
      · rw [pT i hiT]; exact iff_of_true C_ca (Or.inr hiT)
      · rw [pO i hiS hiT]
        exact iff_of_false (WeakPreference.Strict.asymm _ A_ac)
          (by rintro (h | h) <;> contradiction)
  refine ⟨p, fun htrans => ?_⟩
  have h1 : majorityRel p a b := by
    rw [majorityRel_iff_two_mul_le p hab, hba, hS]; omega
  have h2 : majorityRel p b c := by
    rw [majorityRel_iff_two_mul_le p hbc, hcb, hT]; omega
  have h3 := htrans a b c h1 h2
  rw [majorityRel_iff_two_mul_le p hac, hca, Set.ncard_union_eq hST, hS, hT] at h3
  omega

/-!
## The corrected version of the bullet, and its failure at one individual
-/

/-- **The majority rule witnesses that transitivity is an independent ingredient of Arrow's
Claim** (Lecture 9, printed p. 131; the printed bullet is transcribed at ledger
`L09-C2(iii)-book`). Our corrected version, a self-set target: for a finite set `N` of
individuals with two distinct members and a set `X` with three distinct alternatives, the
majority rule satisfies IIA and Par, is not dictatorial, and at some profile induces a
relation that is not transitive.

**Added condition, stated openly:** `hN`, two distinct individuals. The standing sentence on
`N` (printed p. 129, transcribed at ledger `L09-C2(iii)-book`, row [S2]) prints no lower bound
on the number of individuals; `majority_transitive_at_one_individual` below is the statement's
failure at one individual. Ledger `L09-C2(iii)`, the `hN` row, paired with the
book-literal record `L09-C2(iii)-book`.

**Elections, disclosed.** `hX` reads the bullet's *for `|X| ≥ 3`* as a condition on every
`X` and on the whole bullet; the readings not taken are some such `X`, and the condition
reaching only IIA and Par. *Not transitive* is read at the relation `majorityRel p` itself;
the reading not taken is its strict part. See ledger `L09-C2(iii)`, the `hX` row and the
`— (conclusion) —` row. -/
theorem majority_witnesses_transitivity_independence [Finite N]
    (hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c) (hN : ∃ i j : N, i ≠ j) :
    RelIIA (X := X) (N := N) majorityRel ∧ RelPar (X := X) (N := N) majorityRel ∧
      ¬ RelDictatorial (X := X) (N := N) majorityRel ∧
      ∃ p : Profile X N,
        ¬ ∀ x y z : X, majorityRel p x y → majorityRel p y z → majorityRel p x z := by
  obtain ⟨a, b, _, hab, _, _⟩ := id hX
  obtain ⟨i0, _, _⟩ := id hN
  haveI : Nonempty N := ⟨i0⟩
  exact ⟨majorityRel_relIIA, majorityRel_relPar, majorityRel_not_relDictatorial hab hN,
    majorityRel_exists_intransitive hX hN⟩

/-- **The bullet's intransitivity clause fails at one individual** (Lecture 9, printed p. 131;
the printed bullet is transcribed at ledger `L09-C2(iii)-book`): with a single individual, no
profile makes the majority relation intransitive. Ledger `L09-C2(iii)`. -/
theorem majority_transitive_at_one_individual :
    ¬ ∃ p : Profile X (Fin 1),
      ¬ ∀ x y z : X, majorityRel p x y → majorityRel p y z → majorityRel p x z := by
  rintro ⟨p, hp⟩
  apply hp
  -- Over one individual, `x ≽_soc y` holds exactly when that individual does not strictly
  -- prefer `y` to `x`.
  have key : ∀ x y : X, majorityRel p x y ↔ ¬ (p 0).toWeakPreference.Strict y x := by
    intro x y
    unfold majorityRel
    by_cases hyx : (p 0).toWeakPreference.Strict y x
    · have e1 : {i : Fin 1 | (p i).toWeakPreference.Strict y x} = Set.univ :=
        Set.eq_univ_of_forall fun i => by rw [Fin.fin_one_eq_zero i]; exact hyx
      have e2 : {i : Fin 1 | (p i).toWeakPreference.Strict x y} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun i hi => by
          rw [Set.mem_setOf_eq, Fin.fin_one_eq_zero i] at hi
          exact WeakPreference.Strict.asymm _ hyx hi
      rw [e1, e2, Set.ncard_univ, Set.ncard_empty]
      simp [hyx]
    · have e1 : {i : Fin 1 | (p i).toWeakPreference.Strict y x} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun i hi => by
          rw [Set.mem_setOf_eq, Fin.fin_one_eq_zero i] at hi
          exact hyx hi
      rw [e1, Set.ncard_empty]
      simp [hyx]
  intro x y z hxy hyz
  rw [key] at hxy hyz ⊢
  intro hzx
  by_cases hxy' : x = y
  · subst hxy'; exact hyz hzx
  · rcases (p 0).toWeakPreference.complete x y hxy' with h | h
    · exact hyz ⟨(p 0).toWeakPreference.trans z x y hzx.1 h,
        fun h' => hzx.2 ((p 0).toWeakPreference.trans x y z h h')⟩
    · exact hxy ⟨h, fun h' => (p 0).no_indiff x y hxy' ⟨h', h⟩⟩

set_option linter.style.longLine false in
/-!
## The printed bullet — the book-literal record `L09-C2(iii)-book`

RECORD-SHAPE: NO DECLARATION — the book defines no "IIA" at this object type; nothing is registered under this ID.

The printed bullet is transcribed, with its page, in the ledger entry `L09-C2(iii)-book`
(`ledger/book-reference/Lecture09.md`), which also carries the vocabulary test that puts this
record in the declaration-free shape of `_format.md`'s *undetermined-content* exception —
trigger B. Tracked audit-log entry: the entry `2026-10-18 — AUDIT-VERDICT of L09-C2(iii) +
L09-C2(iii)-book (Rubinstein.Lecture09.majority_witnesses_transitivity_independence,
Rubinstein.Lecture09.majority_transitive_at_one_individual)` of `ledger/audit-log/Lecture09.md`,
landed in commit `f9b23a51`.

`majority_witnesses_transitivity_independence` above is the corrected self-set target paired
with that record.
-/

end Rubinstein.Lecture09
