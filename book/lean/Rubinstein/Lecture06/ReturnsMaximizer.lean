/-
Lecture 6 — A Producer: the returns maximizer with `L` inputs and `M` outputs.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 6, § "Producer Behavior", example 6, printed p. 90
(PDF p. 100); the input/output partition of the Comment of printed p. 92 (PDF p. 102).

-/

import Rubinstein.Lecture06.ProducerBehavior
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Rubinstein.Lecture06

open Rubinstein.Lecture01

/-- **Ledger `L06-C10-twoinputs`.** The ratio of the profit `∑ k, p k * z k` to the input
cost `∑ i : Fin L, p (Fin.castAdd M i) * (-z (Fin.castAdd M i))`, the first `L`
coordinates of `Fin (L + M)` being the inputs and the last `M` the outputs. -/
noncomputable def inputOutputReturnsRatio {L M : ℕ} (p z : Fin (L + M) → ℝ) : ℝ :=
  (∑ k, p k * z k) / ∑ i : Fin L, p (Fin.castAdd M i) * (-z (Fin.castAdd M i))

/-- **Ledger `L06-C10-twoinputs`.** The plan `z ∈ Z` maximizes `inputOutputReturnsRatio p`
over the technology `Z`. -/
def IsInputOutputReturnsMaximizerChoiceAt {L M : ℕ} {Z : Set (Fin (L + M) → ℝ)}
    (p : Fin (L + M) → ℝ) (z : Z) : Prop :=
  ∀ z' : Z, inputOutputReturnsRatio p z'.val ≤ inputOutputReturnsRatio p z.val

/-- (Internal helper, not a book item — CLAUDE.md §2.8.) -/
theorem aux_rmnr_isRationalProducerChoiceAt_congr {K : ℕ} {Z : Set (Fin K → ℝ)}
    (pref : WeakPreference (ProducerSpace Z)) {p q : Fin K → ℝ}
    (h : ∀ w ∈ Z, ∑ k, p k * w k = ∑ k, q k * w k) (z : Z) :
    IsRationalProducerChoiceAt pref p z ↔ IsRationalProducerChoiceAt pref q z := by
  have hset : producerChoiceSet Z p = producerChoiceSet Z q := by
    ext x
    simp only [producerChoiceSet, Set.mem_setOf_eq, h _ x.1.2]
  unfold IsRationalProducerChoiceAt
  rw [hset, h _ z.2]

/-- (Internal helper, not a book item — CLAUDE.md §2.8.) -/
theorem aux_rmnr_profit_three {K : ℕ} (r : Fin K → ℝ) (a b c : Fin K) (x y w : ℝ) :
    ∑ k, r k * (Pi.single a x + Pi.single b y + Pi.single c w : Fin K → ℝ) k
      = r a * x + r b * y + r c * w := by
  simp [Pi.single_apply, mul_add, Finset.sum_add_distrib]

/-- (Internal helper, not a book item — CLAUDE.md §2.8.) -/
theorem aux_rmnr_ratio_three {L M : ℕ} (r : Fin (L + M) → ℝ) (j0 j1 : Fin L) (k0 : Fin M)
    (x y w : ℝ) :
    inputOutputReturnsRatio r (Pi.single (Fin.castAdd M j0) x + Pi.single (Fin.castAdd M j1) y
          + Pi.single (Fin.natAdd L k0) w)
      = (r (Fin.castAdd M j0) * x + r (Fin.castAdd M j1) * y + r (Fin.natAdd L k0) * w)
        / (r (Fin.castAdd M j0) * -x + r (Fin.castAdd M j1) * -y) := by
  have hne : ∀ i : Fin L, Fin.castAdd M i ≠ Fin.natAdd L k0 := fun i =>
    Fin.ne_of_val_ne (by rw [Fin.val_castAdd, Fin.val_natAdd]; omega)
  unfold inputOutputReturnsRatio
  rw [aux_rmnr_profit_three]
  congr 1
  simp [Pi.single_apply, hne, mul_add, Finset.sum_add_distrib]
  ring

/-- (Internal helper, not a book item — CLAUDE.md §2.8.) -/
theorem aux_rmnr_not_representable_of_indices {L M : ℕ} (j0 j1 : Fin L) (k0 : Fin M)
    (hj : j0 ≠ j1) :
    ∃ Z : Set (Fin (L + M) → ℝ), ¬ ∃ pref : WeakPreference (ProducerSpace Z),
      ∀ p : Fin (L + M) → ℝ, (∀ i : Fin L, 0 < p (Fin.castAdd M i)) → ∀ z : Z,
        IsInputOutputReturnsMaximizerChoiceAt p z ↔ IsRationalProducerChoiceAt pref p z := by
  have hne : ∀ i : Fin L, Fin.castAdd M i ≠ Fin.natAdd L k0 := fun i =>
    Fin.ne_of_val_ne (by rw [Fin.val_castAdd, Fin.val_natAdd]; omega)
  have h01 : Fin.castAdd M j0 ≠ Fin.castAdd M j1 := fun h => hj (Fin.castAdd_injective L M h)
  obtain ⟨A, hA⟩ : ∃ A : Fin (L + M) → ℝ, A = Pi.single (Fin.castAdd M j0) (-3)
      + Pi.single (Fin.castAdd M j1) 0 + Pi.single (Fin.natAdd L k0) 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin (L + M) → ℝ, B = Pi.single (Fin.castAdd M j0) 3
      + Pi.single (Fin.castAdd M j1) (-2) + Pi.single (Fin.natAdd L k0) 2 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Fin (L + M) → ℝ, p = fun _ => 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin (L + M) → ℝ, q = fun k =>
      1 + Pi.single (Fin.castAdd M j1) (1 : ℝ) k + Pi.single (Fin.natAdd L k0) (1 : ℝ) k :=
    ⟨_, rfl⟩
  have hq0 : q (Fin.castAdd M j0) = 1 := by simp [hq, h01, hne]
  have hq1 : q (Fin.castAdd M j1) = 2 := by simp [hq, hne]; norm_num
  have hqo : q (Fin.natAdd L k0) = 2 := by simp [hq, (hne j1).symm]; norm_num
  have hp_pos : ∀ i : Fin L, 0 < p (Fin.castAdd M i) := by intro i; simp [hp]
  have hq_pos : ∀ i : Fin L, 0 < q (Fin.castAdd M i) := by
    intro i
    simp only [hq, Pi.single_apply, if_neg (hne i)]
    split_ifs <;> norm_num
  have rAp : inputOutputReturnsRatio p A = -1 := by
    rw [hA, aux_rmnr_ratio_three]; simp [hp]
  have rBp : inputOutputReturnsRatio p B = -3 := by
    rw [hB, aux_rmnr_ratio_three]; simp [hp]; norm_num
  have rAq : inputOutputReturnsRatio q A = -1 := by
    rw [hA, aux_rmnr_ratio_three, hq0, hq1, hqo]; norm_num
  have rBq : inputOutputReturnsRatio q B = 3 := by
    rw [hB, aux_rmnr_ratio_three, hq0, hq1, hqo]; norm_num
  have htwin : ∀ w ∈ ({A, B} : Set (Fin (L + M) → ℝ)), ∑ k, p k * w k = ∑ k, q k * w k := by
    intro w hw
    rcases hw with hw | hw
    · rw [hw, hA, aux_rmnr_profit_three, aux_rmnr_profit_three, hq0, hq1, hqo]; simp [hp]
    · rw [Set.mem_singleton_iff] at hw
      rw [hw, hB, aux_rmnr_profit_three, aux_rmnr_profit_three, hq0, hq1, hqo]; simp [hp]
  refine ⟨{A, B}, ?_⟩
  rintro ⟨pref, h⟩
  let zA : ({A, B} : Set (Fin (L + M) → ℝ)) := ⟨A, Set.mem_insert _ _⟩
  let zB : ({A, B} : Set (Fin (L + M) → ℝ)) := ⟨B, Set.mem_insert_of_mem _ rfl⟩
  have hBq : IsInputOutputReturnsMaximizerChoiceAt q zB := by
    rintro ⟨z', hz'⟩
    change inputOutputReturnsRatio q z' ≤ inputOutputReturnsRatio q B
    rcases hz' with hz' | hz'
    · rw [hz', rAq, rBq]; norm_num
    · rw [Set.mem_singleton_iff] at hz'
      rw [hz']
  have hBpRat : IsRationalProducerChoiceAt pref p zB :=
    (aux_rmnr_isRationalProducerChoiceAt_congr pref htwin zB).mpr ((h q hq_pos zB).mp hBq)
  have hle : inputOutputReturnsRatio p A ≤ inputOutputReturnsRatio p B :=
    (h p hp_pos zB).mpr hBpRat zA
  rw [rAp, rBp] at hle
  norm_num at hle

/-- **Ledger `L06-C10-twoinputs`, principal declaration.** With at least two inputs and at
least one output, some technology `Z` admits no preference relation on `ProducerSpace Z`
whose maximization reproduces the returns maximizer's choice
(`IsInputOutputReturnsMaximizerChoiceAt`) at every price vector whose input prices are
positive.

The conditions `hL : 2 ≤ L` and `hM : 0 < M` are added by us; the printed sentence
(ledger `L06-C10-book`) carries neither. -/
theorem returnsMaximizer_not_representable (L M : ℕ) (hL : 2 ≤ L) (hM : 0 < M) :
    ∃ Z : Set (Fin (L + M) → ℝ), ¬ ∃ pref : WeakPreference (ProducerSpace Z),
      ∀ p : Fin (L + M) → ℝ, (∀ i : Fin L, 0 < p (Fin.castAdd M i)) → ∀ z : Z,
        IsInputOutputReturnsMaximizerChoiceAt p z ↔ IsRationalProducerChoiceAt pref p z :=
  aux_rmnr_not_representable_of_indices ⟨0, by omega⟩ ⟨1, hL⟩ ⟨0, hM⟩ (by simp)

set_option linter.style.longLine false in
/-!
## The printed example-6 sentence — the book-literal record `L06-C10-book`

RECORD-SHAPE: NO DECLARATION — the book defines no "represented as the maximization of a preference relation" at this object type; nothing is registered under this ID.

The printed sentence is transcribed, with its page, at the `— (conclusion) —` row of the
ledger entry `L06-C10-twoinputs` (`ledger/book-reference/Lecture06.md`); the record is the
entry `L06-C10-book` of the same file. Artifact provenance: the entry headed
*2026-10-18 — AUDIT-VERDICT of `L06-C10-twoinputs` (`Rubinstein.Lecture06.returnsMaximizer_not_representable`) and its paired record `L06-C10-book` (no declaration) — gate round 1*
of `ledger/audit-log/Lecture06.md` @ `3785cc39`, its **Record-shape re-derivation** bullet.

`returnsMaximizer_not_representable` above is the corrected self-set target paired with
that record.
-/

end Rubinstein.Lecture06
