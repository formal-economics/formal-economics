/-
Kahneman & Tversky (1979), "Prospect Theory: An Analysis of Decision under Risk" — full
reference in `papers/README.md`. Section 3 ("Theory"), printed pp. 281–282: subcertainty, the
preferences of Allais' example under equation (1), and regressiveness with respect to `p`
(catalogue item `KT79-13`).
-/

import Papers.KahnemanTversky1979.Evaluation
import Papers.KahnemanTversky1979.ChoiceProblems

namespace Papers.KahnemanTversky1979

/-- **Subcertainty** (catalogue item `KT79-13`).

The printed text this renders is transcribed at one host: the entry `KT79-13` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Subcertainty` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
def Subcertainty (π : unitInterval → ℝ) : Prop :=
  ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 → π p + π (unitInterval.symm p) < 1

/-- **Regressive with respect to `p`** (catalogue item `KT79-13`).

The printed text this renders is named at one host: the entry `KT79-13` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Regressive` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The elections this rendering makes are disclosed in full at that host.** Written out in full:
at every `p < q` inside the open interval `(0, 1)`, the rise `π q - π p` of `π` from `p` to `q`
is strictly less than the rise `q - p` of the expectation principle's `π(p) = p`; the hedge
*generally* is rendered by no condition (precedent key `P-1301`). The readings not taken are
separated from this one by the instances written at that row. -/
def Regressive (π : unitInterval → ℝ) : Prop :=
  ∀ p q : unitInterval, 0 < (p : ℝ) → (p : ℝ) < q → (q : ℝ) < 1 → π q - π p < (q : ℝ) - p

/-- (Internal helper, not a book item.) **`Problem1.A` is the simple prospect
`(2400, .66; 2500, .33)`.** -/
theorem Problem1.A_eq_simple :
    Prospect.simple 2400 ⟨0.66, by norm_num, by norm_num⟩ 2500
      ⟨0.33, by norm_num, by norm_num⟩ (by norm_num) = Problem1.A := by
  have h : ¬ ((0.66 : ℝ) + 0.33 = 1) := by norm_num
  unfold Prospect.simple Problem1.A
  simp only [h, if_false]
  congr 1
  rw [show (1 : ℝ) - 0.66 - 0.33 = 0.01 by norm_num]
  simp only [Multiset.insert_eq_cons]
  exact Multiset.cons_swap _ _ _

/-- (Internal helper, not a book item.) **`Problem2.C` is the simple prospect
`(2500, .33; 0, .67)`.** -/
theorem Problem2.C_eq_simple :
    Prospect.simple 2500 ⟨0.33, by norm_num, by norm_num⟩ 0
      ⟨0.67, by norm_num, by norm_num⟩ (by norm_num) = Problem2.C := by
  have h : (0.33 : ℝ) + 0.67 = 1 := by norm_num
  unfold Prospect.simple Problem2.C Prospect.withNull
  simp only [h, if_true]
  congr 1
  norm_num

/-- (Internal helper, not a book item.) **`Problem2.D` is the simple prospect
`(2400, .34; 0, .66)`.** -/
theorem Problem2.D_eq_simple :
    Prospect.simple 2400 ⟨0.34, by norm_num, by norm_num⟩ 0
      ⟨0.66, by norm_num, by norm_num⟩ (by norm_num) = Problem2.D := by
  have h : (0.34 : ℝ) + 0.66 = 1 := by norm_num
  unfold Prospect.simple Problem2.D Prospect.withNull
  simp only [h, if_true]
  congr 1
  norm_num

/-- (Internal helper, not a book item.) **`Problem1.A ≠ Problem1.B`.** -/
theorem Problem1.A_ne_B : Problem1.A ≠ Problem1.B := by
  intro he
  have := congrArg (fun P : Prospect ℝ => Multiset.card P.pairs) he
  simp [Problem1.A, Problem1.B, Prospect.sure] at this

/-- (Internal helper, not a book item.) **`Problem2.D ≠ Problem2.C`.** -/
theorem Problem2.D_ne_C : Problem2.D ≠ Problem2.C := by
  intro he
  have h : ((2500 : ℝ), (0.33 : ℝ)) ∈ Problem2.C.pairs := by
    simp [Problem2.C, Prospect.withNull]
  rw [← he] at h
  simp [Problem2.D, Prospect.withNull] at h

/-- (Internal helper, not a book item.) **The value of `Problem1.A` under equation (1).** -/
theorem Equation1.value_problem1A {V : Prospect ℝ → ℝ} {π : unitInterval → ℝ} {v : ℝ → ℝ}
    (h1 : Equation1 V π v) :
    V Problem1.A = π ⟨0.66, by norm_num, by norm_num⟩ * v 2400 +
      π ⟨0.33, by norm_num, by norm_num⟩ * v 2500 := by
  rw [← Problem1.A_eq_simple]
  exact h1.2.2.2 _ _ _ _ _ (by
    unfold IsRegularProspect IsStrictlyPositiveProspect IsStrictlyNegativeProspect; norm_num)

/-- (Internal helper, not a book item.) **The value of `Problem2.C` under equation (1).** -/
theorem Equation1.value_problem2C {V : Prospect ℝ → ℝ} {π : unitInterval → ℝ} {v : ℝ → ℝ}
    (h1 : Equation1 V π v) :
    V Problem2.C = π ⟨0.33, by norm_num, by norm_num⟩ * v 2500 := by
  rw [← Problem2.C_eq_simple, h1.2.2.2 _ _ _ _ _ (by
    unfold IsRegularProspect IsStrictlyPositiveProspect IsStrictlyNegativeProspect; norm_num),
    h1.1, mul_zero, add_zero]

/-- (Internal helper, not a book item.) **The value of `Problem2.D` under equation (1).** -/
theorem Equation1.value_problem2D {V : Prospect ℝ → ℝ} {π : unitInterval → ℝ} {v : ℝ → ℝ}
    (h1 : Equation1 V π v) :
    V Problem2.D = π ⟨0.34, by norm_num, by norm_num⟩ * v 2400 := by
  rw [← Problem2.D_eq_simple, h1.2.2.2 _ _ _ _ _ (by
    unfold IsRegularProspect IsStrictlyPositiveProspect IsStrictlyNegativeProspect; norm_num),
    h1.1, mul_zero, add_zero]

/-- **The prevalent preferences in Problems 1 and 2 yield `π(.66) + π(.34) < 1` under equation
(1)** (catalogue item `KT79-13(34)`) — our corrected self-set target, paired with the book-literal
record `KT79-13(34)-book`.

The printed text this renders is named at one host: the entry `KT79-13(34)` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `— (conclusion) —` row, which points at the
rows of `KT79-13(34)-book` that transcribe it (CLAUDE.md §2.10, the durable-prose contract,
rule 1).

**The added condition, stated openly:** `hv : 0 < v 2400`, which the printed sentence does not
carry. Its row is the `hv` row of the entry `KT79-13(34)`, `BOOK-ISSUE`, with the counterexample
that makes it load-bearing.

**The reading this statement takes, written out in full:** each prevalent preference is the
choice the theory's rule makes between the two prospects of its problem — that prospect is the
prospect of highest value `V`, `IsProspectOfHighestValue` of the entry `KT79-09`, every other
prospect of the problem having a strictly lower value. The reading not taken — a weakly highest
value — is separated from this one at the `hB` row of the entry `KT79-13(34)`. -/
theorem problem1_problem2_subcertainty (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ)
    (v : ℝ → ℝ) (h1 : Equation1 V π v) (hsure : SureProspectsCoincide V v)
    (hB : IsProspectOfHighestValue V {Problem1.A, Problem1.B} Problem1.B)
    (hC : IsProspectOfHighestValue V {Problem2.C, Problem2.D} Problem2.C)
    (hv : 0 < v 2400) :
    v 2400 > π ⟨0.66, by norm_num, by norm_num⟩ * v 2400 +
        π ⟨0.33, by norm_num, by norm_num⟩ * v 2500 ∧
      (1 - π ⟨0.66, by norm_num, by norm_num⟩) * v 2400 >
        π ⟨0.33, by norm_num, by norm_num⟩ * v 2500 ∧
      π ⟨0.33, by norm_num, by norm_num⟩ * v 2500 >
        π ⟨0.34, by norm_num, by norm_num⟩ * v 2400 ∧
      1 - π ⟨0.66, by norm_num, by norm_num⟩ > π ⟨0.34, by norm_num, by norm_num⟩ ∧
      π ⟨0.66, by norm_num, by norm_num⟩ + π ⟨0.34, by norm_num, by norm_num⟩ < 1 := by
  have hAB : V Problem1.A < V Problem1.B :=
    hB.2 Problem1.A (Set.mem_insert _ _) Problem1.A_ne_B
  have hDC : V Problem2.D < V Problem2.C :=
    hC.2 Problem2.D (Set.mem_insert_of_mem _ (Set.mem_singleton _)) Problem2.D_ne_C
  rw [h1.value_problem1A, show V Problem1.B = v 2400 from (hsure 2400).2] at hAB
  rw [h1.value_problem2C, h1.value_problem2D] at hDC
  have ha' : (1 - π ⟨0.66, by norm_num, by norm_num⟩) * v 2400 >
      π ⟨0.33, by norm_num, by norm_num⟩ * v 2500 := by linarith
  have hc : 1 - π ⟨0.66, by norm_num, by norm_num⟩ > π ⟨0.34, by norm_num, by norm_num⟩ :=
    lt_of_mul_lt_mul_right (hDC.trans ha') hv.le
  exact ⟨hAB, ha', hDC, hc, by linarith⟩

set_option linter.style.longLine false in
/-!
### The printed sentences on Allais' example — the book-literal record `KT79-13(34)-book`

RECORD-SHAPE: NO DECLARATION — the paper defines no "version of Allais' example" at this object type; nothing is registered under this ID.

The printed sentences are transcribed, with their pages, in the ledger entry `KT79-13(34)-book`
(`ledger/paper-reference/KahnemanTversky1979.md`), which also carries the vocabulary test that
puts this record in the declaration-free shape of `ledger/book-reference/_format.md`'s
*undetermined-content* exception — trigger B. The theorem above is the corrected self-set target
paired with that record.
-/

/-- (Internal helper, not a book item.) **If `0 ≤ a + b * t` for every `t` with `0 < t < 1`,
then `0 ≤ a`.** -/
theorem aux_nonneg_of_affine_nonneg_on_Ioo {a b : ℝ}
    (h : ∀ t : ℝ, 0 < t → t < 1 → 0 ≤ a + b * t) : 0 ≤ a := by
  refine le_of_not_gt fun ha => ?_
  rcases le_or_gt b 0 with hb | hb
  · have := h (1 / 2) (by norm_num) (by norm_num)
    linarith
  · have ht0 : 0 < min (1 / 2 : ℝ) (-a / (2 * b)) :=
      lt_min (by norm_num) (div_pos (by linarith) (by linarith))
    have ht1 : min (1 / 2 : ℝ) (-a / (2 * b)) < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hbt : b * min (1 / 2 : ℝ) (-a / (2 * b)) ≤ -a / 2 :=
      calc b * min (1 / 2 : ℝ) (-a / (2 * b)) ≤ b * (-a / (2 * b)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le
        _ = -a / 2 := by field_simp
    have := h _ ht0 ht1
    linarith

/-- **Subcertainty, of a monotone weighting function that vanishes at `0` and is affine inside
`(0, 1)`, entails that it is regressive with respect to `p`** (catalogue item `KT79-13(62)`) —
our corrected self-set target, paired with the book-literal record `KT79-13(62)-book`.

The printed text this renders is named at one host: the entry `KT79-13(62)` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `— (conclusion) —` row, which points at the
row of `KT79-13(62)-book` that transcribes it (CLAUDE.md §2.10, the durable-prose contract,
rule 1).

**The added conditions, stated openly:** `hmono : Monotone π`, `h0 : π 0 = 0` and
`haff : ∃ a b : ℝ, ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 → π p = a + b * p`, which the
printed sentence does not carry. Their rows are the `hmono`, `h0` and `haff` rows of the entry
`KT79-13(62)`, each `BOOK-ISSUE`, with the counterexample that makes it load-bearing.

**The reading this statement takes:** *regressive with respect to `p`* is `Regressive`, whose
elections are disclosed at the entry `KT79-13`'s `Regressive` row. -/
theorem regressive_of_subcertainty_of_affine (π : unitInterval → ℝ) (hS : Subcertainty π)
    (hmono : Monotone π) (h0 : π 0 = 0)
    (haff : ∃ a b : ℝ, ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 → π p = a + b * p) :
    Regressive π := by
  obtain ⟨a, b, hab⟩ := haff
  have hnn : ∀ t : ℝ, 0 < t → t < 1 → 0 ≤ a + b * t := fun t ht0 ht1 => by
    have hle := hmono (unitInterval.nonneg' (t := ⟨t, ht0.le, ht1.le⟩))
    rwa [h0, hab ⟨t, ht0.le, ht1.le⟩ ht0 ht1] at hle
  have ha := aux_nonneg_of_affine_nonneg_on_Ioo hnn
  intro p q hp hpq hq
  have hσ0 : 0 < ((unitInterval.symm p : unitInterval) : ℝ) := by
    rw [unitInterval.coe_symm_eq]; linarith
  have hσ1 : ((unitInterval.symm p : unitInterval) : ℝ) < 1 := by
    rw [unitInterval.coe_symm_eq]; linarith
  have hsub := hS p hp (hpq.trans hq)
  rw [hab p hp (hpq.trans hq), hab (unitInterval.symm p) hσ0 hσ1,
    unitInterval.coe_symm_eq] at hsub
  have hb : b < 1 := by linarith
  rw [hab q (hp.trans hpq) hq, hab p hp (hpq.trans hq)]
  have hslope := mul_lt_of_lt_one_left (sub_pos.mpr hpq) hb
  linarith

set_option linter.style.longLine false in
/-!
### The printed sentence on regressiveness — the book-literal record `KT79-13(62)-book`

RECORD-SHAPE: NO DECLARATION — the paper defines no "regressive" at this object type; nothing is registered under this ID.

The printed sentence is transcribed, with its page, in the ledger entry `KT79-13(62)-book`
(`ledger/paper-reference/KahnemanTversky1979.md`), which also carries the vocabulary test that
puts this record in the declaration-free shape of `ledger/book-reference/_format.md`'s
*undetermined-content* exception — trigger B. The theorem above is the corrected self-set target
paired with that record.
-/

end Papers.KahnemanTversky1979
