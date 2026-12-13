/-
Kahneman & Tversky (1979), "Prospect Theory: An Analysis of Decision under Risk" — full
reference in `papers/README.md`. Section 4 ("Discussion"), subsection "Risk Attitudes", printed
pp. 284–285: the modal choices of Problems 1 and 2 (Allais' example) and of Problems 7 and 8
under prospect theory (catalogue item `KT79-16`, catalogue entries #41 and #42).
-/

import Papers.KahnemanTversky1979.Subcertainty
import Papers.KahnemanTversky1979.ValueFunction

namespace Papers.KahnemanTversky1979

/-! ### The printed claims of pp. 284–285, corrected — the entry `KT79-16` -/

/-- (Internal helper, not a book item.) **For `A ≠ B`,
`IsProspectOfHighestValue V {A, B} B ↔ V A < V B`.** -/
theorem aux_substitutionViolations_chooses_snd_iff {V : Prospect ℝ → ℝ} {A B : Prospect ℝ}
    (h : A ≠ B) : IsProspectOfHighestValue V {A, B} B ↔ V A < V B := by
  constructor
  · rintro ⟨-, hc⟩
    exact hc A (Set.mem_insert _ _) h
  · intro hl
    refine ⟨Set.mem_insert_of_mem _ (Set.mem_singleton _), fun P hP hne => ?_⟩
    rcases Set.mem_insert_iff.mp hP with rfl | hP
    · exact hl
    · exact absurd (Set.mem_singleton_iff.mp hP) hne

/-- (Internal helper, not a book item.) **For `B ≠ A`,
`IsProspectOfHighestValue V {A, B} A ↔ V B < V A`.** -/
theorem aux_substitutionViolations_chooses_fst_iff {V : Prospect ℝ → ℝ} {A B : Prospect ℝ}
    (h : B ≠ A) : IsProspectOfHighestValue V {A, B} A ↔ V B < V A := by
  rw [Set.pair_comm]
  exact aux_substitutionViolations_chooses_snd_iff h

/-- (Internal helper, not a book item.) **`Problem7.A ≠ Problem7.B`.** -/
theorem Problem7.A_ne_B : Problem7.A ≠ Problem7.B := by
  intro he
  have h : ((6000 : ℝ), (0.45 : ℝ)) ∈ Problem7.A.pairs := by
    simp [Problem7.A, Prospect.withNull]
  rw [he] at h
  simp [Problem7.B, Prospect.withNull] at h

/-- (Internal helper, not a book item.) **`Problem8.D ≠ Problem8.C`.** -/
theorem Problem8.D_ne_C : Problem8.D ≠ Problem8.C := by
  intro he
  have h : ((6000 : ℝ), (0.001 : ℝ)) ∈ Problem8.C.pairs := by
    simp [Problem8.C, Prospect.withNull]
  rw [← he] at h
  simp [Problem8.D, Prospect.withNull] at h

/-- **When the theory makes the modal choices of Problems 1 and 2, in terms of `π(.33)/π(.34)`,
`v(2,400)/v(2,500)` and `π(.33)/(1 − π(.66))`, with `0 < π(.34)`, `0 < 1 − π(.66)` and
`0 < v(2,500)`** (catalogue item `KT79-16`, catalogue entry #41) — **our corrected self-set
target**, paired with the book-literal record `KT79-16-book`, which registers the printed
sentences untouched, `BOOK-ISSUE`.

The printed text this renders is named at one host: the entry `KT79-16` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row, which
points at the row of `KT79-16-book` that transcribes it (CLAUDE.md §2.10, the durable-prose
contract, rule 1).

**The added conditions, stated openly:** `hπ34 : 0 < π ⟨0.34, …⟩`,
`hπ66 : 0 < 1 - π ⟨0.66, …⟩` and `hv : 0 < v 2500`, which the printed sentence does not carry.
Their rows are the `hπ34`, `hπ66` and `hv` rows of this theorem in the entry `KT79-16`, each
`BOOK-ISSUE`, with the counterexample that makes it load-bearing.

**The reading this statement takes, written out in full:** the pattern follows from the theory
when, in each problem, the theory's rule chooses the pattern's prospect — that prospect is the
prospect of highest value `V` between the problem's two prospects, `IsProspectOfHighestValue` of
the entry `KT79-09`, the other prospect having a strictly lower value; the printed chain is its
two comparisons, both asserted, each quotient term for term. The readings not taken are
separated from this one at this theorem's `— (conclusion) —` row in the entry `KT79-16`. -/
theorem problem1_problem2_choices_iff_ratios (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ)
    (v : ℝ → ℝ) (h1 : Equation1 V π v) (hsure : SureProspectsCoincide V v)
    (hπ34 : 0 < π ⟨0.34, by norm_num, by norm_num⟩)
    (hπ66 : 0 < 1 - π ⟨0.66, by norm_num, by norm_num⟩)
    (hv : 0 < v 2500) :
    (IsProspectOfHighestValue V {Problem1.A, Problem1.B} Problem1.B ∧
        IsProspectOfHighestValue V {Problem2.C, Problem2.D} Problem2.C) ↔
      (π ⟨0.33, by norm_num, by norm_num⟩ / π ⟨0.34, by norm_num, by norm_num⟩ >
          v 2400 / v 2500 ∧
        v 2400 / v 2500 >
          π ⟨0.33, by norm_num, by norm_num⟩ / (1 - π ⟨0.66, by norm_num, by norm_num⟩)) := by
  rw [aux_substitutionViolations_chooses_snd_iff Problem1.A_ne_B,
    aux_substitutionViolations_chooses_fst_iff Problem2.D_ne_C, h1.value_problem1A,
    h1.value_problem2C, h1.value_problem2D, show V Problem1.B = v 2400 from (hsure 2400).2,
    gt_iff_lt, gt_iff_lt, div_lt_div_iff₀ hv hπ34, div_lt_div_iff₀ hπ66 hv]
  constructor
  · rintro ⟨hAB, hDC⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hDC, hAB⟩
    exact ⟨by linarith, by linarith⟩

/-- **When the theory makes the modal choices of Problems 7 and 8, in terms of
`π(.001)/π(.002)`, `v(3,000)/v(6,000)` and `π(.45)/π(.90)`, with `0 < π(.002)`, `0 < π(.90)` and
`0 < v(6,000)`** (catalogue item `KT79-16`, catalogue entry #42) — **our corrected self-set
target**, paired with the book-literal record `KT79-16-book`, which registers the printed
sentences untouched, `BOOK-ISSUE`.

The printed text this renders is named at one host: the entry `KT79-16` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row, which
points at the row of `KT79-16-book` that transcribes it (CLAUDE.md §2.10, the durable-prose
contract, rule 1).

**The added conditions, stated openly:** `hπ002 : 0 < π ⟨0.002, …⟩`, `hπ90 : 0 < π ⟨0.9, …⟩`
and `hv : 0 < v 6000`, which the printed sentence does not carry. Their rows are the `hπ002`,
`hπ90` and `hv` rows of this theorem in the entry `KT79-16`, each `BOOK-ISSUE`, with the
counterexample that makes it load-bearing.

**The reading this statement takes, written out in full:** as for
`problem1_problem2_choices_iff_ratios` — the observed choices are implied by the theory when, in
each problem, the theory's rule chooses the observed prospect, `IsProspectOfHighestValue` of the
entry `KT79-09`, the other prospect having a strictly lower value; the printed chain is its two
comparisons, both asserted, each quotient term for term. The readings not taken are separated
from this one at `problem1_problem2_choices_iff_ratios`'s `— (conclusion) —` row in the entry
`KT79-16`. -/
theorem problem7_problem8_choices_iff_ratios (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ)
    (v : ℝ → ℝ) (h1 : Equation1 V π v)
    (hπ002 : 0 < π ⟨0.002, by norm_num, by norm_num⟩)
    (hπ90 : 0 < π ⟨0.9, by norm_num, by norm_num⟩)
    (hv : 0 < v 6000) :
    (IsProspectOfHighestValue V {Problem7.A, Problem7.B} Problem7.B ∧
        IsProspectOfHighestValue V {Problem8.C, Problem8.D} Problem8.C) ↔
      (π ⟨0.001, by norm_num, by norm_num⟩ / π ⟨0.002, by norm_num, by norm_num⟩ >
          v 3000 / v 6000 ∧
        v 3000 / v 6000 >
          π ⟨0.45, by norm_num, by norm_num⟩ / π ⟨0.9, by norm_num, by norm_num⟩) := by
  have hA : V Problem7.A = π ⟨0.45, by norm_num, by norm_num⟩ * v 6000 :=
    aux_valueFunction_value_withNull h1 _ _ _ _
  have hB : V Problem7.B = π ⟨0.9, by norm_num, by norm_num⟩ * v 3000 :=
    aux_valueFunction_value_withNull h1 _ _ _ _
  have hC : V Problem8.C = π ⟨0.001, by norm_num, by norm_num⟩ * v 6000 :=
    aux_valueFunction_value_withNull h1 _ _ _ _
  have hD : V Problem8.D = π ⟨0.002, by norm_num, by norm_num⟩ * v 3000 :=
    aux_valueFunction_value_withNull h1 _ _ _ _
  rw [aux_substitutionViolations_chooses_snd_iff Problem7.A_ne_B,
    aux_substitutionViolations_chooses_fst_iff Problem8.D_ne_C, hA, hB, hC, hD,
    gt_iff_lt, gt_iff_lt, div_lt_div_iff₀ hv hπ002, div_lt_div_iff₀ hπ90 hv]
  constructor
  · rintro ⟨hAB, hDC⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hDC, hAB⟩
    exact ⟨by linarith, by linarith⟩

set_option linter.style.longLine false in
/-!
### The printed sentences of pp. 284–285 — the book-literal record `KT79-16-book`

RECORD-SHAPE: NO DECLARATION — the paper defines no "Allais-type violation" at this object type; nothing is registered under this ID.

The printed sentences are transcribed, with their pages, in the ledger entry `KT79-16-book`
(`ledger/paper-reference/KahnemanTversky1979.md`), which also carries the vocabulary test that
puts this record in the declaration-free shape of `ledger/book-reference/_format.md`'s
*undetermined-content* exception — trigger B. The two theorems above are the corrected self-set
targets paired with that record.
-/

end Papers.KahnemanTversky1979
