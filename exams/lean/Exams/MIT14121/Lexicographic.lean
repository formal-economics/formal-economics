/-
MIT 14.121 Problem Set 1, Question 3 — the lexicographic preference relation on `ℜ²`
that the question's setup paragraph defines, the three properties sub-part (a) asks
to be shown of it, the non-existence sub-part (b)'s first sentence asks to be
shown of it, and the answer to the question sub-part (c) prints after its recap.

Source: `exams/pdf/mit-14121/MIT14121-PS1.pdf`, Question 3. Externally authored
problem set; not a Rubinstein book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS1.md`.

Vocabulary reused rather than redefined (CLAUDE.md §2.1):
`Rubinstein.Lecture01.WeakPreference` (fields `rel`, `refl`, `complete`, `trans`);
`Rubinstein.Lecture01.WeakPreference.Strict`; `WeakPreference.Continuous`, the
project's registered rendering of a continuous preference relation (`L02-D3`);
`Exams.MIT14121.RepresentsRel`, this document's one registered rendering of
*"represents"*, minted at ledger entry `MIT1-P2-1` and reused here unchanged.

Named, not reused — at `Rubinstein.Lecture02.UnitSquare`, not this question's
`ℝ × ℝ`: `Rubinstein.Lecture02.lexPref` (`L02-D2`);
`Rubinstein.Lecture02.lexUnitSquare_not_hasUtilityRepresentation` (`L02-C4`).

Import narrowly (CLAUDE.md §3.4): never a bare `import Mathlib`.
-/

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Real.Basic
import Rubinstein.Lecture01.Preferences
import Rubinstein.Lecture01.Indifference
import Rubinstein.Lecture02.Continuity
import Exams.MIT14121.Utility

namespace Exams.MIT14121

open Rubinstein.Lecture01

/-- **The lexicographic relation `≽_P` on `ℜ²`** — MIT 14.121 Problem Set 1,
Question 3, its setup paragraph (PDF p. 1), written in the closed form that
paragraph prints.

Printed definiens and its correspondence to this closed form: ledger entry
`MIT1-P3-1` in `ledger/exam-reference/MIT14121-PS1.md`, the `— (definiens) —` row. -/
def lexPref (x y : ℝ × ℝ) : Prop :=
  x.1 > y.1 ∨ (x.1 = y.1 ∧ x.2 ≥ y.2)

/-- **MIT 14.121 Problem Set 1, Question 3(a), completeness.** The question's
lexicographic relation is complete on distinct pairs.

Printed text, hypothesis correspondence and the modeling elections: ledger entry
`MIT1-P3-1` in `ledger/exam-reference/MIT14121-PS1.md`. -/
theorem lexPref_complete (x y : ℝ × ℝ) (h : x ≠ y) :
    lexPref x y ∨ lexPref y x := by
  -- Completeness holds on all pairs here; `h : x ≠ y` is unused (it is a faithful
  -- part of the `WeakPreference.complete` field shape).
  rcases lt_trichotomy x.1 y.1 with h1 | h1 | h1
  · exact Or.inr (Or.inl h1)
  · rcases le_total x.2 y.2 with h2 | h2
    · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
  · exact Or.inl (Or.inl h1)

/-- **MIT 14.121 Problem Set 1, Question 3(a), reflexivity.** The question's
lexicographic relation is reflexive.

Printed text, hypothesis correspondence and the modeling elections: ledger entry
`MIT1-P3-1` in `ledger/exam-reference/MIT14121-PS1.md`. -/
theorem lexPref_refl (x : ℝ × ℝ) : lexPref x x := by
  exact Or.inr ⟨rfl, le_refl _⟩

/-- **MIT 14.121 Problem Set 1, Question 3(a), transitivity.** The question's
lexicographic relation is transitive.

Printed text, hypothesis correspondence and the modeling elections: ledger entry
`MIT1-P3-1` in `ledger/exam-reference/MIT14121-PS1.md`. -/
theorem lexPref_trans (x y z : ℝ × ℝ) (hxy : lexPref x y) (hyz : lexPref y z) :
    lexPref x z := by
  rcases hxy with h1 | ⟨h1e, h1g⟩ <;> rcases hyz with h2 | ⟨h2e, h2g⟩
  · exact Or.inl (lt_trans h2 h1)
  · exact Or.inl (lt_of_eq_of_lt h2e.symm h1)
  · exact Or.inl (lt_of_lt_of_eq h2 h1e.symm)
  · exact Or.inr ⟨h1e.trans h2e, le_trans h2g h1g⟩

/-- **MIT 14.121 Problem Set 1, Question 3(a).** The question's lexicographic
relation defines a complete, reflexive and transitive preference relation on `ℜ²`.

Printed text, hypothesis correspondence and the modeling elections: ledger entry
`MIT1-P3-1` in `ledger/exam-reference/MIT14121-PS1.md`, the `— (bundled result) —`
row. Its three laws are the named obligations `lexPref_refl`, `lexPref_complete` and
`lexPref_trans` above. -/
def lexPlanePref : WeakPreference (ℝ × ℝ) where
  rel := lexPref
  refl := lexPref_refl
  complete := lexPref_complete
  trans := lexPref_trans

/-- **MIT 14.121 Problem Set 1, Question 3(b), first sentence.** No utility function
on `ℜ²` represents the question's lexicographic relation.

Printed text, hypothesis correspondence and the modeling elections: ledger entry
`MIT1-P3-2` in `ledger/exam-reference/MIT14121-PS1.md`. The rendering of
*"represents"* is `Exams.MIT14121.RepresentsRel`, filed **OUR-ANSWER** in that
entry's `— (definiens) —` row under precedent key `P-139`. -/
theorem lexPref_no_utility_representation :
    ¬ ∃ u : ℝ × ℝ → ℝ, RepresentsRel lexPref u := by
  rintro ⟨u, hu⟩
  -- At each abscissa `a`, the relation holds one way only between `(a, 0)` and
  -- `(a, 1)`: its second disjunct needs `0 ≥ 1` to put `(a, 0)` above `(a, 1)`.
  -- So a representing `u` must separate them strictly.
  have hstrict : ∀ a : ℝ, u (a, 0) < u (a, 1) := by
    intro a
    have hnot : ¬ lexPref ((a, 0) : ℝ × ℝ) ((a, 1) : ℝ × ℝ) := by
      rintro (h | ⟨-, h⟩)
      · exact lt_irrefl a h
      · norm_num at h
    exact not_le.mp fun hle => hnot ((hu (a, 0) (a, 1)).mpr hle)
  -- Across abscissae the first disjunct decides, so the open intervals
  -- `(u (a, 0), u (a, 1))` are ordered by `a` and hence pairwise disjoint.
  have hsep : ∀ a b : ℝ, a < b → u (a, 1) ≤ u (b, 0) := fun a b hab =>
    (hu (b, 0) (a, 1)).mp (Or.inl hab)
  -- Pick a rational in each of those intervals.
  have hpick : ∀ a : ℝ, ∃ q : ℚ, u (a, 0) < (q : ℝ) ∧ (q : ℝ) < u (a, 1) :=
    fun a => exists_rat_btwn (hstrict a)
  choose q hq using hpick
  -- Disjointness makes the choice `q : ℝ → ℚ` strictly increasing, so injective.
  have hqmono : StrictMono q := by
    intro a b hab
    have h : (q a : ℝ) < (q b : ℝ) :=
      lt_trans (lt_of_lt_of_le (hq a).2 (hsep a b hab)) (hq b).1
    exact_mod_cast h
  -- An injection of the uncountable `ℝ` into the countable `ℚ` is impossible.
  exact not_injective_uncountable_countable q hqmono.injective

/-! ## Question 3(c) — which of the recapped theorem's properties lexicographic
preferences violate -/

/-- **Strict monotonicity on `ℜ²`** — MIT 14.121 Problem Set 1, Question 3(c)
(PDF p. 1), one of the two axioms that sub-part's recap names.

Printed text, the election of this rendering and its correspondence: ledger entry
`MIT1-P3-4` in `ledger/exam-reference/MIT14121-PS1.md`, the `— (answer form F) —`
row. Same body as `Rubinstein.Lecture01.WeakPreference.IsStronglyMonotone`
(`L04-D2`), at the carrier this question prints. -/
def IsStrictlyMonotone (w : WeakPreference (ℝ × ℝ)) : Prop :=
  ∀ x y : ℝ × ℝ, (x.1 ≥ y.1 ∧ x.2 ≥ y.2) → x ≠ y → w.Strict x y

/-- **The answer form `F`** — MIT 14.121 Problem Set 1, Question 3(c) (PDF p. 1),
the question printed after that sub-part's recap.

`ANSWER-FORM: OURS — the document prints only the question; F is ours, not the document's.`

Printed text, the four-box correspondence, the constituent renderings and the
freeze: ledger entry `MIT1-P3-4` in `ledger/exam-reference/MIT14121-PS1.md`, the
`— (answer form F) —` row. -/
def LexViolatesOnlyContinuity : Prop :=
  (∀ x y : ℝ × ℝ, x ≠ y → lexPref x y ∨ lexPref y x) ∧
  (∀ x : ℝ × ℝ, lexPref x x) ∧
  (∀ x y z : ℝ × ℝ, lexPref x y → lexPref y z → lexPref x z) ∧
  ¬ lexPlanePref.Continuous ∧
  IsStrictlyMonotone lexPlanePref

-- (Internal helper, not a book item.) The question's lexicographic relation is
-- strictly monotone: weakly raising both coordinates, at a point that actually
-- moves, is a strict improvement.
theorem lexPlanePref_isStrictlyMonotone : IsStrictlyMonotone lexPlanePref := by
  intro x y hge hne
  obtain ⟨h1, h2⟩ := hge
  rcases lt_or_eq_of_le h1 with hlt | heq
  · -- `y.1 < x.1`: the dominant coordinate decides outright.
    refine ⟨Or.inl hlt, ?_⟩
    rintro (h | ⟨he, -⟩)
    · exact (lt_asymm hlt) h
    · exact (ne_of_lt hlt) he
  · -- `y.1 = x.1`: the tie is broken by the second coordinate, which is then strict.
    have h2lt : y.2 < x.2 :=
      lt_of_le_of_ne h2 (fun h => hne (Prod.ext heq.symm h.symm))
    refine ⟨Or.inr ⟨heq.symm, h2⟩, ?_⟩
    rintro (h | ⟨-, h⟩)
    · exact (ne_of_gt h) heq
    · exact (not_le.mpr h2lt) h

-- (Internal helper, not a book item.) The question's lexicographic relation is not
-- a continuous preference relation, in the sense of `WeakPreference.Continuous`
-- (ledger entry `L02-D3`). Witness below: `(0,0)` is not at least as good as
-- `(0,1)`, yet every ball around `(0,0)` holds a point `(ε, 0)` with `ε > 0`, which
-- the relation's first disjunct puts above `(0,1)`. The metric on `ℝ × ℝ` is
-- Mathlib's canonical `Prod.metricSpaceMax`, the sup metric.
theorem lexPlanePref_not_continuous : ¬ lexPlanePref.Continuous := by
  intro hcont
  -- `(0,0)` is not at least as good as `(0,1)`: neither disjunct fires.
  have hnot : ¬ lexPlanePref.rel ((0 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) := by
    rintro (h | ⟨-, h⟩)
    · exact lt_irrefl _ h
    · norm_num at h
  obtain ⟨rₐ, hrₐ, r_b, hr_b, hball⟩ :=
    hcont ((0 : ℝ), (1 : ℝ)) ((0 : ℝ), (0 : ℝ)) hnot
  have hx : ((0 : ℝ), (1 : ℝ)) ∈ Metric.ball (((0 : ℝ), (1 : ℝ)) : ℝ × ℝ) rₐ :=
    Metric.mem_ball_self hrₐ
  -- The intruder sits in the second ball: its sup-distance to `(0,0)` is `r_b / 2`.
  have hy : ((r_b / 2 : ℝ), (0 : ℝ))
      ∈ Metric.ball (((0 : ℝ), (0 : ℝ)) : ℝ × ℝ) r_b := by
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    · rw [Real.dist_eq]; simpa using hr_b
  -- Yet it is above `(0,1)`, by the first disjunct alone.
  refine hball _ hx _ hy (Or.inl ?_)
  change (0 : ℝ) < r_b / 2
  linarith

/-- **MIT 14.121 Problem Set 1, Question 3(c)** (PDF p. 1).

Printed text, the four-box correspondence and the freeze: ledger entry `MIT1-P3-4`
in `ledger/exam-reference/MIT14121-PS1.md`. The answer form is
`Exams.MIT14121.LexViolatesOnlyContinuity`, filed **OUR-ANSWER** in that entry's
`— (answer form F) —` row. -/
theorem lexPref_violates_only_continuity : LexViolatesOnlyContinuity := by
  -- The three (a)-properties are the already-proven obligations on the bare
  -- relation; continuity fails and strict monotonicity holds by the two helpers.
  exact ⟨lexPref_complete, lexPref_refl, lexPref_trans,
    lexPlanePref_not_continuous, lexPlanePref_isStrictlyMonotone⟩

end Exams.MIT14121
