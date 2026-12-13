/-
MIT 14.121 Problem Set 1, Question 2 — a utility function representing a preference
relation, and the invariance of that property under a strictly increasing transform.

Source: `exams/pdf/mit-14121/MIT14121-PS1.pdf`, Question 2. Externally authored
problem set; not a Rubinstein book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS1.md`.
Modeling elections: precedent keys `P-134` and `P-139` in
`ledger/book-reference/_precedents.md`.

Import narrowly (CLAUDE.md §3.4): never a bare `import Mathlib`.
-/

import Mathlib.Data.Real.Basic
import Mathlib.Order.Monotone.Basic

namespace Exams.MIT14121

variable {X : Type*}

/-- **`u` represents `r`.** Carried on a bare binary relation `r`.

`ANSWER-FORM: OURS — the source names the form and defines it nowhere; F is ours, not the source's.`

Filed **OUR-ANSWER** — ledger entry `MIT1-P2-1` in
`ledger/exam-reference/MIT14121-PS1.md`, its `— (definiens) —` row; precedent key `P-139`
in `ledger/book-reference/_precedents.md` for the naming sentence and the search
establishing the absence; the compiling separations in
`ledger/audit-log/MIT14121-PS1.md`. -/
def RepresentsRel (r : X → X → Prop) (u : X → ℝ) : Prop :=
  ∀ x y : X, r x y ↔ u x ≥ u y

/-- **MIT 14.121 Problem Set 1, Question 2.** A strictly increasing transform of a
utility function representing the question's preference relation again represents it.

Printed text, hypothesis correspondence and the modeling elections: ledger entry
`MIT1-P2-1` in `ledger/exam-reference/MIT14121-PS1.md`, where the `RepresentsRel` standing
in `hu` and in the conclusion is filed **OUR-ANSWER**. -/
theorem representsRel_comp_strictMono {r : X → X → Prop} {u : X → ℝ} {f : ℝ → ℝ}
    (hf : StrictMono f) (hu : RepresentsRel r u) : RepresentsRel r (f ∘ u) := by
  intro x y
  -- The question's chain, read off the definition of `RepresentsRel`:
  -- `r x y ⟺ u x ≥ u y ⟺ f (u x) ≥ f (u y) = (f ∘ u) x ≥ (f ∘ u) y`.
  -- The first step is `hu x y`. The middle step is the only place `hf` is
  -- load-bearing: a strictly increasing `f` reflects the order in BOTH
  -- directions (`StrictMono.le_iff_le`), where a merely monotone `f` would give
  -- the forward implication alone.
  rw [hu x y, Function.comp_apply, Function.comp_apply, ge_iff_le, ge_iff_le,
    hf.le_iff_le]

end Exams.MIT14121
