/-
MIT 14.121 Problem Set 1, Question 1 — the preference relation of the question's
head, and the indifference relation `∼_P` and strict relation `≻_P` it induces.

Source: `exams/pdf/mit-14121/MIT14121-PS1.pdf`, Question 1. Externally authored
problem set; not a Rubinstein book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS1.md`.
Modeling election for the head's preference vocabulary: precedent keys `P-107` and
`P-114` in `ledger/book-reference/_precedents.md`.

Vocabulary reused rather than redefined (CLAUDE.md §2.1):
`Rubinstein.Lecture01.WeakPreference` (fields `rel`, `refl`, `complete`, `trans`),
`Rubinstein.Lecture01.WeakPreference.Indiff` and
`Rubinstein.Lecture01.WeakPreference.Strict`.

Import narrowly (CLAUDE.md §3.4): never a bare `import Mathlib`.
-/

import Rubinstein.Lecture01.Indifference

namespace Exams.MIT14121

open Rubinstein.Lecture01

variable {X : Type*}

/-- **MIT 14.121 Problem Set 1, Question 1, part 1.** The indifference relation
`∼_P` induced by the question's preference relation is symmetric.

Printed text, hypothesis correspondence and the modeling election: ledger entry
`MIT1-P1-1` in `ledger/exam-reference/MIT14121-PS1.md`. -/
theorem indiff_symm (w : WeakPreference X) {x y : X}
    (h : w.Indiff x y) : w.Indiff y x :=
  And.symm h

/-- **MIT 14.121 Problem Set 1, Question 1, part 2.** The indifference relation
`∼_P` induced by the question's preference relation is reflexive.

Printed text, hypothesis correspondence and the modeling election: ledger entry
`MIT1-P1-2` in `ledger/exam-reference/MIT14121-PS1.md`. -/
theorem indiff_refl (w : WeakPreference X) (x : X) : w.Indiff x x :=
  ⟨w.refl x, w.refl x⟩

/-- **MIT 14.121 Problem Set 1, Question 1, part 3.** The indifference relation
`∼_P` induced by the question's preference relation is transitive.

Printed text, hypothesis correspondence and the modeling election: ledger entry
`MIT1-P1-3` in `ledger/exam-reference/MIT14121-PS1.md`. -/
theorem indiff_trans (w : WeakPreference X) {x y z : X}
    (h₁ : w.Indiff x y) (h₂ : w.Indiff y z) : w.Indiff x z :=
  ⟨w.trans x y z h₁.1 h₂.1, w.trans z y x h₂.2 h₁.2⟩

/-- **MIT 14.121 Problem Set 1, Question 1, part 4.** Strict preference followed by
weak preference gives strict preference.

Printed text, hypothesis correspondence and the modeling election: ledger entry
`MIT1-P1-4` in `ledger/exam-reference/MIT14121-PS1.md`. -/
theorem strict_of_strict_of_rel (w : WeakPreference X) {x y z : X}
    (h₁ : w.Strict x y) (h₂ : w.rel y z) : w.Strict x z :=
  ⟨w.trans x y z h₁.1 h₂, fun hzx => h₁.2 (w.trans y z x h₂ hzx)⟩

/-- **MIT 14.121 Problem Set 1, Question 1, part 3, closing sentence.** The
indifference relation `∼_P` induced by the question's preference relation is an
equivalence relation.

Printed text, hypothesis correspondence and the modeling election: ledger entry
`MIT1-P1-3R` in `ledger/exam-reference/MIT14121-PS1.md`. -/
theorem indiff_equivalence (w : WeakPreference X) : Equivalence w.Indiff :=
  ⟨indiff_refl w, indiff_symm w, indiff_trans w⟩

end Exams.MIT14121
