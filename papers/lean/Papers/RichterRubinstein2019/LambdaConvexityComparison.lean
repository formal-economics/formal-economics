/-
Richter and Rubinstein (2019), "Convex preferences: A new definition" — full reference in
`papers/README.md`. A self-set target, not printed in the paper (catalogue item `RR19-S1`, set
by the owner on 2026-10-11: `ledger/STATUS.md`, this paper's section): the paper's Λ-convexity
(Definition 1, first paragraph, printed p. 1170; `RR19-D1`) against the book's (Lecture 4,
printed p. 54; `L04-D10`), one theorem per direction.
-/

import Rubinstein.Lecture04.LambdaConvexity
import Papers.RichterRubinstein2019.LambdaConvexity

namespace Papers.RichterRubinstein2019

open Rubinstein.Lecture01

universe u

variable {X : Type u}

/-- **The strict parts of a set of primitive orderings** (catalogue item `RR19-S1`, a
self-set target).

The printed sentences this rendering rests on are transcribed at one host: the entry `RR19-S1`
of `ledger/paper-reference/RichterRubinstein2019.md`, its row for this definition.

**The election this rendering makes is disclosed in full at that host**, that row. The
election, written out: the book's Λ-convexity (`L04-D10`) receives, for each primitive ordering
in `Λ`, its strict part in the conjunction form, `WeakPreference.Strict` (`L01`). The readings
not taken are the primitive orderings themselves, and their irreflexive kernels
(`x ≥ₖ y ∧ x ≠ y`). The negation form (`¬ y ≥ₖ x`) is, for each primitive ordering, the same
relation as the conjunction form (`Rubinstein.Lecture02.strict_iff_not_rel`). -/
def strictParts (Λ : Set (WeakPreference X)) : Set (X → X → Prop) :=
  WeakPreference.Strict '' Λ

/-- **Direction (b): the book's Λ-convexity, at the strict parts, implies the paper's**
(catalogue item `RR19-S1`, a self-set target, not printed in the paper; set by the owner on
2026-10-11: `ledger/STATUS.md`, this paper's section).

The book's definition is transcribed at one host, the entry `RR19-S1` of
`ledger/paper-reference/RichterRubinstein2019.md`; the paper's at the entry `RR19-D1` of the
same file. The election this statement inherits from `RR19-D1` is disclosed at the entry
`RR19-S1`, its `w` row. -/
theorem isLambdaConvex_of_isLambdaConvex_strictParts (w : WeakPreference X)
    (Λ : Set (WeakPreference X)) (h : WeakPreference.IsLambdaConvex w (strictParts Λ)) :
    IsLambdaConvex w Λ := by
  intro a b H
  by_contra hba
  have hab : w.Strict a b := by
    refine ⟨?_, hba⟩
    by_cases hEq : a = b
    · subst hEq
      exact absurd (w.refl a) hba
    · exact (w.complete a b hEq).resolve_right hba
  obtain ⟨s, ⟨r, hr, rfl⟩, hsub⟩ := h b
  obtain ⟨y, hby, hya⟩ := H r hr
  have hyb : w.Strict y b :=
    ⟨w.trans y a b hya hab.1, fun hb => hab.2 (w.trans b y a hb hya)⟩
  exact (hsub hyb).2 hby

/-- **Direction (a): the paper's Λ-convexity does not imply the book's, at the strict parts**
(catalogue item `RR19-S1`, a self-set target, not printed in the paper; set by the owner on
2026-10-11: `ledger/STATUS.md`, this paper's section).

The book's definition is transcribed at one host, the entry `RR19-S1` of
`ledger/paper-reference/RichterRubinstein2019.md`; the paper's at the entry `RR19-D1` of the
same file. The election this statement inherits from `RR19-D1` is disclosed at the entry
`RR19-S1`, its `w` row. -/
theorem not_forall_isLambdaConvex_strictParts_of_isLambdaConvex :
    ¬ ∀ (X : Type u) (w : WeakPreference X) (Λ : Set (WeakPreference X)),
      IsLambdaConvex w Λ → WeakPreference.IsLambdaConvex w (strictParts Λ) := by
  intro hall
  let w : WeakPreference PUnit.{u+1} :=
    ⟨fun _ _ => True, fun _ => trivial, fun _ _ _ => Or.inl trivial, fun _ _ _ _ _ => trivial⟩
  obtain ⟨s, ⟨r, hr, _⟩, _⟩ := hall PUnit w ∅ (fun _ _ _ => trivial) PUnit.unit
  exact hr

end Papers.RichterRubinstein2019
