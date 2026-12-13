/-
Kahneman & Tversky (1979), "Prospect Theory: An Analysis of Decision under Risk" — full
reference in `papers/README.md`. Appendix, printed p. 289: the setting of the axiomatic analysis —
its set of regular prospects, the preference relation `≳` with its three properties and its
indifference `≃`, and the two assumptions that follow — and the three key axioms, Independence,
Cancellation and Solvability (catalogue item `KT79-22`).
-/

import Papers.KahnemanTversky1979.Evaluation
import Mathlib.Order.Antisymmetrization

namespace Papers.KahnemanTversky1979.Appendix

/-! ### The setting -/

/-- **A prospect `(x, p; y, q)` of the Appendix's set** (catalogue item `KT79-22`).

The printed text this renders is transcribed at one host: the entry `KT79-22` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Appendix.IsDomainProspect`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
def IsDomainProspect (x : ℝ) (p : unitInterval) (y : ℝ) (q : unitInterval) : Prop :=
  IsRegularProspect x p y q ∧ (p : ℝ) + q < 1

/-- **The swap indifference `(x, p; y, q) ≃ (y, q; x, p)`** of a preference relation `pref`
between prospects (catalogue item `KT79-22`).

The printed text this renders is transcribed at one host: the entry `KT79-22` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Appendix.SwapIndifference`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
def SwapIndifference (pref : Prospect ℝ → Prospect ℝ → Prop) : Prop :=
  ∀ (x : ℝ) (p : unitInterval) (y : ℝ) (q : unitInterval) (h : IsDomainProspect x p y q)
    (h' : IsDomainProspect y q x p),
    AntisymmRel pref (Prospect.simple x p y q h.2.le) (Prospect.simple y q x p h'.2.le)

/-- **The null outcome and the impossible event as a multiplicative zero** of a preference
relation `pref` between prospects (catalogue item `KT79-22`).

The printed text this renders is transcribed at one host: the entry `KT79-22` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Appendix.MultiplicativeZero`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
def MultiplicativeZero (pref : Prospect ℝ → Prospect ℝ → Prop) : Prop :=
  (∀ (x : ℝ) (p q r : unitInterval) (hq : IsDomainProspect x p 0 q)
      (hr : IsDomainProspect x p 0 r),
      AntisymmRel pref (Prospect.simple x p 0 q hq.2.le) (Prospect.simple x p 0 r hr.2.le)) ∧
    ∀ (x : ℝ) (p : unitInterval) (y z : ℝ) (hy : IsDomainProspect x p y 0)
      (hz : IsDomainProspect x p z 0),
      AntisymmRel pref (Prospect.simple x p y 0 hy.2.le) (Prospect.simple x p z 0 hz.2.le)

/-- **The setting of the Appendix's axiomatic analysis**, of a preference relation `pref`
between prospects, `pref P Q` reading `P ≳ Q` (catalogue item `KT79-22`).

The printed text this renders is transcribed at one host: the entry `KT79-22` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Appendix.Setting` `— (definiens) —` row
and the rows of its fields (CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
structure Setting (pref : Prospect ℝ → Prospect ℝ → Prop) : Prop where
  /-- The row of the field `connected` of the entry `KT79-22`. -/
  connected : Std.Total pref
  /-- The row of the field `symmetric` of the entry `KT79-22`. -/
  symmetric : Std.Symm pref
  /-- The row of the field `transitive` of the entry `KT79-22`. -/
  transitive : IsTrans (Prospect ℝ) pref
  /-- The row of the field `swap` of the entry `KT79-22`. -/
  swap : SwapIndifference pref
  /-- The row of the field `multiplicativeZero` of the entry `KT79-22`. -/
  multiplicativeZero : MultiplicativeZero pref

/-! ### The three key axioms -/

/-- **Independence**, the first key axiom of the Appendix, of a preference relation `pref`
between prospects (catalogue item `KT79-22`).

The printed text this renders is transcribed at one host: the entry `KT79-22` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Appendix.Independence`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
def Independence (pref : Prospect ℝ → Prospect ℝ → Prop) : Prop :=
  ∀ (x : ℝ) (p : unitInterval) (y : ℝ) (q : unitInterval) (x' : ℝ) (p' : unitInterval)
    (y' : ℝ) (q' : unitInterval) (h₁ : IsDomainProspect x p y q)
    (h₂ : IsDomainProspect x p y' q') (h₃ : IsDomainProspect x' p' y q)
    (h₄ : IsDomainProspect x' p' y' q'),
    (pref (Prospect.simple x p y q h₁.2.le) (Prospect.simple x p y' q' h₂.2.le) ↔
      pref (Prospect.simple x' p' y q h₃.2.le) (Prospect.simple x' p' y' q' h₄.2.le))

/-- **Cancellation**, the second key axiom of the Appendix, of a preference relation `pref`
between prospects (catalogue item `KT79-22`).

The printed text this renders is transcribed at one host: the entry `KT79-22` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Appendix.Cancellation`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
def Cancellation (pref : Prospect ℝ → Prospect ℝ → Prop) : Prop :=
  ∀ (x : ℝ) (p : unitInterval) (y : ℝ) (q : unitInterval) (x' : ℝ) (p' : unitInterval)
    (y' : ℝ) (q' : unitInterval) (x'' : ℝ) (p'' : unitInterval) (y'' : ℝ)
    (q'' : unitInterval) (h₁ : IsDomainProspect x p y' q') (h₂ : IsDomainProspect x' p' y q)
    (h₃ : IsDomainProspect x' p' y'' q'') (h₄ : IsDomainProspect x'' p'' y' q')
    (h₅ : IsDomainProspect x p y'' q'') (h₆ : IsDomainProspect x'' p'' y q),
    pref (Prospect.simple x p y' q' h₁.2.le) (Prospect.simple x' p' y q h₂.2.le) →
      pref (Prospect.simple x' p' y'' q'' h₃.2.le) (Prospect.simple x'' p'' y' q' h₄.2.le) →
        pref (Prospect.simple x p y'' q'' h₅.2.le) (Prospect.simple x'' p'' y q h₆.2.le)

/-- **Solvability**, the third key axiom of the Appendix, of a preference relation `pref`
between prospects (catalogue item `KT79-22`).

The printed text this renders is transcribed at one host: the entry `KT79-22` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Appendix.Solvability`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
def Solvability (pref : Prospect ℝ → Prospect ℝ → Prop) : Prop :=
  ∀ (x : ℝ) (p : unitInterval) (y : ℝ) (q : unitInterval) (y' : ℝ) (q' : unitInterval)
    (z : ℝ) (r : unitInterval) (h₁ : IsDomainProspect x p y q)
    (h₂ : IsDomainProspect x p y' q'),
    pref (Prospect.simple x p y q h₁.2.le) (Prospect.withNull z r r.2.1 r.2.2) →
      pref (Prospect.withNull z r r.2.1 r.2.2) (Prospect.simple x p y' q' h₂.2.le) →
        ∃ (y'' : ℝ) (q'' : unitInterval) (h₃ : IsDomainProspect x p y'' q''),
          AntisymmRel pref (Prospect.simple x p y'' q'' h₃.2.le)
            (Prospect.withNull z r r.2.1 r.2.2)

end Papers.KahnemanTversky1979.Appendix
