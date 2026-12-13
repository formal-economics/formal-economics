/-
Kahneman & Tversky (1979), "Prospect Theory: An Analysis of Decision under Risk" — full
reference in `papers/README.md`. Appendix, printed p. 289: the additive representation, its
Archimedean proviso and the derivation of `f = g`; and the multiplicative model to which the
bilinear model reduces on prospects with a single non-zero outcome (catalogue item `KT79-23`).
-/

import Papers.KahnemanTversky1979.Axiomatization
import Papers.KahnemanTversky1979.ValueFunction

namespace Papers.KahnemanTversky1979.Appendix

/-! ### The additive representation -/

/-- **A scale `V` which preserves the preference order `pref`, with `f` and `g` in two arguments
such that `V(x, p; y, q) = f(x, p) + g(y, q)`** (catalogue item `KT79-23`).

The printed text this renders is transcribed at one host: the entry `KT79-23` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `IsAdditiveRepresentation`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The elections this rendering makes are disclosed in full at that host.** Written out in full:
at every two prospects `P` and `Q` of the set of `IsDomainProspect`, `pref P Q` holds exactly when
`V Q ≤ V P`; and at every prospect `(x, p; y, q)` of that set, `V` takes the value
`f x p + g y q`. The readings not taken are separated from this one by the instances written at
that row. -/
def IsAdditiveRepresentation (pref : Prospect ℝ → Prospect ℝ → Prop) (V : Prospect ℝ → ℝ)
    (f g : ℝ → unitInterval → ℝ) : Prop :=
  (∀ (x : ℝ) (p : unitInterval) (y : ℝ) (q : unitInterval) (x' : ℝ) (p' : unitInterval)
      (y' : ℝ) (q' : unitInterval) (h : IsDomainProspect x p y q)
      (h' : IsDomainProspect x' p' y' q'),
      (pref (Prospect.simple x p y q h.2.le) (Prospect.simple x' p' y' q' h'.2.le) ↔
        V (Prospect.simple x' p' y' q' h'.2.le) ≤ V (Prospect.simple x p y q h.2.le))) ∧
    ∀ (x : ℝ) (p : unitInterval) (y : ℝ) (q : unitInterval) (h : IsDomainProspect x p y q),
      V (Prospect.simple x p y q h.2.le) = f x p + g y q

/-- **`f` and `g` are interval scales** for the preference order `pref` (catalogue item
`KT79-23`).

The printed text this renders is named at one host: the entry `KT79-23` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `AreIntervalScales` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The election this rendering makes is disclosed in full at that host.** Written out in full:
for every `V'`, `f'`, `g'` with `IsAdditiveRepresentation pref V' f' g'`, there are reals
`a > 0`, `b`, `a' > 0`, `b'` with `f' = a * f + b` and `g' = a' * g + b'` at every pair of every
prospect of the set of `IsDomainProspect`. The reading not taken is separated from this one by the
instance written at that row. -/
def AreIntervalScales (pref : Prospect ℝ → Prospect ℝ → Prop) (f g : ℝ → unitInterval → ℝ) :
    Prop :=
  ∀ (V' : Prospect ℝ → ℝ) (f' g' : ℝ → unitInterval → ℝ), IsAdditiveRepresentation pref V' f' g' →
    ∃ a b a' b' : ℝ, 0 < a ∧ 0 < a' ∧
      ∀ (x : ℝ) (p : unitInterval) (y : ℝ) (q : unitInterval), IsDomainProspect x p y q →
        f' x p = a * f x p + b ∧ g' y q = a' * g y q + b'

/-- **The preference order `pref` is Archimedean** (catalogue item `KT79-23`).

The printed text this renders is named at one host: the entry `KT79-23` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `ArchimedeanAxiom` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The election this rendering makes is disclosed in full at that host.** Written out in full: no
sequence `(x n, p n)` of pairs indexed by `ℕ` is at once a standard sequence and strictly bounded
— a standard sequence at the second pairs `(y, q)` and `(y', q')` being one with
`(x 0, p 0; y, q)` not indifferent to `(x 0, p 0; y', q')` and `(x n, p n; y, q)` indifferent to
`(x (n + 1), p (n + 1); y', q')` at every `n`; strictly bounded, one with some `(c, r; y, q)`
strictly preferred to every `(x n, p n; y, q)` and every `(x n, p n; y, q)` strictly preferred to
some `(c', r'; y, q)`; every prospect named a prospect of the set of `IsDomainProspect`. The
readings not taken are separated from this one by the instances written at that row. -/
def ArchimedeanAxiom (pref : Prospect ℝ → Prospect ℝ → Prop) : Prop :=
  ∀ (x : ℕ → ℝ) (p : ℕ → unitInterval) (y : ℝ) (q : unitInterval) (y' : ℝ) (q' : unitInterval)
    (c : ℝ) (r : unitInterval) (c' : ℝ) (r' : unitInterval)
    (h : ∀ n, IsDomainProspect (x n) (p n) y q) (h' : ∀ n, IsDomainProspect (x n) (p n) y' q')
    (hc : IsDomainProspect c r y q) (hc' : IsDomainProspect c' r' y q),
    ¬ AntisymmRel pref (Prospect.simple (x 0) (p 0) y q (h 0).2.le)
        (Prospect.simple (x 0) (p 0) y' q' (h' 0).2.le) →
      (∀ n, AntisymmRel pref (Prospect.simple (x n) (p n) y q (h n).2.le)
        (Prospect.simple (x (n + 1)) (p (n + 1)) y' q' (h' (n + 1)).2.le)) →
        ¬ ∀ n,
          (pref (Prospect.simple c r y q hc.2.le) (Prospect.simple (x n) (p n) y q (h n).2.le) ∧
            ¬ pref (Prospect.simple (x n) (p n) y q (h n).2.le)
              (Prospect.simple c r y q hc.2.le)) ∧
          (pref (Prospect.simple (x n) (p n) y q (h n).2.le) (Prospect.simple c' r' y q hc'.2.le) ∧
            ¬ pref (Prospect.simple c' r' y q hc'.2.le)
              (Prospect.simple (x n) (p n) y q (h n).2.le))

/-- (Internal helper, not a book item.) **A prospect `(x, p; y, q)` with `p + q < 1` satisfies
`IsDomainProspect`.** -/
theorem aux_representations_isDomainProspect_of_lt {x : ℝ} {p : unitInterval} {y : ℝ}
    {q : unitInterval} (h : (p : ℝ) + q < 1) : IsDomainProspect x p y q :=
  ⟨(isRegularProspect_iff x p y q h.le).mpr (Or.inl h), h⟩

/-- (Internal helper, not a book item.)
**`IsDomainProspect x p y q → IsDomainProspect y q x p`.**
-/
theorem aux_representations_isDomainProspect_swap {x : ℝ} {p : unitInterval} {y : ℝ}
    {q : unitInterval} (h : IsDomainProspect x p y q) : IsDomainProspect y q x p :=
  aux_representations_isDomainProspect_of_lt (by linarith [h.2])

/-- (Internal helper, not a book item.)
**`IsDomainProspect x p y q → IsDomainProspect x p 0 0`.**
-/
theorem aux_representations_isDomainProspect_zero_right {x : ℝ} {p : unitInterval} {y : ℝ}
    {q : unitInterval} (h : IsDomainProspect x p y q) : IsDomainProspect x p 0 0 :=
  aux_representations_isDomainProspect_of_lt (by
    rw [Set.Icc.coe_zero, add_zero]; linarith [h.2, unitInterval.nonneg q])

/-- (Internal helper, not a book item.)
**`IsDomainProspect x p y q → IsDomainProspect 0 0 y q`.**
-/
theorem aux_representations_isDomainProspect_zero_left {x : ℝ} {p : unitInterval} {y : ℝ}
    {q : unitInterval} (h : IsDomainProspect x p y q) : IsDomainProspect 0 0 y q :=
  aux_representations_isDomainProspect_of_lt (by
    rw [Set.Icc.coe_zero, zero_add]; linarith [h.2, unitInterval.nonneg p])

/-- (Internal helper, not a book item.) **A connected and symmetric relation holds between every
two prospects.** -/
theorem aux_representations_forall_of_total_symm {pref : Prospect ℝ → Prospect ℝ → Prop}
    (hconn : Std.Total pref) (hsymm : Std.Symm pref) (P Q : Prospect ℝ) : pref P Q :=
  (hconn.total P Q).elim id (hsymm.symm Q P)

/-- (Internal helper, not a book item.) **For a relation holding between every two prospects,
every additive representation has `f x p = f 0 0` and `g y q = g 0 0` at every prospect
`(x, p; y, q)` satisfying `IsDomainProspect`.** -/
theorem aux_representations_const_of_forall {pref : Prospect ℝ → Prospect ℝ → Prop}
    {V : Prospect ℝ → ℝ} {f g : ℝ → unitInterval → ℝ} (hall : ∀ P Q, pref P Q)
    (hrep : IsAdditiveRepresentation pref V f g) {x : ℝ} {p : unitInterval} {y : ℝ}
    {q : unitInterval} (hD : IsDomainProspect x p y q) : f x p = f 0 0 ∧ g y q = g 0 0 := by
  have h0 : IsDomainProspect 0 0 0 0 :=
    aux_representations_isDomainProspect_of_lt (by rw [Set.Icc.coe_zero, add_zero]; norm_num)
  have h1 := aux_representations_isDomainProspect_zero_right hD
  have h2 := aux_representations_isDomainProspect_zero_left hD
  have a1 := (hrep.1 x p 0 0 0 0 0 0 h1 h0).mp (hall _ _)
  have a2 := (hrep.1 0 0 0 0 x p 0 0 h0 h1).mp (hall _ _)
  have b1 := (hrep.1 0 0 y q 0 0 0 0 h2 h0).mp (hall _ _)
  have b2 := (hrep.1 0 0 0 0 0 0 y q h0 h2).mp (hall _ _)
  have e0 := hrep.2 0 0 0 0 h0
  have e1 := hrep.2 x p 0 0 h1
  have e2 := hrep.2 0 0 y q h2
  constructor <;> linarith

/-- **Independence, Cancellation and Solvability, of a connected and symmetric preference order
that is Archimedean, are sufficient for the additive representation** (catalogue item
`KT79-23(A1)`) — our corrected self-set target, paired with the book-literal record
`KT79-23(A1)-book`.

The printed text this renders is named at one host: the entry `KT79-23(A1)` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `— (conclusion) —` row, which points at the
row of `KT79-23(A1)-book` that transcribes it (CLAUDE.md §2.10, the durable-prose contract,
rule 1).

**The added conditions, stated openly:** `hconn : Std.Total pref` and `hsymm : Std.Symm pref`,
which the printed sentence does not carry. Their rows are the `hconn` and `hsymm` rows of the
entry `KT79-23(A1)`, each `BOOK-ISSUE`, with the counterexample that makes it load-bearing.

**The readings this statement takes:** the additive representation is `IsAdditiveRepresentation`
with `AreIntervalScales`, and *Archimedean* is `ArchimedeanAxiom`, whose elections are disclosed
at the entry `KT79-23`'s rows of those three definitions. -/
theorem exists_additiveRepresentation (pref : Prospect ℝ → Prospect ℝ → Prop)
    (hconn : Std.Total pref) (hsymm : Std.Symm pref) (hI : Independence pref)
    (hC : Cancellation pref) (hS : Solvability pref) (hA : ArchimedeanAxiom pref) :
    ∃ (V : Prospect ℝ → ℝ) (f g : ℝ → unitInterval → ℝ),
      IsAdditiveRepresentation pref V f g ∧ AreIntervalScales pref f g := by
  have hall := aux_representations_forall_of_total_symm hconn hsymm
  refine ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0,
    ⟨fun _ _ _ _ _ _ _ _ _ _ => iff_of_true (hall _ _) le_rfl, fun _ _ _ _ _ => by norm_num⟩, ?_⟩
  intro V' f' g' hrep'
  refine ⟨1, f' 0 0, 1, g' 0 0, one_pos, one_pos, fun x p y q hD => ?_⟩
  obtain ⟨hf, hg⟩ := aux_representations_const_of_forall hall hrep' hD
  simp only [mul_zero, zero_add]
  exact ⟨hf, hg⟩

set_option linter.style.longLine false in
/-!
### The printed sentence on the additive representation — the book-literal record `KT79-23(A1)-book`

RECORD-SHAPE: NO DECLARATION — the paper defines no "Archimedean" at this object type; nothing is registered under this ID.

The printed sentence is transcribed, with its page, in the ledger entry `KT79-23(A1)-book`
(`ledger/paper-reference/KahnemanTversky1979.md`), which also carries the vocabulary test that
puts this record in the declaration-free shape of `ledger/book-reference/_format.md`'s
*undetermined-content* exception — trigger B. The theorem above is the corrected self-set target
paired with that record.
-/

/-- **Since `(x, p; y, q) ≃ (y, q; x, p)`, `f(x, p) + g(y, q) = f(y, q) + g(x, p)`** (catalogue
item `KT79-23`).

The printed text this renders is named at one host: the entry `KT79-23` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row, which
points at the row of `KT79-23(A3)-book` that transcribes it (CLAUDE.md §2.10, the durable-prose
contract, rule 1).

**The election this statement makes is disclosed in full at that host.** Written out in full: the
equation is asserted at every `(x, p; y, q)` of the set of `IsDomainProspect`. The reading not
taken is separated from this one by the instance written at that row. -/
theorem additiveRepresentation_swap (pref : Prospect ℝ → Prospect ℝ → Prop)
    (V : Prospect ℝ → ℝ) (f g : ℝ → unitInterval → ℝ) (hrep : IsAdditiveRepresentation pref V f g)
    (hint : AreIntervalScales pref f g) (hswap : SwapIndifference pref) :
    ∀ (x : ℝ) (p : unitInterval) (y : ℝ) (q : unitInterval), IsDomainProspect x p y q →
      f x p + g y q = f y q + g x p := by
  intro x p y q hD
  have hD' := aux_representations_isDomainProspect_swap hD
  obtain ⟨h1, h2⟩ := hswap x p y q hD hD'
  have a1 := (hrep.1 x p y q y q x p hD hD').mp h1
  have a2 := (hrep.1 y q x p x p y q hD' hD).mp h2
  have e1 := hrep.2 x p y q hD
  have e2 := hrep.2 y q x p hD'
  linarith

/-- **Letting `q = 0` yields `f = g`, of interval scales `f` and `g` that agree at the pair
`(0, 0)`** (catalogue item `KT79-23(A3)`) — our corrected self-set target, paired with the
book-literal record `KT79-23(A3)-book`.

The printed text this renders is named at one host: the entry `KT79-23(A3)` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `— (conclusion) —` row, which points at the
row of `KT79-23(A3)-book` that transcribes it (CLAUDE.md §2.10, the durable-prose contract,
rule 1).

**The added condition, stated openly:** `hnorm : f 0 0 = g 0 0`, which the printed sentence does
not carry. Its row is the `hnorm` row of the entry `KT79-23(A3)`, `BOOK-ISSUE`, with the
counterexample that makes it load-bearing.

**The election this statement makes is disclosed in full at that entry's `— (conclusion) —`
row.** Written out in full: `f = g` is asserted at every pair of every prospect of the set of
`IsDomainProspect`. The reading not taken is separated from this one by the instance written at
that row. -/
theorem additiveRepresentation_f_eq_g (pref : Prospect ℝ → Prospect ℝ → Prop)
    (V : Prospect ℝ → ℝ) (f g : ℝ → unitInterval → ℝ) (hrep : IsAdditiveRepresentation pref V f g)
    (hint : AreIntervalScales pref f g) (hswap : SwapIndifference pref) (hnorm : f 0 0 = g 0 0) :
    ∀ (x : ℝ) (p : unitInterval) (y : ℝ) (q : unitInterval), IsDomainProspect x p y q →
      f x p = g x p ∧ f y q = g y q := by
  intro x p y q hD
  have s1 := additiveRepresentation_swap pref V f g hrep hint hswap x p 0 0
    (aux_representations_isDomainProspect_zero_right hD)
  have s2 := additiveRepresentation_swap pref V f g hrep hint hswap y q 0 0
    (aux_representations_isDomainProspect_zero_right (aux_representations_isDomainProspect_swap hD))
  constructor <;> linarith

set_option linter.style.longLine false in
/-!
### The printed sentence on `f = g` — the book-literal record `KT79-23(A3)-book`

RECORD-SHAPE: NO DECLARATION — the paper defines no "interval scales" at this object type; nothing is registered under this ID.

The printed sentence is transcribed, with its page, in the ledger entry `KT79-23(A3)-book`
(`ledger/paper-reference/KahnemanTversky1979.md`), which also carries the vocabulary test that
puts this record in the declaration-free shape of `ledger/book-reference/_format.md`'s
*undetermined-content* exception — trigger B. The theorem above is the corrected self-set target
paired with that record.
-/

/-! ### The multiplicative model -/

/-- **On a prospect `(x, p)` with a single non-zero outcome, the bilinear model reduces to
`V(x, p) = π(p)v(x)`** (catalogue item `KT79-23`).

The printed text this renders is transcribed at one host: the entry `KT79-23` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
theorem equation1_reduces_multiplicative (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ)
    (v : ℝ → ℝ) (h1 : Equation1 V π v) (x : ℝ) (hx : x ≠ 0) (p : unitInterval) :
    V (Prospect.withNull x p p.2.1 p.2.2) = π p * v x := by
  exact aux_valueFunction_value_withNull h1 x p p.2.1 p.2.2

end Papers.KahnemanTversky1979.Appendix
