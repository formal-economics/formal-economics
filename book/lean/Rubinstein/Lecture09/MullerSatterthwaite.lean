/-
Lecture 9 — Social Choice: the Muller–Satterthwaite companion.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 9 "Social Choice", printed p. 133 (PDF p. 143),
§ "Related Issues", result 1.

This file registers the corrected self-set target paired with the declaration-free
book-literal record `L09-C3(MS)`; its rows are in ledger `L09-C3(MS)-companion`
(`ledger/book-reference/Lecture09.md`).

It reuses `SWF`, `Profile`, `LinearPreference` and `Par` (`SocialChoice.lean`),
`Dictatorial` (`Arrow.lean`) and the Lecture-1 `WeakPreference.Strict`
(`Lecture01/Indifference.lean`).
-/

import Rubinstein.Lecture09.Arrow

namespace Rubinstein.Lecture09

open Rubinstein.Lecture01

/-- **Strong positive association** of a social welfare function `F`: whenever profiles `p`
and `p'` and an alternative `a` are such that every alternative an individual ranks strictly
below `a` at `p` that individual still ranks strictly below `a` at `p'`, then for every
alternative `c`, a strict social preference for `a` over `c` at `p` persists at `p'`, and so
does a weak one.

This condition is **ours, not Rubinstein's**. It is the hypothesis `hSPA` of
`muller_satterthwaite`, recorded as a BOOK-ISSUE row of the ledger entry
`L09-C3(MS)-companion`, whose paired book-literal record is `L09-C3(MS)`. -/
def StrongPositiveAssociation {X N : Type*} (F : SWF X N) : Prop :=
  ∀ (p p' : Profile X N) (a : X),
    (∀ (i : N) (b : X),
      (p i).toWeakPreference.Strict a b → (p' i).toWeakPreference.Strict a b) →
    ∀ c : X, ((F p).Strict a c → (F p').Strict a c) ∧ ((F p).rel a c → (F p').rel a c)

/-!
### Proof-internal machinery

`StrongPositiveAssociation F` implies `IIA F`; `muller_satterthwaite` then follows from
`arrow_impossibility`.
-/

/-- (Internal helper, not a book item.) For distinct `x` and `y`, some ordering keeps `w`'s
strict ranking of `x` versus `y` and ranks both `x` and `y` strictly above every other
alternative. -/
theorem aux_exists_pairTop {X : Type*} (w : LinearPreference X) {x y : X} (hxy : x ≠ y) :
    ∃ q : LinearPreference X,
      (q.toWeakPreference.Strict x y ↔ w.toWeakPreference.Strict x y) ∧
        ∀ b, b ≠ x → b ≠ y →
          q.toWeakPreference.Strict x b ∧ q.toWeakPreference.Strict y b := by
  by_cases h : w.toWeakPreference.Strict x y
  · refine ⟨(w.moveToTop y).moveToTop x, ?_, fun b hbx hby => ⟨?_, ?_⟩⟩
    · exact iff_of_true (LinearPreference.moveToTop_strict_top _ hxy.symm) h
    · exact LinearPreference.moveToTop_strict_top _ hbx
    · exact (LinearPreference.moveToTop_strict_iff _ hxy.symm hbx).mpr
        (LinearPreference.moveToTop_strict_top _ hby)
  · refine ⟨(w.moveToTop x).moveToTop y, ?_, fun b hbx hby => ⟨?_, ?_⟩⟩
    · exact iff_of_false
        (WeakPreference.Strict.asymm _ (LinearPreference.moveToTop_strict_top _ hxy)) h
    · exact (LinearPreference.moveToTop_strict_iff _ hxy hby).mpr
        (LinearPreference.moveToTop_strict_top _ hbx)
    · exact LinearPreference.moveToTop_strict_top _ hby

/-- (Internal helper, not a book item.) If `q` ranks `x` and `y` above every other
alternative and agrees with `r` on the strict ranking of `x` versus `y`, then every
alternative that `r` ranks strictly below `x` is also ranked strictly below `x` by `q`. -/
theorem aux_not_fall_pairTop_left {X : Type*} {r q : LinearPreference X} {x y : X}
    (hq₁ : q.toWeakPreference.Strict x y ↔ r.toWeakPreference.Strict x y)
    (hq₂ : ∀ b, b ≠ x → b ≠ y →
      q.toWeakPreference.Strict x b ∧ q.toWeakPreference.Strict y b) :
    ∀ b, r.toWeakPreference.Strict x b → q.toWeakPreference.Strict x b := by
  intro b hb
  by_cases hbx : b = x
  · subst hbx
    exact absurd hb (WeakPreference.Strict.irrefl _ _)
  by_cases hby : b = y
  · subst hby
    exact hq₁.mpr hb
  exact (hq₂ b hbx hby).1

/-- (Internal helper, not a book item.) The `y` counterpart of `aux_not_fall_pairTop_left`:
under the same hypotheses on `q` and `r`, with `x ≠ y`, every alternative that `r` ranks
strictly below `y` is also ranked strictly below `y` by `q`. -/
theorem aux_not_fall_pairTop_right {X : Type*} {r q : LinearPreference X} {x y : X}
    (hxy : x ≠ y)
    (hq₁ : q.toWeakPreference.Strict x y ↔ r.toWeakPreference.Strict x y)
    (hq₂ : ∀ b, b ≠ x → b ≠ y →
      q.toWeakPreference.Strict x b ∧ q.toWeakPreference.Strict y b) :
    ∀ b, r.toWeakPreference.Strict y b → q.toWeakPreference.Strict y b := by
  intro b hb
  by_cases hby : b = y
  · subst hby
    exact absurd hb (WeakPreference.Strict.irrefl _ _)
  by_cases hbx : b = x
  · subst hbx
    have hn : ¬ r.toWeakPreference.Strict b y := WeakPreference.Strict.asymm _ hb
    exact q.strict_of_not_strict hxy (fun h => hn (hq₁.mp h))
  exact (hq₂ b hbx hby).2

/-- (Internal helper, not a book item.) Under `StrongPositiveAssociation F`, a weak social
preference for `x` over a distinct `y` transfers from `p` to any `p'` on which every
individual's strict ranking of `x` versus `y` is unchanged. -/
theorem aux_rel_transfer_of_spa {X N : Type*} {F : SWF X N}
    (hSPA : StrongPositiveAssociation F) {x y : X} (hxy : x ≠ y) {p p' : Profile X N}
    (h : ∀ i : N, (p i).toWeakPreference.Strict x y ↔ (p' i).toWeakPreference.Strict x y)
    (hrel : (F p).rel x y) : (F p').rel x y := by
  choose q hq₁ hq₂ using fun i => aux_exists_pairTop (p' i) hxy
  have hfwd : (F q).rel x y :=
    (hSPA p q x (fun i => aux_not_fall_pairTop_left ((hq₁ i).trans (h i).symm) (hq₂ i))
      y).2 hrel
  by_contra hn
  have hstr : (F p').Strict y x :=
    ⟨((F p').complete x y hxy).resolve_left hn, hn⟩
  have hback : (F q).Strict y x :=
    (hSPA p' q y (fun i => aux_not_fall_pairTop_right hxy (hq₁ i) (hq₂ i)) x).1 hstr
  exact hback.2 hfwd

/-- (Internal helper, not a book item.) `StrongPositiveAssociation F` implies `IIA F`. -/
theorem iia_of_strongPositiveAssociation {X N : Type*} {F : SWF X N}
    (hSPA : StrongPositiveAssociation F) : IIA F := by
  intro x y p p' h
  by_cases hxy : x = y
  · subst hxy
    exact ⟨fun _ => (F p').refl x, fun _ => (F p).refl x⟩
  · exact ⟨aux_rel_transfer_of_spa hSPA hxy h,
      aux_rel_transfer_of_spa hSPA hxy (fun i => (h i).symm)⟩

/-- With finitely many individuals and three distinct alternatives, every social welfare
function `F` satisfying `Par` and `StrongPositiveAssociation` is `Dictatorial`. The
corrected self-set target paired with the book-literal record `L09-C3(MS)`. Rows: ledger
`L09-C3(MS)-companion`.

**Added conditions, stated openly:** `hX` — three distinct alternatives; `hSPA` —
`StrongPositiveAssociation F`, carried in place of the printed hypothesis *monotonicity*,
which has no registered rendering at this object type (ledger `L09-C3(MS)`). Each is filed
BOOK-ISSUE in ledger `L09-C3(MS)-companion`, paired with the book-literal record
`L09-C3(MS)`. -/
theorem muller_satterthwaite {X N : Type*} [Finite N] (F : SWF X N)
    (hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c) (hPar : Par F)
    (hSPA : StrongPositiveAssociation F) :
    Dictatorial F :=
  arrow_impossibility F hX hPar (iia_of_strongPositiveAssociation hSPA)

end Rubinstein.Lecture09
