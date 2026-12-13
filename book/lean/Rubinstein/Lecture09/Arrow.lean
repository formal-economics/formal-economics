/-
Lecture 9 — Social Choice: Arrow's Impossibility Theorem.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 9 "Social Choice", printed p. 131 (PDF p. 141),
§ "Arrow's Impossibility Theorem".

This file formalizes the lecture's central result — Arrow's Impossibility Theorem
(the book labels it a "Claim") — together with the *dictatorial* property its
conclusion introduces:

* the **dictatorial** property `Dictatorial` — some fixed individual's ordering is
  the social ranking on every profile (printed p. 131);
* **Arrow's Impossibility Theorem** `arrow_impossibility` — every SWF that satisfies
  Par and IIA over a set of at least three alternatives is dictatorial (printed
  p. 131).

It reuses the Lecture-9 basic-model vocabulary from `SocialChoice.lean` (`SWF`,
`Profile`, `LinearPreference`, `Par`, `IIA`) and the Lecture-1 preference relation
`WeakPreference` with its induced strict part `WeakPreference.Strict`; the
dependency runs one way (CLAUDE.md §3.3).

Import narrowly (CLAUDE.md §3.4): add the specific `Mathlib.*` modules each item
needs — never a bare `import Mathlib`.
-/

import Rubinstein.Lecture09.SocialChoice

namespace Rubinstein.Lecture09

open Rubinstein.Lecture01

/-!
## The dictatorial property (Lecture 9, printed p. 131)

Arrow's Claim introduces its conclusion inline:

> *"`F` is dictatorial if there is some individual `i* ∈ N` such that
> `F(≻₁, …, ≻ₙ) ≡ ≻ᵢ*`."*

So `F` is **dictatorial** iff there is one fixed individual `i*` — chosen
independently of the profile — whose ordering `≻ᵢ*` *is* the social ranking, on
**every** profile. The quantifier structure is `∃ i*, ∀ profile, F(profile) ≡ ≻ᵢ*`:
the book's surface notation leaves the profile free, but the proof (Step 3) is
explicit that "`m*` will have this property regardless of which profile `P` we start
with", so the single dictator dictates on all profiles.

### The relation identity `≡` (the encoding decision — see ledger `L09-C1`)

The left side `F(≻₁, …, ≻ₙ)` is the **weak** social relation `≽ = F p`
(`WeakPreference X`: complete, reflexive, transitive), whose strict part is
`WeakPreference.Strict`; the right side `≻ᵢ*` is individual `i*`'s **strict**
ordering (a `LinearPreference`, i.e. a strict total order — no ties). We render the
identity `≡` as *their strict parts coincide*:

  `∀ x y, (F p).Strict x y ↔ (p i*).toWeakPreference.Strict x y`.

This is the reading the book's own proof establishes — Steps 4–5 derive the strict
social ranking `a ≻ c` from the dictator's strict `a ≻ᵢ* c`. It is **equivalent** to
the full weak-relation identity `x ≽ y ⟺ (x = y ∨ x ≻ᵢ* y)` (the social order is the
reflexive closure of `≻ᵢ*`): because `≻ᵢ*` is total, coinciding strict parts force
the weak social order `≽` to be antisymmetric too, hence to equal that reflexive
closure. So the strict-parts form captures the full identity, not a weakening; it is
chosen because it is exactly what the argument delivers and it needs no `x ≠ y` guard
(both strict relations are irreflexive, so the biconditional is trivial on the
diagonal).
-/

/-- **Dictatorial** (Lecture 9, printed p. 131): the property of a social welfare
function `F` that some fixed individual is a *dictator* — one `i` whose ordering is
the social ranking on **every** profile. `F` is dictatorial iff there is an
individual `i` such that for every profile `p` and all alternatives `x, y`, society
strictly prefers `x` to `y` exactly when `i` does (`x ≻ y ⟺ x ≻ᵢ y`, i.e.
`(F p).Strict x y ↔ (p i).toWeakPreference.Strict x y`).

The dictator `i` is fixed independently of the profile (`∃ i, ∀ p, …`; see the
section docstring for why the book's free-profile notation means this). The identity
`F(p) ≡ ≻ᵢ` of the Claim is rendered as *the strict parts coincide* — the reading the
proof establishes and, because the individual ordering is total, equivalent to the
full weak-relation identity `x ≽ y ⟺ (x = y ∨ x ≻ᵢ y)`. See the section docstring and
ledger `L09-C1`. -/
def Dictatorial {X N : Type*} (F : SWF X N) : Prop :=
  ∃ i : N, ∀ (p : Profile X N) (x y : X),
    (F p).Strict x y ↔ (p i).toWeakPreference.Strict x y

/-!
## Internal proof machinery for Arrow's theorem

Everything from here to the theorem below is proof-internal scaffolding for
`arrow_impossibility` — auxiliary lemmas and constructed profiles (the prover's
lane, CLAUDE.md §2.10). None of it is a book item and none of it is registered in
the ledger.
-/

section ArrowMachinery

variable {X N : Type*}

/-- (Internal helper, not a book item.) An ordering ranks any two distinct
alternatives strictly, one way or the other: totality of the strict part of a
`LinearPreference`, from completeness plus `no_indiff`. -/
theorem LinearPreference.strict_total (w : LinearPreference X) {x y : X} (hxy : x ≠ y) :
    w.toWeakPreference.Strict x y ∨ w.toWeakPreference.Strict y x := by
  rcases w.complete x y hxy with h | h
  · by_cases h' : w.toWeakPreference.rel y x
    · exact absurd ⟨h, h'⟩ (w.no_indiff x y hxy)
    · exact Or.inl ⟨h, h'⟩
  · by_cases h' : w.toWeakPreference.rel x y
    · exact absurd ⟨h', h⟩ (w.no_indiff x y hxy)
    · exact Or.inr ⟨h, h'⟩

/-- (Internal helper, not a book item.) In an ordering, "not `x ≻ y`" flips to
`y ≻ x` on distinct alternatives. -/
theorem LinearPreference.strict_of_not_strict (w : LinearPreference X) {x y : X}
    (hxy : x ≠ y) (h : ¬ w.toWeakPreference.Strict x y) : w.toWeakPreference.Strict y x :=
  (w.strict_total hxy).resolve_left h

/-- (Internal helper, not a book item.) On distinct alternatives an ordering's
strict part is decided: `y ≻ x ↔ ¬ x ≻ y`. -/
theorem LinearPreference.strict_iff_not_strict (w : LinearPreference X) {x y : X}
    (hxy : x ≠ y) :
    w.toWeakPreference.Strict y x ↔ ¬ w.toWeakPreference.Strict x y :=
  ⟨fun h => WeakPreference.Strict.asymm _ h, fun h => w.strict_of_not_strict hxy h⟩

/-- (Internal helper, not a book item.) In any preference relation, if not
`x ≻ y` then `y ≽ x` — completeness turned into a weak fact (the diagonal case is
reflexivity, so no `x ≠ y` guard is needed). -/
theorem aux_rel_of_not_strict (w : WeakPreference X) {x y : X}
    (h : ¬ w.Strict x y) : w.rel y x := by
  by_cases hyx : w.rel y x
  · exact hyx
  · by_cases hxy : x = y
    · subst hxy; exact absurd (w.refl x) hyx
    · rcases w.complete x y hxy with h' | h'
      · exact absurd ⟨h', hyx⟩ h
      · exact absurd h' hyx

/-- (Internal helper, not a book item.) With three pairwise-distinct alternatives
available, every pair `u, v` has a third element differing from both (the book's
tacit "|X| ≥ 3 ⇒ two other distinct alternatives exist" step). -/
theorem aux_exists_third {v₁ v₂ v₃ : X} (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃)
    (h23 : v₂ ≠ v₃) (u v : X) : ∃ d : X, d ≠ u ∧ d ≠ v := by
  by_cases h1u : v₁ = u
  · by_cases h2v : v₂ = v
    · exact ⟨v₃, fun h => h13 (h1u.trans h.symm), fun h => h23 (h2v.trans h.symm)⟩
    · exact ⟨v₂, fun h => h12 (h1u.trans h.symm), h2v⟩
  · by_cases h1v : v₁ = v
    · by_cases h2u : v₂ = u
      · exact ⟨v₃, fun h => h23 (h2u.trans h.symm), fun h => h13 (h1v.trans h.symm)⟩
      · exact ⟨v₂, h2u, fun h => h12 (h1v.trans h.symm)⟩
    · exact ⟨v₁, h1u, h1v⟩

/-!
### Profile surgery (the book's "modifications" of a profile, pp. 131–133)

Each construction below rebuilds an ordering by a propositional formula on the old
one (no decidability on `X` is used), and discharges the `LinearPreference` laws at
definition time. These are the prover's proof-internal `def`s (data scaffolding,
CLAUDE.md §2.10).
-/

/-- (Internal helper, not a book item.) The ordering `w` with alternative `c` moved
to the **top**: `c` now beats everything else, and pairs not involving `c` keep
their `w`-ranking. -/
def LinearPreference.moveToTop (w : LinearPreference X) (c : X) : LinearPreference X where
  toWeakPreference :=
    { rel := fun x y => x = c ∨ (y ≠ c ∧ w.toWeakPreference.rel x y)
      refl := by
        intro x
        by_cases hx : x = c
        · exact Or.inl hx
        · exact Or.inr ⟨hx, w.refl x⟩
      complete := by
        intro x y hxy
        by_cases hx : x = c
        · exact Or.inl (Or.inl hx)
        · by_cases hy : y = c
          · exact Or.inr (Or.inl hy)
          · rcases w.complete x y hxy with h | h
            · exact Or.inl (Or.inr ⟨hy, h⟩)
            · exact Or.inr (Or.inr ⟨hx, h⟩)
      trans := by
        rintro x y z (hx | ⟨hy, hxy⟩) hyz
        · exact Or.inl hx
        · rcases hyz with hy' | ⟨hz, hyz⟩
          · exact absurd hy' hy
          · exact Or.inr ⟨hz, w.trans x y z hxy hyz⟩ }
  no_indiff := by
    intro x y hxy h
    obtain ⟨h1, h2⟩ :
        (x = c ∨ (y ≠ c ∧ w.toWeakPreference.rel x y)) ∧
          (y = c ∨ (x ≠ c ∧ w.toWeakPreference.rel y x)) := h
    rcases h1 with hx | ⟨hy, hxy'⟩
    · rcases h2 with hy | ⟨hx', _⟩
      · exact hxy (hx.trans hy.symm)
      · exact hx' hx
    · rcases h2 with hy' | ⟨_, hyx'⟩
      · exact hy hy'
      · exact w.no_indiff x y hxy ⟨hxy', hyx'⟩

/-- (Internal helper, not a book item.) After `moveToTop`, `c` strictly beats every
other alternative. -/
theorem LinearPreference.moveToTop_strict_top (w : LinearPreference X) {c y : X}
    (hy : y ≠ c) : (w.moveToTop c).toWeakPreference.Strict c y := by
  refine ⟨Or.inl rfl, ?_⟩
  rintro (h | ⟨hc, _⟩)
  · exact hy h
  · exact hc rfl

/-- (Internal helper, not a book item.) `moveToTop c` preserves the strict ranking
of every pair not involving `c`. -/
theorem LinearPreference.moveToTop_strict_iff (w : LinearPreference X) {c x y : X}
    (hx : x ≠ c) (hy : y ≠ c) :
    (w.moveToTop c).toWeakPreference.Strict x y ↔ w.toWeakPreference.Strict x y := by
  constructor
  · rintro ⟨hxy | ⟨_, hxy⟩, hn⟩
    · exact absurd hxy hx
    · exact ⟨hxy, fun hyx => hn (Or.inr ⟨hx, hyx⟩)⟩
  · rintro ⟨hxy, hn⟩
    refine ⟨Or.inr ⟨hy, hxy⟩, ?_⟩
    rintro (h | ⟨_, hyx⟩)
    · exact hy h
    · exact hn hyx

/-- (Internal helper, not a book item.) The ordering `w` with alternative `c` moved
to the **bottom**: everything else now beats `c`, and pairs not involving `c` keep
their `w`-ranking. -/
def LinearPreference.moveToBottom (w : LinearPreference X) (c : X) : LinearPreference X where
  toWeakPreference :=
    { rel := fun x y => y = c ∨ (x ≠ c ∧ w.toWeakPreference.rel x y)
      refl := by
        intro x
        by_cases hx : x = c
        · exact Or.inl hx
        · exact Or.inr ⟨hx, w.refl x⟩
      complete := by
        intro x y hxy
        by_cases hy : y = c
        · exact Or.inl (Or.inl hy)
        · by_cases hx : x = c
          · exact Or.inr (Or.inl hx)
          · rcases w.complete x y hxy with h | h
            · exact Or.inl (Or.inr ⟨hx, h⟩)
            · exact Or.inr (Or.inr ⟨hy, h⟩)
      trans := by
        rintro x y z hxy (hz | ⟨hy, hyz⟩)
        · exact Or.inl hz
        · rcases hxy with hy' | ⟨hx, hxy⟩
          · exact absurd hy' hy
          · exact Or.inr ⟨hx, w.trans x y z hxy hyz⟩ }
  no_indiff := by
    intro x y hxy h
    obtain ⟨h1, h2⟩ :
        (y = c ∨ (x ≠ c ∧ w.toWeakPreference.rel x y)) ∧
          (x = c ∨ (y ≠ c ∧ w.toWeakPreference.rel y x)) := h
    rcases h1 with hy | ⟨hx, hxy'⟩
    · rcases h2 with hx | ⟨hy', _⟩
      · exact hxy (hx.trans hy.symm)
      · exact hy' hy
    · rcases h2 with hx' | ⟨_, hyx'⟩
      · exact hx hx'
      · exact w.no_indiff x y hxy ⟨hxy', hyx'⟩

/-- (Internal helper, not a book item.) After `moveToBottom`, every other
alternative strictly beats `c`. -/
theorem LinearPreference.moveToBottom_strict_bot (w : LinearPreference X) {c y : X}
    (hy : y ≠ c) : (w.moveToBottom c).toWeakPreference.Strict y c := by
  refine ⟨Or.inl rfl, ?_⟩
  rintro (h | ⟨hc, _⟩)
  · exact hy h
  · exact hc rfl

/-- (Internal helper, not a book item.) `moveToBottom c` preserves the strict
ranking of every pair not involving `c`. -/
theorem LinearPreference.moveToBottom_strict_iff (w : LinearPreference X) {c x y : X}
    (hx : x ≠ c) (hy : y ≠ c) :
    (w.moveToBottom c).toWeakPreference.Strict x y ↔ w.toWeakPreference.Strict x y := by
  constructor
  · rintro ⟨hxy | ⟨_, hxy⟩, hn⟩
    · exact absurd hxy hy
    · exact ⟨hxy, fun hyx => hn (Or.inr ⟨hy, hyx⟩)⟩
  · rintro ⟨hxy, hn⟩
    refine ⟨Or.inr ⟨hx, hxy⟩, ?_⟩
    rintro (h | ⟨_, hyx⟩)
    · exact hx h
    · exact hn hyx

/-- (Internal helper, not a book item.) The ordering `w` with alternative `e`
re-seated **immediately below** `a`: `e` beats exactly what `a` strictly beats,
loses to exactly what is weakly above `a`, and pairs not involving `e` keep their
`w`-ranking (so for `a ≠ e` the new order runs `… a, e …` with nothing between). -/
def LinearPreference.insertBelow (w : LinearPreference X) (a e : X) : LinearPreference X where
  toWeakPreference :=
    { rel := fun x y =>
        (x = e ∧ y = e) ∨ (x = e ∧ y ≠ e ∧ w.toWeakPreference.Strict a y) ∨
          (x ≠ e ∧ y = e ∧ w.toWeakPreference.rel x a) ∨
            (x ≠ e ∧ y ≠ e ∧ w.toWeakPreference.rel x y)
      refl := by
        intro x
        by_cases hx : x = e
        · exact Or.inl ⟨hx, hx⟩
        · exact Or.inr (Or.inr (Or.inr ⟨hx, hx, w.refl x⟩))
      complete := by
        intro x y hxy
        by_cases hx : x = e
        · have hy : y ≠ e := fun h => hxy (hx.trans h.symm)
          by_cases hya : w.toWeakPreference.rel y a
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hy, hx, hya⟩)))
          · by_cases hay : a = y
            · exact absurd (hay ▸ w.refl a) hya
            · rcases w.complete a y hay with h | h
              · exact Or.inl (Or.inr (Or.inl ⟨hx, hy, h, hya⟩))
              · exact absurd h hya
        · by_cases hy : y = e
          · by_cases hxa : w.toWeakPreference.rel x a
            · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hx, hy, hxa⟩)))
            · by_cases hax : a = x
              · exact absurd (hax ▸ w.refl a) hxa
              · rcases w.complete a x hax with h | h
                · exact Or.inr (Or.inr (Or.inl ⟨hy, hx, h, hxa⟩))
                · exact absurd h hxa
          · rcases w.complete x y hxy with h | h
            · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨hx, hy, h⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hy, hx, h⟩)))
      trans := by
        rintro x y z
          (⟨hx, hy⟩ | ⟨hx, hy, hay⟩ | ⟨hx, hy, hxa⟩ | ⟨hx, hy, hxy⟩)
          (⟨hy', hz⟩ | ⟨hy', hz, haz⟩ | ⟨hy', hz, hya⟩ | ⟨hy', hz, hyz⟩)
        · exact Or.inl ⟨hx, hz⟩
        · exact Or.inr (Or.inl ⟨hx, hz, haz⟩)
        · exact absurd hy hy'
        · exact absurd hy hy'
        · exact absurd hy' hy
        · exact absurd hy' hy
        · exact Or.inl ⟨hx, hz⟩
        · refine Or.inr (Or.inl ⟨hx, hz, ?_⟩)
          exact ⟨w.trans a y z hay.1 hyz, fun hza =>
            hay.2 (w.trans y z a hyz hza)⟩
        · exact Or.inr (Or.inr (Or.inl ⟨hx, hz, hxa⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hx, hz, w.trans x a z hxa haz.1⟩))
        · exact absurd hy hy'
        · exact absurd hy hy'
        · exact absurd hy' hy
        · exact absurd hy' hy
        · exact Or.inr (Or.inr (Or.inl ⟨hx, hz, w.trans x y a hxy hya⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hx, hz, w.trans x y z hxy hyz⟩)) }
  no_indiff := by
    intro x y hxy h
    obtain ⟨h1, h2⟩ :
        ((x = e ∧ y = e) ∨ (x = e ∧ y ≠ e ∧ w.toWeakPreference.Strict a y) ∨
            (x ≠ e ∧ y = e ∧ w.toWeakPreference.rel x a) ∨
              (x ≠ e ∧ y ≠ e ∧ w.toWeakPreference.rel x y)) ∧
          ((y = e ∧ x = e) ∨ (y = e ∧ x ≠ e ∧ w.toWeakPreference.Strict a x) ∨
              (y ≠ e ∧ x = e ∧ w.toWeakPreference.rel y a) ∨
                (y ≠ e ∧ x ≠ e ∧ w.toWeakPreference.rel y x)) := h
    rcases h1 with ⟨hx, hy⟩ | ⟨hx, hy, hay⟩ | ⟨hx, hy, hxa⟩ | ⟨hx, hy, hxy'⟩
    · exact hxy (hx.trans hy.symm)
    · rcases h2 with ⟨hy2, _⟩ | ⟨hy2, _, _⟩ | ⟨_, _, hya⟩ | ⟨_, hx2, _⟩
      · exact hy hy2
      · exact hy hy2
      · exact hay.2 hya
      · exact hx2 hx
    · rcases h2 with ⟨_, hx2⟩ | ⟨_, _, hax⟩ | ⟨hy2, _, _⟩ | ⟨hy2, _, _⟩
      · exact hx hx2
      · exact hax.2 hxa
      · exact hy2 hy
      · exact hy2 hy
    · rcases h2 with ⟨hy2, _⟩ | ⟨hy2, _, _⟩ | ⟨_, hx2, _⟩ | ⟨_, _, hyx'⟩
      · exact hy hy2
      · exact hy hy2
      · exact hx hx2
      · exact w.no_indiff x y hxy ⟨hxy', hyx'⟩

/-- (Internal helper, not a book item.) After `insertBelow a e` (with `a ≠ e`), `a`
strictly beats `e`. -/
theorem LinearPreference.insertBelow_strict_self (w : LinearPreference X) {a e : X}
    (hae : a ≠ e) : (w.insertBelow a e).toWeakPreference.Strict a e := by
  refine ⟨Or.inr (Or.inr (Or.inl ⟨hae, rfl, w.refl a⟩)), ?_⟩
  rintro (⟨_, h⟩ | ⟨_, hne, hs⟩ | ⟨he, _⟩ | ⟨he, _⟩)
  · exact hae h
  · exact hs.2 hs.1
  · exact he rfl
  · exact he rfl

/-- (Internal helper, not a book item.) After `insertBelow a e`, the re-seated `e`
strictly beats another alternative `y ≠ e` exactly when `a` strictly beats `y` in
`w`. -/
theorem LinearPreference.insertBelow_strict_below (w : LinearPreference X) {a e y : X}
    (hy : y ≠ e) :
    (w.insertBelow a e).toWeakPreference.Strict e y ↔ w.toWeakPreference.Strict a y := by
  constructor
  · rintro ⟨⟨_, h⟩ | ⟨_, _, hs⟩ | ⟨he, _⟩ | ⟨he, _⟩, _⟩
    · exact absurd h hy
    · exact hs
    · exact absurd rfl he
    · exact absurd rfl he
  · intro hs
    refine ⟨Or.inr (Or.inl ⟨rfl, hy, hs⟩), ?_⟩
    rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hya⟩ | ⟨_, he, _⟩)
    · exact hy h
    · exact hy h
    · exact hs.2 hya
    · exact he rfl

/-- (Internal helper, not a book item.) `insertBelow a e` preserves the strict
ranking of every pair not involving `e`. -/
theorem LinearPreference.insertBelow_strict_iff (w : LinearPreference X) {a e x y : X}
    (hx : x ≠ e) (hy : y ≠ e) :
    (w.insertBelow a e).toWeakPreference.Strict x y ↔ w.toWeakPreference.Strict x y := by
  constructor
  · rintro ⟨⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, hxy⟩, hn⟩
    · exact absurd h hx
    · exact absurd h hx
    · exact absurd h hy
    · exact ⟨hxy, fun hyx => hn (Or.inr (Or.inr (Or.inr ⟨hy, hx, hyx⟩)))⟩
  · rintro ⟨hxy, hn⟩
    refine ⟨Or.inr (Or.inr (Or.inr ⟨hx, hy, hxy⟩)), ?_⟩
    rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, hyx⟩)
    · exact hy h
    · exact hy h
    · exact hx h
    · exact hn hyx

/-!
### IIA machinery, the pivot scaffold, and the book's Step 1
-/

/-- (Internal helper, not a book item.) IIA applied to both orders of one pair: if
every individual ranks the (distinct) pair `x, y` the same way in `p` and in `q`,
then the two social relations agree on the strict comparisons of that pair, both
ways. -/
theorem aux_iia_pair_transfer {F : SWF X N} (hIIA : IIA F) {p q : Profile X N}
    {x y : X} (hxy : x ≠ y)
    (h : ∀ i, (p i).toWeakPreference.Strict x y ↔ (q i).toWeakPreference.Strict x y) :
    ((F p).Strict x y ↔ (F q).Strict x y) ∧ ((F p).Strict y x ↔ (F q).Strict y x) := by
  have h' : ∀ i, (p i).toWeakPreference.Strict y x ↔ (q i).toWeakPreference.Strict y x := by
    intro i
    rw [LinearPreference.strict_iff_not_strict (p i) hxy,
      LinearPreference.strict_iff_not_strict (q i) hxy]
    exact not_congr (h i)
  have h1 := hIIA x y p q h
  have h2 := hIIA y x p q h'
  exact ⟨and_congr h1 (not_congr h2), and_congr h2 (not_congr h1)⟩

/-- (Internal helper, not a book item.) Least-switch principle on `ℕ`: a property
false at `0` and true at `n` turns from false to true at some step below `n`. -/
theorem aux_exists_switch {Q : ℕ → Prop} :
    ∀ n : ℕ, ¬ Q 0 → Q n → ∃ m : ℕ, m < n ∧ ¬ Q m ∧ Q (m + 1) := by
  intro n
  induction n with
  | zero => exact fun h0 hn => absurd hn h0
  | succ k ih =>
    intro h0 hk1
    by_cases hk : Q k
    · obtain ⟨m, hm, h⟩ := ih h0 hk
      exact ⟨m, Nat.lt_succ_of_lt hm, h⟩
    · exact ⟨k, Nat.lt_succ_self k, hk, hk1⟩

/-- (Internal helper, not a book item.) The canonical coalition profile (the book's
`P^m`, printed p. 132): individuals of rank `f i < m` order alternatives by the base
ordering `w₀` with `b` moved to the top; everyone else with `b` moved to the
bottom. -/
def natCoalitionProfile (w₀ : LinearPreference X) (b : X) (f : N → ℕ) (m : ℕ) :
    Profile X N :=
  fun i => if f i < m then w₀.moveToTop b else w₀.moveToBottom b

/-- (Internal helper, not a book item.) In the canonical coalition profile,
individual `i` ranks `b` above `x ≠ b` exactly when `f i < m`. -/
theorem natCoalitionProfile_pair (w₀ : LinearPreference X) {b x : X} (f : N → ℕ)
    (m : ℕ) (hx : x ≠ b) (i : N) :
    f i < m ↔ (natCoalitionProfile w₀ b f m i).toWeakPreference.Strict b x := by
  by_cases h : f i < m
  · simp only [natCoalitionProfile, if_pos h]
    exact iff_of_true h (w₀.moveToTop_strict_top hx)
  · simp only [natCoalitionProfile, if_neg h]
    exact iff_of_false h
      (WeakPreference.Strict.asymm _ (w₀.moveToBottom_strict_bot hx))

/-- (Internal helper, not a book item.) In the canonical coalition profile, `b` is
extremal — best or worst — for every individual. -/
theorem natCoalitionProfile_extremal (w₀ : LinearPreference X) (b : X) (f : N → ℕ)
    (m : ℕ) (i : N) :
    (∀ x, x ≠ b → (natCoalitionProfile w₀ b f m i).toWeakPreference.Strict b x) ∨
      (∀ x, x ≠ b → (natCoalitionProfile w₀ b f m i).toWeakPreference.Strict x b) := by
  by_cases h : f i < m
  · left
    intro x hx
    simp only [natCoalitionProfile, if_pos h]
    exact w₀.moveToTop_strict_top hx
  · right
    intro x hx
    simp only [natCoalitionProfile, if_neg h]
    exact w₀.moveToBottom_strict_bot hx

/-- (Internal helper, not a book item.) Contradiction core of the book's **Step 1**
(printed pp. 131–132): with `b` extremal for every individual, the social relation
cannot place two distinct alternatives `a, c ≠ b` weakly around `b`
(`a ≽ b ≽ c`) — moving `c` above `a` in every ordering (which touches no
`(a, b)`- or `(b, c)`-comparison) would make `c` socially beat `a` by Par while IIA
keeps `a ≽ b ≽ c`, a contradiction. -/
theorem aux_step1_core {F : SWF X N} (hPar : Par F) (hIIA : IIA F) {p : Profile X N}
    {b a c : X}
    (hext : ∀ i, (∀ x, x ≠ b → (p i).toWeakPreference.Strict b x) ∨
      (∀ x, x ≠ b → (p i).toWeakPreference.Strict x b))
    (ha : a ≠ b) (hc : c ≠ b) (hac : a ≠ c)
    (hab : (F p).rel a b) (hbc : (F p).rel b c) : False := by
  classical
  -- per-individual surgery: `b`-top individuals drop `a` to the bottom, `b`-bottom
  -- individuals raise `c` to the top; both put `c` above `a` and neither touches
  -- the pairs `(a, b)`, `(b, c)`.
  have key : ∀ i, ∃ w' : LinearPreference X,
      w'.toWeakPreference.Strict c a ∧
        ((p i).toWeakPreference.Strict a b ↔ w'.toWeakPreference.Strict a b) ∧
        ((p i).toWeakPreference.Strict b c ↔ w'.toWeakPreference.Strict b c) := by
    intro i
    rcases hext i with hi | hi
    · refine ⟨(p i).moveToBottom a, (p i).moveToBottom_strict_bot hac.symm, ?_, ?_⟩
      · exact iff_of_false
          (WeakPreference.Strict.asymm _ (hi a ha))
          (WeakPreference.Strict.asymm _ ((p i).moveToBottom_strict_bot ha.symm))
      · exact ((p i).moveToBottom_strict_iff ha.symm hac.symm).symm
    · refine ⟨(p i).moveToTop c, (p i).moveToTop_strict_top hac, ?_, ?_⟩
      · exact ((p i).moveToTop_strict_iff hac hc.symm).symm
      · exact iff_of_false
          (WeakPreference.Strict.asymm _ (hi c hc))
          (WeakPreference.Strict.asymm _ ((p i).moveToTop_strict_top hc.symm))
  let p' : Profile X N := fun i => Classical.choose (key i)
  have h1 : ∀ i, (p' i).toWeakPreference.Strict c a :=
    fun i => (Classical.choose_spec (key i)).1
  have h2 : ∀ i, (p i).toWeakPreference.Strict a b ↔ (p' i).toWeakPreference.Strict a b :=
    fun i => (Classical.choose_spec (key i)).2.1
  have h3 : ∀ i, (p i).toWeakPreference.Strict b c ↔ (p' i).toWeakPreference.Strict b c :=
    fun i => (Classical.choose_spec (key i)).2.2
  have hca : (F p').Strict c a := hPar c a p' h1
  have hab' : (F p').rel a b := (hIIA a b p p' h2).mp hab
  have hbc' : (F p').rel b c := (hIIA b c p p' h3).mp hbc
  exact hca.2 ((F p').trans a b c hab' hbc')

/-- (Internal helper, not a book item.) The book's **Step 1** (printed pp. 131–132):
if `b` is extremal (best or worst) for every individual, then socially `b` is the
unique best or the unique worst alternative. The tacit "there are two other
*distinct* alternatives" step is repaired through `hthird` (|X| ≥ 3). -/
theorem aux_step1 {F : SWF X N} (hPar : Par F) (hIIA : IIA F)
    (hthird : ∀ u v : X, ∃ d : X, d ≠ u ∧ d ≠ v) {b : X} {p : Profile X N}
    (hext : ∀ i, (∀ x, x ≠ b → (p i).toWeakPreference.Strict b x) ∨
      (∀ x, x ≠ b → (p i).toWeakPreference.Strict x b)) :
    (∀ x, x ≠ b → (F p).Strict b x) ∨ (∀ x, x ≠ b → (F p).Strict x b) := by
  by_contra hcon
  rcases not_or.mp hcon with ⟨hnb, hnw⟩
  obtain ⟨a, hA⟩ := not_forall.mp hnb
  have ha : a ≠ b := by
    by_contra h
    exact hA fun h' => absurd h h'
  have hna : ¬ (F p).Strict b a := fun hs => hA fun _ => hs
  obtain ⟨c, hC⟩ := not_forall.mp hnw
  have hc : c ≠ b := by
    by_contra h
    exact hC fun h' => absurd h h'
  have hnc : ¬ (F p).Strict c b := fun hs => hC fun _ => hs
  have hab : (F p).rel a b := aux_rel_of_not_strict _ hna
  have hbc : (F p).rel b c := aux_rel_of_not_strict _ hnc
  by_cases hac : a = c
  · subst hac
    obtain ⟨d, hda, hdb⟩ := hthird a b
    rcases (F p).complete d b hdb with hdbr | hbdr
    · exact aux_step1_core hPar hIIA hext hdb ha hda hdbr hbc
    · exact aux_step1_core hPar hIIA hext ha hdb hda.symm hab hbdr
  · exact aux_step1_core hPar hIIA hext ha hc hac hab hbc

/-- (Internal helper, not a book item.) The book's **Steps 2–3** (printed p. 132):
with finitely many individuals there are a pivotal individual `i'` and a coalition
`S` with `i' ∉ S` such that on every profile in which exactly the members of `S`
rank `b` above `x ≠ b`, society ranks `x` above `b` — while on every profile in
which exactly `S ∪ {i'}` ranks `b` above `x ≠ b`, society ranks `b` above `x`.
Step 2's "regardless of which profile we start with" upgrade is the IIA pair
transfer `aux_iia_pair_transfer`; the switch point comes from `aux_exists_switch`
along the canonical profiles `natCoalitionProfile`. -/
theorem aux_step3_pivot [Finite N] {F : SWF X N} (hPar : Par F) (hIIA : IIA F)
    {b x₀ : X} (hx₀ : x₀ ≠ b)
    (hthird : ∀ u v : X, ∃ d : X, d ≠ u ∧ d ≠ v)
    (w₀ : LinearPreference X) :
    ∃ (i' : N) (S : N → Prop), ¬ S i' ∧
      (∀ (p : Profile X N) (x : X), x ≠ b →
        (∀ i, S i ↔ (p i).toWeakPreference.Strict b x) → (F p).Strict x b) ∧
      (∀ (p : Profile X N) (x : X), x ≠ b →
        (∀ i, (S i ∨ i = i') ↔ (p i).toWeakPreference.Strict b x) → (F p).Strict b x) := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin N
  -- `b` is not uniquely best when nobody tops it …
  have hQ0 : ¬ ∀ x, x ≠ b →
      (F (natCoalitionProfile w₀ b (fun i => (e i : ℕ)) 0)).Strict b x := by
    intro hQ
    have hbot : ∀ i,
        ((natCoalitionProfile w₀ b (fun i => (e i : ℕ)) 0) i).toWeakPreference.Strict x₀ b := by
      intro i
      simp only [natCoalitionProfile, if_neg (Nat.not_lt_zero _)]
      exact w₀.moveToBottom_strict_bot hx₀
    exact (WeakPreference.Strict.asymm _ (hPar x₀ b _ hbot)) (hQ x₀ hx₀)
  -- … and uniquely best when everybody tops it (Par at both ends).
  have hQn : ∀ x, x ≠ b →
      (F (natCoalitionProfile w₀ b (fun i => (e i : ℕ)) n)).Strict b x := by
    intro x hx
    have htop : ∀ i,
        ((natCoalitionProfile w₀ b (fun i => (e i : ℕ)) n) i).toWeakPreference.Strict b x := by
      intro i
      simp only [natCoalitionProfile, if_pos (e i).is_lt]
      exact w₀.moveToTop_strict_top hx
    exact hPar b x _ htop
  obtain ⟨m, hmn, hnQm, hQm1⟩ :=
    aux_exists_switch (Q := fun m => ∀ x, x ≠ b →
      (F (natCoalitionProfile w₀ b (fun i => (e i : ℕ)) m)).Strict b x) n hQ0 hQn
  refine ⟨e.symm ⟨m, hmn⟩, fun i => (e i : ℕ) < m, ?_, ?_, ?_⟩
  · -- the pivot is not in the coalition
    simp only [Equiv.apply_symm_apply]
    exact Nat.lt_irrefl m
  · -- the coalition alone leaves `b` uniquely worst, on every profile
    intro p x hx hpair
    have hworstPm : ∀ y, y ≠ b →
        (F (natCoalitionProfile w₀ b (fun i => (e i : ℕ)) m)).Strict y b :=
      (aux_step1 hPar hIIA hthird
        (natCoalitionProfile_extremal w₀ b (fun i => (e i : ℕ)) m)).resolve_left hnQm
    have hagree : ∀ i, (p i).toWeakPreference.Strict b x ↔
        ((natCoalitionProfile w₀ b (fun i => (e i : ℕ)) m) i).toWeakPreference.Strict b x :=
      fun i => (hpair i).symm.trans
        (natCoalitionProfile_pair w₀ (fun i => (e i : ℕ)) m hx i)
    exact (aux_iia_pair_transfer hIIA (Ne.symm hx) hagree).2.mpr (hworstPm x hx)
  · -- the coalition plus the pivot makes `b` uniquely best, on every profile
    intro p x hx hpair
    have hsucc : ∀ i, ((e i : ℕ) < m ∨ i = e.symm ⟨m, hmn⟩) ↔ (e i : ℕ) < m + 1 := by
      intro i
      constructor
      · rintro (h | rfl)
        · exact Nat.lt_succ_of_lt h
        · simp only [Equiv.apply_symm_apply]
          exact Nat.lt_succ_self m
      · intro h
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with h' | h'
        · exact Or.inl h'
        · right
          have he : e i = ⟨m, hmn⟩ := Fin.ext h'
          rw [← he, Equiv.symm_apply_apply]
    have hagree : ∀ i, (p i).toWeakPreference.Strict b x ↔
        ((natCoalitionProfile w₀ b (fun i => (e i : ℕ)) (m + 1)) i).toWeakPreference.Strict b x :=
      fun i => (hpair i).symm.trans
        ((hsucc i).trans (natCoalitionProfile_pair w₀ (fun i => (e i : ℕ)) (m + 1) hx i))
    exact (aux_iia_pair_transfer hIIA (Ne.symm hx) hagree).1.mpr (hQm1 x hx)

/-- (Internal helper, not a book item.) The book's **Step 4** (printed pp. 132–133):
given the pivot data of Step 3, whenever the pivotal individual strictly prefers `a`
to `c` (both `≠ b`), so does society — on every profile. The surgery: the pivot
re-seats `b` immediately below `a`, coalition members raise `b` to the top, everyone
else drops `b` to the bottom; Step 3 then forces `a ≻ b ≻ c` socially, and IIA
carries `a ≻ c` back. -/
theorem aux_step4 {F : SWF X N} (hIIA : IIA F) {b : X} {S : N → Prop} {i' : N}
    (hnS : ¬ S i')
    (hworst : ∀ (p : Profile X N) (x : X), x ≠ b →
      (∀ i, S i ↔ (p i).toWeakPreference.Strict b x) → (F p).Strict x b)
    (hbest : ∀ (p : Profile X N) (x : X), x ≠ b →
      (∀ i, (S i ∨ i = i') ↔ (p i).toWeakPreference.Strict b x) → (F p).Strict b x) :
    ∀ (p : Profile X N) (a c : X), a ≠ b → c ≠ b →
      (p i').toWeakPreference.Strict a c → (F p).Strict a c := by
  classical
  intro p a c ha hc hac
  have hacne : a ≠ c := by
    rintro rfl
    exact WeakPreference.Strict.irrefl _ a hac
  have key : ∀ i, ∃ w' : LinearPreference X,
      (S i ↔ w'.toWeakPreference.Strict b a) ∧
        ((S i ∨ i = i') ↔ w'.toWeakPreference.Strict b c) ∧
        ((p i).toWeakPreference.Strict a c ↔ w'.toWeakPreference.Strict a c) := by
    intro i
    by_cases hi : i = i'
    · subst hi
      refine ⟨(p i).insertBelow a b, ?_, ?_, ?_⟩
      · exact iff_of_false hnS
          (WeakPreference.Strict.asymm _ ((p i).insertBelow_strict_self ha))
      · exact iff_of_true (Or.inr rfl) (((p i).insertBelow_strict_below hc).mpr hac)
      · exact ((p i).insertBelow_strict_iff ha hc).symm
    · by_cases hS : S i
      · refine ⟨(p i).moveToTop b, ?_, ?_, ?_⟩
        · exact iff_of_true hS ((p i).moveToTop_strict_top ha)
        · exact iff_of_true (Or.inl hS) ((p i).moveToTop_strict_top hc)
        · exact ((p i).moveToTop_strict_iff ha hc).symm
      · refine ⟨(p i).moveToBottom b, ?_, ?_, ?_⟩
        · exact iff_of_false hS
            (WeakPreference.Strict.asymm _ ((p i).moveToBottom_strict_bot ha))
        · exact iff_of_false (fun h => h.elim hS hi)
            (WeakPreference.Strict.asymm _ ((p i).moveToBottom_strict_bot hc))
        · exact ((p i).moveToBottom_strict_iff ha hc).symm
  let p' : Profile X N := fun i => Classical.choose (key i)
  have hA : ∀ i, S i ↔ (p' i).toWeakPreference.Strict b a :=
    fun i => (Classical.choose_spec (key i)).1
  have hB : ∀ i, (S i ∨ i = i') ↔ (p' i).toWeakPreference.Strict b c :=
    fun i => (Classical.choose_spec (key i)).2.1
  have hC : ∀ i, (p i).toWeakPreference.Strict a c ↔ (p' i).toWeakPreference.Strict a c :=
    fun i => (Classical.choose_spec (key i)).2.2
  have hab' : (F p').Strict a b := hworst p' a ha hA
  have hbc' : (F p').Strict b c := hbest p' c hc hB
  exact (aux_iia_pair_transfer hIIA hacne hC).1.mpr
    (WeakPreference.Strict.trans (F p') hab' hbc')

/-- (Internal helper, not a book item.) The book's **Step 5**, first half (printed
p. 133): if the pivotal individual strictly prefers `a` to `b`, so does society —
on every profile. A third alternative `c` goes immediately below `a` for the pivot
and to the top for everyone else; Step 4 gives `a ≻ c` socially, Par gives `c ≻ b`,
and IIA carries `a ≻ b` back. -/
theorem aux_step5_top {F : SWF X N} (hPar : Par F) (hIIA : IIA F)
    (hthird : ∀ u v : X, ∃ d : X, d ≠ u ∧ d ≠ v) {b : X} {i' : N}
    (hstep4 : ∀ (p : Profile X N) (a c : X), a ≠ b → c ≠ b →
      (p i').toWeakPreference.Strict a c → (F p).Strict a c) :
    ∀ (p : Profile X N) (a : X), a ≠ b →
      (p i').toWeakPreference.Strict a b → (F p).Strict a b := by
  classical
  intro p a ha hab
  obtain ⟨c, hca, hcb⟩ := hthird a b
  have key : ∀ i, ∃ w' : LinearPreference X,
      w'.toWeakPreference.Strict c b ∧
        ((p i).toWeakPreference.Strict a b ↔ w'.toWeakPreference.Strict a b) ∧
        (i = i' → w'.toWeakPreference.Strict a c) := by
    intro i
    by_cases hi : i = i'
    · subst hi
      refine ⟨(p i).insertBelow a c, ?_, ?_, fun _ => ?_⟩
      · exact ((p i).insertBelow_strict_below (Ne.symm hcb)).mpr hab
      · exact ((p i).insertBelow_strict_iff (Ne.symm hca) (Ne.symm hcb)).symm
      · exact (p i).insertBelow_strict_self (Ne.symm hca)
    · refine ⟨(p i).moveToTop c, ?_, ?_, fun h => absurd h hi⟩
      · exact (p i).moveToTop_strict_top (Ne.symm hcb)
      · exact ((p i).moveToTop_strict_iff (Ne.symm hca) (Ne.symm hcb)).symm
  let p' : Profile X N := fun i => Classical.choose (key i)
  have h1 : ∀ i, (p' i).toWeakPreference.Strict c b :=
    fun i => (Classical.choose_spec (key i)).1
  have h2 : ∀ i, (p i).toWeakPreference.Strict a b ↔ (p' i).toWeakPreference.Strict a b :=
    fun i => (Classical.choose_spec (key i)).2.1
  have h3 : (p' i').toWeakPreference.Strict a c :=
    (Classical.choose_spec (key i')).2.2 rfl
  have hac' : (F p').Strict a c := hstep4 p' a c ha hcb h3
  have hcb' : (F p').Strict c b := hPar c b p' h1
  exact (aux_iia_pair_transfer hIIA ha h2).1.mpr
    (WeakPreference.Strict.trans (F p') hac' hcb')

/-- (Internal helper, not a book item.) The book's **Step 5**, second half (printed
p. 133, the "(or `b ≻ᵢ* a` … `b ≻ a`)" clause), proof mirrored: if the pivotal
individual strictly prefers `b` to `a`, so does society. A third alternative `c`
goes immediately below `b` for the pivot and to the bottom for everyone else; Par
gives `b ≻ c` socially, Step 4 gives `c ≻ a`, and IIA carries `b ≻ a` back. -/
theorem aux_step5_bot {F : SWF X N} (hPar : Par F) (hIIA : IIA F)
    (hthird : ∀ u v : X, ∃ d : X, d ≠ u ∧ d ≠ v) {b : X} {i' : N}
    (hstep4 : ∀ (p : Profile X N) (a c : X), a ≠ b → c ≠ b →
      (p i').toWeakPreference.Strict a c → (F p).Strict a c) :
    ∀ (p : Profile X N) (a : X), a ≠ b →
      (p i').toWeakPreference.Strict b a → (F p).Strict b a := by
  classical
  intro p a ha hba
  obtain ⟨c, hca, hcb⟩ := hthird a b
  have key : ∀ i, ∃ w' : LinearPreference X,
      w'.toWeakPreference.Strict b c ∧
        ((p i).toWeakPreference.Strict b a ↔ w'.toWeakPreference.Strict b a) ∧
        (i = i' → w'.toWeakPreference.Strict c a) := by
    intro i
    by_cases hi : i = i'
    · subst hi
      refine ⟨(p i).insertBelow b c, ?_, ?_, fun _ => ?_⟩
      · exact (p i).insertBelow_strict_self (Ne.symm hcb)
      · exact ((p i).insertBelow_strict_iff (Ne.symm hcb) (Ne.symm hca)).symm
      · exact ((p i).insertBelow_strict_below (Ne.symm hca)).mpr hba
    · refine ⟨(p i).moveToBottom c, ?_, ?_, fun h => absurd h hi⟩
      · exact (p i).moveToBottom_strict_bot (Ne.symm hcb)
      · exact ((p i).moveToBottom_strict_iff (Ne.symm hcb) (Ne.symm hca)).symm
  let p' : Profile X N := fun i => Classical.choose (key i)
  have h1 : ∀ i, (p' i).toWeakPreference.Strict b c :=
    fun i => (Classical.choose_spec (key i)).1
  have h2 : ∀ i, (p i).toWeakPreference.Strict b a ↔ (p' i).toWeakPreference.Strict b a :=
    fun i => (Classical.choose_spec (key i)).2.1
  have h3 : (p' i').toWeakPreference.Strict c a :=
    (Classical.choose_spec (key i')).2.2 rfl
  have hbc' : (F p').Strict b c := hPar b c p' h1
  have hca' : (F p').Strict c a := hstep4 p' c a hcb ha h3
  exact (aux_iia_pair_transfer hIIA (Ne.symm ha) h2).1.mpr
    (WeakPreference.Strict.trans (F p') hbc' hca')

end ArrowMachinery

/-!
## Arrow's Impossibility Theorem (Lecture 9, printed p. 131)

Under the standing basic model (printed p. 129 — a set `X` of alternatives, a
**finite** set `N` of individuals each with an ordering, and an SWF `F` whose social
output is complete/reflexive/transitive), the lecture's central result is:

> **Claim.** *"If `|X| ≥ 3` and the SWF `F` satisfies conditions Par and IIA, then
> `F` is dictatorial."*

A **one-directional** implication, universally quantified over SWFs: the three
"if"-clause conditions `|X| ≥ 3`, `Par`, and `IIA` force `F` to be dictatorial.

### The four ingredients, and where each honestly lives (see ledger `L09-C1`)

Right after the Claim the book names *"the four ingredients of the theorem: Par, IIA,
Transitivity (of the social preferences) and `|X| ≥ 3`."* The rendering places each
honestly:

* **Par** and **IIA** are the premises `hPar : Par F`, `hIIA : IIA F` — the Claim's
  own "if"-clause.
* **`|X| ≥ 3`** is `hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c` — three *distinct*
  alternatives. `X` is **not** assumed finite (the book imposes no cardinality bound
  but `≥ 3`), so this is an existential, **not** `3 ≤ Nat.card X` (which is `0`, hence
  false, for infinite `X`) and with **no** `[Finite X]`/`[Fintype X]` instance
  (CLAUDE.md §2.5, §7 red 6).
* **Transitivity of the social preference** (with completeness and reflexivity) is the
  fourth ingredient but is **not** in the Claim's sentence: it comes from the
  definition of an SWF, whose social output is a `WeakPreference X` (complete,
  reflexive, transitive — Note 4, p. 129). So it is supplied by the *type* of `F`
  (`SWF X N`), not laundered into the premises — the faithful home the book gives it
  (majority rule shows that dropping transitivity breaks the theorem).
* **`N` finite** is the standing `[Finite N]` of the basic model (printed p. 129) —
  the book's "`N` a finite set". No `Nonempty N` is added (the book states none; the
  empty-`N` corner needs no premise, as `Par` is unsatisfiable there).
-/

/-- **Arrow's Impossibility Theorem** (Lecture 9, printed p. 131; the book labels it a
"Claim"): on a basic model with a **finite** set of individuals `N`, every social
welfare function `F` that satisfies Par and IIA over a set of **at least three**
alternatives is **dictatorial**.

The hypotheses are exactly the Claim's: `hX` — at least three distinct alternatives
(`|X| ≥ 3`, stated existentially because `X` is not assumed finite); `hPar : Par F`;
`hIIA : IIA F`. The social order's transitivity/completeness/reflexivity — the fourth
"ingredient" the book names — is supplied by the SWF codomain type `WeakPreference X`
(Note 4), not by an added premise; `[Finite N]` is the basic model's standing "`N`
finite". No condition is placed on `X` beyond `|X| ≥ 3`, and no order/finiteness
typeclass on `X`. See the section docstring and ledger `L09-C1`. -/
theorem arrow_impossibility {X N : Type*} [Finite N] (F : SWF X N)
    (hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c) (hPar : Par F) (hIIA : IIA F) :
    Dictatorial F := by
  classical
  obtain ⟨v₁, v₂, v₃, h12, h13, h23⟩ := hX
  rcases isEmpty_or_nonempty N with hN | hN
  · -- no individuals: Par at the (empty-antecedent) diagonal is already
    -- contradictory, so this case cannot arise
    haveI := hN
    exact absurd (hPar v₁ v₁ (fun i => isEmptyElim i) fun i => isEmptyElim i)
      (WeakPreference.Strict.irrefl _ v₁)
  · rcases isEmpty_or_nonempty (LinearPreference X) with hL | hL
    · -- no ordering on `X` exists at all: there are no profiles, so any
      -- individual is vacuously a dictator
      obtain ⟨i₀⟩ := hN
      exact ⟨i₀, fun p => (hL.false (p i₀)).elim⟩
    · obtain ⟨w₀⟩ := hL
      -- the real case: fix `b := v₁`, find the pivotal individual, run Steps 4–5
      have hthird : ∀ u v : X, ∃ d : X, d ≠ u ∧ d ≠ v := aux_exists_third h12 h13 h23
      obtain ⟨i', S, hnS, hworst, hbest⟩ :=
        aux_step3_pivot hPar hIIA (Ne.symm h12) hthird w₀
      have hstep4 := aux_step4 hIIA hnS hworst hbest
      have h5t := aux_step5_top hPar hIIA hthird hstep4
      have h5b := aux_step5_bot hPar hIIA hthird hstep4
      -- the pivot's strict preference always prevails socially …
      have hkey : ∀ (p : Profile X N) (x y : X),
          (p i').toWeakPreference.Strict x y → (F p).Strict x y := by
        intro p x y hxy
        by_cases hyb : y = v₁
        · rw [hyb] at hxy ⊢
          have hx : x ≠ v₁ := by
            intro hxeq
            rw [hxeq] at hxy
            exact WeakPreference.Strict.irrefl _ v₁ hxy
          exact h5t p x hx hxy
        · by_cases hxb : x = v₁
          · rw [hxb] at hxy ⊢
            exact h5b p y hyb hxy
          · exact hstep4 p x y hxb hyb hxy
      -- … and conversely, by totality of the pivot's ordering
      refine ⟨i', fun p x y => ⟨fun hs => ?_, hkey p x y⟩⟩
      have hxy : x ≠ y := by
        intro heq
        rw [heq] at hs
        exact WeakPreference.Strict.irrefl _ y hs
      rcases LinearPreference.strict_total (p i') hxy with h | h
      · exact h
      · exact absurd (hkey p y x h) (WeakPreference.Strict.asymm _ hs)

end Rubinstein.Lecture09
