/-
Lecture 9 — Social Choice: independence of Arrow's four ingredients.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 9 "Social Choice", printed p. 131 (PDF p. 141),
§ "Arrow's Impossibility Theorem" — the paragraph immediately after the Claim,
before the proof. It draws on two earlier passages: the aggregation **Examples** of
printed p. 130 (the *anti-dictator*, Example 4) and the **Paradox of Voting** of
printed p. 128 (the pairwise *majority rule* and its Condorcet cycle).

The book gives one witness per ingredient:

* **Par** — the *anti-dictator* SWF (satisfies IIA but not Par) — formalized here;
* **IIA** — the *Borda rule* (satisfies Par but not IIA) — the book itself defers
  this "(see Problem 1)", so it is a Problem-Set-9 target, **not** rendered here;

So this file contains sub-parts (i) and (iv). It introduces the two witness
constructions the book names — the anti-dictator SWF (`antiDictator`) and the
pairwise majority relation (`majorityRel`) — as first-class definitions (CLAUDE.md
§2.2), and reuses the Lecture-9 vocabulary from `SocialChoice.lean` / `Arrow.lean`
(`SWF`, `Profile`, `LinearPreference`, `Par`, `IIA`, `Dictatorial`) and the Lecture-1
preference relation `WeakPreference` with its induced strict part
`WeakPreference.Strict`; the dependency runs one way (CLAUDE.md §3.3).

Import narrowly (CLAUDE.md §3.4): add the specific `Mathlib.*` modules each item
needs — never a bare `import Mathlib`.
-/

import Rubinstein.Lecture09.Arrow
import Mathlib.Data.Set.Card

namespace Rubinstein.Lecture09

open Rubinstein.Lecture01

variable {X N : Type*}

/-!
## The anti-dictator SWF (Lecture 9, Example 4, printed p. 130)

Fix a distinguished individual `i₀`. The *anti-dictator* SWF assigns to every profile
the social preference relation that is the **converse (flip)** of `i₀`'s ordering:
`x` is socially at least as good as `y` exactly when `i₀` ranks `y` at least as good
as `x`. So the weak social relation is `x ≽_soc y :⟺ y ≽ᵢ₀ x`, and its induced strict
part is `x ≻_soc y ⟺ y ≻ᵢ₀ x` — precisely the book's Example 4.

### Well-definedness (why this is a genuine SWF, no deferred proof)

An SWF must output a `WeakPreference X` (complete, reflexive, transitive — Note 4,
p. 129). The converse of a `WeakPreference` is again a `WeakPreference`: reflexivity
is symmetric in the two arguments, completeness of the flip is completeness with the
pair swapped, and transitivity of the flip is transitivity with the chain reversed.
All three proof fields are discharged directly from `i₀`'s ordering `p i₀` — there is
nothing to defer, so this is a **proof-complete definition**, not a claim.

This construction needs **no** finiteness of `N` and imposes **no** typeclass on `X`;
`N` is inhabited by the parameter `i₀`. See ledger `L09-C2`.
-/

/-- **The anti-dictator SWF** (Lecture 9, Example 4, printed p. 130): for a fixed
individual `i₀`, the social welfare function whose output on every profile `p` is the
**converse** of `i₀`'s ordering — `x` is socially at least as good as `y`
(`(antiDictator i₀ p).rel x y`) exactly when `i₀` ranks `y` at least as good as `x`
(`(p i₀).rel y x`). Its induced strict social preference is `x ≻_soc y ⟺ y ≻ᵢ₀ x`.

The output is a genuine `WeakPreference X` because the converse of a complete,
reflexive, transitive relation is again complete, reflexive and transitive — so the
three fields are discharged directly from `i₀`'s ordering, with no deferred proof.
Carries no typeclass on `X` and no finiteness of `N` (`N` is inhabited by `i₀`). See
the section docstring and ledger `L09-C2`. -/
def antiDictator (i₀ : N) : SWF X N := fun p =>
  { rel := fun x y => (p i₀).toWeakPreference.rel y x
    refl := fun x => (p i₀).toWeakPreference.refl x
    complete := fun x y hxy => (p i₀).toWeakPreference.complete y x (Ne.symm hxy)
    trans := fun x y z hxy hyz => (p i₀).toWeakPreference.trans z y x hyz hxy }

/--
## The pairwise majority rule (Lecture 9, Paradox of Voting, printed p. 128)


The **pairwise (Condorcet) majority rule**: `x` is socially at least as good as `y`
iff at least as many individuals strictly prefer `x` to `y` as strictly prefer `y` to
`x`. Writing `#{i : x ≻ᵢ y}` for the number of individuals whose ordering ranks `x`
strictly above `y`, the weak social relation is

  `x ≽_soc y :⟺ #{i : y ≻ᵢ x} ≤ #{i : x ≻ᵢ y}`,

and its induced strict part is `x ≻_soc y ⟺ #{i : y ≻ᵢ x} < #{i : x ≻ᵢ y}` (a strict
majority). This is the rule the Paradox-of-Voting passage names "the majority rule"
(the pairwise rule), **not** Example 2 of p. 130 (the count victories rule, whose
comparison of `x` and `y` depends on their contests against *all* other alternatives
and so fails IIA).

### Modeling notes

* For `|X| = 2` transitivity holds trivially, and then it *is* an SWF (sub-part (iv)).

See ledger `L09-C2`. -/
def majorityRel (p : Profile X N) (x y : X) : Prop :=
  {i : N | (p i).toWeakPreference.Strict y x}.ncard ≤
    {i : N | (p i).toWeakPreference.Strict x y}.ncard

/-!
## Proof-internal machinery for the witnesses

Everything from here to the theorems below is proof-internal scaffolding (the
prover's lane, CLAUDE.md §2.10): a base strict ordering on the arbitrary carrier
`X` (from the well-ordering theorem), the Condorcet "`x ≻ y ≻ z` on top" ordering,
and the packaging of the majority rule as a genuine `SWF` for
`|X| = 2` used by (iv). None is a book item and none is registered in the ledger.
-/

/-- (Internal helper, not a book item.) A `LinearOrder` on `X` induces a
`LinearPreference X`: the weak relation is `≤`, and `no_indiff` is exactly the
`LinearOrder`'s antisymmetry. -/
noncomputable def LinearPreference.ofLinearOrder [LinearOrder X] : LinearPreference X where
  toWeakPreference :=
    { rel := fun x y => x ≤ y
      refl := le_refl
      complete := fun x y _ => le_total x y
      trans := fun _ _ _ h1 h2 => le_trans h1 h2 }
  no_indiff := fun _ _ hxy h => hxy (le_antisymm h.1 h.2)

/-- (Internal helper, not a book item.) Every type carries a `LinearPreference`
(a strict ordering of `X`), by the well-ordering theorem — the base ordering out of
which the witness profiles below are built. -/
theorem exists_linearPreference : Nonempty (LinearPreference X) := by
  letI : LinearOrder X := IsWellOrder.linearOrder (WellOrderingRel (α := X))
  exact ⟨LinearPreference.ofLinearOrder⟩

/-- (Internal helper, not a book item.) The ordering with `x`, `y`, `z` re-seated on
top in that strict order (`x ≻ y ≻ z`), everything else kept below. -/
noncomputable def topThree (w₀ : LinearPreference X) (x y z : X) : LinearPreference X :=
  ((w₀.moveToTop z).moveToTop y).moveToTop x

/-- (Internal helper, not a book item.) In `topThree w₀ x y z`, the top element `x`
strictly beats the middle element `y`. -/
theorem topThree_top_beats_mid (w₀ : LinearPreference X) {x y z : X} (hyx : y ≠ x) :
    (topThree w₀ x y z).toWeakPreference.Strict x y := by
  unfold topThree
  exact LinearPreference.moveToTop_strict_top _ hyx

/-- (Internal helper, not a book item.) In `topThree w₀ x y z`, the top element `x`
strictly beats the bottom element `z`. -/
theorem topThree_top_beats_bot (w₀ : LinearPreference X) {x y z : X} (hzx : z ≠ x) :
    (topThree w₀ x y z).toWeakPreference.Strict x z := by
  unfold topThree
  exact LinearPreference.moveToTop_strict_top _ hzx

/-- (Internal helper, not a book item.) In `topThree w₀ x y z`, the middle element
`y` strictly beats the bottom element `z`. -/
theorem topThree_mid_beats_bot (w₀ : LinearPreference X) {x y z : X}
    (hyx : y ≠ x) (hzx : z ≠ x) (hzy : z ≠ y) :
    (topThree w₀ x y z).toWeakPreference.Strict y z := by
  unfold topThree
  rw [LinearPreference.moveToTop_strict_iff _ hyx hzx]
  exact LinearPreference.moveToTop_strict_top _ hzy

/-- (Internal helper, not a book item.) The pairwise majority relation is always
reflexive: `x ≽_soc x` holds because both vote counts are equal (`0 ≤ 0`). -/
theorem majorityRel_refl (p : Profile X N) (x : X) : majorityRel p x x := le_refl _

/-- (Internal helper, not a book item.) The pairwise majority relation is always
complete: `x ≽_soc y ∨ y ≽_soc x` is totality of `≤` on the two vote counts. -/
theorem majorityRel_complete (p : Profile X N) (x y : X) :
    majorityRel p x y ∨ majorityRel p y x := le_total _ _

/-- (Internal helper, not a book item.) For `|X| = 2` the pairwise majority relation
is transitive: among any `x, y, z ∈ {a, b}` two must coincide, and each coincidence
collapses the goal to a hypothesis or to reflexivity. -/
theorem majorityRel_trans_of_card_two {a b : X} (ha2 : ∀ x : X, x = a ∨ x = b)
    (p : Profile X N) (x y z : X)
    (hxy : majorityRel p x y) (hyz : majorityRel p y z) : majorityRel p x z := by
  have key : x = y ∨ y = z ∨ x = z := by
    rcases ha2 x with hx | hx <;> rcases ha2 y with hy | hy <;> rcases ha2 z with hz | hz <;>
      first
      | exact Or.inl (hx.trans hy.symm)
      | exact Or.inr (Or.inl (hy.trans hz.symm))
      | exact Or.inr (Or.inr (hx.trans hz.symm))
  rcases key with h | h | h
  · rw [← h] at hyz; exact hyz
  · rw [← h]; exact hxy
  · rw [h]; exact majorityRel_refl p z

/-- (Internal helper, not a book item.) The pairwise majority rule packaged as a
genuine `SWF` for `|X| = 2`: its social output `majorityRel p` is reflexive,
complete, and (by `majorityRel_trans_of_card_two`) transitive, hence a
`WeakPreference X`. This is the witness `F` of (iv). It needs **no** finiteness of
`N` (the finiteness the theorem carries is consumed only by the vote counting). -/
noncomputable def majoritySWF {a b : X} (ha2 : ∀ x : X, x = a ∨ x = b) : SWF X N :=
  fun p =>
    { rel := majorityRel p
      refl := majorityRel_refl p
      complete := fun x y _ => majorityRel_complete p x y
      trans := fun x y z => majorityRel_trans_of_card_two ha2 p x y z }

/-!
## (i) Par is an independent ingredient — the anti-dictator (printed p. 131)

Under the book's independence framing, dropping Par while **keeping** IIA,
transitivity and `|X| ≥ 3` fails to force dictatorship: the anti-dictator `F` is a
nondictatorial SWF that satisfies IIA (and, being an `SWF`, has a transitive social
output) but violates Par. So `Par` cannot be omitted from Arrow's Claim.

The three asserted properties are exactly the book's description of the witness (the
framing sentence supplies "nondictatorial", the bullet supplies "satisfies IIA but
not Par"):

* `IIA (antiDictator i₀)` — the social `x`-vs-`y` comparison depends only on `i₀`'s
  ranking of `x` vs `y` (via its converse), so it is IIA;
* `¬ Dictatorial (antiDictator i₀)` — no individual's ordering is the social ranking
  on every profile (on a profile where everyone strictly prefers `a` to `b`, society
  strictly prefers `b` to `a`, disagreeing with each individual);
* `¬ Par (antiDictator i₀)` — on that same profile Par would require `a ≻_soc b`,
  whereas the anti-dictator gives `b ≻_soc a`.

### Faithfulness note on `|X| ≥ 3` (see ledger `L09-C2`)

`hX : |X| ≥ 3` is the book's **kept** ingredient for the Par-drop case, rendered
exactly as in Arrow (`arrow_impossibility`) — three distinct alternatives, stated
existentially because `X` is not assumed finite. The witness's nondictatoriality and
Par-violation in fact consume only `|X| ≥ 2` (two distinct alternatives suffice to
build a strict individual preference); the extra strength is the book's ambient
setting and stays (an unused book hypothesis is faithful, not dropped — playbook D2).
No `[Finite N]` is imposed: the anti-dictator's independence holds for any inhabited
`N`, a faithful generalization consistent with the finiteness-free `Par` / `IIA`
(playbook A3).
-/

/-- **(i) Independence of Par** (Lecture 9, printed p. 131): the anti-dictator SWF
witnesses that Par cannot be dropped from Arrow's Claim. For any distinguished
individual `i₀` and any set of at least three alternatives, `antiDictator i₀` is a
**nondictatorial** SWF that **satisfies IIA** (its social output is transitive by
construction) but **violates Par**.

The hypothesis `hX` is Arrow's own `|X| ≥ 3` — the ingredient kept when Par is
dropped — stated existentially (three distinct alternatives) because `X` is not
assumed finite. See the section docstring and ledger `L09-C2`. -/
theorem antiDictator_witnesses_Par_independence (i₀ : N)
    (hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    IIA (antiDictator (X := X) i₀) ∧ ¬ Dictatorial (antiDictator (X := X) i₀) ∧
      ¬ Par (antiDictator (X := X) i₀) := by
  refine ⟨?_, ?_, ?_⟩
  · -- IIA: the social `x`-vs-`y` relation is `i₀`'s flipped `y`-vs-`x` relation,
    -- which (as `w.rel y x ↔ ¬ w.Strict x y`) depends only on `i₀`'s strict ranking
    -- of the pair — exactly what the IIA antecedent fixes.
    intro x y p p' h
    change (p i₀).toWeakPreference.rel y x ↔ (p' i₀).toWeakPreference.rel y x
    constructor
    · intro hr
      exact aux_rel_of_not_strict _ (fun hs' => ((h i₀).mpr hs').2 hr)
    · intro hr
      exact aux_rel_of_not_strict _ (fun hs => ((h i₀).mp hs).2 hr)
  · -- ¬ Dictatorial: on a constant profile with a strict pair, society's strict
    -- order is the flip of every individual's, so no individual dictates.
    rintro ⟨i, hi⟩
    obtain ⟨w⟩ := exists_linearPreference (X := X)
    obtain ⟨a, b, _c, hab, _, _⟩ := hX
    rcases w.strict_total hab with hsab | hsba
    · exact WeakPreference.Strict.asymm _ hsab ((hi (fun _ => w) a b).mpr hsab)
    · exact WeakPreference.Strict.asymm _ hsba ((hi (fun _ => w) b a).mpr hsba)
  · -- ¬ Par: on that same constant profile Par would force `a ≻_soc b`, but the
    -- anti-dictator delivers `b ≻_soc a`, contradicting asymmetry.
    intro hpar
    obtain ⟨w⟩ := exists_linearPreference (X := X)
    obtain ⟨a, b, _c, hab, _, _⟩ := hX
    rcases w.strict_total hab with hsab | hsba
    · exact WeakPreference.Strict.asymm _ hsab (hpar a b (fun _ => w) (fun _ => hsab))
    · exact WeakPreference.Strict.asymm _ hsba (hpar b a (fun _ => w) (fun _ => hsba))

/-!
## (iv) `|X| ≥ 3` is an independent ingredient — majority on two alternatives (printed p. 131)

The claim is rendered as the **existence** of such an SWF, exactly the book's
independence assertion ("we present an example of a nondictatorial SWF"). Transitivity
of the social order — the third kept ingredient — is carried by the witness's type
`SWF X N` (whose codomain `WeakPreference X` is transitive by Note 4), so it is not an
added premise. The witness supplied at the proof stage is the majority rule
(`majorityRel`, packaged as a `WeakPreference` via the `|X| = 2` transitivity).

### Faithfulness / non-vacuity note (see ledger `L09-C2`)

`hX2 : |X| = 2` is stated exactly (two distinct alternatives that exhaust `X`),
paralleling Arrow's existential `|X| ≥ 3`. The `|X| = 2` hypothesis
is load-bearing, not decorative: by Arrow (`arrow_impossibility`) the very same
conclusion `∃ F, Par F ∧ IIA F ∧ ¬ Dictatorial F` is **false** for `|X| ≥ 3`.
-/

/-- **(iv) Independence of `|X| ≥ 3`** (Lecture 9, printed p. 131): for exactly two
alternatives and at least two individuals there **exists** a nondictatorial social
welfare function satisfying Par and IIA — so `|X| ≥ 3` cannot be dropped from Arrow's
Claim. Transitivity of the social order (the third kept ingredient) is carried by the
witness's type `SWF X N`; the witness supplied at the proof stage is the pairwise
majority rule (`majorityRel`), which for `|X| = 2` induces a trivially transitive
relation.

`hX2` states `|X| = 2` (two distinct alternatives exhausting `X`); `[Finite N]` is the
model's standing finiteness (consumed by vote-counting). By contrast, for `|X| ≥ 3` this
existence statement is false (Arrow's Claim). See the section docstring and ledger `L09-C2`.

**Added condition, stated openly:** `hN2`, two distinct individuals. It is ours, not the
book's; `no_nondictatorial_SWF_at_one_individual` below is the statement's failure at one
individual. Ledger `L09-C2`, the `hN2` row, paired with the book-literal record
`exists_nondictatorial_SWF_of_card_two_book` (ledger `L09-C2(iv)-book`). -/
theorem exists_nondictatorial_SWF_of_card_two [Finite N]
    (hX2 : ∃ a b : X, a ≠ b ∧ ∀ x : X, x = a ∨ x = b)
    (hN2 : ∃ i j : N, i ≠ j) :
    ∃ F : SWF X N, Par F ∧ IIA F ∧ ¬ Dictatorial F := by
  classical
  obtain ⟨a, b, hab, ha2⟩ := hX2
  obtain ⟨i0, j0, hij0⟩ := hN2
  haveI : Nonempty N := ⟨i0⟩
  obtain ⟨w₀⟩ := exists_linearPreference (X := X)
  -- The witness is the majority rule, a genuine SWF for `|X| = 2`.
  refine ⟨majoritySWF (N := N) ha2, ?_, ?_, ?_⟩
  · -- Par: if everyone strictly prefers `x` to `y`, the `x`-side vote set is all of
    -- `N` (positive count) and the `y`-side set is empty, so society strictly
    -- prefers `x` to `y`.
    intro x y p hall
    refine ⟨?_, ?_⟩
    · change majorityRel p x y
      unfold majorityRel
      have hempty : {i : N | (p i).toWeakPreference.Strict y x} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        exact fun i hi => WeakPreference.Strict.asymm _ (hall i) hi
      rw [hempty, Set.ncard_empty]
      exact Nat.zero_le _
    · change ¬ majorityRel p y x
      unfold majorityRel
      have huniv : {i : N | (p i).toWeakPreference.Strict x y} = Set.univ :=
        Set.eq_univ_of_forall hall
      have hempty : {i : N | (p i).toWeakPreference.Strict y x} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        exact fun i hi => WeakPreference.Strict.asymm _ (hall i) hi
      rw [huniv, hempty, Set.ncard_empty, Set.ncard_univ]
      exact Nat.not_le.mpr Nat.card_pos
  · -- IIA: the two vote-count sets for the pair `(x, y)` depend only on the
    -- individuals' strict rankings of `x, y` (the reverse pair `(y, x)` via
    -- `strict_iff_not_strict`), which the antecedent fixes.
    intro x y p p' h
    change majorityRel p x y ↔ majorityRel p' x y
    by_cases hxy : x = y
    · subst hxy
      exact iff_of_true (majorityRel_refl p x) (majorityRel_refl p' x)
    · have hrev : ∀ i, (p i).toWeakPreference.Strict y x ↔ (p' i).toWeakPreference.Strict y x := by
        intro i
        rw [LinearPreference.strict_iff_not_strict (p i) hxy,
          LinearPreference.strict_iff_not_strict (p' i) hxy]
        exact not_congr (h i)
      have hset1 : {i : N | (p i).toWeakPreference.Strict x y} =
          {i : N | (p' i).toWeakPreference.Strict x y} := by
        ext i; exact h i
      have hset2 : {i : N | (p i).toWeakPreference.Strict y x} =
          {i : N | (p' i).toWeakPreference.Strict y x} := by
        ext i; exact hrev i
      unfold majorityRel
      rw [hset1, hset2]
  · -- ¬ Dictatorial: for a candidate dictator `i`, take `j ≠ i` and the profile where
    -- `i` alone ranks `a ≻ b` while everyone else ranks `b ≻ a`. Then the `b`-vs-`a`
    -- majority holds (a tie kept as `b ≽ a`), so society does *not* strictly prefer
    -- `a` to `b`, whereas `i` does — the dictator biconditional fails.
    rintro ⟨i, hi⟩
    have hj : ∃ j : N, j ≠ i := by
      by_cases hi0 : i = i0
      · exact ⟨j0, fun h => hij0 (hi0 ▸ h.symm)⟩
      · exact ⟨i0, fun h => hi0 h.symm⟩
    obtain ⟨j, hji⟩ := hj
    have hwab : (w₀.moveToTop a).toWeakPreference.Strict a b :=
      w₀.moveToTop_strict_top (Ne.symm hab)
    have hwba : (w₀.moveToTop b).toWeakPreference.Strict b a :=
      w₀.moveToTop_strict_top hab
    set pI : Profile X N := fun k => if k = i then w₀.moveToTop a else w₀.moveToTop b with hpI
    have hpI_i : pI i = w₀.moveToTop a := by rw [hpI]; simp only [if_pos]
    have hpI_k : ∀ k, k ≠ i → pI k = w₀.moveToTop b := by
      intro k hk; rw [hpI]; simp only [if_neg hk]
    have hset_ab : {k : N | (pI k).toWeakPreference.Strict a b} = {i} := by
      ext k
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro hk
        by_contra hki
        rw [hpI_k k hki] at hk
        exact (WeakPreference.Strict.asymm _ hwba) hk
      · intro hk
        subst hk
        rw [hpI_i]; exact hwab
    have hj_mem : j ∈ {k : N | (pI k).toWeakPreference.Strict b a} := by
      simp only [Set.mem_setOf_eq]
      rw [hpI_k j hji]; exact hwba
    have hmaj_ba : majorityRel pI b a := by
      unfold majorityRel
      rw [hset_ab, Set.ncard_singleton]
      exact (Set.ncard_pos).mpr ⟨j, hj_mem⟩
    have hpii : (pI i).toWeakPreference.Strict a b := by rw [hpI_i]; exact hwab
    have hsoc : (majoritySWF (N := N) ha2 pI).Strict a b := (hi pI a b).mpr hpii
    exact hsoc.2 hmaj_ba

/-- (Internal helper, not a book item.) With a single individual, Par alone makes the SWF
dictatorial, with the individual `0` as dictator. -/
theorem aux_par_dictatorial_at_one_individual (F : SWF X (Fin 1)) (hP : Par F) :
    Dictatorial F := by
  refine ⟨0, fun p x y => ⟨fun h => ?_, fun h => hP x y p (Fin.forall_fin_one.mpr h)⟩⟩
  have hxy : x ≠ y := fun e => WeakPreference.Strict.irrefl (F p) x (e ▸ h)
  by_contra hn
  have hyx : (F p).Strict y x :=
    hP y x p (Fin.forall_fin_one.mpr ((p 0).strict_of_not_strict hxy hn))
  exact WeakPreference.Strict.asymm (F p) h hyx

/-- **Sub-part (iv) fails at one individual** (Lecture 9, printed p. 131; the printed
bullet is transcribed at ledger `L09-C2(iv)-book`): with a single individual, no social
welfare function satisfies Par and IIA and is nondictatorial. Ledger `L09-C2`. -/
theorem no_nondictatorial_SWF_at_one_individual :
    ¬ ∃ F : SWF X (Fin 1), Par F ∧ IIA F ∧ ¬ Dictatorial F := by
  rintro ⟨F, hP, -, hD⟩
  exact hD (aux_par_dictatorial_at_one_individual F hP)

/-!
## The printed bullet — the book-literal record `L09-C2(iv)-book`

The printed bullet is transcribed, with its page, in the ledger entry `L09-C2(iv)-book`
(`ledger/book-reference/Lecture09.md`), which also carries the vocabulary test that puts this
record in the ordinary shape. `exists_nondictatorial_SWF_of_card_two` above is the corrected
self-set target paired with that record.
-/

/-- **Sub-part (iv) — the book-literal record** (Lecture 9, printed p. 131; ledger
`L09-C2(iv)-book`). This is `exists_nondictatorial_SWF_of_card_two` above with the premise
`hN2` **removed**, because that premise is ours and not the book's (ledger `L09-C2`, its
`hN2` row). `N` is left a finite set of individuals, its number bounded nowhere. Every other
rendering call is that entry's. -/
theorem exists_nondictatorial_SWF_of_card_two_book [Finite N]
    (hX2 : ∃ a b : X, a ≠ b ∧ ∀ x : X, x = a ∨ x = b) :
    ∃ F : SWF X N, Par F ∧ IIA F ∧ ¬ Dictatorial F := by
  sorry

end Rubinstein.Lecture09
