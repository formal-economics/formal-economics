/-
Kahneman & Tversky (1979), "Prospect Theory: An Analysis of Decision under Risk" — full
reference in `papers/README.md`. Section 2 ("Critique"), subsection *The Isolation Effect*,
printed pp. 271–272: Problem 10's two-stage game, its options in terms of final outcomes and
probabilities, and the supposition that choices between prospects are determined solely by the
probabilities of final states (catalogue item `KT79-25`).
-/

import Papers.KahnemanTversky1979.SubstitutionAxiom

namespace Papers.KahnemanTversky1979

variable {X : Type*}

/-! ### Two-stage prospects, offered prospects, and the supposition

The printed text these declarations render is transcribed at one host: the entry `KT79-25` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `— (definiens) —` rows of these
declarations (CLAUDE.md §2.10, the durable-prose contract, rule 1). -/

/-- **An option of a two-stage game** (catalogue item `KT79-25`): in the first stage, the
probability `1 - advance` to end the game without winning anything and the probability `advance`
to move into the second stage, where the prospect `second` is played.

**The election this rendering makes is disclosed in full at the entry `KT79-25` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `TwoStageProspect` `— (definiens) —` row.**
Written out in full: an option is the probability of reaching the second stage together with the
prospect played there, the choice being made before the game starts. The reading not taken is
separated from this one at that row. -/
structure TwoStageProspect (X : Type*) where
  /-- The probability to move into the second stage. -/
  advance : ℝ
  /-- That probability is nonnegative. -/
  advance_nonneg : 0 ≤ advance
  /-- That probability is at most `1`. -/
  advance_le_one : advance ≤ 1
  /-- The prospect played in the second stage. -/
  second : Prospect X

/-- **A two-stage option in terms of final outcomes and probabilities** (catalogue item
`KT79-25`).

**The election this rendering makes is disclosed in full at the entry `KT79-25` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `TwoStageProspect.finalOutcomes`
`— (definiens) —` row.** Written out in full: the option is the mixture `(A, p)` of the prospect
`A` played in the second stage with the probability `p` of reaching it, `Prospect.mixture`
(registered at the entry `KT79-05`), reused unchanged. The reading not taken is separated from
this one at that row. -/
noncomputable def TwoStageProspect.finalOutcomes [Zero X] (G : TwoStageProspect X) :
    Prospect X :=
  G.second.mixture G.advance G.advance_nonneg G.advance_le_one

/-- **A prospect as offered in a choice problem** (catalogue item `KT79-25`): in the standard
formulation, a prospect; in the sequential formulation, an option of a two-stage game. -/
inductive OfferedProspect (X : Type*)
  /-- A prospect offered in the standard formulation. -/
  | standard (P : Prospect X)
  /-- An option of a two-stage game, offered in the sequential formulation. -/
  | sequential (G : TwoStageProspect X)

/-- **An offered prospect in terms of final outcomes and probabilities** (catalogue item
`KT79-25`): a prospect offered in the standard formulation is itself; an option of a two-stage
game is `TwoStageProspect.finalOutcomes` of it. -/
noncomputable def OfferedProspect.finalOutcomes [Zero X] : OfferedProspect X → Prospect X
  | .standard P => P
  | .sequential G => G.finalOutcomes

/-- **The supposition that choices between prospects are determined solely by the probabilities
of final states** (catalogue item `KT79-25`), of a preference `prefers` between options of any
type `O`, `prefers a b` reading *`a` is preferred to `b`*, each option `a` carrying the prospect
`final a` of its final states.

**The election this rendering makes is disclosed in full at the entry `KT79-25` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `ChoiceDeterminedByFinalStates`
`— (definiens) —` row.** Written out in full: whenever `a` and `a'` give every final state the same
probability, and so do `b` and `b'`, `a` is preferred to `b` exactly when `a'` is preferred to
`b'`; the probability of a final state is `Prospect.chance` (registered at the entry `KT79-05`).
The readings not taken are separated from this one at that row. -/
def ChoiceDeterminedByFinalStates {O : Type*} (final : O → Prospect X)
    (prefers : O → O → Prop) : Prop :=
  ∀ a b a' b' : O, (∀ z, (final a).chance z = (final a').chance z) →
    (∀ z, (final b).chance z = (final b').chance z) → (prefers a b ↔ prefers a' b')

/-! ### Problem 10

The printed problem these declarations render is transcribed at one host: the entry `KT79-25` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Problem10.former` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1). -/

/-- **Problem 10's option `(4,000, .80)`** (catalogue item `KT79-25`).

**The election this rendering makes is disclosed in full at the entry `KT79-25` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Problem10.former` `— (definiens) —` row**,
filed under precedent key `P-51` of `ledger/book-reference/_precedents.md`. Written out in full:
the outcomes of the problem are typed `ℝ`, amounts of money. The readings not taken — `ℕ`, an
arbitrary outcome type, and tenet (ii)'s final states — are separated from this one at that row. -/
def Problem10.former : TwoStageProspect ℝ where
  advance := 0.25
  advance_nonneg := by norm_num
  advance_le_one := by norm_num
  second := Prospect.withNull 4000 0.8 (by norm_num) (by norm_num)

/-- **Problem 10's option `(3,000)`** (catalogue item `KT79-25`). -/
def Problem10.latter : TwoStageProspect ℝ where
  advance := 0.25
  advance_nonneg := by norm_num
  advance_le_one := by norm_num
  second := Prospect.sure 3000

/-! ### What the paper states of Problem 10 -/

-- (Internal helper, not a book item.) Problem 10's option `(4,000, .80)` in terms of final
-- outcomes is Problem 4's prospect `C`, through `problem4_eq_mixture_problem3` (`KT79-05`).
private theorem aux_problem10_former_finalOutcomes :
    Problem10.former.finalOutcomes = Problem4.C := by
  simp only [TwoStageProspect.finalOutcomes, Problem10.former]
  exact problem4_eq_mixture_problem3.1.symm

-- (Internal helper, not a book item.) Problem 10's option `(3,000)` in terms of final outcomes
-- is Problem 4's prospect `D`, through `problem4_eq_mixture_problem3` (`KT79-05`).
private theorem aux_problem10_latter_finalOutcomes :
    Problem10.latter.finalOutcomes = Problem4.D := by
  simp only [TwoStageProspect.finalOutcomes, Problem10.latter]
  exact problem4_eq_mixture_problem3.2.symm

/-- **Problem 10's options give a `.25 × .80 = .20` chance to win `4000` and a `.25 × 1.0 = .25`
chance to win `3000`** (catalogue item `KT79-25`).

The printed sentence this renders is transcribed at one host: the entry `KT79-25` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
theorem problem10_chances :
    Problem10.former.finalOutcomes.chance 4000 = 0.25 * 0.80 ∧ (0.25 : ℝ) * 0.80 = 0.20 ∧
      Problem10.latter.finalOutcomes.chance 3000 = 0.25 * 1.0 ∧ (0.25 : ℝ) * 1.0 = 0.25 := by
  simp only [TwoStageProspect.finalOutcomes, Problem10.former, Problem10.latter,
    Prospect.mixture, Prospect.withNull, Prospect.sure, Prospect.chance,
    Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton]
  norm_num [Multiset.filter_singleton]

/-- **In terms of final outcomes and probabilities, Problem 10's options are Problem 4's
prospects** (catalogue item `KT79-25`).

The printed sentence this renders is transcribed at one host: the entry `KT79-25` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
theorem problem10_finalOutcomes :
    Problem10.former.finalOutcomes = Prospect.withNull 4000 0.20 (by norm_num) (by norm_num) ∧
      Problem10.latter.finalOutcomes = Prospect.withNull 3000 0.25 (by norm_num) (by norm_num) ∧
      Problem10.former.finalOutcomes = Problem4.C ∧
      Problem10.latter.finalOutcomes = Problem4.D := by
  refine ⟨?_, aux_problem10_latter_finalOutcomes, aux_problem10_former_finalOutcomes,
    aux_problem10_latter_finalOutcomes⟩
  rw [aux_problem10_former_finalOutcomes]
  simp only [Problem4.C, Prospect.withNull, Prospect.mk.injEq]
  norm_num

/-- **The reversal of the modal choices of Problems 4 and 10 violates the supposition that choices
between prospects are determined solely by the probabilities of final states** (catalogue item
`KT79-25`, entry `KT79-25(4)`).

The printed sentence this renders is transcribed at one host: the entry `KT79-25(4)` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `— (conclusion) —` row (CLAUDE.md §2.10, the
durable-prose contract, rule 1).

**The election this statement makes is disclosed in full at the entry `KT79-25(4)`** — its row of
the binder `hrev`. Written out in full: *the reversal of preferences* is the two modal choices,
each held one way only — `Problem4.D` is not preferred to `Problem4.C` offered in the standard
formulation, and `Problem10.former` is not preferred to `Problem10.latter` offered in the
sequential formulation. The readings not taken are separated from this one by the instances
written at that row. -/
theorem not_choiceDeterminedByFinalStates_of_problem4_problem10
    (prefers : OfferedProspect ℝ → OfferedProspect ℝ → Prop)
    (hrev : ¬ prefers (.standard Problem4.D) (.standard Problem4.C) ∧
      ¬ prefers (.sequential Problem10.former) (.sequential Problem10.latter)) :
    prefers (.standard Problem4.C) (.standard Problem4.D) →
      prefers (.sequential Problem10.latter) (.sequential Problem10.former) →
      ¬ ChoiceDeterminedByFinalStates OfferedProspect.finalOutcomes prefers := by
  intro h4 _ hS
  refine hrev.2 ((hS (.standard Problem4.C) (.standard Problem4.D)
    (.sequential Problem10.former) (.sequential Problem10.latter) ?_ ?_).mp h4)
  · intro _
    simp only [OfferedProspect.finalOutcomes, aux_problem10_former_finalOutcomes]
  · intro _
    simp only [OfferedProspect.finalOutcomes, aux_problem10_latter_finalOutcomes]

end Papers.KahnemanTversky1979
