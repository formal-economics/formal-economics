/-
Kahneman & Tversky (1979), "Prospect Theory: An Analysis of Decision under Risk" — full
reference in `papers/README.md`. Section 3 ("Theory"), printed pp. 274–275: the operations of
the editing phase — coding, combination, segregation, cancellation, simplification and the
detection of dominance (catalogue item `KT79-08`).
-/

import Papers.KahnemanTversky1979.IsolationEffect
import Papers.KahnemanTversky1979.SubstitutionAxiom

namespace Papers.KahnemanTversky1979

variable {X : Type*}

/-! ### Coding -/

/-- **The prospect `P`, its outcomes coded relative to the reference point `r`** (catalogue item
`KT79-08`).

The printed text this renders is transcribed at one host: the entry `KT79-08` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Prospect.code` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

Written out in full: each outcome `x` of `P` is coded as its deviation `x - r` from the reference
point, each probability kept; the outcomes are typed `ℝ`, amounts of money, under precedent key
`P-51` of `ledger/book-reference/_precedents.md`, at that entry's row of the binder
`(P : Prospect ℝ)` of `Prospect.code`. -/
def Prospect.code (P : Prospect ℝ) (r : ℝ) : Prospect ℝ where
  pairs := P.pairs.map fun q => (q.1 - r, q.2)
  prob_nonneg := by
    simp only [Multiset.mem_map]
    rintro _ ⟨q, hq, rfl⟩
    exact P.prob_nonneg q hq
  sum_prob := by
    rw [Multiset.map_map]
    exact P.sum_prob

/-- **Coded relative to the current asset position, the final states of a prospect are the
amounts it gives** (catalogue item `KT79-08`).

The printed sentence this renders is named at one host: the entry `KT79-08` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
theorem Prospect.code_integrate (P : Prospect ℝ) (w : ℝ) : (P.integrate w).code w = P := by
  cases P with
  | mk pairs h1 h2 =>
    simp only [Prospect.code, Prospect.integrate, Multiset.map_map, Function.comp_def,
      add_sub_cancel_left, Multiset.map_id']

/-! ### Combination -/

open Classical in
/-- **The prospect `P`, the probabilities of its identical outcomes combined** (catalogue item
`KT79-08`).

The printed text this renders is transcribed at one host: the entry `KT79-08` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Prospect.combine` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

Written out in full: `P.combine` holds, for each outcome that some pair of `P` carries, exactly
one pair — that outcome, with its chance in `P` (`Prospect.chance`, registered at the entry
`KT79-05`). -/
noncomputable def Prospect.combine (P : Prospect X) : Prospect X where
  pairs := (P.pairs.map Prod.fst).dedup.map fun x => (x, P.chance x)
  prob_nonneg := by
    simp only [Multiset.mem_map]
    rintro _ ⟨x, -, rfl⟩
    exact Multiset.sum_nonneg fun r hr => by
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hr
      exact P.prob_nonneg q (Multiset.mem_of_mem_filter hq)
  sum_prob := by
    have hite : ∀ x : X, P.chance x =
        (P.pairs.map fun q => if q.1 = x then q.2 else 0).sum := by
      intro x
      unfold Prospect.chance
      induction P.pairs using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        by_cases h : a.1 = x
        · simp [h, ih]
        · simp [h, ih]
    simp only [Multiset.map_map, Function.comp_def, hite]
    rw [Multiset.sum_map_sum_map, ← P.sum_prob]
    congr 1
    apply Multiset.map_congr rfl
    intro q hq
    have hmem : q.1 ∈ (P.pairs.map Prod.fst).toFinset :=
      Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hq)
    have h := Finset.sum_ite_eq (P.pairs.map Prod.fst).toFinset q.1 (fun _ => q.2)
    simp only [hmem, if_true] at h
    exact h

/-- **The prospect the printed example of combination reduces** (catalogue item `KT79-08`).

The printed list this renders is named at one host: the entry `KT79-08` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `combinationExample` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

Written out in full: the printed pairs, with the null outcome the printed list omits restored as
one pair `(0, 0.5)`, carrying the probability the printed pairs leave. -/
def combinationExample : Prospect ℝ where
  pairs := {(200, 0.25), (200, 0.25), (0, 0.5)}
  prob_nonneg := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro q (rfl | rfl | rfl) <;> norm_num
  sum_prob := by norm_num

/-- **The printed example of combination** (catalogue item `KT79-08`).

The printed sentence this renders is named at one host: the entry `KT79-08` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
theorem combinationExample_combine :
    combinationExample.combine = Prospect.withNull 200 0.5 (by norm_num) (by norm_num) := by
  classical
  simp only [Prospect.combine, Prospect.withNull, combinationExample, Prospect.chance,
    Prospect.mk.injEq, Multiset.insert_eq_cons]
  rw [show (Multiset.map Prod.fst ((200, (0.25 : ℝ)) ::ₘ (200, 0.25) ::ₘ {((0 : ℝ), (0.5 : ℝ))}))
      = (200 : ℝ) ::ₘ 200 ::ₘ {0} by simp]
  rw [Multiset.dedup_cons_of_mem (by simp), Multiset.dedup_cons_of_notMem (by norm_num)]
  simp [Multiset.filter_cons, Multiset.filter_singleton]
  norm_num

/-! ### Segregation -/

/-- **`c` is the riskless component of the prospect `P`** (catalogue item `KT79-08`).

The printed term this renders and the printed gloss it rests on are named at one host: the entry
`KT79-08` of `ledger/paper-reference/KahnemanTversky1979.md`, its
`Prospect.IsRisklessComponent` `— (definiens) —` row (CLAUDE.md §2.10, the durable-prose
contract, rule 1).

Its election is filed at that row under precedent key `P-110` of
`ledger/book-reference/_precedents.md` (the key set by `ProblemSet7.md` `PS7-P1(b)-T5a`). The
election, written out in full: `c` is the riskless component of `P` when either `c` is a gain,
`0 < c`, and is the least outcome of the pairs of `P` of positive probability, or `c` is a loss,
`c < 0`, and is the greatest outcome of those pairs. -/
def Prospect.IsRisklessComponent (P : Prospect ℝ) (c : ℝ) : Prop :=
  (0 < c ∧ (∀ q ∈ P.pairs, 0 < q.2 → c ≤ q.1) ∧ ∃ q ∈ P.pairs, 0 < q.2 ∧ q.1 = c) ∨
    (c < 0 ∧ (∀ q ∈ P.pairs, 0 < q.2 → q.1 ≤ c) ∧ ∃ q ∈ P.pairs, 0 < q.2 ∧ q.1 = c)

/-- **The prospect `P` is segregated into its riskless component `c` and the risky component
`R`** (catalogue item `KT79-08`).

The printed text this renders and the printed gloss it rests on are named at one host: the entry
`KT79-08` of `ledger/paper-reference/KahnemanTversky1979.md`, its `Prospect.Segregates`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

Its election is filed at that row under precedent key `P-110` of
`ledger/book-reference/_precedents.md` (the key set by `ProblemSet7.md` `PS7-P1(b)-T5a`). The
election, written out in full: `P` is segregated into `c` and `R` when `c` is the riskless
component of `P` (`Prospect.IsRisklessComponent`) and `P` is `R` integrated with `c` by
`Prospect.integrate` (registered at the entry `KT79-03`) — each outcome of `R` plus `c`, each
probability kept. -/
def Prospect.Segregates (P : Prospect ℝ) (c : ℝ) (R : Prospect ℝ) : Prop :=
  P.IsRisklessComponent c ∧ P = R.integrate c

/-- **The prospect the first printed example of segregation decomposes** (catalogue item
`KT79-08`). -/
def segregationExampleGain : Prospect ℝ where
  pairs := {(300, 0.8), (200, 0.2)}
  prob_nonneg := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro q (rfl | rfl) <;> norm_num
  sum_prob := by norm_num

/-- **The prospect the second printed example of segregation decomposes** (catalogue item
`KT79-08`). -/
def segregationExampleLoss : Prospect ℝ where
  pairs := {(-400, 0.4), (-100, 0.6)}
  prob_nonneg := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro q (rfl | rfl) <;> norm_num
  sum_prob := by norm_num

/-- **The printed examples of segregation** (catalogue item `KT79-08`).

The printed sentences this renders are named at one host: the entry `KT79-08` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

Written out in full: the sure gain of `200` is the riskless component `200`, and the sure loss of
`100` is the riskless component `-100`, the amount paid. -/
theorem segregation_examples :
    segregationExampleGain.Segregates 200
        (Prospect.withNull 100 0.8 (by norm_num) (by norm_num)) ∧
      segregationExampleLoss.Segregates (-100)
        (Prospect.withNull (-300) 0.4 (by norm_num) (by norm_num)) := by
  refine ⟨⟨Or.inl ⟨by norm_num, ?_, ?_⟩, ?_⟩, ⟨Or.inr ⟨by norm_num, ?_, ?_⟩, ?_⟩⟩
  · simp only [segregationExampleGain, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton]
    rintro q (rfl | rfl) _ <;> norm_num
  · exact ⟨(200, 0.2), by simp [segregationExampleGain], by norm_num, rfl⟩
  · simp only [segregationExampleGain, Prospect.withNull, Prospect.integrate, Prospect.mk.injEq,
      Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
    norm_num
  · simp only [segregationExampleLoss, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton]
    rintro q (rfl | rfl) _ <;> norm_num
  · exact ⟨(-100, 0.6), by simp [segregationExampleLoss], by norm_num, rfl⟩
  · simp only [segregationExampleLoss, Prospect.withNull, Prospect.integrate, Prospect.mk.injEq,
      Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
    norm_num

/-! ### Cancellation -/

/-- **Cancellation of a shared component: the offered prospects `offered` reduce to `reduced`
by discarding a component they share** (catalogue item `KT79-08`), each offered prospect being
`compose c A` — the shared component `c` composed with a prospect `A`.

The printed text this renders is transcribed at one host: the entry `KT79-08` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `CancelsSharedComponent`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

Written out in full: `offered` holds two or more prospects, and for one component `c` it is the
set of the prospects `compose c A`, `A` ranging over `reduced`; the composition `compose` of a
prospect from a component and a prospect is the caller's. -/
def CancelsSharedComponent {C : Type*} (compose : C → Prospect X → Prospect X)
    (offered reduced : Set (Prospect X)) : Prop :=
  offered.Nontrivial ∧ ∃ c : C, offered = compose c '' reduced

/-- **The printed instance of cancellation in Problem 10** (catalogue item `KT79-08`).

The printed sentences this renders are named at one host: the entry `KT79-08` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

Written out in full: Problem 10's options are rendered in terms of their final outcomes and
probabilities, by Problem 4's prospects; the results of the second stage by Problem 3's; and the
first stage, shared by both options, by the probability of reaching the second stage, composed by
`Prospect.mixture` (registered at the entry `KT79-05`). -/
theorem cancellation_problem10 :
    CancelsSharedComponent
      (fun (p : {p : ℝ // 0 ≤ p ∧ p ≤ 1}) (A : Prospect ℝ) => A.mixture p.1 p.2.1 p.2.2)
      {Problem4.C, Problem4.D} {Problem3.A, Problem3.B} := by
  refine ⟨?_, ⟨⟨0.25, by norm_num, by norm_num⟩, ?_⟩⟩
  · apply Set.nontrivial_pair
    intro h
    have := congrArg Prospect.pairs h
    simp [Problem4.C, Problem4.D, Prospect.withNull, Multiset.insert_eq_cons,
      Multiset.cons_eq_cons] at this
  · rw [Set.image_pair]
    exact congrArg₂ (fun a b => ({a, b} : Set (Prospect ℝ))) problem4_eq_mixture_problem3.1
      problem4_eq_mixture_problem3.2

/-- **The printed instance of cancellation in Problems 11 and 12** (catalogue item `KT79-08`).

The printed sentence this renders is named at one host: the entry `KT79-08` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

Written out in full: in each problem the offered prospects are rendered in terms of final states,
by the prospects `Problems11And12.finalStatesAC` (registered at the entry `KT79-07`) and
`Prospect.sure 1500`, at the bonus alone, no holding counted; the shared component is the problem's
bonus, composed with each option by `Prospect.integrate` (registered at the entry `KT79-03`). -/
theorem cancellation_problems11And12 :
    CancelsSharedComponent (fun (b : ℝ) (A : Prospect ℝ) => A.integrate b)
        {Problems11And12.finalStatesAC, Prospect.sure (1500 : ℝ)} {Problem11.A, Problem11.B} ∧
      CancelsSharedComponent (fun (b : ℝ) (A : Prospect ℝ) => A.integrate b)
        {Problems11And12.finalStatesAC, Prospect.sure (1500 : ℝ)} {Problem12.C, Problem12.D} := by
  obtain ⟨-, hA, hC, hB, hD⟩ := problems11And12_finalStates
  have hne : Problems11And12.finalStatesAC ≠ Prospect.sure (1500 : ℝ) := by
    intro h
    have := congrArg (fun P : Prospect ℝ => Multiset.card P.pairs) h
    simp [Problems11And12.finalStatesAC, Prospect.sure] at this
  refine ⟨⟨Set.nontrivial_pair hne, Problem11.bonus, ?_⟩,
    ⟨Set.nontrivial_pair hne, Problem12.bonus, ?_⟩⟩
  · rw [Set.image_pair]; beta_reduce; rw [hA, hB]
  · rw [Set.image_pair]; beta_reduce; rw [← hC, ← hD]

/-- **`Q` is the prospect `P` with its constituent `c` discarded** (catalogue item `KT79-08`).

The printed text this renders is transcribed at one host: the entry `KT79-08` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Prospect.DiscardsConstituent`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

Written out in full: one pair of `P` equal to `c` is replaced by the pair `(0, c.2)`, the null
outcome with the probability of `c`, every other pair of `P` kept. -/
def Prospect.DiscardsConstituent [Zero X] (c : X × ℝ) (P Q : Prospect X) : Prop :=
  ∃ R : Multiset (X × ℝ), P.pairs = c ::ₘ R ∧ Q.pairs = (0, c.2) ::ₘ R

/-- **Cancellation of a common constituent: the offered prospects `offered` reduce to `reduced`
by discarding a constituent common to them** (catalogue item `KT79-08`).

The printed text this renders is transcribed at one host: the entry `KT79-08` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `CancelsCommonConstituent`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

Written out in full: `offered` holds two or more prospects, and for one constituent `c` each
prospect of `offered` gives, by discarding `c` (`Prospect.DiscardsConstituent`), a prospect of
`reduced`, and each prospect of `reduced` is so given by one of `offered`. -/
def CancelsCommonConstituent [Zero X] (offered reduced : Set (Prospect X)) : Prop :=
  offered.Nontrivial ∧ ∃ c : X × ℝ,
    (∀ P ∈ offered, ∃ Q ∈ reduced, P.DiscardsConstituent c Q) ∧
      ∀ Q ∈ reduced, ∃ P ∈ offered, P.DiscardsConstituent c Q

/-- **The first prospect of the choice of the printed example of cancellation** (catalogue item
`KT79-08`). -/
def CancellationExample.A : Prospect ℝ where
  pairs := {(200, 0.2), (100, 0.5), (-50, 0.3)}
  prob_nonneg := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro q (rfl | rfl | rfl) <;> norm_num
  sum_prob := by norm_num

/-- **The second prospect of the choice of the printed example of cancellation** (catalogue item
`KT79-08`). -/
def CancellationExample.B : Prospect ℝ where
  pairs := {(200, 0.2), (150, 0.5), (-100, 0.3)}
  prob_nonneg := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro q (rfl | rfl | rfl) <;> norm_num
  sum_prob := by norm_num

/-- **The first prospect of the choice the printed example of cancellation is reduced to**
(catalogue item `KT79-08`).

Written out in full: the printed pairs, with the null outcome the printed list omits restored as
one pair `(0, 0.2)`, carrying the probability the printed pairs leave; the election is disclosed
at the entry's `CancellationExample.A'` `— (definiens) —` row. -/
def CancellationExample.A' : Prospect ℝ where
  pairs := {(100, 0.5), (-50, 0.3), (0, 0.2)}
  prob_nonneg := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro q (rfl | rfl | rfl) <;> norm_num
  sum_prob := by norm_num

/-- **The second prospect of the choice the printed example of cancellation is reduced to**
(catalogue item `KT79-08`).

Written out in full: the printed pairs, with the null outcome the printed list omits restored as
one pair `(0, 0.2)`, carrying the probability the printed pairs leave; the election is disclosed
at the entry's `CancellationExample.B'` `— (definiens) —` row. -/
def CancellationExample.B' : Prospect ℝ where
  pairs := {(150, 0.5), (-100, 0.3), (0, 0.2)}
  prob_nonneg := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro q (rfl | rfl | rfl) <;> norm_num
  sum_prob := by norm_num

/-- **The printed example of cancellation of a common constituent** (catalogue item `KT79-08`).

The printed sentence this renders is named at one host: the entry `KT79-08` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
theorem cancellation_example :
    CancelsCommonConstituent {CancellationExample.A, CancellationExample.B}
      {CancellationExample.A', CancellationExample.B'} := by
  have hA : CancellationExample.A.DiscardsConstituent (200, 0.2) CancellationExample.A' := by
    refine ⟨{(100, 0.5), (-50, 0.3)}, by simp [CancellationExample.A], ?_⟩
    simp only [CancellationExample.A', Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl
  have hB : CancellationExample.B.DiscardsConstituent (200, 0.2) CancellationExample.B' := by
    refine ⟨{(150, 0.5), (-100, 0.3)}, by simp [CancellationExample.B], ?_⟩
    simp only [CancellationExample.B', Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl
  refine ⟨?_, (200, 0.2), ?_, ?_⟩
  · apply Set.nontrivial_pair
    intro h
    have := congrArg Prospect.pairs h
    simp [CancellationExample.A, CancellationExample.B, Multiset.cons_eq_cons] at this
    norm_num at this
  · rintro P (rfl | rfl)
    · exact ⟨_, Or.inl rfl, hA⟩
    · exact ⟨_, Or.inr rfl, hB⟩
  · rintro Q (rfl | rfl)
    · exact ⟨_, Or.inl rfl, hA⟩
    · exact ⟨_, Or.inr rfl, hB⟩

/-! ### Simplification -/

/-- **`ρ` rounds every real number to the step `δ`** (catalogue item `KT79-08`).

The printed word this renders is named at one host: the entry `KT79-08` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `IsRoundingMap` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

Written out in full: the step `δ` is positive, and `ρ` sends each real number `x` to an integer
multiple of `δ` nearest to `x` — either of the two at a tie. -/
def IsRoundingMap (δ : ℝ) (ρ : ℝ → ℝ) : Prop :=
  0 < δ ∧ ∀ x : ℝ, (∃ k : ℤ, ρ x = k * δ) ∧ ∀ k : ℤ, abs (ρ x - x) ≤ abs (k * δ - x)

/-- **`Q` is the prospect `P`, its outcomes rounded to the step `δ`** (catalogue item `KT79-08`).

The printed text this renders is named at one host: the entry `KT79-08` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Prospect.RoundsOutcomes`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

Written out in full: one rounding map `ρ` to the step `δ` (`IsRoundingMap`) sends the outcome of
every pair of `P` to its rounded value, each probability kept. -/
def Prospect.RoundsOutcomes (δ : ℝ) (P Q : Prospect ℝ) : Prop :=
  ∃ ρ : ℝ → ℝ, IsRoundingMap δ ρ ∧ Q.pairs = P.pairs.map fun q => (ρ q.1, q.2)

/-- **`Q` is the prospect `P`, its probabilities rounded to the step `δ`** (catalogue item
`KT79-08`).

The printed text this renders is named at one host: the entry `KT79-08` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Prospect.RoundsProbabilities`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

Written out in full: one rounding map `ρ` to the step `δ` (`IsRoundingMap`) sends the probability
of every pair of `P` to its rounded value, each outcome kept. -/
def Prospect.RoundsProbabilities (δ : ℝ) (P Q : Prospect X) : Prop :=
  ∃ ρ : ℝ → ℝ, IsRoundingMap δ ρ ∧ Q.pairs = P.pairs.map fun q => (q.1, ρ q.2)

-- (Internal helper, not a book item.) Rounding `x / δ` to the nearest integer and scaling back
-- by `δ` is a rounding map to the step `δ`.
theorem isRoundingMap_mul_round {δ : ℝ} (hδ : 0 < δ) :
    IsRoundingMap δ (fun x => δ * round (x / δ)) := by
  refine ⟨hδ, fun x => ⟨⟨round (x / δ), by ring⟩, fun k => ?_⟩⟩
  have h1 := round_le (x / δ) k
  have e1 : δ * round (x / δ) - x = δ * (round (x / δ) - x / δ) := by field_simp
  have e2 : (k : ℝ) * δ - x = δ * (k - x / δ) := by field_simp
  rw [e1, e2, abs_mul, abs_mul, abs_of_pos hδ, abs_sub_comm (round (x / δ) : ℝ),
    abs_sub_comm (k : ℝ)]
  exact mul_le_mul_of_nonneg_left h1 hδ.le

/-- **The printed example of simplification by rounding** (catalogue item `KT79-08`).

The printed sentence this renders is named at one host: the entry `KT79-08` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

Written out in full: the recoding is a rounding of the outcomes (`Prospect.RoundsOutcomes`)
followed by a rounding of the probabilities (`Prospect.RoundsProbabilities`), at some steps. -/
theorem simplification_example :
    ∃ (δₓ δₚ : ℝ) (R : Prospect ℝ),
      (Prospect.withNull 101 0.49 (by norm_num) (by norm_num)).RoundsOutcomes δₓ R ∧
        R.RoundsProbabilities δₚ (Prospect.withNull 100 0.5 (by norm_num) (by norm_num)) := by
  let R : Prospect ℝ :=
    { pairs := {(100, 0.49), (0, 0.51)}
      prob_nonneg := by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
        rintro q (rfl | rfl) <;> norm_num
      sum_prob := by norm_num }
  refine ⟨100, 0.1, R, ⟨_, isRoundingMap_mul_round (by norm_num), ?_⟩,
    ⟨_, isRoundingMap_mul_round (by norm_num), ?_⟩⟩
  · simp only [R, Prospect.withNull, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton]
    norm_num
  · simp only [R, Prospect.withNull, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton]
    norm_num

/-- **`Q` is the prospect `P` with an extremely unlikely outcome discarded, at the threshold `ε`**
(catalogue item `KT79-08`).

The printed text this renders is named at one host: the entry `KT79-08` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Prospect.DiscardsUnlikely`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

Written out in full: a pair `c` of `P` whose probability is below `ε` is discarded
(`Prospect.DiscardsConstituent`). -/
def Prospect.DiscardsUnlikely [Zero X] (ε : ℝ) (P Q : Prospect X) : Prop :=
  ∃ c : X × ℝ, c.2 < ε ∧ P.DiscardsConstituent c Q

/-! ### Detection of dominance -/

/-- **The offered prospects `offered` left once the dominated ones are rejected** (catalogue item
`KT79-08`), `dominates Q P` reading *`Q` dominates `P`*.

The printed text this renders is transcribed at one host: the entry `KT79-08` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `rejectDominated` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

Written out in full: an offered prospect is rejected when another offered prospect dominates it,
and the others are left; the relation `dominates` is the caller's. -/
def rejectDominated (dominates : Prospect X → Prospect X → Prop) (offered : Set (Prospect X)) :
    Set (Prospect X) :=
  {P | P ∈ offered ∧ ¬ ∃ Q ∈ offered, Q ≠ P ∧ dominates Q P}

end Papers.KahnemanTversky1979
