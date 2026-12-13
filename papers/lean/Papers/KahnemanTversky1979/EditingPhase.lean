/-
Kahneman & Tversky (1979), "Prospect Theory: An Analysis of Decision under Risk" — full
reference in `papers/README.md`. Section 3 ("Theory"), printed pp. 274–275: the editing phase,
the operations that permit or prevent one another, and the dependence of the final edited
prospects on the sequence of the editing operations (catalogue item `KT79-26`).
-/

import Papers.KahnemanTversky1979.Editing

namespace Papers.KahnemanTversky1979

/-! ### The editing phase -/

/-- **An operation on a prospect, applied to the offered prospects `S` one prospect at a time**
(catalogue item `KT79-26`): one application replaces one offered prospect `P` by a prospect `Q`
with `op P Q`, giving `T`.

The printed text this renders is named at one host: the entry `KT79-26` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `applySeparately` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The election this rendering makes is disclosed in full at that host.** Written out in full:
`T` is `S` with one of its prospects `P` removed and `Q` inserted. The reading not taken is
separated from this one by the instance written at that row. -/
def applySeparately (op : Prospect ℝ → Prospect ℝ → Prop) (S T : Set (Prospect ℝ)) : Prop :=
  ∃ P ∈ S, ∃ Q, op P Q ∧ T = insert Q (S \ {P})

/-- **The major operations of the editing phase** (catalogue item `KT79-26`), at the reference
point `r`, the rounding steps `δₓ` of outcomes and `δₚ` of probabilities, the threshold `ε` of an
extremely unlikely outcome, the composition `compose` of a prospect from a shared component, and
the relation `dominates`, `dominates Q P` reading *`Q` dominates `P`*.

The printed text this renders is named at one host: the entry `KT79-26` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `majorEditingOperations`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The elections this rendering makes are disclosed in full at that host.** Written out in full:
each operation registered at the entry `KT79-08`, as a relation between the offered prospects
before and after one application — coding at `r` (`Prospect.code`), combination
(`Prospect.combine`), rounding of outcomes at `δₓ` and of probabilities at `δₚ`
(`Prospect.RoundsOutcomes`, `Prospect.RoundsProbabilities`) and the discarding of an outcome
below `ε` (`Prospect.DiscardsUnlikely`), each applied to one offered prospect
(`applySeparately`); segregation, an application of which leaves the offered prospects as they
are, an offered prospect having a riskless component (`Prospect.Segregates`); the cancellation of
a component shared by way of `compose` (`CancelsSharedComponent`) and of a common constituent
(`CancelsCommonConstituent`); and the detection of dominance (`rejectDominated`). The data
`r`, `δₓ`, `δₚ`, `ε`, `compose` and `dominates` are the caller's, the same at every
application. The readings not taken are separated from this one by the instances written at that
row. -/
def majorEditingOperations (r δₓ δₚ ε : ℝ) {C : Type*} (compose : C → Prospect ℝ → Prospect ℝ)
    (dominates : Prospect ℝ → Prospect ℝ → Prop) :
    Set (Set (Prospect ℝ) → Set (Prospect ℝ) → Prop) :=
  {applySeparately fun P Q => Q = P.code r,
    applySeparately fun P Q => Q = P.combine,
    fun S T => T = S ∧ ∃ P ∈ S, ∃ c R, P.Segregates c R,
    CancelsSharedComponent compose,
    CancelsCommonConstituent,
    applySeparately (Prospect.RoundsOutcomes δₓ),
    applySeparately (Prospect.RoundsProbabilities δₚ),
    applySeparately (Prospect.DiscardsUnlikely ε),
    fun S T => T = rejectDominated dominates S}

/-- **The offered prospects `S` are taken to `T` by the operations of a sequence, applied in
order** (catalogue item `KT79-26`): the empty sequence leaves `S` as it is, and `O :: l` applies
`O` once and then the sequence `l`.

The printed text this renders is named at one host: the entry `KT79-26` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `applySequence` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
def applySequence :
    (l : List (Set (Prospect ℝ) → Set (Prospect ℝ) → Prop)) → (S T : Set (Prospect ℝ)) → Prop
  | [], S, T => T = S
  | O :: l, S, T => ∃ U, O S U ∧ applySequence l U T

/-- **The editing phase: the offered prospects `S` are edited to `T` by the operations `ops`**
(catalogue item `KT79-26`).

The printed text this renders is transcribed at one host: the entry `KT79-26` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Edits` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The election this rendering makes is disclosed in full at that host.** Written out in full:
`T` results from `S` by some finite sequence of operations of `ops`, applied in order
(`applySequence`), an operation of `ops` occurring in it any number of times; the family `ops` is
the caller's, its major operations `majorEditingOperations`. The readings not taken are
separated from this one by the instances written at that row. The outcomes are typed `ℝ`, amounts
of money, under precedent key `P-51` of `ledger/book-reference/_precedents.md`, at that entry's
row of the binder `(S : Set (Prospect ℝ))`. -/
def Edits (ops : Set (Set (Prospect ℝ) → Set (Prospect ℝ) → Prop)) (S T : Set (Prospect ℝ)) :
    Prop :=
  ∃ l : List (Set (Prospect ℝ) → Set (Prospect ℝ) → Prop), (∀ O ∈ l, O ∈ ops) ∧ applySequence l S T

/-! ### Operations that permit or prevent one another -/

/-- **The operation `O` applies to the offered prospects `S`** (catalogue item `KT79-26`).

The printed text this renders is named at one host: the entry `KT79-26` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `OperationApplies` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The election this rendering makes is disclosed in full at that host.** Written out in full:
some application of `O` to `S` gives offered prospects other than `S`. The reading not taken is
separated from this one by the instance written at that row. -/
def OperationApplies (O : Set (Prospect ℝ) → Set (Prospect ℝ) → Prop) (S : Set (Prospect ℝ)) :
    Prop :=
  ∃ T, O S T ∧ T ≠ S

/-- **The operation `O` permits or prevents, at the offered prospects `S`, the application of the
operation `O'`** (catalogue item `KT79-26`).

The printed text this renders is transcribed at one host: the entry `KT79-26` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `PermitsOrPrevents` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The election this rendering makes is disclosed in full at that host.** Written out in full:
some application of `O` to `S` gives offered prospects `T` at which `O'` applies
(`OperationApplies`) exactly when it does not apply at `S` — it permits `O'` where `O'` did not
apply, and prevents it where it did. The reading not taken is separated from this one by the
instance written at that row. -/
def PermitsOrPrevents (O O' : Set (Prospect ℝ) → Set (Prospect ℝ) → Prop)
    (S : Set (Prospect ℝ)) : Prop :=
  ∃ T, O S T ∧ ¬ (OperationApplies O' T ↔ OperationApplies O' S)

-- (Internal helper, not a book item.) A prospect is determined by its pairs.
theorem Prospect.ext_pairs {X : Type*} {P Q : Prospect X} (h : P.pairs = Q.pairs) : P = Q := by
  cases P; cases Q; simp only [Prospect.mk.injEq]; exact h

-- (Internal helper, not a book item.) A discarded constituent is a pair of the prospect.
theorem Prospect.DiscardsConstituent.mem {X : Type*} [Zero X] {c : X × ℝ} {P Q : Prospect X}
    (h : P.DiscardsConstituent c Q) : c ∈ P.pairs := by
  obtain ⟨R, hP, -⟩ := h
  rw [hP]
  exact Multiset.mem_cons_self _ _

-- (Internal helper, not a book item.) Discarding a given constituent of a prospect gives one
-- prospect.
theorem Prospect.DiscardsConstituent.unique {X : Type*} [Zero X] {c : X × ℝ}
    {P Q Q' : Prospect X} (h : P.DiscardsConstituent c Q) (h' : P.DiscardsConstituent c Q') :
    Q = Q' := by
  obtain ⟨R, hP, hQ⟩ := h
  obtain ⟨R', hP', hQ'⟩ := h'
  have hR : R = R' := (Multiset.cons_inj_right c).mp (hP.symm.trans hP')
  exact Prospect.ext_pairs (by rw [hQ, hQ', hR])

-- (Internal helper, not a book item.) A cancelled common constituent is a pair of every offered
-- prospect.
theorem CancelsCommonConstituent.exists_common {X : Type*} [Zero X] {S T : Set (Prospect X)}
    (h : CancelsCommonConstituent S T) : ∃ c : X × ℝ, ∀ P ∈ S, c ∈ P.pairs := by
  obtain ⟨-, c, h1, -⟩ := h
  refine ⟨c, fun P hP => ?_⟩
  obtain ⟨Q, -, hQ⟩ := h1 P hP
  exact hQ.mem

-- (Internal helper, not a book item.) The outcome of a pair of a combined prospect is an outcome
-- of the prospect.
theorem Prospect.fst_mem_of_mem_combine {X : Type*} {P : Prospect X} {c : X × ℝ}
    (hc : c ∈ P.combine.pairs) : c.1 ∈ P.pairs.map Prod.fst := by
  classical
  simp only [Prospect.combine, Multiset.mem_map, Multiset.mem_dedup] at hc
  obtain ⟨x, hx, rfl⟩ := hc
  simpa using hx

-- (Internal helper, not a book item.) Combination is a member of `majorEditingOperations`.
theorem combine_mem_majorEditingOperations (r δₓ δₚ ε : ℝ) {C : Type*}
    (compose : C → Prospect ℝ → Prospect ℝ) (dominates : Prospect ℝ → Prospect ℝ → Prop) :
    (applySeparately fun P Q => Q = P.combine) ∈
      majorEditingOperations r δₓ δₚ ε compose dominates :=
  Set.mem_insert_of_mem _ (Set.mem_insert _ _)

-- (Internal helper, not a book item.) The cancellation of a common constituent is a member of
-- `majorEditingOperations`.
theorem cancelsCommonConstituent_mem_majorEditingOperations (r δₓ δₚ ε : ℝ) {C : Type*}
    (compose : C → Prospect ℝ → Prospect ℝ) (dominates : Prospect ℝ → Prospect ℝ → Prop) :
    (CancelsCommonConstituent : Set (Prospect ℝ) → Set (Prospect ℝ) → Prop) ∈
      majorEditingOperations r δₓ δₚ ε compose dominates :=
  Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))

-- (Internal helper, not a book item.) Combination and the cancellation of a common constituent
-- are different operations.
theorem combine_ne_cancelsCommonConstituent :
    (applySeparately fun P Q => Q = P.combine) ≠
      (CancelsCommonConstituent : Set (Prospect ℝ) → Set (Prospect ℝ) → Prop) := by
  intro h
  have h1 : applySeparately (fun P Q => Q = P.combine) {Prospect.sure (0 : ℝ)}
      {(Prospect.sure (0 : ℝ)).combine} :=
    ⟨_, rfl, _, rfl, by simp⟩
  rw [h] at h1
  exact Set.not_nontrivial_singleton h1.1

-- (Internal helper, not a book item.) The prospect `(200, .25; 300, .75)`.
def SequenceWitness.second : Prospect ℝ where
  pairs := {(200, 0.25), (300, 0.75)}
  prob_nonneg := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro q (rfl | rfl) <;> norm_num
  sum_prob := by norm_num

-- (Internal helper, not a book item.) The prospect `(0, .25; 200, .25; 0, .5)`.
def SequenceWitness.firstCancelled : Prospect ℝ where
  pairs := {(0, 0.25), (200, 0.25), (0, 0.5)}
  prob_nonneg := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro q (rfl | rfl | rfl) <;> norm_num
  sum_prob := by norm_num

-- (Internal helper, not a book item.) The prospect `(0, .25; 300, .75)`.
def SequenceWitness.secondCancelled : Prospect ℝ where
  pairs := {(0, 0.25), (300, 0.75)}
  prob_nonneg := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro q (rfl | rfl) <;> norm_num
  sum_prob := by norm_num

-- (Internal helper, not a book item.)
theorem SequenceWitness.combinationExample_ne_second :
    combinationExample ≠ SequenceWitness.second := by
  intro h
  have := congrArg (fun P : Prospect ℝ => Multiset.card P.pairs) h
  simp [combinationExample, SequenceWitness.second] at this

-- (Internal helper, not a book item.)
theorem SequenceWitness.discards_first :
    combinationExample.DiscardsConstituent (200, 0.25) SequenceWitness.firstCancelled :=
  ⟨{(200, 0.25), (0, 0.5)}, by simp [combinationExample],
    by simp [SequenceWitness.firstCancelled]⟩

-- (Internal helper, not a book item.)
theorem SequenceWitness.discards_second :
    SequenceWitness.second.DiscardsConstituent (200, 0.25) SequenceWitness.secondCancelled :=
  ⟨{(300, 0.75)}, by simp [SequenceWitness.second], by simp [SequenceWitness.secondCancelled]⟩

-- (Internal helper, not a book item.) Cancelling the common constituent `(200, .25)`.
theorem SequenceWitness.cancels :
    CancelsCommonConstituent ({combinationExample, SequenceWitness.second} : Set (Prospect ℝ))
      {SequenceWitness.firstCancelled, SequenceWitness.secondCancelled} := by
  refine ⟨Set.nontrivial_pair SequenceWitness.combinationExample_ne_second, (200, 0.25), ?_, ?_⟩
  · rintro P (rfl | rfl)
    · exact ⟨_, Or.inl rfl, SequenceWitness.discards_first⟩
    · exact ⟨_, Or.inr rfl, SequenceWitness.discards_second⟩
  · rintro Q (rfl | rfl)
    · exact ⟨_, Or.inl rfl, SequenceWitness.discards_first⟩
    · exact ⟨_, Or.inr rfl, SequenceWitness.discards_second⟩

-- (Internal helper, not a book item.)
theorem SequenceWitness.cancelled_ne_offered :
    ({SequenceWitness.firstCancelled, SequenceWitness.secondCancelled} : Set (Prospect ℝ)) ≠
      {combinationExample, SequenceWitness.second} := by
  intro h
  have hmem : SequenceWitness.secondCancelled ∈
      ({combinationExample, SequenceWitness.second} : Set (Prospect ℝ)) :=
    h ▸ Set.mem_insert_of_mem _ rfl
  rcases hmem with h' | h'
  · have := congrArg (fun P : Prospect ℝ => Multiset.card P.pairs) h'
    simp [SequenceWitness.secondCancelled, combinationExample] at this
  · have := congrArg Prospect.pairs (Set.mem_singleton_iff.mp h')
    simp [SequenceWitness.secondCancelled, SequenceWitness.second, Multiset.insert_eq_cons]
      at this

-- (Internal helper, not a book item.) No pair is common to `combinationExample.combine` and
-- `SequenceWitness.second`.
theorem SequenceWitness.not_mem_combine_of_mem_second {c : ℝ × ℝ}
    (h1 : c ∈ combinationExample.combine.pairs) (h2 : c ∈ SequenceWitness.second.pairs) :
    False := by
  rw [combinationExample_combine] at h1
  simp only [Prospect.withNull, SequenceWitness.second, Multiset.insert_eq_cons,
    Multiset.mem_cons, Multiset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> norm_num [Prod.ext_iff] at h2

-- (Internal helper, not a book item.) Once `combinationExample` is combined, the cancellation of
-- a common constituent does not apply.
theorem SequenceWitness.not_cancels_after_combine (V : Set (Prospect ℝ)) :
    ¬ CancelsCommonConstituent (insert combinationExample.combine
      (({combinationExample, SequenceWitness.second} : Set (Prospect ℝ)) \
        {combinationExample})) V := by
  intro h
  obtain ⟨c, hc⟩ := h.exists_common
  exact SequenceWitness.not_mem_combine_of_mem_second (hc _ (Set.mem_insert _ _))
    (hc _ (Set.mem_insert_of_mem _ (Set.mem_sdiff_singleton.mpr
      ⟨Set.mem_insert_of_mem _ rfl, SequenceWitness.combinationExample_ne_second.symm⟩)))

/-- **Some editing operations either permit or prevent the application of others** (catalogue
item `KT79-26`).

The printed sentence this renders is named at one host: the entry `KT79-26` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
theorem exists_permitsOrPrevents (r δₓ δₚ ε : ℝ) {C : Type*}
    (compose : C → Prospect ℝ → Prospect ℝ) (dominates : Prospect ℝ → Prospect ℝ → Prop) :
    ∃ O ∈ majorEditingOperations r δₓ δₚ ε compose dominates,
      ∃ O' ∈ majorEditingOperations r δₓ δₚ ε compose dominates,
        O ≠ O' ∧ ∃ S, PermitsOrPrevents O O' S := by
  refine ⟨_, combine_mem_majorEditingOperations r δₓ δₚ ε compose dominates, _,
    cancelsCommonConstituent_mem_majorEditingOperations r δₓ δₚ ε compose dominates,
    combine_ne_cancelsCommonConstituent, {combinationExample, SequenceWitness.second},
    insert combinationExample.combine
      (({combinationExample, SequenceWitness.second} : Set (Prospect ℝ)) \ {combinationExample}),
    ⟨combinationExample, Set.mem_insert _ _, _, rfl, rfl⟩, fun hiff => ?_⟩
  obtain ⟨V, hV, -⟩ := hiff.mpr ⟨_, SequenceWitness.cancels, SequenceWitness.cancelled_ne_offered⟩
  exact SequenceWitness.not_cancels_after_combine V hV

/-! ### The printed example: simplification and dominance -/

/-- **`Q` dominates `P`** (catalogue item `KT79-26`).

The printed text this renders is transcribed at one host: the entry `KT79-26` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Prospect.Dominates` `— (definiens) —`
row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The election this rendering makes is disclosed in full at that host.** Written out in full:
at every amount `x`, `Q` yields an outcome of at least `x` with a probability no smaller than `P`
does, and with a greater one at some `x` — the probability being the sum of the probabilities of
the pairs whose outcome is at least `x`. -/
def Prospect.Dominates (Q P : Prospect ℝ) : Prop :=
  (∀ x : ℝ, ((P.pairs.filter fun q => x ≤ q.1).map Prod.snd).sum ≤
      ((Q.pairs.filter fun q => x ≤ q.1).map Prod.snd).sum) ∧
    ∃ x : ℝ, ((P.pairs.filter fun q => x ≤ q.1).map Prod.snd).sum <
      ((Q.pairs.filter fun q => x ≤ q.1).map Prod.snd).sum

/-- **The first prospect of the printed example of an operation permitting another** (catalogue
item `KT79-26`).

Written out in full: the printed pairs, with the null outcome the printed list omits restored as
one pair `(0, 0.31)`, carrying the probability the printed pairs leave; the election is disclosed
at the entry's `DominanceExample.A` `— (definiens) —` row. -/
def DominanceExample.A : Prospect ℝ where
  pairs := {(500, 0.2), (101, 0.49), (0, 0.31)}
  prob_nonneg := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro q (rfl | rfl | rfl) <;> norm_num
  sum_prob := by norm_num

/-- **The second prospect of the printed example of an operation permitting another** (catalogue
item `KT79-26`).

Written out in full: the printed pairs, with the null outcome the printed list omits restored as
one pair `(0, 0.34)`, carrying the probability the printed pairs leave; the election is disclosed
at the entry's `DominanceExample.B` `— (definiens) —` row. -/
def DominanceExample.B : Prospect ℝ where
  pairs := {(500, 0.15), (99, 0.51), (0, 0.34)}
  prob_nonneg := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro q (rfl | rfl | rfl) <;> norm_num
  sum_prob := by norm_num

/-- **The first prospect of the printed example, its second constituent simplified to
`(100, .50)`** (catalogue item `KT79-26`).

Written out in full: the pairs of `DominanceExample.A`, its pair `(101, 0.49)` replaced by
`(100, 0.5)` and its null pair by `(0, 0.3)`, carrying the probability the other pairs leave; the
election is disclosed at the entry's `DominanceExample.A'` `— (definiens) —` row. -/
def DominanceExample.A' : Prospect ℝ where
  pairs := {(500, 0.2), (100, 0.5), (0, 0.3)}
  prob_nonneg := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro q (rfl | rfl | rfl) <;> norm_num
  sum_prob := by norm_num

/-- **The second prospect of the printed example, its second constituent simplified to
`(100, .50)`** (catalogue item `KT79-26`).

Written out in full: the pairs of `DominanceExample.B`, its pair `(99, 0.51)` replaced by
`(100, 0.5)` and its null pair by `(0, 0.35)`, carrying the probability the other pairs leave; the
election is disclosed at the entry's `DominanceExample.B'` `— (definiens) —` row. -/
def DominanceExample.B' : Prospect ℝ where
  pairs := {(500, 0.15), (100, 0.5), (0, 0.35)}
  prob_nonneg := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro q (rfl | rfl | rfl) <;> norm_num
  sum_prob := by norm_num

-- (Internal helper, not a book item.) The prospect `(500, .2; 100, .49; 0, .31)`.
def RoundingWitness.A : Prospect ℝ where
  pairs := {(500, 0.2), (100, 0.49), (0, 0.31)}
  prob_nonneg := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro q (rfl | rfl | rfl) <;> norm_num
  sum_prob := by norm_num

-- (Internal helper, not a book item.) The prospect `(500, .15; 100, .51; 0, .34)`.
def RoundingWitness.B : Prospect ℝ where
  pairs := {(500, 0.15), (100, 0.51), (0, 0.34)}
  prob_nonneg := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro q (rfl | rfl | rfl) <;> norm_num
  sum_prob := by norm_num

-- (Internal helper, not a book item.) `DominanceExample.A'` dominates `DominanceExample.B'`.
theorem RoundingWitness.A'_dominates_B' : DominanceExample.A'.Dominates DominanceExample.B' := by
  refine ⟨fun x => ?_, ⟨500, ?_⟩⟩
  all_goals
    simp only [DominanceExample.A', DominanceExample.B', Multiset.insert_eq_cons,
      Multiset.filter_cons, Multiset.filter_singleton]
  · split_ifs <;> norm_num <;> linarith
  · norm_num

/-- **The printed example: the first prospect will appear to dominate the second if the second
constituents of both are simplified to `(100, .50)`** (catalogue item `KT79-26`).

The printed sentence this renders is named at one host: the entry `KT79-26` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

Written out in full: at steps common to both prospects, a rounding of the outcomes
(`Prospect.RoundsOutcomes`) followed by a rounding of the probabilities
(`Prospect.RoundsProbabilities`) takes `DominanceExample.A` to `DominanceExample.A'` and
`DominanceExample.B` to `DominanceExample.B'`, and `DominanceExample.A'` dominates
`DominanceExample.B'` (`Prospect.Dominates`). -/
theorem dominanceExample_simplified :
    (∃ δₓ δₚ : ℝ,
      (∃ R, DominanceExample.A.RoundsOutcomes δₓ R ∧ R.RoundsProbabilities δₚ DominanceExample.A') ∧
        ∃ R, DominanceExample.B.RoundsOutcomes δₓ R ∧
          R.RoundsProbabilities δₚ DominanceExample.B') ∧
      DominanceExample.A'.Dominates DominanceExample.B' := by
  refine ⟨⟨100, 0.05, ⟨RoundingWitness.A, ?_, ?_⟩, RoundingWitness.B, ?_, ?_⟩,
    RoundingWitness.A'_dominates_B'⟩
  all_goals
    refine ⟨_, isRoundingMap_mul_round (by norm_num), ?_⟩
    simp only [RoundingWitness.A, RoundingWitness.B, DominanceExample.A, DominanceExample.B,
      DominanceExample.A', DominanceExample.B', Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton]
    norm_num

/-! ### The dependence of the final edited prospects on the sequence of the operations -/

/-- **At the offered prospects `S`, the final edited prospects depend on the sequence of the
operations of `ops`** (catalogue item `KT79-26`).

The printed text this renders is named at one host: the entry `KT79-26` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `FinalEditedProspectsDependOnSequence`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The election this rendering makes is disclosed in full at that host.** Written out in full:
the final edited prospects of a sequence of operations are the offered prospects it takes `S` to
(`applySequence`), and they depend on the sequence when a sequence `l` of operations of `ops` and
a reordering `l'` of it take `S` to different sets of final edited prospects. The readings not
taken are separated from this one by the instances written at that row. -/
def FinalEditedProspectsDependOnSequence
    (ops : Set (Set (Prospect ℝ) → Set (Prospect ℝ) → Prop)) (S : Set (Prospect ℝ)) : Prop :=
  ∃ l l' : List (Set (Prospect ℝ) → Set (Prospect ℝ) → Prop),
    l.Perm l' ∧ (∀ O ∈ l, O ∈ ops) ∧ {T | applySequence l S T} ≠ {T | applySequence l' S T}

-- (Internal helper, not a book item.) Cancelling `(200, .25)` and then combining
-- `SequenceWitness.firstCancelled`.
theorem SequenceWitness.applySequence_cancel_combine :
    applySequence [CancelsCommonConstituent, applySeparately fun P Q => Q = P.combine]
      {combinationExample, SequenceWitness.second}
      (insert SequenceWitness.firstCancelled.combine
        (({SequenceWitness.firstCancelled, SequenceWitness.secondCancelled} :
          Set (Prospect ℝ)) \ {SequenceWitness.firstCancelled})) :=
  ⟨_, SequenceWitness.cancels, _, ⟨_, Set.mem_insert _ _, _, rfl, rfl⟩, rfl⟩

-- (Internal helper, not a book item.) Combining first and then cancelling a common constituent
-- keeps `SequenceWitness.firstCancelled` among the final edited prospects.
theorem SequenceWitness.firstCancelled_mem_of_applySequence {T : Set (Prospect ℝ)}
    (h : applySequence [applySeparately fun P Q => Q = P.combine, CancelsCommonConstituent]
      {combinationExample, SequenceWitness.second} T) :
    SequenceWitness.firstCancelled ∈ T := by
  obtain ⟨U, ⟨P, hP, Q, rfl, rfl⟩, V, hV, rfl⟩ := h
  rcases hP with rfl | rfl
  · exact (SequenceWitness.not_cancels_after_combine _ hV).elim
  · obtain ⟨-, c, h1, -⟩ := hV
    obtain ⟨Q₁, hQ₁, hd₁⟩ := h1 combinationExample (Set.mem_insert_of_mem _
      (Set.mem_sdiff_singleton.mpr ⟨Set.mem_insert _ _,
        SequenceWitness.combinationExample_ne_second⟩))
    obtain ⟨Q₂, -, hd₂⟩ := h1 _ (Set.mem_insert _ _)
    have hc1 := hd₁.mem
    have hc2 := Prospect.fst_mem_of_mem_combine hd₂.mem
    have hc : c = (200, 0.25) := by
      simp only [combinationExample, SequenceWitness.second, Multiset.insert_eq_cons,
        Multiset.mem_cons, Multiset.mem_singleton, Multiset.map_cons,
        Multiset.map_singleton] at hc1 hc2
      rcases hc1 with rfl | rfl | rfl
      · rfl
      · rfl
      · norm_num at hc2
    subst hc
    rwa [hd₁.unique SequenceWitness.discards_first] at hQ₁

-- (Internal helper, not a book item.)
theorem SequenceWitness.firstCancelled_combine_ne :
    SequenceWitness.firstCancelled.combine ≠ SequenceWitness.firstCancelled := by
  classical
  intro h
  have := congrArg (fun P : Prospect ℝ => Multiset.card P.pairs) h
  simp only [Prospect.combine, Multiset.card_map, SequenceWitness.firstCancelled,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at this
  rw [Multiset.dedup_cons_of_mem (by simp), Multiset.dedup_cons_of_notMem (by norm_num)] at this
  simp at this

-- (Internal helper, not a book item.)
theorem SequenceWitness.firstCancelled_notMem :
    SequenceWitness.firstCancelled ∉ insert SequenceWitness.firstCancelled.combine
      (({SequenceWitness.firstCancelled, SequenceWitness.secondCancelled} : Set (Prospect ℝ)) \
        {SequenceWitness.firstCancelled}) := by
  rintro (h | h)
  · exact SequenceWitness.firstCancelled_combine_ne h.symm
  · exact (Set.mem_sdiff_singleton.mp h).2 rfl

/-- **The final edited prospects could depend on the sequence of editing operations** (catalogue
item `KT79-26`).

The printed sentence this renders is named at one host: the entry `KT79-26` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
theorem exists_finalEditedProspects_dependOnSequence (r δₓ δₚ ε : ℝ) {C : Type*}
    (compose : C → Prospect ℝ → Prospect ℝ) (dominates : Prospect ℝ → Prospect ℝ → Prop) :
    ∃ S, FinalEditedProspectsDependOnSequence
      (majorEditingOperations r δₓ δₚ ε compose dominates) S := by
  refine ⟨{combinationExample, SequenceWitness.second},
    [CancelsCommonConstituent, applySeparately fun P Q => Q = P.combine],
    [applySeparately fun P Q => Q = P.combine, CancelsCommonConstituent],
    List.Perm.swap _ _ [], ?_, ne_of_mem_of_not_mem' SequenceWitness.applySequence_cancel_combine
      fun h => SequenceWitness.firstCancelled_notMem
        (SequenceWitness.firstCancelled_mem_of_applySequence h)⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨cancelsCommonConstituent_mem_majorEditingOperations r δₓ δₚ ε compose dominates,
    combine_mem_majorEditingOperations r δₓ δₚ ε compose dominates⟩

end Papers.KahnemanTversky1979
