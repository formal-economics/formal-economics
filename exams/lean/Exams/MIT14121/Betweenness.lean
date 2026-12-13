/-
Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 3. The
exercise it names is in Mas-Colell, Whinston and Green, *Microeconomic Theory*
(`[MWG 1995]`), Exercise 6.B.5.

The independence axiom, the betweenness axiom and the continuity axiom as properties of a binary
relation on lotteries, the property that its indifference curves are straight lines, and the
property that its indifference lines are parallel; sub-part (a)'s implication, the implications of
sub-part (b)'s first and second sentences, the negation of the proposition sub-part (b)'s third
sentence asks about, and the existence of a binary relation on lotteries that satisfies the
betweenness axiom and not the independence axiom.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS2.md`, entries
`MIT2-P3(a)`, `MIT2-P3(b1)`, `MIT2-P3(b2)`, `MIT2-P3(b3)` and `MIT2-P3(c)`.
-/

import Rubinstein.Lecture07.Lotteries
import Mathlib.Order.Antisymmetrization
import Mathlib.Topology.UnitInterval
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace Exams.MIT14121.PS2

open Rubinstein.Lecture07

variable {Z : Type*} [Fintype Z]

/-- **The independence axiom** for a binary relation `R` on the lotteries over `Z`, `R L L'` read
as `L ≿ L'`. Printed text: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P3(a)`, the
`— (definiens) —` row for `SatisfiesIndependenceAxiom`. -/
def SatisfiesIndependenceAxiom (R : Lottery Z → Lottery Z → Prop) : Prop :=
  ∀ (L L' L'' : Lottery Z) (α : ℝ) (h₀ : 0 < α) (h₁ : α < 1),
    R L L' ↔ R (L.mix L'' α h₀.le h₁.le) (L'.mix L'' α h₀.le h₁.le)

/-- **The betweenness axiom** for a binary relation `R` on the lotteries over `Z`, `R L L'` read
as `L ≿ L'` and `AntisymmRel R` as the indifference `∼`. Printed text:
`ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P3(a)`, the `— (definiens) —` row for
`SatisfiesBetweennessAxiom`. -/
def SatisfiesBetweennessAxiom (R : Lottery Z → Lottery Z → Prop) : Prop :=
  ∀ (L L' : Lottery Z) («λ» : ℝ) (h₀ : 0 < «λ») (h₁ : «λ» < 1),
    AntisymmRel R L L' → AntisymmRel R (L.mix L' «λ» h₀.le h₁.le) L

/-- **MIT2-P3(a).** A binary relation `R` on the lotteries over three outcomes that satisfies the
independence axiom satisfies the betweenness axiom. Printed text and hypothesis correspondence:
`ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P3(a)`. -/
theorem satisfiesBetweennessAxiom_of_satisfiesIndependenceAxiom
    {R : Lottery (Fin 3) → Lottery (Fin 3) → Prop} (hind : SatisfiesIndependenceAxiom R) :
    SatisfiesBetweennessAxiom R := by
  intro L L' lam h₀ h₁ h
  have hα₀ : 0 < 1 - lam := sub_pos.mpr h₁
  have hα₁ : 1 - lam < 1 := sub_lt_self 1 h₀
  have hswap : L'.mix L (1 - lam) hα₀.le hα₁.le = L.mix L' lam h₀.le h₁.le := by
    have e := Lottery.mix_mix_right L L' (α := 1) (γ := lam) zero_le_one le_rfl h₀.le h₁.le
      (by linarith) (by linarith)
    rw [Lottery.mix_one] at e
    exact e.trans (Lottery.mix_congr_weight L L' (mul_one lam) _ _ _ _)
  have hself : L.mix L (1 - lam) hα₀.le hα₁.le = L := Lottery.mix_self L (1 - lam) _ _
  have hfst := (hind L' L L (1 - lam) hα₀ hα₁).mp h.2
  have hsnd := (hind L L' L (1 - lam) hα₀ hα₁).mp h.1
  rw [hswap, hself] at hfst
  rw [hself, hswap] at hsnd
  exact ⟨hfst, hsnd⟩

/-- **The continuity axiom** for a binary relation `R` on the lotteries over `Z`, `R L L'` read as
`L ≿ L'`. Printed text: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P3(b1)`, the
`— (definiens) —` row for `SatisfiesContinuityAxiom`. -/
def SatisfiesContinuityAxiom (R : Lottery Z → Lottery Z → Prop) : Prop :=
  ∀ L L' L'' : Lottery Z,
    IsClosed {α : unitInterval |
        R (L.mix L' α (unitInterval.nonneg α) (unitInterval.le_one α)) L''} ∧
      IsClosed {α : unitInterval |
        R L'' (L.mix L' α (unitInterval.nonneg α) (unitInterval.le_one α))}

/-- **Indifference curves are straight lines**, for a binary relation `R` on the lotteries over
`Z`, `R L L'` read as `L ≿ L'` and `AntisymmRel R` as the indifference `∼`. Printed text, and the
election this rendering makes: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P3(b1)`, the
`— (definiens) —` row for `IndifferenceCurvesAreStraightLines`. -/
def IndifferenceCurvesAreStraightLines (R : Lottery Z → Lottery Z → Prop) : Prop :=
  ∀ L L' : Lottery Z, AntisymmRel R L L' →
    ∀ (α : ℝ) (h₀ : 0 ≤ α) (h₁ : α ≤ 1), AntisymmRel R (L.mix L' α h₀ h₁) L

/-- **MIT2-P3(b1).** A binary relation `R` on the lotteries over three outcomes that satisfies the
continuity axiom and the betweenness axiom has indifference curves that are straight lines.
Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS2.md`, entry
`MIT2-P3(b1)`. -/
theorem indifferenceCurvesAreStraightLines_of_satisfiesContinuityAxiom_of_satisfiesBetweennessAxiom
    {R : Lottery (Fin 3) → Lottery (Fin 3) → Prop} (hcont : SatisfiesContinuityAxiom R)
    (hbetw : SatisfiesBetweennessAxiom R) : IndifferenceCurvesAreStraightLines R := by
  intro L L' h α h₀ h₁
  have hdense : Dense (Set.Ioo (0 : unitInterval) 1) := by
    rw [dense_iff_closure_eq, closure_Ioo zero_ne_one, unitInterval.univ_eq_Icc]
  exact hdense.induction
    (P := fun β : unitInterval =>
      AntisymmRel R (L.mix L' β (unitInterval.nonneg β) (unitInterval.le_one β)) L)
    (fun β hβ => hbetw L L' β hβ.1 hβ.2 h) ((hcont L L' L).1.inter (hcont L L' L).2)
    ⟨α, h₀, h₁⟩

/-- **MIT2-P3(b2).** A binary relation `R` on the lotteries over three outcomes whose indifference
curves are straight lines satisfies the betweenness axiom. Printed text and hypothesis
correspondence: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P3(b2)`. -/
theorem satisfiesBetweennessAxiom_of_indifferenceCurvesAreStraightLines
    {R : Lottery (Fin 3) → Lottery (Fin 3) → Prop} (hstr : IndifferenceCurvesAreStraightLines R) :
    SatisfiesBetweennessAxiom R := by
  intro L L' lam h₀ h₁ h
  exact hstr L L' h lam h₀.le h₁.le

/-- **The indifference lines are parallel**, for a binary relation `R` on the lotteries over `Z`,
`R L L'` read as `L ≿ L'` and `AntisymmRel R` as the indifference `∼`: any two indifference curves
of `R` whose affine span in `Z → ℝ` has a one-dimensional direction have parallel affine spans.

Rendering elected: *parallel* is `AffineSubspace.Parallel`, one affine subspace a translate of the
other, so that a line is parallel to itself; parallel lines read as distinct lines that do not
meet is the reading not taken.

Printed text, and the elections this rendering makes: `ledger/exam-reference/MIT14121-PS2.md`,
entry `MIT2-P3(b3)`, the `— (definiens) —` row for `IndifferenceLinesAreParallel`. -/
def IndifferenceLinesAreParallel (R : Lottery Z → Lottery Z → Prop) : Prop :=
  ∀ L M : Lottery Z,
    Module.finrank ℝ (affineSpan ℝ (Subtype.val '' {N | AntisymmRel R N L})).direction = 1 →
    Module.finrank ℝ (affineSpan ℝ (Subtype.val '' {N | AntisymmRel R N M})).direction = 1 →
    (affineSpan ℝ (Subtype.val '' {N | AntisymmRel R N L})).Parallel
      (affineSpan ℝ (Subtype.val '' {N | AntisymmRel R N M}))

/-- (Internal helper for MIT2-P3(b3), not a registered item.) The linear form `x 1 + x 2`. -/
def b3Num (x : Fin 3 → ℝ) : ℝ := x 1 + x 2

/-- (Internal helper for MIT2-P3(b3), not a registered item.) The linear form
`x 0 + 2 * x 1 + x 2`. -/
def b3Den (x : Fin 3 → ℝ) : ℝ := x 0 + 2 * x 1 + x 2

/-- (Internal helper for MIT2-P3(b3), not a registered item.) `b3Rel L L'` holds iff
`b3Num L'.val * b3Den L.val ≤ b3Num L.val * b3Den L'.val`; it is represented by
`b3Num / b3Den` (`aux_b3Rel_iff_div_le`). -/
def b3Rel (L L' : Lottery (Fin 3)) : Prop :=
  b3Num L'.val * b3Den L.val ≤ b3Num L.val * b3Den L'.val

/-- (Internal helper for MIT2-P3(b3), not a registered item.) The lottery `(0, 1, 0)`. -/
def b3E1 : Lottery (Fin 3) :=
  ⟨![0, 1, 0], fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_three]⟩

/-- (Internal helper for MIT2-P3(b3), not a registered item.) The lottery `(1/2, 0, 1/2)`. -/
noncomputable def b3H : Lottery (Fin 3) :=
  ⟨![1 / 2, 0, 1 / 2], fun i => by fin_cases i <;> norm_num, by
    simp [Fin.sum_univ_three]; norm_num⟩

/-- (Internal helper for MIT2-P3(b3), not a registered item.) The lottery `(1/2, 1/2, 0)`. -/
noncomputable def b3M : Lottery (Fin 3) :=
  ⟨![1 / 2, 1 / 2, 0], fun i => by fin_cases i <;> norm_num, by
    simp [Fin.sum_univ_three]; norm_num⟩

/-- (Internal helper for MIT2-P3(b3), not a registered item.) The lottery `(2/3, 0, 1/3)`. -/
noncomputable def b3Q : Lottery (Fin 3) :=
  ⟨![2 / 3, 0, 1 / 3], fun i => by fin_cases i <;> norm_num, by
    simp [Fin.sum_univ_three]; norm_num⟩

/-- (Internal helper for MIT2-P3(b3), not a registered item.) The coordinates of `b3E1`. -/
lemma aux_b3E1_val : b3E1.val 0 = 0 ∧ b3E1.val 1 = 1 ∧ b3E1.val 2 = 0 := ⟨rfl, rfl, rfl⟩

/-- (Internal helper for MIT2-P3(b3), not a registered item.) The coordinates of `b3H`. -/
lemma aux_b3H_val : b3H.val 0 = 1 / 2 ∧ b3H.val 1 = 0 ∧ b3H.val 2 = 1 / 2 := ⟨rfl, rfl, rfl⟩

/-- (Internal helper for MIT2-P3(b3), not a registered item.) The coordinates of `b3M`. -/
lemma aux_b3M_val : b3M.val 0 = 1 / 2 ∧ b3M.val 1 = 1 / 2 ∧ b3M.val 2 = 0 := ⟨rfl, rfl, rfl⟩

/-- (Internal helper for MIT2-P3(b3), not a registered item.) The coordinates of `b3Q`. -/
lemma aux_b3Q_val : b3Q.val 0 = 2 / 3 ∧ b3Q.val 1 = 0 ∧ b3Q.val 2 = 1 / 3 := ⟨rfl, rfl, rfl⟩

/-- (Internal helper for MIT2-P3(b3), not a registered item.) The coordinates of a lottery over
`Fin 3` sum to `1`. -/
lemma aux_b3_sum (N : Lottery (Fin 3)) : N.val 0 + N.val 1 + N.val 2 = 1 := by
  simpa [Fin.sum_univ_three] using N.2.2

/-- (Internal helper for MIT2-P3(b3), not a registered item.) The coordinates of
`L.mix L' α h₀ h₁`. -/
lemma aux_b3_mix_val (L L' : Lottery (Fin 3)) (α : ℝ) (h₀ : 0 ≤ α) (h₁ : α ≤ 1) (j : Fin 3) :
    (L.mix L' α h₀ h₁).val j = α * L.val j + (1 - α) * L'.val j := by
  simp only [Lottery.mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- (Internal helper for MIT2-P3(b3), not a registered item.) `b3Num` of a mixture. -/
lemma aux_b3Num_mix (L L' : Lottery (Fin 3)) (α : ℝ) (h₀ : 0 ≤ α) (h₁ : α ≤ 1) :
    b3Num (L.mix L' α h₀ h₁).val = α * b3Num L.val + (1 - α) * b3Num L'.val := by
  simp only [b3Num, aux_b3_mix_val]
  ring

/-- (Internal helper for MIT2-P3(b3), not a registered item.) `b3Den` of a mixture. -/
lemma aux_b3Den_mix (L L' : Lottery (Fin 3)) (α : ℝ) (h₀ : 0 ≤ α) (h₁ : α ≤ 1) :
    b3Den (L.mix L' α h₀ h₁).val = α * b3Den L.val + (1 - α) * b3Den L'.val := by
  simp only [b3Den, aux_b3_mix_val]
  ring

/-- (Internal helper for MIT2-P3(b3), not a registered item.) Indifference under `b3Rel`. -/
lemma aux_b3Rel_antisymmRel_iff {L L' : Lottery (Fin 3)} :
    AntisymmRel b3Rel L L' ↔ b3Num L.val * b3Den L'.val = b3Num L'.val * b3Den L.val :=
  ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.symm.le, h.le⟩⟩

/-- (Internal helper for MIT2-P3(b3), not a registered item.) `b3Rel` satisfies the continuity
axiom. -/
lemma aux_b3Rel_satisfiesContinuityAxiom : SatisfiesContinuityAxiom b3Rel := by
  intro L L' L''
  have hn : Continuous fun α : unitInterval =>
      b3Num (L.mix L' α (unitInterval.nonneg α) (unitInterval.le_one α)).val := by
    simp only [aux_b3Num_mix]
    fun_prop
  have hd : Continuous fun α : unitInterval =>
      b3Den (L.mix L' α (unitInterval.nonneg α) (unitInterval.le_one α)).val := by
    simp only [aux_b3Den_mix]
    fun_prop
  exact ⟨isClosed_le (continuous_const.mul hd) (hn.mul continuous_const),
    isClosed_le (hn.mul continuous_const) (continuous_const.mul hd)⟩

/-- (Internal helper for MIT2-P3(b3), not a registered item.) `b3Rel` satisfies the betweenness
axiom. -/
lemma aux_b3Rel_satisfiesBetweennessAxiom : SatisfiesBetweennessAxiom b3Rel := by
  intro L L' lam h₀ h₁ h
  rw [aux_b3Rel_antisymmRel_iff] at h ⊢
  rw [aux_b3Num_mix, aux_b3Den_mix]
  linear_combination (lam - 1) * h

/-- (Internal helper for MIT2-P3(b3), not a registered item.) `N` is indifferent to `b3E1` iff
`N.val 0 = N.val 2`. -/
lemma aux_b3_antisymmRel_e1_iff (N : Lottery (Fin 3)) :
    AntisymmRel b3Rel N b3E1 ↔ N.val 0 = N.val 2 := by
  obtain ⟨e0, e1, e2⟩ := aux_b3E1_val
  rw [aux_b3Rel_antisymmRel_iff]
  have hs := aux_b3_sum N
  simp only [b3Num, b3Den, e0, e1, e2]
  constructor <;> intro h <;> linarith

/-- (Internal helper for MIT2-P3(b3), not a registered item.) `N` is indifferent to `b3M` iff
`N.val 0 = N.val 1 + 2 * N.val 2`. -/
lemma aux_b3_antisymmRel_m_iff (N : Lottery (Fin 3)) :
    AntisymmRel b3Rel N b3M ↔ N.val 0 = N.val 1 + 2 * N.val 2 := by
  obtain ⟨m0, m1, m2⟩ := aux_b3M_val
  rw [aux_b3Rel_antisymmRel_iff]
  have hs := aux_b3_sum N
  simp only [b3Num, b3Den, m0, m1, m2]
  constructor <;> intro h <;> linarith

/-- (Internal helper for MIT2-P3(b3), not a registered item.) The vector span of the
indifference curve through `b3E1` is `ℝ ∙ (b3H.val -ᵥ b3E1.val)`. -/
lemma aux_b3_vectorSpan_e1 :
    vectorSpan ℝ (Subtype.val '' {N | AntisymmRel b3Rel N b3E1}) =
      ℝ ∙ (b3H.val -ᵥ b3E1.val) := by
  obtain ⟨h0, h1, h2⟩ := aux_b3H_val
  obtain ⟨e0, e1, e2⟩ := aux_b3E1_val
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro x ⟨a, ⟨p, hp, rfl⟩, b, ⟨q, hq, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨2 * (p.val 0 - q.val 0), ?_⟩
    have hp' := (aux_b3_antisymmRel_e1_iff p).1 hp
    have hq' := (aux_b3_antisymmRel_e1_iff q).1 hq
    have sp := aux_b3_sum p
    have sq := aux_b3_sum q
    funext i
    fin_cases i <;> simp [vsub_eq_sub, h0, h1, h2, e0, e1, e2] <;> linarith
  · rw [Submodule.span_singleton_le_iff_mem]
    refine vsub_mem_vectorSpan ℝ ⟨b3H, (aux_b3_antisymmRel_e1_iff b3H).2 ?_, rfl⟩
      ⟨b3E1, ⟨le_refl _, le_refl _⟩, rfl⟩
    rw [h0, h2]

/-- (Internal helper for MIT2-P3(b3), not a registered item.) The vector span of the
indifference curve through `b3M` is `ℝ ∙ (b3Q.val -ᵥ b3M.val)`. -/
lemma aux_b3_vectorSpan_m :
    vectorSpan ℝ (Subtype.val '' {N | AntisymmRel b3Rel N b3M}) =
      ℝ ∙ (b3Q.val -ᵥ b3M.val) := by
  obtain ⟨q0, q1, q2⟩ := aux_b3Q_val
  obtain ⟨m0, m1, m2⟩ := aux_b3M_val
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro x ⟨a, ⟨p, hp, rfl⟩, b, ⟨q, hq, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨6 * (p.val 0 - q.val 0), ?_⟩
    have hp' := (aux_b3_antisymmRel_m_iff p).1 hp
    have hq' := (aux_b3_antisymmRel_m_iff q).1 hq
    have sp := aux_b3_sum p
    have sq := aux_b3_sum q
    funext i
    fin_cases i <;> simp [vsub_eq_sub, q0, q1, q2, m0, m1, m2] <;> linarith
  · rw [Submodule.span_singleton_le_iff_mem]
    refine vsub_mem_vectorSpan ℝ ⟨b3Q, (aux_b3_antisymmRel_m_iff b3Q).2 ?_, rfl⟩
      ⟨b3M, ⟨le_refl _, le_refl _⟩, rfl⟩
    rw [q0, q1, q2]
    norm_num

/-- (Internal helper for MIT2-P3(b3), not a registered item.) If the vector span of `s` is
`ℝ ∙ d` with `d ≠ 0`, the direction of the affine span of `s` has `finrank` `1`. -/
lemma aux_b3_finrank_direction_eq_one {s : Set (Fin 3 → ℝ)} {d : Fin 3 → ℝ} (hd : d ≠ 0)
    (hs : vectorSpan ℝ s = ℝ ∙ d) : Module.finrank ℝ (affineSpan ℝ s).direction = 1 := by
  rw [direction_affineSpan, hs]
  exact (LinearEquiv.toSpanNonzeroSingleton ℝ (Fin 3 → ℝ) d hd).finrank_eq.symm.trans
    (CommSemiring.finrank_self ℝ)

/-- (Internal helper for MIT2-P3(b3), not a registered item.) The direction of the affine span
of the indifference curve through `b3E1` has `finrank` `1`. -/
lemma aux_b3_finrank_e1 :
    Module.finrank ℝ (affineSpan ℝ (Subtype.val '' {N | AntisymmRel b3Rel N b3E1})).direction
      = 1 := by
  refine aux_b3_finrank_direction_eq_one ?_ aux_b3_vectorSpan_e1
  intro h
  have h0 := congrFun h 0
  rw [vsub_eq_sub, Pi.sub_apply, aux_b3H_val.1, aux_b3E1_val.1] at h0
  norm_num at h0

/-- (Internal helper for MIT2-P3(b3), not a registered item.) The direction of the affine span
of the indifference curve through `b3M` has `finrank` `1`. -/
lemma aux_b3_finrank_m :
    Module.finrank ℝ (affineSpan ℝ (Subtype.val '' {N | AntisymmRel b3Rel N b3M})).direction
      = 1 := by
  refine aux_b3_finrank_direction_eq_one ?_ aux_b3_vectorSpan_m
  intro h
  have h0 := congrFun h 0
  rw [vsub_eq_sub, Pi.sub_apply, aux_b3Q_val.1, aux_b3M_val.1] at h0
  norm_num at h0

/-- (Internal helper for MIT2-P3(b3), not a registered item.) The affine spans of the
indifference curves through `b3E1` and through `b3M` are not parallel. -/
lemma aux_b3_not_parallel :
    ¬ (affineSpan ℝ (Subtype.val '' {N | AntisymmRel b3Rel N b3E1})).Parallel
        (affineSpan ℝ (Subtype.val '' {N | AntisymmRel b3Rel N b3M})) := by
  intro hpar
  have hdir := hpar.direction_eq
  rw [direction_affineSpan, direction_affineSpan, aux_b3_vectorSpan_e1,
    aux_b3_vectorSpan_m] at hdir
  have hmem : b3H.val -ᵥ b3E1.val ∈ ℝ ∙ (b3Q.val -ᵥ b3M.val) := by
    rw [← hdir]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hmem
  have c0 := congrFun ht 0
  have c1 := congrFun ht 1
  simp only [Pi.smul_apply, smul_eq_mul, vsub_eq_sub, Pi.sub_apply, aux_b3H_val.1,
    aux_b3H_val.2.1, aux_b3E1_val.1, aux_b3E1_val.2.1, aux_b3Q_val.1, aux_b3Q_val.2.1,
    aux_b3M_val.1, aux_b3M_val.2.1] at c0 c1
  linarith

/-- (Internal helper for MIT2-P3(b3), not a registered item.) `b3Rel` does not satisfy
`IndifferenceLinesAreParallel`. -/
lemma aux_b3Rel_not_indifferenceLinesAreParallel : ¬ IndifferenceLinesAreParallel b3Rel :=
  fun h => aux_b3_not_parallel (h b3E1 b3M aux_b3_finrank_e1 aux_b3_finrank_m)

/-- (Internal helper for MIT2-P3(b3), not a registered item.) Some binary relation on the
lotteries over three outcomes satisfies the continuity axiom and the betweenness axiom and does
not satisfy `IndifferenceLinesAreParallel`. -/
lemma aux_b3_exists_counterexample :
    ∃ R : Lottery (Fin 3) → Lottery (Fin 3) → Prop,
      SatisfiesContinuityAxiom R ∧ SatisfiesBetweennessAxiom R ∧
        ¬ IndifferenceLinesAreParallel R :=
  ⟨b3Rel, aux_b3Rel_satisfiesContinuityAxiom, aux_b3Rel_satisfiesBetweennessAxiom,
    aux_b3Rel_not_indifferenceLinesAreParallel⟩

/-- **MIT2-P3(b3).** Not every binary relation `R` on the lotteries over three outcomes that
satisfies the continuity axiom and the betweenness axiom has parallel indifference lines. Printed
text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P3(b3)`;
the class of relations the printed question ranges over is the election disclosed at that entry's
`— (conclusion) —` row. -/
theorem
  not_forall_indifferenceLinesAreParallel_of_satisfiesContinuityAxiom_of_satisfiesBetweennessAxiom :
    ¬ (∀ {R : Lottery (Fin 3) → Lottery (Fin 3) → Prop},
      SatisfiesContinuityAxiom R → SatisfiesBetweennessAxiom R →
        IndifferenceLinesAreParallel R) :=
  fun hP => aux_b3Rel_not_indifferenceLinesAreParallel
    (hP aux_b3Rel_satisfiesContinuityAxiom aux_b3Rel_satisfiesBetweennessAxiom)

/-- (Internal helper for MIT2-P3(b3), not a registered item.) `b3Den` is positive on
lotteries. -/
lemma aux_b3Den_pos (L : Lottery (Fin 3)) : 0 < b3Den L.val := by
  have hs := aux_b3_sum L
  have h1 := L.2.1 1
  simp only [b3Den]
  linarith

/-- (Internal helper for MIT2-P3(b3), not a registered item.) `b3Rel` is reflexive. -/
lemma aux_b3Rel_refl (L : Lottery (Fin 3)) : b3Rel L L := le_refl _

/-- (Internal helper for MIT2-P3(b3), not a registered item.) `b3Rel` is total. -/
lemma aux_b3Rel_total (L L' : Lottery (Fin 3)) : b3Rel L L' ∨ b3Rel L' L := le_total _ _

/-- (Internal helper for MIT2-P3(b3), not a registered item.) `b3Rel` is transitive. -/
lemma aux_b3Rel_trans {L L' L'' : Lottery (Fin 3)} (h₁ : b3Rel L L') (h₂ : b3Rel L' L'') :
    b3Rel L L'' := by
  have a := mul_le_mul_of_nonneg_right h₁ (aux_b3Den_pos L'').le
  have b := mul_le_mul_of_nonneg_right h₂ (aux_b3Den_pos L).le
  refine le_of_mul_le_mul_right ?_ (aux_b3Den_pos L')
  linarith

/-- (Internal helper for MIT2-P3(b3), not a registered item.) `b3Rel L L'` iff
`b3Num L'.val / b3Den L'.val ≤ b3Num L.val / b3Den L.val`. -/
lemma aux_b3Rel_iff_div_le (L L' : Lottery (Fin 3)) :
    b3Rel L L' ↔ b3Num L'.val / b3Den L'.val ≤ b3Num L.val / b3Den L.val := by
  rw [div_le_div_iff₀ (aux_b3Den_pos L') (aux_b3Den_pos L)]
  rfl

/-- (Internal helper for MIT2-P3(b3), not a registered item.) The upper and the lower contour
sets of `b3Rel` are closed in the lotteries. -/
lemma aux_b3Rel_isClosed_contours (L' : Lottery (Fin 3)) :
    IsClosed {L : Lottery (Fin 3) | b3Rel L L'} ∧ IsClosed {L : Lottery (Fin 3) | b3Rel L' L} := by
  have hv (i : Fin 3) : Continuous fun L : Lottery (Fin 3) => L.val i :=
    (continuous_apply i).comp continuous_subtype_val
  have hn : Continuous fun L : Lottery (Fin 3) => b3Num L.val := (hv 1).add (hv 2)
  have hd : Continuous fun L : Lottery (Fin 3) => b3Den L.val :=
    ((hv 0).add (continuous_const.mul (hv 1))).add (hv 2)
  exact ⟨isClosed_le (continuous_const.mul hd) (hn.mul continuous_const),
    isClosed_le (hn.mul continuous_const) (continuous_const.mul hd)⟩

/-- (Internal helper for MIT2-P3(b3), not a registered item.) `b3Rel` satisfies
`IndifferenceCurvesAreStraightLines`. -/
lemma aux_b3Rel_indifferenceCurvesAreStraightLines :
    IndifferenceCurvesAreStraightLines b3Rel := by
  intro L L' h α h₀ h₁
  rw [aux_b3Rel_antisymmRel_iff] at h ⊢
  rw [aux_b3Num_mix, aux_b3Den_mix]
  linear_combination (α - 1) * h

/-- (Internal helper for MIT2-P3(b3), not a registered item.) `b3Rel` does not satisfy the
independence axiom. -/
lemma aux_b3Rel_not_satisfiesIndependenceAxiom : ¬ SatisfiesIndependenceAxiom b3Rel := by
  intro hind
  have hHE1 : b3Rel b3H b3E1 :=
    ((aux_b3_antisymmRel_e1_iff b3H).2 (by rw [aux_b3H_val.1, aux_b3H_val.2.2])).1
  have h := (hind b3H b3E1 b3Q (1 / 2) (by norm_num) (by norm_num)).1 hHE1
  unfold b3Rel at h
  rw [aux_b3Num_mix, aux_b3Num_mix, aux_b3Den_mix, aux_b3Den_mix] at h
  obtain ⟨h0, h1, h2⟩ := aux_b3H_val
  obtain ⟨e0, e1, e2⟩ := aux_b3E1_val
  obtain ⟨q0, q1, q2⟩ := aux_b3Q_val
  simp only [b3Num, b3Den, h0, h1, h2, e0, e1, e2, q0, q1, q2] at h
  norm_num at h

/-- (Internal helper for MIT2-P3(b3), not a registered item.) Some
`Rubinstein.Lecture01.WeakPreference` on the lotteries over three outcomes has a relation that
satisfies the continuity axiom and the betweenness axiom and does not satisfy
`IndifferenceLinesAreParallel`. -/
lemma aux_b3_exists_weakPreference_counterexample :
    ∃ w : Rubinstein.Lecture01.WeakPreference (Lottery (Fin 3)),
      SatisfiesContinuityAxiom w.rel ∧ SatisfiesBetweennessAxiom w.rel ∧
        ¬ IndifferenceLinesAreParallel w.rel :=
  ⟨⟨b3Rel, aux_b3Rel_refl, fun L L' _ => aux_b3Rel_total L L', fun _ _ _ => aux_b3Rel_trans⟩,
    aux_b3Rel_satisfiesContinuityAxiom, aux_b3Rel_satisfiesBetweennessAxiom,
    aux_b3Rel_not_indifferenceLinesAreParallel⟩

/-- **MIT2-P3(c).** Some binary relation `R` on the lotteries over three outcomes satisfies the
betweenness axiom and does not satisfy the independence axiom. Printed text and hypothesis
correspondence: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P3(c)`; the reading of the
printed comparison is the election disclosed at that entry's `— (conclusion) —` row. -/
theorem exists_satisfiesBetweennessAxiom_and_not_satisfiesIndependenceAxiom :
    ∃ R : Lottery (Fin 3) → Lottery (Fin 3) → Prop,
      SatisfiesBetweennessAxiom R ∧ ¬ SatisfiesIndependenceAxiom R := by
  exact ⟨b3Rel, aux_b3Rel_satisfiesBetweennessAxiom, aux_b3Rel_not_satisfiesIndependenceAxiom⟩

end Exams.MIT14121.PS2
