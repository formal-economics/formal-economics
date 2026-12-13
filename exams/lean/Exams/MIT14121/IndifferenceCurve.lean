/-
`exams/pdf/mit-14121/MIT14121-PS4.pdf` — MIT 14.121 Problem Set 4, Question 1(c). Externally
authored problem set; not a Rubinstein book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS4.md`, entries
`MIT4-P1-T3`, `MIT4-P1-T4` and `MIT4-P1-T5`; the shape of `MIT4-P1-T4`'s registered statement is
elected at that entry's `— (conclusion) —` row.
-/

import Exams.MIT14121.UtilityFromExpenditure
import Rubinstein.Lecture05.ConsumerProblem

namespace Exams.MIT14121.PS4

/-- **`exams/pdf/mit-14121/MIT14121-PS4.pdf` — MIT 14.121 Problem Set 4, Question 1(c), its first
two sentences.** For a continuous, strictly increasing (`StrictMono`) and quasi-concave utility
function `u` on `ℝ²₊` whose least cost of reaching each of its levels `u x` at strictly positive
prices `p₁`, `p₂` is `p₁ * p₂ / (p₁ + p₂) * u x`, for reals `u₀` and `x₁` with
`x₁ ∈ firstGoodRange u₀`, and for a real `p₂` with `0 < p₂`: every `x₂` such that a bundle with
first coordinate `x₁` and second coordinate `x₂` lies in the budget set at the prices `(1, p₂)`
and the wealth `1 * p₂ / (1 + p₂) * u₀` is the second coordinate of a bundle whose first
coordinate is `x₁` and whose utility is at most `u₀`.

**Added condition, ours and not the document's: `hp₂ : 0 < p₂`.** It is filed BOOK-ISSUE, with
the counterexample that makes it load-bearing, at the `hp₂` row of entry `MIT4-P1-T3`; the
printed sentences are registered untouched as the book-literal record `MIT4-P1-T3-book`.

Printed text, hypothesis correspondence, and the election disclosed at the `— (conclusion) —`
row: `ledger/exam-reference/MIT14121-PS4.md`, entry `MIT4-P1-T3`. The binders `u`, `hcont`,
`hinc`, `hqc` and `hexp` are those of `isIdentityOnAxes_of_expenditure_eq`, reused unchanged. -/
theorem affordable_subset_utility_le_of_expenditure_eq
    (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hcont : Continuous u) (hinc : StrictMono u)
    (hqc : Rubinstein.Lecture04.IsQuasiconcaveOnOrthant u)
    (hexp : ∀ p₁ p₂ : ℝ, 0 < p₁ → 0 < p₂ → ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
      IsLeast
        ((fun y : ↥(Rubinstein.Lecture04.nonnegOrthant 2) => p₁ * y.val 0 + p₂ * y.val 1) ''
          {y | u x ≤ u y})
        (p₁ * p₂ / (p₁ + p₂) * u x))
    (u₀ x₁ : ℝ) (hx₁ : x₁ ∈ firstGoodRange u₀) (p₂ : ℝ) (hp₂ : 0 < p₂) :
    {x₂ : ℝ | ∃ x ∈ Rubinstein.Lecture05.budgetSet ![1, p₂] (1 * p₂ / (1 + p₂) * u₀),
        x.val 0 = x₁ ∧ x.val 1 = x₂} ⊆
      {x₂ : ℝ | ∃ x : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
        x.val 0 = x₁ ∧ x.val 1 = x₂ ∧ u x ≤ u₀} := by
  rintro x₂ ⟨x, hxB, hx0, hx1⟩
  refine ⟨x, hx0, hx1, ?_⟩
  have hlow : 1 * p₂ / (1 + p₂) * u x ≤ 1 * x.val 0 + p₂ * x.val 1 :=
    (hexp 1 p₂ one_pos hp₂ x).2 ⟨x, le_refl (u x), rfl⟩
  have hsum : ∑ k, ![1, p₂] k * x.val k ≤ 1 * p₂ / (1 + p₂) * u₀ := hxB
  rw [Fin.sum_univ_two] at hsum
  have hcost : 1 * x.val 0 + p₂ * x.val 1 ≤ 1 * p₂ / (1 + p₂) * u₀ := hsum
  have hc : 0 < 1 * p₂ / (1 + p₂) := div_pos (mul_pos one_pos hp₂) (add_pos one_pos hp₂)
  exact le_of_mul_le_mul_left (hlow.trans hcost) hc

set_option linter.style.longLine false in
/-!
## Question 1(c), its first two sentences as printed — the book-literal record `MIT4-P1-T3-book`

RECORD-SHAPE: NO DECLARATION — the book defines no "set of values of x₂" at this object type; nothing is registered under this ID.

The record — its rows, its vocabulary test and its falsity line — is the ledger entry
`MIT4-P1-T3-book` (`ledger/exam-reference/MIT14121-PS4.md`), paired with the corrected self-set
target `affordable_subset_utility_le_of_expenditure_eq` above.

Artifact provenance: the tracked slice `ledger/audit-log/MIT14121-PS4.md`, entry
*2026-10-11 — AUDIT-FINDINGS of `MIT4-P1`* (added at commit `c4aaac51`) and entry
*2026-10-11 — AUDIT-VERDICT of `MIT4-P1`* (added at commit `12cb8bfc`).
-/

/-- **The budget line's height at `x₁`, a lower bound of the indifference curve there**:
`1 * x₁ + p₂ * m = 1 * p₂ / (1 + p₂) * u₀`, and every bundle `x` with `x.val 0 = x₁` and
`u x = u₀` has `m ≤ x.val 1`, with `m = x.val 1` exactly when the cost
`1 * x.val 0 + p₂ * x.val 1` of `x` is the least cost, at the prices `(1, p₂)`, of a bundle whose
utility is at least `u₀`.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the source's.

Printed text: `ledger/exam-reference/MIT14121-PS4.md`, entry `MIT4-P1-T4`, the
`— (answer form F) —` row. -/
def IsBudgetLineLowerBound (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (u₀ x₁ p₂ m : ℝ) : Prop :=
  1 * x₁ + p₂ * m = 1 * p₂ / (1 + p₂) * u₀ ∧
    ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 2), x.val 0 = x₁ → u x = u₀ →
      m ≤ x.val 1 ∧
        (m = x.val 1 ↔
          IsLeast
            ((fun y : ↥(Rubinstein.Lecture04.nonnegOrthant 2) => 1 * y.val 0 + p₂ * y.val 1) ''
              {y | u₀ ≤ u y})
            (1 * x.val 0 + p₂ * x.val 1))

/-- (Internal helper, unregistered; not a book item.) `b` lies in the set of second coordinates
`x.val 1` of the bundles `x` with `x.val 0 = x₁` in the budget set at the prices `(1, p₂)` and
the wealth `w` exactly when `0 ≤ x₁`, `0 ≤ b` and `1 * x₁ + p₂ * b ≤ w`. -/
theorem aux_mem_budgetSlice_iff (p₂ w x₁ b : ℝ) :
    b ∈ {x₂ : ℝ | ∃ x ∈ Rubinstein.Lecture05.budgetSet ![1, p₂] w,
        x.val 0 = x₁ ∧ x.val 1 = x₂} ↔
      0 ≤ x₁ ∧ 0 ≤ b ∧ 1 * x₁ + p₂ * b ≤ w := by
  constructor
  · rintro ⟨x, hxB, hx0, hx1⟩
    have hsum : ∑ k, ![1, p₂] k * x.val k ≤ w := hxB
    rw [Fin.sum_univ_two] at hsum
    have hcost : 1 * x.val 0 + p₂ * x.val 1 ≤ w := hsum
    have h0 : 0 ≤ x.val 0 := x.property 0
    have h1 : 0 ≤ x.val 1 := x.property 1
    rw [hx0, hx1] at hcost
    rw [hx0] at h0
    rw [hx1] at h1
    exact ⟨h0, h1, hcost⟩
  · rintro ⟨h0, hb, hc⟩
    refine ⟨⟨![x₁, b], Fin.forall_fin_two.mpr ⟨h0, hb⟩⟩, ?_, rfl, rfl⟩
    change ∑ k, ![1, p₂] k * ![x₁, b] k ≤ w
    rw [Fin.sum_univ_two]
    exact hc

/-- (Internal helper, unregistered; not a book item.) If `m` is a greatest element of the set of
second coordinates `x.val 1` of the bundles `x` with `x.val 0 = x₁` in the budget set at the
prices `(1, p₂)` and the wealth `w`, then `0 < p₂`. -/
theorem aux_pos_of_isGreatest_budgetSlice {p₂ w x₁ m : ℝ}
    (hm : IsGreatest {x₂ : ℝ | ∃ x ∈ Rubinstein.Lecture05.budgetSet ![1, p₂] w,
        x.val 0 = x₁ ∧ x.val 1 = x₂} m) :
    0 < p₂ := by
  obtain ⟨h0, hm0, hc⟩ := (aux_mem_budgetSlice_iff p₂ w x₁ m).1 hm.1
  by_contra hp
  push Not at hp
  have hc' : 1 * x₁ + p₂ * (m + 1) ≤ w := by linarith
  have hle : m + 1 ≤ m :=
    hm.2 ((aux_mem_budgetSlice_iff p₂ w x₁ (m + 1)).2 ⟨h0, by linarith, hc'⟩)
  linarith

/-- (Internal helper, unregistered; not a book item.) If `0 < p₂` and `m` is a greatest element
of the set of second coordinates `x.val 1` of the bundles `x` with `x.val 0 = x₁` in the budget
set at the prices `(1, p₂)` and the wealth `w`, then `1 * x₁ + p₂ * m = w`. -/
theorem aux_cost_eq_of_isGreatest_budgetSlice {p₂ w x₁ m : ℝ} (hp₂ : 0 < p₂)
    (hm : IsGreatest {x₂ : ℝ | ∃ x ∈ Rubinstein.Lecture05.budgetSet ![1, p₂] w,
        x.val 0 = x₁ ∧ x.val 1 = x₂} m) :
    1 * x₁ + p₂ * m = w := by
  obtain ⟨h0, hm0, hc⟩ := (aux_mem_budgetSlice_iff p₂ w x₁ m).1 hm.1
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (w - 1 * x₁) / p₂ := ⟨_, rfl⟩
  have hpt : p₂ * t = w - 1 * x₁ := by
    rw [ht]
    exact mul_div_cancel₀ _ hp₂.ne'
  have hmt' : p₂ * m ≤ p₂ * t := by linarith
  have hmt : m ≤ t := le_of_mul_le_mul_left hmt' hp₂
  have htm : t ≤ m :=
    hm.2 ((aux_mem_budgetSlice_iff p₂ w x₁ t).2 ⟨h0, hm0.trans hmt, by linarith⟩)
  have htm' : p₂ * t ≤ p₂ * m := mul_le_mul_of_nonneg_left htm hp₂.le
  linarith

/-- (Internal helper, unregistered; not a book item.) Given `hexp`, `0 < p₂` and
`1 * x₁ + p₂ * m = 1 * p₂ / (1 + p₂) * u₀`, `IsBudgetLineLowerBound u u₀ x₁ p₂ m` holds. -/
theorem aux_isBudgetLineLowerBound_of_cost_eq
    (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hexp : ∀ p₁ p₂ : ℝ, 0 < p₁ → 0 < p₂ → ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
      IsLeast
        ((fun y : ↥(Rubinstein.Lecture04.nonnegOrthant 2) => p₁ * y.val 0 + p₂ * y.val 1) ''
          {y | u x ≤ u y})
        (p₁ * p₂ / (p₁ + p₂) * u x))
    {u₀ x₁ p₂ m : ℝ} (hp₂ : 0 < p₂) (hcost : 1 * x₁ + p₂ * m = 1 * p₂ / (1 + p₂) * u₀) :
    IsBudgetLineLowerBound u u₀ x₁ p₂ m := by
  refine ⟨hcost, fun x hx0 hux => ?_⟩
  have H := hexp 1 p₂ one_pos hp₂ x
  rw [hux] at H
  have hlow : 1 * p₂ / (1 + p₂) * u₀ ≤ 1 * x.val 0 + p₂ * x.val 1 := H.2 ⟨x, hux.ge, rfl⟩
  rw [hx0] at hlow
  have hle' : p₂ * m ≤ p₂ * x.val 1 := by linarith
  refine ⟨le_of_mul_le_mul_left hle' hp₂, ⟨fun hmx => ?_, fun hL => ?_⟩⟩
  · have hc : 1 * x.val 0 + p₂ * x.val 1 = 1 * p₂ / (1 + p₂) * u₀ := by
      rw [hx0, ← hmx]
      exact hcost
    rw [hc]
    exact H
  · have hc : 1 * x.val 0 + p₂ * x.val 1 = 1 * p₂ / (1 + p₂) * u₀ := hL.unique H
    rw [hx0] at hc
    have heq : p₂ * x.val 1 = p₂ * m := by linarith
    exact (mul_left_cancel₀ hp₂.ne' heq).symm

/-- **`exams/pdf/mit-14121/MIT14121-PS4.pdf` — MIT 14.121 Problem Set 4, Question 1(c), its third
sentence.** For a continuous, strictly increasing (`StrictMono`) and quasi-concave utility
function `u` on `ℝ²₊` whose least cost of reaching each of its levels `u x` at strictly positive
prices `p₁`, `p₂` is `p₁ * p₂ / (p₁ + p₂) * u x`, for reals `u₀` and `x₁` with
`x₁ ∈ firstGoodRange u₀`, and for a real `p₂`: every greatest element `m` of the set of `x₂` such
that a bundle with first coordinate `x₁` and second coordinate `x₂` lies in the budget set at the
prices `(1, p₂)` and the wealth `1 * p₂ / (1 + p₂) * u₀` satisfies
`IsBudgetLineLowerBound u u₀ x₁ p₂ m`.

Printed text, hypothesis correspondence, and the elections disclosed at the `— (conclusion) —`
row: `ledger/exam-reference/MIT14121-PS4.md`, entry `MIT4-P1-T4`. The binders `u`, `hcont`,
`hinc`, `hqc` and `hexp` are those of `isIdentityOnAxes_of_expenditure_eq`, reused unchanged, and
the set is the left side of the inclusion `affordable_subset_utility_le_of_expenditure_eq`
concludes. -/
theorem largest_affordable_isBudgetLineLowerBound_of_expenditure_eq
    (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hcont : Continuous u) (hinc : StrictMono u)
    (hqc : Rubinstein.Lecture04.IsQuasiconcaveOnOrthant u)
    (hexp : ∀ p₁ p₂ : ℝ, 0 < p₁ → 0 < p₂ → ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
      IsLeast
        ((fun y : ↥(Rubinstein.Lecture04.nonnegOrthant 2) => p₁ * y.val 0 + p₂ * y.val 1) ''
          {y | u x ≤ u y})
        (p₁ * p₂ / (p₁ + p₂) * u x))
    (u₀ x₁ : ℝ) (hx₁ : x₁ ∈ firstGoodRange u₀) (p₂ : ℝ) :
    ∀ m : ℝ,
      IsGreatest
        {x₂ : ℝ | ∃ x ∈ Rubinstein.Lecture05.budgetSet ![1, p₂] (1 * p₂ / (1 + p₂) * u₀),
          x.val 0 = x₁ ∧ x.val 1 = x₂} m →
        IsBudgetLineLowerBound u u₀ x₁ p₂ m := by
  intro m hm
  have hp₂ : 0 < p₂ := aux_pos_of_isGreatest_budgetSlice hm
  exact aux_isBudgetLineLowerBound_of_cost_eq u hexp hp₂
    (aux_cost_eq_of_isGreatest_budgetSlice hp₂ hm)

/-- **The square of `√u₀ − √x₁`**, `(Real.sqrt u₀ - Real.sqrt x₁) ^ 2` — the answer form of entry
`MIT4-P1-T5`.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the source's.

Printed text: `ledger/exam-reference/MIT14121-PS4.md`, entry `MIT4-P1-T5`, the
`— (answer form F) —` row. -/
noncomputable def indifferenceCurveSecondGood (x₁ u₀ : ℝ) : ℝ :=
  (Real.sqrt u₀ - Real.sqrt x₁) ^ 2

/-- (Internal helper, unregistered; not a book item.) If `0 < a`, `0 < b` and
`b * a / (b + a) * v ≤ b * a ^ 2 + a * b ^ 2`, then `v ≤ (a + b) ^ 2`. -/
theorem aux_le_sq_add_of_mul_le {a b v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : b * a / (b + a) * v ≤ b * a ^ 2 + a * b ^ 2) : v ≤ (a + b) ^ 2 := by
  have hc : 0 < b * a / (b + a) := by positivity
  have hid : b * a ^ 2 + a * b ^ 2 = b * a / (b + a) * (a + b) ^ 2 := by
    field_simp
    ring
  rw [hid] at h
  exact le_of_mul_le_mul_left h hc

/-- (Internal helper, unregistered; not a book item.) If `0 < a`, `0 < b`, `0 ≤ α`, `0 ≤ β`,
`b * α ^ 2 + a * β ^ 2 = a * b * (a + b)` and `(a + b) ^ 2 ≤ (α + β) ^ 2`, then `α = a` and
`β = b`. -/
theorem aux_eq_of_cost_eq_of_sq_add_le {a b α β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hcost : b * α ^ 2 + a * β ^ 2 = a * b * (a + b))
    (hsq : (a + b) ^ 2 ≤ (α + β) ^ 2) : α = a ∧ β = b := by
  have hab : 0 < a * b := mul_pos ha hb
  have h1 : (b * α - a * β) ^ 2 = 0 := by
    nlinarith [sq_nonneg (b * α - a * β), mul_le_mul_of_nonneg_left hsq hab.le]
  have h2 : b * α = a * β := by
    have h := (pow_eq_zero_iff (n := 2) (by norm_num)).mp h1
    linarith
  have h3 : α + β = a + b := by
    have hsq' : (α + β) ^ 2 = (a + b) ^ 2 := by nlinarith
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq'
  constructor
  · nlinarith
  · nlinarith

/-- (Internal helper, unregistered; not a book item.) Given `hexp`, `u z ≤ (a + b) ^ 2` at every
bundle `z` with `z.val 0 = a ^ 2` and `z.val 1 = b ^ 2`, where `0 ≤ a` and `0 ≤ b`. -/
theorem aux_utility_le_sq_add (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hexp : ∀ p₁ p₂ : ℝ, 0 < p₁ → 0 < p₂ → ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
      IsLeast
        ((fun y : ↥(Rubinstein.Lecture04.nonnegOrthant 2) => p₁ * y.val 0 + p₂ * y.val 1) ''
          {y | u x ≤ u y})
        (p₁ * p₂ / (p₁ + p₂) * u x))
    (z : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz0 : z.val 0 = a ^ 2) (hz1 : z.val 1 = b ^ 2) : u z ≤ (a + b) ^ 2 := by
  rcases ha.eq_or_lt with rfl | ha'
  · have h := aux_utility_le_coord1_of_coord0_eq_zero u hexp z (by rw [hz0]; norm_num)
    rw [hz1] at h
    rw [zero_add]
    exact h
  rcases hb.eq_or_lt with rfl | hb'
  · have h := aux_utility_le_coord0_of_coord1_eq_zero u hexp z (by rw [hz1]; norm_num)
    rw [hz0] at h
    rw [add_zero]
    exact h
  have hlow : b * a / (b + a) * u z ≤ b * z.val 0 + a * z.val 1 :=
    (hexp b a hb' ha' z).2 ⟨z, le_refl (u z), rfl⟩
  rw [hz0, hz1] at hlow
  exact aux_le_sq_add_of_mul_le ha' hb' hlow

/-- (Internal helper, unregistered; not a book item.) Given `hexp`, `0 < a`, `0 < b` and a bundle
`e` with `u e = (a + b) ^ 2`, `(a + b) ^ 2 ≤ u z` at every bundle `z` with `z.val 0 = a ^ 2` and
`z.val 1 = b ^ 2`. -/
theorem aux_sq_add_le_utility (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hexp : ∀ p₁ p₂ : ℝ, 0 < p₁ → 0 < p₂ → ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
      IsLeast
        ((fun y : ↥(Rubinstein.Lecture04.nonnegOrthant 2) => p₁ * y.val 0 + p₂ * y.val 1) ''
          {y | u x ≤ u y})
        (p₁ * p₂ / (p₁ + p₂) * u x))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (e : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) (he : u e = (a + b) ^ 2)
    (z : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) (hz0 : z.val 0 = a ^ 2)
    (hz1 : z.val 1 = b ^ 2) : (a + b) ^ 2 ≤ u z := by
  obtain ⟨y, hy, hyeq⟩ := (hexp b a hb ha e).1
  have hy' : u e ≤ u y := hy
  have hyeq' : b * y.val 0 + a * y.val 1 = b * a / (b + a) * u e := hyeq
  have hy0 : Real.sqrt (y.val 0) ^ 2 = y.val 0 := Real.sq_sqrt (y.property 0)
  have hy1 : Real.sqrt (y.val 1) ^ 2 = y.val 1 := Real.sq_sqrt (y.property 1)
  have hle : u y ≤ (Real.sqrt (y.val 0) + Real.sqrt (y.val 1)) ^ 2 :=
    aux_utility_le_sq_add u hexp y (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hy0.symm hy1.symm
  have hcost : b * Real.sqrt (y.val 0) ^ 2 + a * Real.sqrt (y.val 1) ^ 2 = a * b * (a + b) := by
    rw [hy0, hy1, hyeq', he]
    field_simp
    ring
  have hsq : (a + b) ^ 2 ≤ (Real.sqrt (y.val 0) + Real.sqrt (y.val 1)) ^ 2 := by
    rw [← he]
    exact hy'.trans hle
  obtain ⟨hα, hβ⟩ :=
    aux_eq_of_cost_eq_of_sq_add_le ha hb (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hcost hsq
  have h0 : y.val 0 = z.val 0 := by rw [← hy0, hα, hz0]
  have h1 : y.val 1 = z.val 1 := by rw [← hy1, hβ, hz1]
  have hyz : y = z := Subtype.ext (funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩))
  rw [← hyz, ← he]
  exact hy'

/-- (Internal helper, unregistered; not a book item.) Given `hcont`, `hinc`, `hqc` and `hexp`,
`u z = (a + b) ^ 2` at every bundle `z` with `z.val 0 = a ^ 2` and `z.val 1 = b ^ 2`, where
`0 ≤ a` and `0 ≤ b`. -/
theorem aux_utility_eq_sq_add (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hcont : Continuous u) (hinc : StrictMono u)
    (hqc : Rubinstein.Lecture04.IsQuasiconcaveOnOrthant u)
    (hexp : ∀ p₁ p₂ : ℝ, 0 < p₁ → 0 < p₂ → ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
      IsLeast
        ((fun y : ↥(Rubinstein.Lecture04.nonnegOrthant 2) => p₁ * y.val 0 + p₂ * y.val 1) ''
          {y | u x ≤ u y})
        (p₁ * p₂ / (p₁ + p₂) * u x))
    (z : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz0 : z.val 0 = a ^ 2) (hz1 : z.val 1 = b ^ 2) : u z = (a + b) ^ 2 := by
  have hT1 := isIdentityOnAxes_of_expenditure_eq u hcont hinc hqc hexp
  rcases ha.eq_or_lt with rfl | ha'
  · rw [hT1.2 z (by rw [hz0]; norm_num), hz1, zero_add]
  rcases hb.eq_or_lt with rfl | hb'
  · rw [hT1.1 z (by rw [hz1]; norm_num), hz0, add_zero]
  obtain ⟨e, he0, he1⟩ : ∃ e : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
      e.val 0 = (a + b) ^ 2 ∧ e.val 1 = 0 :=
    ⟨⟨![(a + b) ^ 2, 0], Fin.forall_fin_two.mpr ⟨sq_nonneg _, le_refl 0⟩⟩, rfl, rfl⟩
  have he : u e = (a + b) ^ 2 := by rw [hT1.1 e he1, he0]
  exact le_antisymm (aux_utility_le_sq_add u hexp z ha hb hz0 hz1)
    (aux_sq_add_le_utility u hexp ha' hb' e he z hz0 hz1)

/-- **`exams/pdf/mit-14121/MIT14121-PS4.pdf` — MIT 14.121 Problem Set 4, Question 1(c), its fourth
sentence.** For a continuous, strictly increasing (`StrictMono`) and quasi-concave utility
function `u` on `ℝ²₊` whose least cost of reaching each of its levels `u x` at strictly positive
prices `p₁`, `p₂` is `p₁ * p₂ / (p₁ + p₂) * u x`, and for reals `u₀` and `x₁` with
`x₁ ∈ firstGoodRange u₀`: a real `x₂` is the second coordinate of a bundle whose first coordinate
is `x₁` and whose utility is `u₀` exactly when `x₂ = indifferenceCurveSecondGood x₁ u₀`.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS4.md`, entry
`MIT4-P1-T5`. The binders `u`, `hcont`, `hinc`, `hqc` and `hexp` are those of
`isIdentityOnAxes_of_expenditure_eq`, reused unchanged. -/
theorem exists_utility_eq_iff_eq_indifferenceCurveSecondGood_of_expenditure_eq
    (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hcont : Continuous u) (hinc : StrictMono u)
    (hqc : Rubinstein.Lecture04.IsQuasiconcaveOnOrthant u)
    (hexp : ∀ p₁ p₂ : ℝ, 0 < p₁ → 0 < p₂ → ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
      IsLeast
        ((fun y : ↥(Rubinstein.Lecture04.nonnegOrthant 2) => p₁ * y.val 0 + p₂ * y.val 1) ''
          {y | u x ≤ u y})
        (p₁ * p₂ / (p₁ + p₂) * u x))
    (u₀ x₁ : ℝ) (hx₁ : x₁ ∈ firstGoodRange u₀) :
    ∀ x₂ : ℝ,
      (∃ x : ↥(Rubinstein.Lecture04.nonnegOrthant 2), x.val 0 = x₁ ∧ x.val 1 = x₂ ∧ u x = u₀) ↔
        x₂ = indifferenceCurveSecondGood x₁ u₀ := by
  intro x₂
  obtain ⟨h0, h1⟩ := hx₁
  have hu₀ : 0 ≤ u₀ := h0.trans h1
  constructor
  · rintro ⟨x, hx0, hx1, hux⟩
    have hx₂ : 0 ≤ x₂ := by
      rw [← hx1]
      exact x.property 1
    have key := aux_utility_eq_sq_add u hcont hinc hqc hexp x (Real.sqrt_nonneg x₁)
      (Real.sqrt_nonneg x₂) (by rw [hx0, Real.sq_sqrt h0]) (by rw [hx1, Real.sq_sqrt hx₂])
    rw [hux] at key
    have hs : Real.sqrt u₀ = Real.sqrt x₁ + Real.sqrt x₂ := by
      rw [key]
      exact Real.sqrt_sq (by positivity)
    unfold indifferenceCurveSecondGood
    rw [hs, add_sub_cancel_left, Real.sq_sqrt hx₂]
  · rintro rfl
    obtain ⟨z, hz0, hz1⟩ : ∃ z : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
        z.val 0 = x₁ ∧ z.val 1 = indifferenceCurveSecondGood x₁ u₀ :=
      ⟨⟨![x₁, indifferenceCurveSecondGood x₁ u₀], Fin.forall_fin_two.mpr ⟨h0, sq_nonneg _⟩⟩,
        rfl, rfl⟩
    refine ⟨z, hz0, hz1, ?_⟩
    have hb : 0 ≤ Real.sqrt u₀ - Real.sqrt x₁ := sub_nonneg.mpr (Real.sqrt_le_sqrt h1)
    rw [aux_utility_eq_sq_add u hcont hinc hqc hexp z (Real.sqrt_nonneg x₁) hb
      (by rw [hz0, Real.sq_sqrt h0]) hz1, add_sub_cancel, Real.sq_sqrt hu₀]

end Exams.MIT14121.PS4
