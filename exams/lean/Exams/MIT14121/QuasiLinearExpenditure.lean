/-
`exams/pdf/mit-14121/MIT14121-PS3.pdf` — MIT 14.121 Problem Set 3, Question 3: the expenditure
function under quasi-linear preferences. Externally authored problem set; not a Rubinstein book
item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P3-T4`.
-/

import Exams.MIT14121.QuasiLinearIndirectUtility

namespace Exams.MIT14121.PS3

/-- **`e` is the expenditure at `(p, ū)`** for the utility function `u`: `e` is the cost at
prices `p` of a Hicksian demand at `(p, ū)`. Printed text:
`ledger/exam-reference/MIT14121-PS3.md`, entry `MIT3-P3-T4`, the `— (definiens) —` row for
`IsExpenditure`. -/
def IsExpenditure {n : ℕ} (u : ↥(consumptionSet n) → ℝ) (p : Fin n → ℝ) (ū e : ℝ) : Prop :=
  ∃ h : ↥(consumptionSet n), IsHicksianDemand u p ū h ∧ ∑ k, p k * h.val k = e

/-- **The separable expenditure form** at the prices in `P`: for some `c : ℝ → ℝ` and some
`φ : (Fin n → ℝ) → ℝ`, the function `(p, w) ↦ w + φ p` is an indirect utility function of `r`
at the prices in `P`, and every expenditure `e` at `(p, ū)` with `p` in `P` equals `c ū - φ p`.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the source's.

Printed text: `ledger/exam-reference/MIT14121-PS3.md`, entry `MIT3-P3-T4`, the
`— (answer form F) —` row. -/
def HasSeparableExpenditureForm {n : ℕ} (r : ↥(consumptionSet n) → ↥(consumptionSet n) → Prop)
    (u : ↥(consumptionSet n) → ℝ) (P : Set (Fin n → ℝ)) : Prop :=
  ∃ (c : ℝ → ℝ) (φ : (Fin n → ℝ) → ℝ), IsIndirectUtility r P (fun p w => w + φ p) ∧
    ∀ p ∈ P, ∀ ū e : ℝ, IsExpenditure u p ū e → e = c ū - φ p

/-- (Internal helper, not a book item.) -/
theorem u_le_of_isHicksianDemand {n : ℕ}
    {r : ↥(consumptionSet n) → ↥(consumptionSet n) → Prop} (hql : IsQuasiLinearInFirstGood r)
    {u : ↥(consumptionSet n) → ℝ} (hu : ∀ x y, r x y ↔ u x ≥ u y)
    {p : Fin n → ℝ} {i0 : Fin n} (hi0 : i0.val = 0) (hp0 : p i0 = 1)
    {ū : ℝ} {h : ↥(consumptionSet n)} (hh : IsHicksianDemand u p ū h)
    {y : ↥(consumptionSet n)} (hy : ū ≤ u y) : u h ≤ u y := by
  by_contra hlt
  obtain ⟨η, hη, hle⟩ := exists_le_shiftFirst_neg_of_lt hql hu (not_le.mp hlt)
  have hcost := hh.2 _ (hy.trans hle)
  rw [sum_mul_shiftFirst p (-η) h hi0, hp0, one_mul] at hcost
  linarith

/-- (Internal helper, not a book item.) -/
theorem cost_add_eq_of_isHicksianDemand {n : ℕ}
    {r : ↥(consumptionSet n) → ↥(consumptionSet n) → Prop} (hql : IsQuasiLinearInFirstGood r)
    {u : ↥(consumptionSet n) → ℝ} (hu : ∀ x y, r x y ↔ u x ≥ u y) {i0 : Fin n}
    (hi0 : i0.val = 0) {φ : (Fin n → ℝ) → ℝ}
    (hφ : IsIndirectUtility r {p | ∀ k : Fin n, k.val = 0 → p k = 1} (fun p w => w + φ p))
    {p p' : Fin n → ℝ} (hp : p ∈ {p : Fin n → ℝ | ∀ k : Fin n, k.val = 0 → p k = 1})
    (hp' : p' ∈ {p : Fin n → ℝ | ∀ k : Fin n, k.val = 0 → p k = 1})
    {ū : ℝ} {h h' : ↥(consumptionSet n)}
    (hh : IsHicksianDemand u p ū h) (hh' : IsHicksianDemand u p' ū h') :
    ∑ k, p k * h.val k + φ p = ∑ k, p' k * h'.val k + φ p' := by
  have h1 : u h ≤ u h' := u_le_of_isHicksianDemand hql hu hi0 (hp i0 hi0) hh hh'.1
  have h2 : u h' ≤ u h := u_le_of_isHicksianDemand hql hu hi0 (hp' i0 hi0) hh' hh.1
  have hm := isMarshallianDemand_of_isHicksianDemand hql hu hi0 (hp i0 hi0) hh
  have hm' := isMarshallianDemand_of_isHicksianDemand hql hu hi0 (hp' i0 hi0) hh'
  exact le_antisymm ((hφ p' hp' p hp _ _ h' h hm' hm).mp ((hu h' h).mpr h1))
    ((hφ p hp p' hp' _ _ h h' hm hm').mp ((hu h h').mpr h2))

/-- **`exams/pdf/mit-14121/MIT14121-PS3.pdf` — MIT 14.121 Problem Set 3, Question 3(c), second
sentence.** For a strictly convex relation that is quasi-linear in the first good and represented
by the utility function `u`, the expenditure function has the form `HasSeparableExpenditureForm`
at the prices whose first entry is `1`.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P3-T4`. -/
theorem hasSeparableExpenditureForm_of_isQuasiLinearInFirstGood {n : ℕ} (hn : 0 < n)
    {r : ↥(consumptionSet n) → ↥(consumptionSet n) → Prop}
    (hsc : IsStrictlyConvex r) (hql : IsQuasiLinearInFirstGood r)
    {u : ↥(consumptionSet n) → ℝ} (hu : ∀ x y, r x y ↔ u x ≥ u y) :
    HasSeparableExpenditureForm r u {p | ∀ k : Fin n, k.val = 0 → p k = 1} := by
  have hi0 : (⟨0, hn⟩ : Fin n).val = 0 := rfl
  obtain ⟨φ, hφ⟩ := exists_isIndirectUtility_wealth_add hn hsc hql hu
  have H : ∀ ū : ℝ, ∃ c₀ : ℝ, ∀ p ∈ {p : Fin n → ℝ | ∀ k : Fin n, k.val = 0 → p k = 1},
      ∀ h : ↥(consumptionSet n), IsHicksianDemand u p ū h → ∑ k, p k * h.val k + φ p = c₀ := by
    intro ū
    by_cases hD : ∃ p₀ ∈ {p : Fin n → ℝ | ∀ k : Fin n, k.val = 0 → p k = 1},
        ∃ h₀ : ↥(consumptionSet n), IsHicksianDemand u p₀ ū h₀
    · obtain ⟨p₀, hp₀, h₀, hh₀⟩ := hD
      exact ⟨_, fun p hp h hh => cost_add_eq_of_isHicksianDemand hql hu hi0 hφ hp hp₀ hh hh₀⟩
    · exact ⟨0, fun p hp h hh => absurd ⟨p, hp, h, hh⟩ hD⟩
  choose c hc using H
  refine ⟨c, φ, hφ, fun p hp ū e he => ?_⟩
  obtain ⟨h, hh, hcost⟩ := he
  have h1 := hc ū p hp h hh
  linarith

end Exams.MIT14121.PS3
