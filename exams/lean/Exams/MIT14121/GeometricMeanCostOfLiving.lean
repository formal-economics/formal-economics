/-
`exams/pdf/mit-14121/MIT14121-PS5.pdf` (sha256 `2404d780…`) — MIT 14.121 Problem Set 5,
Question 3, sub-part (d), its second sentence: the comparison of the Paasche and Laspeyres price
indexes of the price change of its sub-part (c) with the cost-of-living adjustment suggested by
the compensating variation, for the consumer whose indirect utility function the question's setup
sentence prints. Externally authored problem set; not a Rubinstein book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS5.md`, entry
`MIT5-P3-T5`.
-/

import Exams.MIT14121.GeometricMeanPriceIndexes

namespace Exams.MIT14121.PS5

/-- **The cost-of-living adjustment suggested by the compensating variation** of the change of
the prices from `p0` to `p1`, for the consumer with utility function `u` at the income `w`: `a`
is `(w - c) / w`, where `c` is the compensating variation `w - E`, with `u0` the greatest value
of `u` on the budget set at the prices `p0` and the income `w` and `E` the least value of
`∑ k, p1 k * x.val k` over the bundles `x` with `u0 ≤ u x`. Printed text:
`ledger/exam-reference/MIT14121-PS5.md`, entry `MIT5-P3-T5`, the `— (definiens) —` row for
`IsCostOfLivingAdjustment`. -/
def IsCostOfLivingAdjustment {L : ℕ} (u : ↥(Rubinstein.Lecture04.nonnegOrthant L) → ℝ)
    (p0 p1 : Fin L → ℝ) (w a : ℝ) : Prop :=
  ∃ c, (∃ u0, IsGreatest (u '' Rubinstein.Lecture05.budgetSet p0 w) u0 ∧
      ∃ E, IsLeast ((fun x : ↥(Rubinstein.Lecture04.nonnegOrthant L) =>
          ∑ k, p1 k * x.val k) '' {x | u0 ≤ u x}) E ∧ c = w - E) ∧
    a = (w - c) / w

/-- **The answer form `F`**, at the reals `l`, `q` and `a`: `a` lies in the open interval
`Set.Ioo q l` — `q < a` and `a < l`.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the source's.

Printed text: `ledger/exam-reference/MIT14121-PS5.md`, entry `MIT5-P3-T5`, the
`— (answer form F) —` row. -/
def IsAbovePaascheAndBelowLaspeyres (l q a : ℝ) : Prop :=
  a ∈ Set.Ioo q l

/-- **The Laspeyres and Paasche price indexes of the consumer of Question 3, at the price change
of its sub-part (c), compared with the cost-of-living adjustment suggested by the compensating
variation** — sub-target `T5` of `MIT5-P3`: for a utility function `u` on the nonnegative orthant
of two goods whose greatest value on the budget set `Rubinstein.Lecture05.budgetSet p I` is
`I / √(p 0 * p 1)` at every price vector `p` with both prices positive and every positive income
`I`, at reals `l`, `q` and `a` that are the Laspeyres price index, the Paasche price index
(`IsLaspeyresPriceIndex`, `IsPaaschePriceIndex`) and the cost-of-living adjustment suggested by
the compensating variation (`IsCostOfLivingAdjustment`) of the change of the prices from
`![100, 100]` to `![400, 100]` at the income `400`, the answer form
`IsAbovePaascheAndBelowLaspeyres` holds.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS5.md`, entry
`MIT5-P3-T5`. -/
theorem paasche_lt_costOfLivingAdjustment_lt_laspeyres
    (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hv : ∀ p : Fin 2 → ℝ, (∀ k, 0 < p k) → ∀ I : ℝ, 0 < I →
      IsGreatest (u '' Rubinstein.Lecture05.budgetSet p I) (I / Real.sqrt (p 0 * p 1)))
    (l q a : ℝ) :
    IsLaspeyresPriceIndex u ![100, 100] ![400, 100] 400 l →
      IsPaaschePriceIndex u ![100, 100] ![400, 100] 400 q →
        IsCostOfLivingAdjustment u ![100, 100] ![400, 100] 400 a →
          IsAbovePaascheAndBelowLaspeyres l q a := by
  intro hl hq ⟨c, hcv, ha⟩
  obtain ⟨rfl, rfl⟩ := (priceIndexes_iff_isFiveHalvesAndEightFifths u hv l q).mp ⟨hl, hq⟩
  obtain rfl : c = -400 := (compensatingVariation_iff_isNegFourHundred u hv c).mp hcv
  subst ha
  constructor <;> norm_num

end Exams.MIT14121.PS5
