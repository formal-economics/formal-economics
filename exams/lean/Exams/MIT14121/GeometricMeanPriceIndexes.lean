/-
`exams/pdf/mit-14121/MIT14121-PS5.pdf` (sha256 `2404d780…`) — MIT 14.121 Problem Set 5,
Question 3, sub-part (d), its first sentence: the Paasche and Laspeyres price indexes of the
price change of its sub-part (c), for the consumer whose indirect utility function the
question's setup sentence prints. Externally authored problem set; not a Rubinstein book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS5.md`, entry
`MIT5-P3-T4`.
-/

import Exams.MIT14121.GeometricMeanCompensatingVariation
import Exams.MIT14121.GeometricMeanHicksianDemand

namespace Exams.MIT14121.PS5

/-- **The Laspeyres price index** of the change of the prices from `p0` to `p1`, for the consumer
with utility function `u` at the income `w` before the change: `l` is
`(∑ k, p1 k * x.val k) / (∑ k, p0 k * x.val k)` at a bundle `x` solving the utility maximization
problem at the prices `p0` and the income `w` (`IsWalrasianDemand`). Printed text:
`ledger/exam-reference/MIT14121-PS5.md`, entry `MIT5-P3-T4`, the `— (definiens) —` row for
`IsLaspeyresPriceIndex`. -/
def IsLaspeyresPriceIndex {L : ℕ} (u : ↥(Rubinstein.Lecture04.nonnegOrthant L) → ℝ)
    (p0 p1 : Fin L → ℝ) (w l : ℝ) : Prop :=
  ∃ x, IsWalrasianDemand u p0 w x ∧ l = (∑ k, p1 k * x.val k) / (∑ k, p0 k * x.val k)

/-- **The Paasche price index** of the change of the prices from `p0` to `p1`, for the consumer
with utility function `u` at the income `w` after the change: `q` is
`(∑ k, p1 k * x.val k) / (∑ k, p0 k * x.val k)` at a bundle `x` solving the utility maximization
problem at the prices `p1` and the income `w` (`IsWalrasianDemand`). Printed text:
`ledger/exam-reference/MIT14121-PS5.md`, entry `MIT5-P3-T4`, the `— (definiens) —` row for
`IsPaaschePriceIndex`. -/
def IsPaaschePriceIndex {L : ℕ} (u : ↥(Rubinstein.Lecture04.nonnegOrthant L) → ℝ)
    (p0 p1 : Fin L → ℝ) (w q : ℝ) : Prop :=
  ∃ x, IsWalrasianDemand u p1 w x ∧ q = (∑ k, p1 k * x.val k) / (∑ k, p0 k * x.val k)

/-- **The answer form `F`**, at the reals `l` and `q`: `l = 5 / 2` and `q = 8 / 5`.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the source's.

Printed text: `ledger/exam-reference/MIT14121-PS5.md`, entry `MIT5-P3-T4`, the
`— (answer form F) —` row. -/
def IsFiveHalvesAndEightFifths (l q : ℝ) : Prop :=
  l = 5 / 2 ∧ q = 8 / 5

/-- (Internal helper, not a book item.) -/
theorem aux_gmpi_zero_mem_budgetSet (p : Fin 2 → ℝ) (I : ℝ) (hI : 0 ≤ I) :
    (⟨0, fun _ => le_refl 0⟩ : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) ∈
      Rubinstein.Lecture05.budgetSet p I := by
  change ∑ k, p k * (0 : Fin 2 → ℝ) k ≤ I
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  exact hI

/-- (Internal helper, not a book item.) -/
theorem aux_gmpi_zero_lt (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hv : ∀ p : Fin 2 → ℝ, (∀ k, 0 < p k) → ∀ I : ℝ, 0 < I →
      IsGreatest (u '' Rubinstein.Lecture05.budgetSet p I) (I / Real.sqrt (p 0 * p 1)))
    (p : Fin 2 → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w) :
    u ⟨0, fun _ => le_refl 0⟩ < w / Real.sqrt (p 0 * p 1) := by
  have hs : 0 < Real.sqrt (p 0 * p 1) := Real.sqrt_pos.mpr (mul_pos (hp 0) (hp 1))
  have hz := aux_gmpi_zero_mem_budgetSet p (w / 2) (half_pos hw).le
  have h := (hv p hp (w / 2) (half_pos hw)).2 (Set.mem_image_of_mem u hz)
  exact h.trans_lt (div_lt_div_of_pos_right (half_lt_self hw) hs)

/-- (Internal helper, not a book item.) -/
theorem aux_gmpi_exists_isWalrasianDemand (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hv : ∀ p : Fin 2 → ℝ, (∀ k, 0 < p k) → ∀ I : ℝ, 0 < I →
      IsGreatest (u '' Rubinstein.Lecture05.budgetSet p I) (I / Real.sqrt (p 0 * p 1)))
    (p : Fin 2 → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w) :
    ∃ x, IsWalrasianDemand u p w x := by
  obtain ⟨⟨y, hyB, hyV⟩, hub⟩ := hv p hp w hw
  exact ⟨y, hyB, isMaxOn_iff.mpr fun z hz => (hub (Set.mem_image_of_mem u hz)).trans hyV.ge⟩

/-- (Internal helper, not a book item.) -/
theorem aux_gmpi_of_isWalrasianDemand (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hv : ∀ p : Fin 2 → ℝ, (∀ k, 0 < p k) → ∀ I : ℝ, 0 < I →
      IsGreatest (u '' Rubinstein.Lecture05.budgetSet p I) (I / Real.sqrt (p 0 * p 1)))
    (p : Fin 2 → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w)
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) (hx : IsWalrasianDemand u p w x) :
    IsGeometricMeanHicksianDemand p (w / Real.sqrt (p 0 * p 1)) x.val := by
  have hs : 0 < Real.sqrt (p 0 * p 1) := Real.sqrt_pos.mpr (mul_pos (hp 0) (hp 1))
  obtain ⟨⟨y, hyB, hyV⟩, -⟩ := hv p hp w hw
  have hle : w / Real.sqrt (p 0 * p 1) ≤ u x := hyV.ge.trans (isMaxOn_iff.mp hx.2 y hyB)
  have hcost : ∑ k, p k * x.val k ≤ w / Real.sqrt (p 0 * p 1) * Real.sqrt (p 0 * p 1) := by
    rw [div_mul_cancel₀ w hs.ne']
    exact hx.1
  exact aux_gmhd_of_cost_le u hv p hp _ (aux_gmpi_zero_lt u hv p hp w hw) x hle hcost

/-- (Internal helper, not a book item.) -/
theorem aux_gmpi_sqrt_quarter : Real.sqrt ((100 : ℝ) / 400) = 1 / 2 :=
  (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)

/-- (Internal helper, not a book item.) -/
theorem aux_gmpi_sqrt_four : Real.sqrt ((400 : ℝ) / 100) = 2 :=
  (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)

/-- (Internal helper, not a book item.) -/
theorem aux_gmpi_old_bundle (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hv : ∀ p : Fin 2 → ℝ, (∀ k, 0 < p k) → ∀ I : ℝ, 0 < I →
      IsGreatest (u '' Rubinstein.Lecture05.budgetSet p I) (I / Real.sqrt (p 0 * p 1)))
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2))
    (hx : IsWalrasianDemand u ![100, 100] 400 x) :
    x.val 0 = 2 ∧ x.val 1 = 2 := by
  have h := aux_gmpi_of_isWalrasianDemand u hv ![100, 100] aux_gmcv_pos_old 400
    (by norm_num) x hx
  rw [aux_gmcv_sqrt_old] at h
  obtain ⟨-, h0, h1⟩ := h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact ⟨h0.trans (by norm_num), h1.trans (by norm_num)⟩

/-- (Internal helper, not a book item.) -/
theorem aux_gmpi_new_bundle (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hv : ∀ p : Fin 2 → ℝ, (∀ k, 0 < p k) → ∀ I : ℝ, 0 < I →
      IsGreatest (u '' Rubinstein.Lecture05.budgetSet p I) (I / Real.sqrt (p 0 * p 1)))
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2))
    (hx : IsWalrasianDemand u ![400, 100] 400 x) :
    x.val 0 = 1 / 2 ∧ x.val 1 = 2 := by
  have h := aux_gmpi_of_isWalrasianDemand u hv ![400, 100] aux_gmcv_pos_new 400
    (by norm_num) x hx
  rw [aux_gmcv_sqrt_new] at h
  obtain ⟨-, h0, h1⟩ := h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  rw [aux_gmpi_sqrt_quarter] at h0
  rw [aux_gmpi_sqrt_four] at h1
  exact ⟨h0.trans (by norm_num), h1.trans (by norm_num)⟩

/-- (Internal helper, not a book item.) -/
theorem aux_gmpi_laspeyres_value (x : Fin 2 → ℝ) (h0 : x 0 = 2) (h1 : x 1 = 2) :
    (∑ k, (![400, 100] : Fin 2 → ℝ) k * x k) / (∑ k, (![100, 100] : Fin 2 → ℝ) k * x k) =
      5 / 2 := by
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1]
  norm_num

/-- (Internal helper, not a book item.) -/
theorem aux_gmpi_paasche_value (x : Fin 2 → ℝ) (h0 : x 0 = 1 / 2) (h1 : x 1 = 2) :
    (∑ k, (![400, 100] : Fin 2 → ℝ) k * x k) / (∑ k, (![100, 100] : Fin 2 → ℝ) k * x k) =
      8 / 5 := by
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1]
  norm_num

/-- **The Laspeyres and Paasche price indexes of the consumer of Question 3, at the price change
of its sub-part (c)** — sub-target `T4` of `MIT5-P3`: for a utility function `u` on the
nonnegative orthant of two goods whose greatest value on the budget set
`Rubinstein.Lecture05.budgetSet p I` is `I / √(p 0 * p 1)` at every price vector `p` with both
prices positive and every positive income `I`, reals `l` and `q` are the Laspeyres and the Paasche
price index (`IsLaspeyresPriceIndex`, `IsPaaschePriceIndex`) of the change of the prices from
`![100, 100]` to `![400, 100]` at the income `400` exactly when the answer form
`IsFiveHalvesAndEightFifths` holds.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS5.md`, entry
`MIT5-P3-T4`; the elections of this rendering are disclosed at that entry's `u`,
`— (definiens) —` and `— (conclusion) —` rows and at entry `MIT5-P3-T1`'s carrier and `hv` rows. -/
theorem priceIndexes_iff_isFiveHalvesAndEightFifths
    (u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ)
    (hv : ∀ p : Fin 2 → ℝ, (∀ k, 0 < p k) → ∀ I : ℝ, 0 < I →
      IsGreatest (u '' Rubinstein.Lecture05.budgetSet p I) (I / Real.sqrt (p 0 * p 1)))
    (l q : ℝ) :
    IsLaspeyresPriceIndex u ![100, 100] ![400, 100] 400 l ∧
        IsPaaschePriceIndex u ![100, 100] ![400, 100] 400 q ↔
      IsFiveHalvesAndEightFifths l q := by
  constructor
  · rintro ⟨⟨x, hx, hl⟩, ⟨y, hy, hq⟩⟩
    obtain ⟨hx0, hx1⟩ := aux_gmpi_old_bundle u hv x hx
    obtain ⟨hy0, hy1⟩ := aux_gmpi_new_bundle u hv y hy
    exact ⟨hl.trans (aux_gmpi_laspeyres_value x.val hx0 hx1),
      hq.trans (aux_gmpi_paasche_value y.val hy0 hy1)⟩
  · rintro ⟨hl, hq⟩
    obtain ⟨x, hx⟩ :=
      aux_gmpi_exists_isWalrasianDemand u hv ![100, 100] aux_gmcv_pos_old 400 (by norm_num)
    obtain ⟨y, hy⟩ :=
      aux_gmpi_exists_isWalrasianDemand u hv ![400, 100] aux_gmcv_pos_new 400 (by norm_num)
    obtain ⟨hx0, hx1⟩ := aux_gmpi_old_bundle u hv x hx
    obtain ⟨hy0, hy1⟩ := aux_gmpi_new_bundle u hv y hy
    exact ⟨⟨x, hx, hl.trans (aux_gmpi_laspeyres_value x.val hx0 hx1).symm⟩,
      ⟨y, hy, hq.trans (aux_gmpi_paasche_value y.val hy0 hy1).symm⟩⟩

end Exams.MIT14121.PS5
