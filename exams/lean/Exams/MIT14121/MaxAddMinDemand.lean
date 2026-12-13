/-
`exams/pdf/mit-14121/MIT14121-PS3.pdf` — MIT 14.121 Problem Set 3, Question 4 — the Marshallian
and Hicksian demands of the utility function `maxAddMinUtility`. Externally authored problem set;
not a Rubinstein book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entries
`MIT3-P4-T2` and `MIT3-P4-T2-h`.
-/

import Exams.MIT14121.MaxAddMinUtility
import Exams.MIT14121.CESDemand

namespace Exams.MIT14121.PS3

/-- **The Hicksian demand correspondence** of the utility function `u` at prices `p` and the
required utility level `ū`: the bundles `x` with `ū ≤ u x` and
`∑ k, p k * x.val k ≤ ∑ k, p k * y.val k` for every bundle `y` with `ū ≤ u y`. Printed text, and
the election of the value at the level `ū` equal to the value of `u` at the zero bundle:
`ledger/exam-reference/MIT14121-PS3.md`, entry `MIT3-P4-T2-h`, the `— (definiens) —` row for
`hicksianDemandCorrespondence`. -/
def hicksianDemandCorrespondence {K : ℕ} (u : ↥(Rubinstein.Lecture04.nonnegOrthant K) → ℝ)
    (p : Fin K → ℝ) (ū : ℝ) : Set ↥(Rubinstein.Lecture04.nonnegOrthant K) :=
  {x | ū ≤ u x ∧ ∀ y : ↥(Rubinstein.Lecture04.nonnegOrthant K), ū ≤ u y →
    ∑ k, p k * x.val k ≤ ∑ k, p k * y.val k}

/-- **The answer form of sub-part (b), the Marshallian demand,** at the parameter `a`, prices `p`
and wealth `w`: the bundles `x` with `x.val 0 = 0` and `x.val 1 = w / p 1` when `p 1 < a * p 0`;
with `p 0 * x.val 0 + p 1 * x.val 1 = w` and `x.val 0 ≤ x.val 1` when `p 1 = a * p 0`; with
`x.val 0 = w / (p 0 + p 1)` and `x.val 1 = w / (p 0 + p 1)` when `a * p 0 < p 1` and
`a * p 1 < p 0`; with `p 0 * x.val 0 + p 1 * x.val 1 = w` and `x.val 1 ≤ x.val 0` when
`p 0 = a * p 1`; and with `x.val 0 = w / p 0` and `x.val 1 = 0` when `p 0 < a * p 1`.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the source's.

Printed text: `ledger/exam-reference/MIT14121-PS3.md`, entry `MIT3-P4-T2`, the
`— (answer form F) —` row. -/
def maxAddMinMarshallianDemand (a : ℝ) (p : Fin 2 → ℝ) (w : ℝ) :
    Set ↥(Rubinstein.Lecture04.nonnegOrthant 2) :=
  {x | (p 1 < a * p 0 ∧ x.val 0 = 0 ∧ x.val 1 = w / p 1) ∨
       (p 1 = a * p 0 ∧ p 0 * x.val 0 + p 1 * x.val 1 = w ∧ x.val 0 ≤ x.val 1) ∨
       (a * p 0 < p 1 ∧ a * p 1 < p 0 ∧
          x.val 0 = w / (p 0 + p 1) ∧ x.val 1 = w / (p 0 + p 1)) ∨
       (p 0 = a * p 1 ∧ p 0 * x.val 0 + p 1 * x.val 1 = w ∧ x.val 1 ≤ x.val 0) ∨
       (p 0 < a * p 1 ∧ x.val 0 = w / p 0 ∧ x.val 1 = 0)}

/-- **The answer form of sub-part (b), the Hicksian demand,** at the parameter `a`, prices `p`
and the required utility level `ū`: the bundles `x` with `x.val 0 = 0` and `x.val 1 = ū / a` when
`p 1 < a * p 0`; with `x.val 0 + a * x.val 1 = ū` and `x.val 0 ≤ x.val 1` when `p 1 = a * p 0`;
with `x.val 0 = ū / (1 + a)` and `x.val 1 = ū / (1 + a)` when `a * p 0 < p 1` and
`a * p 1 < p 0`; with `a * x.val 0 + x.val 1 = ū` and `x.val 1 ≤ x.val 0` when `p 0 = a * p 1`;
and with `x.val 0 = ū / a` and `x.val 1 = 0` when `p 0 < a * p 1`.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the source's.

Printed text: `ledger/exam-reference/MIT14121-PS3.md`, entry `MIT3-P4-T2-h`, the
`— (answer form F) —` row. -/
def maxAddMinHicksianDemand (a : ℝ) (p : Fin 2 → ℝ) (ū : ℝ) :
    Set ↥(Rubinstein.Lecture04.nonnegOrthant 2) :=
  {x | (p 1 < a * p 0 ∧ x.val 0 = 0 ∧ x.val 1 = ū / a) ∨
       (p 1 = a * p 0 ∧ x.val 0 + a * x.val 1 = ū ∧ x.val 0 ≤ x.val 1) ∨
       (a * p 0 < p 1 ∧ a * p 1 < p 0 ∧
          x.val 0 = ū / (1 + a) ∧ x.val 1 = ū / (1 + a)) ∨
       (p 0 = a * p 1 ∧ a * x.val 0 + x.val 1 = ū ∧ x.val 1 ≤ x.val 0) ∨
       (p 0 < a * p 1 ∧ x.val 0 = ū / a ∧ x.val 1 = 0)}

/-- (Internal helper, not a book item.) -/
theorem aux_mam_le_fst_affine {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (z : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) :
    maxAddMinUtility a z ≤ a * z.val 0 + z.val 1 := by
  rcases le_total (z.val 1) (z.val 0) with h | h
  · exact (aux_maxAddMinUtility_of_snd_le_fst ha0 h).le
  · rw [aux_maxAddMinUtility_of_fst_le_snd ha0 h]
    linarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr h)]

/-- (Internal helper, not a book item.) -/
theorem aux_mam_le_snd_affine {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (z : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) :
    maxAddMinUtility a z ≤ z.val 0 + a * z.val 1 := by
  rcases le_total (z.val 1) (z.val 0) with h | h
  · rw [aux_maxAddMinUtility_of_snd_le_fst ha0 h]
    linarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr h)]
  · exact (aux_maxAddMinUtility_of_fst_le_snd ha0 h).le

/-- (Internal helper, not a book item.) -/
theorem aux_mam_bound_c0 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {p : Fin 2 → ℝ}
    (hp1 : 0 ≤ p 1) (hpa : p 1 ≤ a * p 0) (z : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) :
    p 1 * maxAddMinUtility a z ≤ a * (p 0 * z.val 0 + p 1 * z.val 1) := by
  have h1 := mul_le_mul_of_nonneg_left (aux_mam_le_snd_affine ha0 ha1 z) hp1
  have h2 := mul_nonneg (sub_nonneg.mpr hpa) (z.property 0)
  linarith

/-- (Internal helper, not a book item.) -/
theorem aux_mam_bound_c1 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {p : Fin 2 → ℝ}
    (hp0 : 0 ≤ p 0) (hpa : p 0 ≤ a * p 1) (z : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) :
    p 0 * maxAddMinUtility a z ≤ a * (p 0 * z.val 0 + p 1 * z.val 1) := by
  have h1 := mul_le_mul_of_nonneg_left (aux_mam_le_fst_affine ha0 ha1 z) hp0
  have h2 := mul_nonneg (sub_nonneg.mpr hpa) (z.property 1)
  linarith

/-- (Internal helper, not a book item.) -/
theorem aux_mam_bound_mid {a : ℝ} (ha0 : 0 ≤ a) {p : Fin 2 → ℝ}
    (h0 : a * p 0 ≤ p 1) (h1 : a * p 1 ≤ p 0) (z : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) :
    (p 0 + p 1) * maxAddMinUtility a z ≤ (1 + a) * (p 0 * z.val 0 + p 1 * z.val 1) := by
  rcases le_total (z.val 1) (z.val 0) with h | h
  · rw [aux_maxAddMinUtility_of_snd_le_fst ha0 h]
    linarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h)]
  · rw [aux_maxAddMinUtility_of_fst_le_snd ha0 h]
    linarith [mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h)]

/-- (Internal helper, not a book item.) -/
theorem aux_mam_tight_c0 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {p : Fin 2 → ℝ}
    (hp1 : 0 < p 1) (hpa : p 1 ≤ a * p 0) {z : ↥(Rubinstein.Lecture04.nonnegOrthant 2)}
    (ht : a * (p 0 * z.val 0 + p 1 * z.val 1) ≤ p 1 * maxAddMinUtility a z) :
    z.val 0 ≤ z.val 1 ∧ (p 1 < a * p 0 → z.val 0 = 0) := by
  have hz0 : 0 ≤ z.val 0 := z.property 0
  have h1 := mul_le_mul_of_nonneg_left (aux_mam_le_snd_affine ha0 ha1.le z) hp1.le
  have h2 := mul_nonneg (sub_nonneg.mpr hpa) hz0
  refine ⟨?_, fun hlt => ?_⟩
  · by_contra hne
    have hlt : z.val 1 < z.val 0 := not_le.mp hne
    rw [aux_maxAddMinUtility_of_snd_le_fst ha0 hlt.le] at ht
    have h3 := mul_pos (mul_pos hp1 (sub_pos.mpr ha1)) (sub_pos.mpr hlt)
    linarith
  · have h4 : (a * p 0 - p 1) * z.val 0 ≤ 0 := by linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right h4 (sub_pos.mpr hlt)) hz0

/-- (Internal helper, not a book item.) -/
theorem aux_mam_tight_c1 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {p : Fin 2 → ℝ}
    (hp0 : 0 < p 0) (hpa : p 0 ≤ a * p 1) {z : ↥(Rubinstein.Lecture04.nonnegOrthant 2)}
    (ht : a * (p 0 * z.val 0 + p 1 * z.val 1) ≤ p 0 * maxAddMinUtility a z) :
    z.val 1 ≤ z.val 0 ∧ (p 0 < a * p 1 → z.val 1 = 0) := by
  have hz1 : 0 ≤ z.val 1 := z.property 1
  have h1 := mul_le_mul_of_nonneg_left (aux_mam_le_fst_affine ha0 ha1.le z) hp0.le
  have h2 := mul_nonneg (sub_nonneg.mpr hpa) hz1
  refine ⟨?_, fun hlt => ?_⟩
  · by_contra hne
    have hlt : z.val 0 < z.val 1 := not_le.mp hne
    rw [aux_maxAddMinUtility_of_fst_le_snd ha0 hlt.le] at ht
    have h3 := mul_pos (mul_pos hp0 (sub_pos.mpr ha1)) (sub_pos.mpr hlt)
    linarith
  · have h4 : (a * p 1 - p 0) * z.val 1 ≤ 0 := by linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right h4 (sub_pos.mpr hlt)) hz1

/-- (Internal helper, not a book item.) -/
theorem aux_mam_tight_mid {a : ℝ} (ha0 : 0 ≤ a) {p : Fin 2 → ℝ}
    (h0 : a * p 0 < p 1) (h1 : a * p 1 < p 0) {z : ↥(Rubinstein.Lecture04.nonnegOrthant 2)}
    (ht : (1 + a) * (p 0 * z.val 0 + p 1 * z.val 1) ≤ (p 0 + p 1) * maxAddMinUtility a z) :
    z.val 0 = z.val 1 := by
  rcases le_total (z.val 1) (z.val 0) with h | h
  · rw [aux_maxAddMinUtility_of_snd_le_fst ha0 h] at ht
    have h4 : (p 0 - a * p 1) * (z.val 0 - z.val 1) ≤ 0 := by linarith
    have h5 := nonpos_of_mul_nonpos_right h4 (sub_pos.mpr h1)
    linarith
  · rw [aux_maxAddMinUtility_of_fst_le_snd ha0 h] at ht
    have h4 : (p 1 - a * p 0) * (z.val 1 - z.val 0) ≤ 0 := by linarith
    have h5 := nonpos_of_mul_nonpos_right h4 (sub_pos.mpr h0)
    linarith

/-- (Internal helper, not a book item.) -/
theorem aux_mam_mem_walrasianDemand_of_bound
    {u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ} {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d)
    {p : Fin 2 → ℝ} {w : ℝ}
    (hbound : ∀ z : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
      c * u z ≤ d * (p 0 * z.val 0 + p 1 * z.val 1))
    {x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)} (hb : p 0 * x.val 0 + p 1 * x.val 1 = w)
    (ht : d * (p 0 * x.val 0 + p 1 * x.val 1) ≤ c * u x) :
    x ∈ walrasianDemand u p w := by
  refine ⟨(aux_ces_mem_budgetSet_iff p w x).mpr hb.le, fun y hy => ?_⟩
  have hy' := (aux_ces_mem_budgetSet_iff p w y).mp hy
  have h1 := hbound y
  have h2 := mul_le_mul_of_nonneg_left hy' hd
  rw [hb] at ht
  exact le_of_mul_le_mul_left (by linarith) hc

/-- (Internal helper, not a book item.) -/
theorem aux_mam_tight_of_mem_walrasianDemand
    {u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ} {c d : ℝ} (hc : 0 ≤ c) (hd : 0 < d)
    {p : Fin 2 → ℝ} {w : ℝ}
    (hbound : ∀ z : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
      c * u z ≤ d * (p 0 * z.val 0 + p 1 * z.val 1))
    (y : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) (hy : p 0 * y.val 0 + p 1 * y.val 1 ≤ w)
    (hyv : d * w ≤ c * u y)
    {x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)} (hx : x ∈ walrasianDemand u p w) :
    p 0 * x.val 0 + p 1 * x.val 1 = w ∧ d * (p 0 * x.val 0 + p 1 * x.val 1) ≤ c * u x := by
  have hxb := (aux_ces_mem_budgetSet_iff p w x).mp hx.1
  have h1 := mul_le_mul_of_nonneg_left (hx.2 y ((aux_ces_mem_budgetSet_iff p w y).mpr hy)) hc
  have h2 := hbound x
  have h3 : w ≤ p 0 * x.val 0 + p 1 * x.val 1 := le_of_mul_le_mul_left (by linarith) hd
  have hb : p 0 * x.val 0 + p 1 * x.val 1 = w := le_antisymm hxb h3
  refine ⟨hb, ?_⟩
  rw [hb]
  linarith

/-- (Internal helper, not a book item.) -/
theorem aux_mam_mem_walrasianDemand_of_mem_marshallian {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k) {w : ℝ} {x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)}
    (hx : x ∈ maxAddMinMarshallianDemand a p w) :
    x ∈ walrasianDemand (maxAddMinUtility a) p w := by
  have hp0 := hp 0
  have hp1 := hp 1
  have hx0 : 0 ≤ x.val 0 := x.property 0
  have hx1 : 0 ≤ x.val 1 := x.property 1
  rcases hx with ⟨h, h0, h1⟩ | ⟨h, hb, hle⟩ | ⟨h, h', h0, h1⟩ | ⟨h, hb, hle⟩ | ⟨h, h0, h1⟩
  · have hle : x.val 0 ≤ x.val 1 := by rw [h0]; exact hx1
    refine aux_mam_mem_walrasianDemand_of_bound hp1 ha0.le
      (aux_mam_bound_c0 ha0.le ha1.le hp1.le h.le) ?_ ?_
    · rw [h0, h1, mul_zero, zero_add, mul_div_cancel₀ _ hp1.ne']
    · rw [aux_maxAddMinUtility_of_fst_le_snd ha0.le hle, h0]
      linarith
  · refine aux_mam_mem_walrasianDemand_of_bound hp1 ha0.le
      (aux_mam_bound_c0 ha0.le ha1.le hp1.le h.le) hb ?_
    rw [aux_maxAddMinUtility_of_fst_le_snd ha0.le hle, h]
    linarith
  · have hs : 0 < p 0 + p 1 := add_pos hp0 hp1
    have hxe : x.val 0 = x.val 1 := h0.trans h1.symm
    refine aux_mam_mem_walrasianDemand_of_bound hs (by linarith)
      (aux_mam_bound_mid ha0.le h.le h'.le) ?_ ?_
    · rw [h0, h1, ← add_mul, mul_div_cancel₀ _ hs.ne']
    · rw [aux_maxAddMinUtility_of_fst_le_snd ha0.le hxe.le, ← hxe]
      linarith
  · refine aux_mam_mem_walrasianDemand_of_bound hp0 ha0.le
      (aux_mam_bound_c1 ha0.le ha1.le hp0.le h.le) hb ?_
    rw [aux_maxAddMinUtility_of_snd_le_fst ha0.le hle, h]
    linarith
  · have hle : x.val 1 ≤ x.val 0 := by rw [h1]; exact hx0
    refine aux_mam_mem_walrasianDemand_of_bound hp0 ha0.le
      (aux_mam_bound_c1 ha0.le ha1.le hp0.le h.le) ?_ ?_
    · rw [h0, h1, mul_zero, add_zero, mul_div_cancel₀ _ hp0.ne']
    · rw [aux_maxAddMinUtility_of_snd_le_fst ha0.le hle, h1]
      linarith

/-- (Internal helper, not a book item.) -/
theorem aux_mam_mem_marshallian_of_mem_walrasianDemand {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k) {w : ℝ}
    {x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)}
    (hx : x ∈ walrasianDemand (maxAddMinUtility a) p w) :
    x ∈ maxAddMinMarshallianDemand a p w := by
  have hp0 := hp 0
  have hp1 := hp 1
  have hw0 : 0 ≤ w := by
    have hxb := (aux_ces_mem_budgetSet_iff p w x).mp hx.1
    have h0 := mul_nonneg hp0.le (x.property 0)
    have h1 := mul_nonneg hp1.le (x.property 1)
    linarith
  rcases le_or_gt (p 1) (a * p 0) with h | h
  · have hc : 0 ≤ w / p 1 := div_nonneg hw0 hp1.le
    have hyA : maxAddMinUtility a (auxCesBundle 0 (w / p 1) le_rfl hc) = 0 + a * (w / p 1) :=
      aux_maxAddMinUtility_of_fst_le_snd ha0.le hc
    obtain ⟨hb, ht⟩ := aux_mam_tight_of_mem_walrasianDemand hp1.le ha0
      (aux_mam_bound_c0 ha0.le ha1.le hp1.le h) (auxCesBundle 0 (w / p 1) le_rfl hc)
      (by
        change p 0 * 0 + p 1 * (w / p 1) ≤ w
        rw [mul_zero, zero_add, mul_div_cancel₀ _ hp1.ne'])
      (by rw [hyA, zero_add, mul_left_comm, mul_div_cancel₀ _ hp1.ne']) hx
    obtain ⟨hle, hz⟩ := aux_mam_tight_c0 ha0.le ha1 hp1 h ht
    rcases h.lt_or_eq with h | h
    · have h0 : x.val 0 = 0 := hz h
      have hpx : p 0 * x.val 0 = 0 := by rw [h0, mul_zero]
      exact Or.inl ⟨h, h0, eq_div_of_mul_eq hp1.ne' (by linarith)⟩
    · exact Or.inr (Or.inl ⟨h, hb, hle⟩)
  rcases le_or_gt (p 0) (a * p 1) with h' | h'
  · have hc : 0 ≤ w / p 0 := div_nonneg hw0 hp0.le
    have hyB : maxAddMinUtility a (auxCesBundle (w / p 0) 0 hc le_rfl) = a * (w / p 0) + 0 :=
      aux_maxAddMinUtility_of_snd_le_fst ha0.le hc
    obtain ⟨hb, ht⟩ := aux_mam_tight_of_mem_walrasianDemand hp0.le ha0
      (aux_mam_bound_c1 ha0.le ha1.le hp0.le h') (auxCesBundle (w / p 0) 0 hc le_rfl)
      (by
        change p 0 * (w / p 0) + p 1 * 0 ≤ w
        rw [mul_zero, add_zero, mul_div_cancel₀ _ hp0.ne'])
      (by rw [hyB, add_zero, mul_left_comm, mul_div_cancel₀ _ hp0.ne']) hx
    obtain ⟨hle, hz⟩ := aux_mam_tight_c1 ha0.le ha1 hp0 h' ht
    rcases h'.lt_or_eq with h' | h'
    · have h1 : x.val 1 = 0 := hz h'
      have hpx : p 1 * x.val 1 = 0 := by rw [h1, mul_zero]
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h', eq_div_of_mul_eq hp0.ne' (by linarith), h1⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h', hb, hle⟩)))
  have hs : 0 < p 0 + p 1 := add_pos hp0 hp1
  have hc : 0 ≤ w / (p 0 + p 1) := div_nonneg hw0 hs.le
  have hyC : maxAddMinUtility a (auxCesBundle (w / (p 0 + p 1)) (w / (p 0 + p 1)) hc hc) =
      w / (p 0 + p 1) + a * (w / (p 0 + p 1)) :=
    aux_maxAddMinUtility_of_fst_le_snd ha0.le le_rfl
  have e : (p 0 + p 1) * (w / (p 0 + p 1)) = w := mul_div_cancel₀ w hs.ne'
  obtain ⟨hb, ht⟩ := aux_mam_tight_of_mem_walrasianDemand hs.le (by linarith : (0 : ℝ) < 1 + a)
    (aux_mam_bound_mid ha0.le h.le h'.le)
    (auxCesBundle (w / (p 0 + p 1)) (w / (p 0 + p 1)) hc hc)
    (by
      change p 0 * (w / (p 0 + p 1)) + p 1 * (w / (p 0 + p 1)) ≤ w
      rw [← add_mul, e])
    (by
      rw [hyC]
      exact le_of_eq (by linear_combination (-(1 + a)) * e)) hx
  have hxe : x.val 0 = x.val 1 := aux_mam_tight_mid ha0.le h h' ht
  have hb' : x.val 0 * (p 0 + p 1) = w := by rw [← hxe] at hb; linarith
  refine Or.inr (Or.inr (Or.inl ⟨h, h', eq_div_of_mul_eq hs.ne' hb', ?_⟩))
  rw [← hxe]
  exact eq_div_of_mul_eq hs.ne' hb'

/-- **Sub-part (b), the Marshallian demand** — MIT 14.121 Problem Set 3, Question 4, sub-target
`T2`. For a real `a` with `0 < a < 1`, at prices `p` with every entry positive and at every real
wealth `w`, a bundle is in the Walrasian demand of `maxAddMinUtility a` exactly when it is in the
answer form `maxAddMinMarshallianDemand a p w`.

`hp : ∀ k, 0 < p k` is a condition the printed text does not carry, added here and stated openly:
without it the statement is false — entry `MIT3-P4-T2`, the `hp` row.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P4-T2`; the consumption set is the election disclosed at entry `MIT3-P4-T1`'s carrier row,
the scope of the quantifier over `a` the election disclosed at entry `MIT3-P4-T2`'s `(a : ℝ)`
row, and the reading of the Marshallian demands and their value at a wealth `w ≤ 0` the elections
disclosed at its `— (conclusion) —` row. -/
theorem mem_walrasianDemand_maxAddMinUtility_iff_mem_maxAddMinMarshallianDemand
    (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (p : Fin 2 → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ)
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) :
    x ∈ walrasianDemand (maxAddMinUtility a) p w ↔ x ∈ maxAddMinMarshallianDemand a p w := by
  exact ⟨aux_mam_mem_marshallian_of_mem_walrasianDemand ha0 ha1 hp,
    aux_mam_mem_walrasianDemand_of_mem_marshallian ha0 ha1 hp⟩

/-- (Internal helper, not a book item.) -/
theorem aux_mam_mem_hicksianCorr_of_bound
    {u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ} {c d : ℝ} (hc : 0 ≤ c) (hd : 0 < d)
    {p : Fin 2 → ℝ} {ū : ℝ}
    (hbound : ∀ z : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
      c * u z ≤ d * (p 0 * z.val 0 + p 1 * z.val 1))
    {x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)} (hx : u x = ū)
    (ht : d * (p 0 * x.val 0 + p 1 * x.val 1) ≤ c * u x) :
    x ∈ hicksianDemandCorrespondence u p ū := by
  refine ⟨hx.ge, fun y hy => ?_⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  have h1 := mul_le_mul_of_nonneg_left hy hc
  have h2 := hbound y
  rw [hx] at ht
  exact le_of_mul_le_mul_left (by linarith) hd

/-- (Internal helper, not a book item.) -/
theorem aux_mam_tight_of_mem_hicksianCorr
    {u : ↥(Rubinstein.Lecture04.nonnegOrthant 2) → ℝ} {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d)
    {p : Fin 2 → ℝ} {ū : ℝ}
    (hbound : ∀ z : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
      c * u z ≤ d * (p 0 * z.val 0 + p 1 * z.val 1))
    (y : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) (hy : ū ≤ u y)
    (hyv : d * (p 0 * y.val 0 + p 1 * y.val 1) ≤ c * ū)
    {x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)} (hx : x ∈ hicksianDemandCorrespondence u p ū) :
    u x = ū ∧ d * (p 0 * x.val 0 + p 1 * x.val 1) ≤ c * u x := by
  have hxy : p 0 * x.val 0 + p 1 * x.val 1 ≤ p 0 * y.val 0 + p 1 * y.val 1 := by
    simpa only [Fin.sum_univ_two] using hx.2 y hy
  have h1 := mul_le_mul_of_nonneg_left hxy hd
  have h2 := hbound x
  have h3 : u x ≤ ū := le_of_mul_le_mul_left (by linarith) hc
  have hux : u x = ū := le_antisymm h3 hx.1
  refine ⟨hux, ?_⟩
  rw [hux]
  linarith

/-- (Internal helper, not a book item.) -/
theorem aux_mam_mem_hicksianCorr_of_mem_hicksian {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k) {ū : ℝ} {x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)}
    (hx : x ∈ maxAddMinHicksianDemand a p ū) :
    x ∈ hicksianDemandCorrespondence (maxAddMinUtility a) p ū := by
  have hp0 := hp 0
  have hp1 := hp 1
  have hx0 : 0 ≤ x.val 0 := x.property 0
  have hx1 : 0 ≤ x.val 1 := x.property 1
  rcases hx with ⟨h, h0, h1⟩ | ⟨h, hu, hle⟩ | ⟨h, h', h0, h1⟩ | ⟨h, hu, hle⟩ | ⟨h, h0, h1⟩
  · have hle : x.val 0 ≤ x.val 1 := by rw [h0]; exact hx1
    refine aux_mam_mem_hicksianCorr_of_bound hp1.le ha0
      (aux_mam_bound_c0 ha0.le ha1.le hp1.le h.le) ?_ ?_
    · rw [aux_maxAddMinUtility_of_fst_le_snd ha0.le hle, h0, h1, zero_add,
        mul_div_cancel₀ _ ha0.ne']
    · rw [aux_maxAddMinUtility_of_fst_le_snd ha0.le hle, h0]
      linarith
  · refine aux_mam_mem_hicksianCorr_of_bound hp1.le ha0
      (aux_mam_bound_c0 ha0.le ha1.le hp1.le h.le) ?_ ?_
    · rw [aux_maxAddMinUtility_of_fst_le_snd ha0.le hle, hu]
    · rw [aux_maxAddMinUtility_of_fst_le_snd ha0.le hle, h]
      linarith
  · have hs : 0 < p 0 + p 1 := add_pos hp0 hp1
    have hxe : x.val 0 = x.val 1 := h0.trans h1.symm
    have e : (1 + a) * (ū / (1 + a)) = ū := mul_div_cancel₀ ū (by linarith : (1 : ℝ) + a ≠ 0)
    refine aux_mam_mem_hicksianCorr_of_bound hs.le (by linarith : (0 : ℝ) < 1 + a)
      (aux_mam_bound_mid ha0.le h.le h'.le) ?_ ?_
    · rw [aux_maxAddMinUtility_of_fst_le_snd ha0.le hxe.le, ← hxe, h0]
      linear_combination e
    · rw [aux_maxAddMinUtility_of_fst_le_snd ha0.le hxe.le, ← hxe]
      linarith
  · refine aux_mam_mem_hicksianCorr_of_bound hp0.le ha0
      (aux_mam_bound_c1 ha0.le ha1.le hp0.le h.le) ?_ ?_
    · rw [aux_maxAddMinUtility_of_snd_le_fst ha0.le hle, hu]
    · rw [aux_maxAddMinUtility_of_snd_le_fst ha0.le hle, h]
      linarith
  · have hle : x.val 1 ≤ x.val 0 := by rw [h1]; exact hx0
    refine aux_mam_mem_hicksianCorr_of_bound hp0.le ha0
      (aux_mam_bound_c1 ha0.le ha1.le hp0.le h.le) ?_ ?_
    · rw [aux_maxAddMinUtility_of_snd_le_fst ha0.le hle, h0, h1, add_zero,
        mul_div_cancel₀ _ ha0.ne']
    · rw [aux_maxAddMinUtility_of_snd_le_fst ha0.le hle, h1]
      linarith

/-- (Internal helper, not a book item.) -/
theorem aux_mam_mem_hicksian_of_mem_hicksianCorr {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k) {ū : ℝ} (hū : 0 ≤ ū)
    {x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)}
    (hx : x ∈ hicksianDemandCorrespondence (maxAddMinUtility a) p ū) :
    x ∈ maxAddMinHicksianDemand a p ū := by
  have hp0 := hp 0
  have hp1 := hp 1
  have hc : 0 ≤ ū / a := div_nonneg hū ha0.le
  rcases le_or_gt (p 1) (a * p 0) with h | h
  · have hzA : maxAddMinUtility a (auxCesBundle 0 (ū / a) le_rfl hc) = 0 + a * (ū / a) :=
      aux_maxAddMinUtility_of_fst_le_snd ha0.le hc
    obtain ⟨hux, ht⟩ := aux_mam_tight_of_mem_hicksianCorr hp1 ha0.le
      (aux_mam_bound_c0 ha0.le ha1.le hp1.le h) (auxCesBundle 0 (ū / a) le_rfl hc)
      (by rw [hzA, zero_add, mul_div_cancel₀ _ ha0.ne'])
      (by
        change a * (p 0 * 0 + p 1 * (ū / a)) ≤ p 1 * ū
        rw [mul_zero, zero_add, mul_left_comm, mul_div_cancel₀ _ ha0.ne']) hx
    obtain ⟨hle, hz⟩ := aux_mam_tight_c0 ha0.le ha1 hp1 h ht
    rw [aux_maxAddMinUtility_of_fst_le_snd ha0.le hle] at hux
    rcases h.lt_or_eq with h | h
    · have h0 : x.val 0 = 0 := hz h
      rw [h0, zero_add] at hux
      exact Or.inl ⟨h, h0, eq_div_of_mul_eq ha0.ne' (by linarith)⟩
    · exact Or.inr (Or.inl ⟨h, hux, hle⟩)
  rcases le_or_gt (p 0) (a * p 1) with h' | h'
  · have hzB : maxAddMinUtility a (auxCesBundle (ū / a) 0 hc le_rfl) = a * (ū / a) + 0 :=
      aux_maxAddMinUtility_of_snd_le_fst ha0.le hc
    obtain ⟨hux, ht⟩ := aux_mam_tight_of_mem_hicksianCorr hp0 ha0.le
      (aux_mam_bound_c1 ha0.le ha1.le hp0.le h') (auxCesBundle (ū / a) 0 hc le_rfl)
      (by rw [hzB, add_zero, mul_div_cancel₀ _ ha0.ne'])
      (by
        change a * (p 0 * (ū / a) + p 1 * 0) ≤ p 0 * ū
        rw [mul_zero, add_zero, mul_left_comm, mul_div_cancel₀ _ ha0.ne']) hx
    obtain ⟨hle, hz⟩ := aux_mam_tight_c1 ha0.le ha1 hp0 h' ht
    rw [aux_maxAddMinUtility_of_snd_le_fst ha0.le hle] at hux
    rcases h'.lt_or_eq with h' | h'
    · have h1 : x.val 1 = 0 := hz h'
      rw [h1, add_zero] at hux
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h', eq_div_of_mul_eq ha0.ne' (by linarith), h1⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h', hux, hle⟩)))
  have hs : 0 < p 0 + p 1 := add_pos hp0 hp1
  have h1a : (0 : ℝ) < 1 + a := by linarith
  have hcs : 0 ≤ ū / (1 + a) := div_nonneg hū h1a.le
  have e : (1 + a) * (ū / (1 + a)) = ū := mul_div_cancel₀ ū h1a.ne'
  have hzC : maxAddMinUtility a (auxCesBundle (ū / (1 + a)) (ū / (1 + a)) hcs hcs) =
      ū / (1 + a) + a * (ū / (1 + a)) :=
    aux_maxAddMinUtility_of_fst_le_snd ha0.le le_rfl
  obtain ⟨hux, ht⟩ := aux_mam_tight_of_mem_hicksianCorr hs h1a.le
    (aux_mam_bound_mid ha0.le h.le h'.le)
    (auxCesBundle (ū / (1 + a)) (ū / (1 + a)) hcs hcs)
    (by
      rw [hzC]
      exact le_of_eq (by linear_combination -e))
    (by
      change (1 + a) * (p 0 * (ū / (1 + a)) + p 1 * (ū / (1 + a))) ≤ (p 0 + p 1) * ū
      exact le_of_eq (by linear_combination (p 0 + p 1) * e)) hx
  have hxe : x.val 0 = x.val 1 := aux_mam_tight_mid ha0.le h h' ht
  rw [aux_maxAddMinUtility_of_fst_le_snd ha0.le hxe.le, ← hxe] at hux
  have hb : x.val 0 * (1 + a) = ū := by linarith
  refine Or.inr (Or.inr (Or.inl ⟨h, h', eq_div_of_mul_eq h1a.ne' hb, ?_⟩))
  rw [← hxe]
  exact eq_div_of_mul_eq h1a.ne' hb

/-- **Sub-part (b), the Hicksian demand** — MIT 14.121 Problem Set 3, Question 4, sub-target
`T2`. For a real `a` with `0 < a < 1`, at prices `p` with every entry positive and at a required
utility level `ū` at least the value of `maxAddMinUtility a` at the zero bundle, a bundle is in
the Hicksian demand correspondence of `maxAddMinUtility a` exactly when it is in the answer form
`maxAddMinHicksianDemand a p ū`.

`hp : ∀ k, 0 < p k` and `hū : maxAddMinUtility a ⟨0, fun _ => le_rfl⟩ ≤ ū` are conditions the
printed text does not carry, added here and stated openly: without any one of them the statement
is false — entry `MIT3-P4-T2-h`, the `hp` and `hū` rows.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P4-T2-h`; the consumption set is the election disclosed at entry `MIT3-P4-T1`'s carrier
row, the scope of the quantifier over `a` the election disclosed at entry `MIT3-P4-T2-h`'s
`(a : ℝ)` row, the reading of the Hicksian demands the election disclosed at its
`— (conclusion) —` row, and the value of the Hicksian demand correspondence at
`ū = maxAddMinUtility a ⟨0, fun _ => le_rfl⟩` the election disclosed at its `— (definiens) —` row
for `hicksianDemandCorrespondence`. -/
theorem mem_hicksianDemandCorrespondence_maxAddMinUtility_iff_mem_maxAddMinHicksianDemand
    (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (p : Fin 2 → ℝ) (hp : ∀ k, 0 < p k) (ū : ℝ)
    (hū : maxAddMinUtility a ⟨0, fun _ => le_rfl⟩ ≤ ū)
    (h : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) :
    h ∈ hicksianDemandCorrespondence (maxAddMinUtility a) p ū ↔
      h ∈ maxAddMinHicksianDemand a p ū := by
  have h0 : maxAddMinUtility a ⟨0, fun _ => le_rfl⟩ = 0 := by
    change max (a * 0) (a * 0) + min 0 0 = 0
    rw [mul_zero, max_self, min_self, add_zero]
  rw [h0] at hū
  exact ⟨aux_mam_mem_hicksian_of_mem_hicksianCorr ha0 ha1 hp hū,
    aux_mam_mem_hicksianCorr_of_mem_hicksian ha0 ha1 hp⟩

end Exams.MIT14121.PS3
