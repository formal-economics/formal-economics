/-
`exams/pdf/mit-14121/MIT14121-PS3.pdf` — MIT 14.121 Problem Set 3, Question 1: Mas-Colell,
Whinston and Green, *Microeconomic Theory*, Exercise 3.D.5 — the CES Walrasian demand and indirect
utility as `ρ` approaches `1` and `−∞`. Externally authored problem set; not a Rubinstein book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P1-T3`.
-/

import Exams.MIT14121.LinearLeontief

namespace Exams.MIT14121.PS3

/-- (Internal helper, not a book item.) -/
theorem aux_cesLimit_exists_mem_of_isUMPValue {K : ℕ}
    {u : ↥(Rubinstein.Lecture04.nonnegOrthant K) → ℝ} {p : Fin K → ℝ} {w v : ℝ}
    (hv : IsUMPValue u p w v) : ∃ z, z ∈ walrasianDemand u p w ∧ u z = v := by
  obtain ⟨z, hzB, hzv⟩ := hv.1
  refine ⟨z, ⟨hzB, fun y hy => ?_⟩, hzv⟩
  rw [hzv]
  exact hv.2 (Set.mem_image_of_mem u hy)

/-- (Internal helper, not a book item.) -/
theorem aux_cesLimit_nonempty {ρ : ℝ} (hρ : ρ ≠ 0) {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k) {w : ℝ}
    (hw : 0 < w) : (walrasianDemand (cesUtility ρ) p w).Nonempty := by
  obtain ⟨z, hz, -⟩ := aux_cesLimit_exists_mem_of_isUMPValue
    ((isUMPValue_cesUtility_iff_eq_cesIndirectUtility ρ hρ p hp w hw _).mpr rfl)
  exact ⟨z, hz⟩

/-- (Internal helper, not a book item.) -/
theorem aux_cesLimit_two_rpow_le {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    (2 : ℝ) ^ e ≤ 1 + e := by
  have h := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) he0 he1
  rwa [show (1 : ℝ) + 1 = 2 by norm_num, mul_one] at h

/-- (Internal helper, not a book item.) -/
theorem aux_cesLimit_two_rpow_ge {ρ : ℝ} (hρ : ρ < 0) : 1 + 1 / ρ ≤ (2 : ℝ) ^ (1 / ρ) := by
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    linarith
  have h1 : 1 * (1 / ρ) ≤ Real.log 2 * (1 / ρ) :=
    mul_le_mul_of_nonpos_right hlog (one_div_neg.mpr hρ).le
  rw [Real.rpow_def_of_pos two_pos]
  linarith [Real.add_one_le_exp (Real.log 2 * (1 / ρ))]

/-- (Internal helper, not a book item.) -/
theorem aux_cesLimit_cesUtility_le_near_one {ρ : ℝ} (hρ0 : 1 / 2 ≤ ρ) (hρ1 : ρ < 1)
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) :
    cesUtility ρ x ≤ (1 + 2 * (1 - ρ)) * (x.val 0 + x.val 1) := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by norm_num) hρ0
  have hx0 : 0 ≤ x.val 0 := x.property 0
  have hx1 : 0 ≤ x.val 1 := x.property 1
  have he0 : 0 ≤ (1 - ρ) / ρ := div_nonneg (by linarith) hρ.le
  have he1 : (1 - ρ) / ρ ≤ 1 := by
    rw [div_le_iff₀ hρ]
    linarith
  have he2 : (1 - ρ) / ρ ≤ 2 * (1 - ρ) := by
    rw [div_le_iff₀ hρ]
    nlinarith
  have hK : (2 : ℝ) ^ ((1 - ρ) / ρ) ≤ 1 + 2 * (1 - ρ) :=
    (aux_cesLimit_two_rpow_le he0 he1).trans (by linarith)
  rw [aux_cesUtility_eq_of_nonneg hρ.le x]
  rcases (add_nonneg hx0 hx1).eq_or_lt with hs | hs
  · have h0 : x.val 0 = 0 := by linarith
    have h1 : x.val 1 = 0 := by linarith
    rw [h0, h1, Real.zero_rpow hρ.ne', add_zero, Real.zero_rpow (one_div_pos.mpr hρ).ne',
      mul_zero]
  · obtain ⟨a, ha⟩ : ∃ a, x.val 0 + x.val 1 = 2 * a := ⟨(x.val 0 + x.val 1) / 2, by ring⟩
    have hapos : 0 < a := by linarith
    obtain ⟨k0, -⟩ := aux_ces_rpow_le_tangent hρ hρ1 hapos hx0
    obtain ⟨k1, -⟩ := aux_ces_rpow_le_tangent hρ hρ1 hapos hx1
    have hid : a ^ (ρ - 1) * (ρ * x.val 0 + (1 - ρ) * a) +
        a ^ (ρ - 1) * (ρ * x.val 1 + (1 - ρ) * a) = 2 * a ^ ρ := by
      rw [aux_ces_rpow_eq_mul_rpow_sub_one hρ.ne' hapos.le]
      linear_combination (a ^ (ρ - 1) * ρ) * ha
    have hsum : x.val 0 ^ ρ + x.val 1 ^ ρ ≤ 2 * a ^ ρ := by linarith
    have hval : (2 * a ^ ρ) ^ (1 / ρ) = 2 ^ ((1 - ρ) / ρ) * (x.val 0 + x.val 1) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg hapos.le ρ),
        ← Real.rpow_mul hapos.le, mul_one_div_cancel hρ.ne', Real.rpow_one, ha,
        show (1 - ρ) / ρ = 1 / ρ - 1 by rw [sub_div, div_self hρ.ne'], Real.rpow_sub two_pos,
        Real.rpow_one]
      ring
    calc (x.val 0 ^ ρ + x.val 1 ^ ρ) ^ (1 / ρ) ≤ (2 * a ^ ρ) ^ (1 / ρ) :=
          Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg hx0 ρ) (Real.rpow_nonneg hx1 ρ)) hsum
            (one_div_pos.mpr hρ).le
      _ = 2 ^ ((1 - ρ) / ρ) * (x.val 0 + x.val 1) := hval
      _ ≤ (1 + 2 * (1 - ρ)) * (x.val 0 + x.val 1) :=
          mul_le_mul_of_nonneg_right hK (add_nonneg hx0 hx1)

/-- (Internal helper, not a book item.) -/
theorem aux_cesLimit_cesUtility_le_min {ρ : ℝ} (hρ : ρ < 0)
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)) :
    cesUtility ρ x ≤ min (x.val 0) (x.val 1) := by
  have hx0 : 0 ≤ x.val 0 := x.property 0
  have hx1 : 0 ≤ x.val 1 := x.property 1
  by_cases hax : x.val 0 = 0 ∨ x.val 1 = 0
  · rw [aux_cesUtility_eq_zero hρ hax]
    exact le_min hx0 hx1
  · have h0 : 0 < x.val 0 := lt_of_le_of_ne hx0 (Ne.symm (not_or.mp hax).1)
    have h1 : 0 < x.val 1 := lt_of_le_of_ne hx1 (Ne.symm (not_or.mp hax).2)
    have hexp : 1 / ρ ≤ 0 := (one_div_neg.mpr hρ).le
    have hq0 : 0 < x.val 0 ^ ρ := Real.rpow_pos_of_pos h0 ρ
    have hq1 : 0 < x.val 1 ^ ρ := Real.rpow_pos_of_pos h1 ρ
    rw [aux_cesUtility_eq x (fun h => hax h.2)]
    refine le_min ?_ ?_
    · calc (x.val 0 ^ ρ + x.val 1 ^ ρ) ^ (1 / ρ) ≤ (x.val 0 ^ ρ) ^ (1 / ρ) :=
            Real.rpow_le_rpow_of_nonpos hq0 (by linarith) hexp
        _ = x.val 0 := by rw [one_div, Real.rpow_rpow_inv hx0 hρ.ne]
    · calc (x.val 0 ^ ρ + x.val 1 ^ ρ) ^ (1 / ρ) ≤ (x.val 1 ^ ρ) ^ (1 / ρ) :=
            Real.rpow_le_rpow_of_nonpos hq1 (by linarith) hexp
        _ = x.val 1 := by rw [one_div, Real.rpow_rpow_inv hx1 hρ.ne]

/-- (Internal helper, not a book item.) -/
theorem aux_cesLimit_le_cesUtility_diag {ρ c : ℝ} (hρ : ρ < 0) (hc : 0 < c)
    {z : ↥(Rubinstein.Lecture04.nonnegOrthant 2)} (hz0 : z.val 0 = c) (hz1 : z.val 1 = c) :
    (1 + 1 / ρ) * c ≤ cesUtility ρ z := by
  have hpos0 : 0 < z.val 0 := by
    rw [hz0]
    exact hc
  have hpos1 : 0 < z.val 1 := by
    rw [hz1]
    exact hc
  rw [aux_cesUtility_eq z (fun h => h.2.elim hpos0.ne' hpos1.ne'), hz0, hz1, ← two_mul,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg hc.le ρ),
    ← Real.rpow_mul hc.le, mul_one_div_cancel hρ.ne, Real.rpow_one]
  exact mul_le_mul_of_nonneg_right (aux_cesLimit_two_rpow_ge hρ) hc.le

/-- (Internal helper, not a book item.) -/
theorem aux_cesLimit_corner {ρ : ℝ} (hρ : 0 < ρ) {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k) {w : ℝ}
    (hw : 0 < w) :
    ∃ c ∈ Rubinstein.Lecture05.budgetSet p w, cesUtility ρ c = w / min (p 0) (p 1) := by
  rcases le_total (p 0) (p 1) with h | h
  · have hc : 0 ≤ w / p 0 := (div_pos hw (hp 0)).le
    refine ⟨auxCesBundle _ _ hc le_rfl, (aux_ces_mem_budgetSet_iff p w _).mpr ?_, ?_⟩
    · change p 0 * (w / p 0) + p 1 * 0 ≤ w
      rw [mul_div_cancel₀ _ (hp 0).ne', mul_zero, add_zero]
    · rw [aux_cesUtility_eq_of_nonneg hρ.le, min_eq_left h]
      exact aux_ces_rpow_add_zero_rpow hρ.ne' hc
  · have hc : 0 ≤ w / p 1 := (div_pos hw (hp 1)).le
    refine ⟨auxCesBundle _ _ le_rfl hc, (aux_ces_mem_budgetSet_iff p w _).mpr ?_, ?_⟩
    · change p 0 * 0 + p 1 * (w / p 1) ≤ w
      rw [mul_div_cancel₀ _ (hp 1).ne', mul_zero, zero_add]
    · rw [aux_cesUtility_eq_of_nonneg hρ.le, min_eq_right h]
      change ((0 : ℝ) ^ ρ + (w / p 1) ^ ρ) ^ (1 / ρ) = w / p 1
      rw [add_comm]
      exact aux_ces_rpow_add_zero_rpow hρ.ne' hc

/-- (Internal helper, not a book item.) -/
theorem aux_cesLimit_add_le_div_min {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k) {w : ℝ}
    {x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)} (hx : p 0 * x.val 0 + p 1 * x.val 1 ≤ w) :
    x.val 0 + x.val 1 ≤ w / min (p 0) (p 1) := by
  have hx0 : 0 ≤ x.val 0 := x.property 0
  have hx1 : 0 ≤ x.val 1 := x.property 1
  rw [le_div_iff₀' (lt_min (hp 0) (hp 1))]
  have h0 := mul_le_mul_of_nonneg_right (min_le_left (p 0) (p 1)) hx0
  have h1 := mul_le_mul_of_nonneg_right (min_le_right (p 0) (p 1)) hx1
  linarith

/-- (Internal helper, not a book item.) -/
theorem aux_cesLimit_value_bounds_near_one {ρ : ℝ} (hρ0 : 1 / 2 ≤ ρ) (hρ1 : ρ < 1)
    {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k) {w : ℝ} (hw : 0 < w) {v : ℝ}
    (hv : IsUMPValue (cesUtility ρ) p w v) :
    w / min (p 0) (p 1) ≤ v ∧ v ≤ (1 + 2 * (1 - ρ)) * (w / min (p 0) (p 1)) := by
  obtain ⟨c, hcB, hcv⟩ := aux_cesLimit_corner (lt_of_lt_of_le (by norm_num) hρ0) hp hw
  refine ⟨?_, ?_⟩
  · rw [← hcv]
    exact hv.2 (Set.mem_image_of_mem _ hcB)
  · obtain ⟨z, hzB, rfl⟩ := hv.1
    exact (aux_cesLimit_cesUtility_le_near_one hρ0 hρ1 z).trans
      (mul_le_mul_of_nonneg_left
        (aux_cesLimit_add_le_div_min hp ((aux_ces_mem_budgetSet_iff p w z).mp hzB))
        (by linarith))

/-- (Internal helper, not a book item.) -/
theorem aux_cesLimit_value_bounds_neg {ρ : ℝ} (hρ : ρ < 0) {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k)
    {w : ℝ} (hw : 0 < w) {v : ℝ} (hv : IsUMPValue (cesUtility ρ) p w v) :
    (1 + 1 / ρ) * (w / (p 0 + p 1)) ≤ v ∧ v ≤ w / (p 0 + p 1) := by
  have hm : 0 < w / (p 0 + p 1) := div_pos hw (add_pos (hp 0) (hp 1))
  obtain ⟨z, hz0, hz1⟩ : ∃ z : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
      z.val 0 = w / (p 0 + p 1) ∧ z.val 1 = w / (p 0 + p 1) :=
    ⟨auxCesBundle _ _ hm.le hm.le, rfl, rfl⟩
  have hzB : z ∈ Rubinstein.Lecture05.budgetSet p w := by
    rw [aux_ces_mem_budgetSet_iff, hz0, hz1]
    exact (aux_leontief_budget_eq w (add_pos (hp 0) (hp 1)).ne').le
  refine ⟨(aux_cesLimit_le_cesUtility_diag hρ hm hz0 hz1).trans
    (hv.2 (Set.mem_image_of_mem _ hzB)), ?_⟩
  obtain ⟨y, hyB, rfl⟩ := hv.1
  exact (aux_cesLimit_cesUtility_le_min hρ y).trans
    (aux_leontief_min_le_div (hp 0) (hp 1) ((aux_ces_mem_budgetSet_iff p w y).mp hyB))

/-- (Internal helper, not a book item.) -/
theorem aux_cesLimit_mem_one_of_one_lt {ρ : ℝ} (hρ : 1 < ρ) {p : Fin 2 → ℝ}
    (hp : ∀ k, 0 < p k) {w : ℝ} (hw : 0 < w) {x : ↥(Rubinstein.Lecture04.nonnegOrthant 2)}
    (hx : x ∈ walrasianDemand (cesUtility ρ) p w) : x ∈ walrasianDemand (cesUtility 1) p w := by
  have hxd := (mem_walrasianDemand_cesUtility_iff_mem_cesDemand ρ (zero_lt_one.trans hρ).ne' p
    hp w hw x).mp hx
  rw [aux_mem_cesDemand_of_one_lt hρ] at hxd
  refine (mem_walrasianDemand_cesUtility_iff_mem_cesDemand 1 one_ne_zero p hp w hw x).mpr
    ((aux_mem_cesDemand_one p w x).mpr ?_)
  rcases hxd with ⟨h, h0, h1⟩ | ⟨h, h0, h1⟩
  · refine ⟨?_, fun _ => h1, fun h' => absurd h' (not_lt.mpr h)⟩
    rw [h0, h1, mul_div_cancel₀ _ (hp 0).ne', mul_zero, add_zero]
  · refine ⟨?_, fun h' => absurd h' (not_lt.mpr h), fun _ => h0⟩
    rw [h0, h1, mul_div_cancel₀ _ (hp 1).ne', mul_zero, zero_add]

/-- (Internal helper, not a book item.) -/
theorem aux_cesLimit_corner_close {P Q a b w η ε : ℝ} (hP : 0 < P) (hPQ : P < Q) (hb : 0 ≤ b)
    (hbud : P * a + Q * b ≤ w) (hη : 2 * Q * η = ε * (Q - P)) (hε : 0 < ε)
    (hsum : w / P - η ≤ a + b) : |a - w / P| < ε ∧ |b - 0| < ε := by
  obtain ⟨V, hV⟩ : ∃ V, V = w / P := ⟨_, rfl⟩
  rw [← hV] at hsum ⊢
  have hPV : P * V = w := by rw [hV, mul_div_cancel₀ _ hP.ne']
  have hQP : 0 < Q - P := sub_pos.mpr hPQ
  have hQ : 0 < Q := hP.trans hPQ
  have hηpos : 0 < η := by nlinarith [mul_pos hε hQP]
  have hQη : 0 < Q * η := mul_pos hQ hηpos
  have hPs : P * (V - η) ≤ P * (a + b) := mul_le_mul_of_nonneg_left hsum hP.le
  have h1 : (Q - P) * b ≤ P * η := by linarith
  have hPη : P * η < Q * η := mul_lt_mul_of_pos_right hPQ hηpos
  have h2 : b < ε := by
    by_contra hcon
    have h3 : (Q - P) * ε ≤ (Q - P) * b := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hQP.le
    linarith
  have h4 : a ≤ V := by
    by_contra hcon
    have h5 : P * V < P * a := mul_lt_mul_of_pos_left (not_le.mp hcon) hP
    nlinarith [mul_nonneg hQ.le hb]
  have h6 : V - a < ε := by
    by_contra hcon
    have h7 : (Q - P) * ε ≤ (Q - P) * (η + b) :=
      mul_le_mul_of_nonneg_left (by linarith [not_lt.mp hcon]) hQP.le
    linarith
  refine ⟨abs_sub_lt_iff.mpr ⟨by linarith, h6⟩, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩

/-- (Internal helper, not a book item.) -/
theorem aux_cesLimit_linear_close {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k) {w : ℝ} (hw : 0 < w)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 2),
      p 0 * x.val 0 + p 1 * x.val 1 ≤ w → w / min (p 0) (p 1) - η ≤ x.val 0 + x.val 1 →
      ∃ y ∈ walrasianDemand (cesUtility 1) p w,
        |x.val 0 - y.val 0| < ε ∧ |x.val 1 - y.val 1| < ε := by
  rcases lt_trichotomy (p 0) (p 1) with h | h | h
  · refine ⟨ε * (p 1 - p 0) / (2 * p 1),
      div_pos (mul_pos hε (sub_pos.mpr h)) (mul_pos two_pos (hp 1)), fun x hx hsum => ?_⟩
    have hc : 0 ≤ w / p 0 := (div_pos hw (hp 0)).le
    refine ⟨auxCesBundle _ _ hc le_rfl, ?_, ?_⟩
    · refine (mem_walrasianDemand_cesUtility_iff_mem_cesDemand 1 one_ne_zero p hp w hw _).mpr
        ((aux_mem_cesDemand_one p w _).mpr
          ⟨?_, fun _ => rfl, fun h' => absurd h' (not_lt.mpr h.le)⟩)
      change p 0 * (w / p 0) + p 1 * 0 = w
      rw [mul_div_cancel₀ _ (hp 0).ne', mul_zero, add_zero]
    · rw [min_eq_left h.le] at hsum
      exact aux_cesLimit_corner_close (hp 0) h (x.property 1) hx
        (mul_div_cancel₀ _ (mul_pos two_pos (hp 1)).ne') hε hsum
  · refine ⟨ε / 2, half_pos hε, fun x hx hsum => ?_⟩
    have hx0 : 0 ≤ x.val 0 := x.property 0
    have hx1 : 0 ≤ x.val 1 := x.property 1
    have hs := aux_cesLimit_add_le_div_min hp hx
    rw [min_eq_left h.le] at hs hsum
    have hd : 0 ≤ x.val 0 + (w / p 0 - (x.val 0 + x.val 1)) := by linarith
    refine ⟨auxCesBundle _ _ hd hx1, ?_, ?_⟩
    · refine (mem_walrasianDemand_cesUtility_iff_mem_cesDemand 1 one_ne_zero p hp w hw _).mpr
        ((aux_mem_cesDemand_one p w _).mpr ⟨?_, fun h' => absurd h' (not_lt.mpr h.ge),
          fun h' => absurd h' (not_lt.mpr h.le)⟩)
      change p 0 * (x.val 0 + (w / p 0 - (x.val 0 + x.val 1))) + p 1 * x.val 1 = w
      rw [← h]
      linear_combination mul_div_cancel₀ w (hp 0).ne'
    · change |x.val 0 - (x.val 0 + (w / p 0 - (x.val 0 + x.val 1)))| < ε ∧
        |x.val 1 - x.val 1| < ε
      rw [sub_self, abs_zero]
      exact ⟨abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩, hε⟩
  · refine ⟨ε * (p 0 - p 1) / (2 * p 0),
      div_pos (mul_pos hε (sub_pos.mpr h)) (mul_pos two_pos (hp 0)), fun x hx hsum => ?_⟩
    have hc : 0 ≤ w / p 1 := (div_pos hw (hp 1)).le
    refine ⟨auxCesBundle _ _ le_rfl hc, ?_, ?_⟩
    · refine (mem_walrasianDemand_cesUtility_iff_mem_cesDemand 1 one_ne_zero p hp w hw _).mpr
        ((aux_mem_cesDemand_one p w _).mpr
          ⟨?_, fun h' => absurd h' (not_lt.mpr h.le), fun _ => rfl⟩)
      change p 0 * 0 + p 1 * (w / p 1) = w
      rw [mul_div_cancel₀ _ (hp 1).ne', mul_zero, zero_add]
    · rw [min_eq_right h.le] at hsum
      obtain ⟨h1, h0⟩ := aux_cesLimit_corner_close (a := x.val 1) (w := w) (hp 1) h (x.property 0)
        (by linarith) (mul_div_cancel₀ _ (mul_pos two_pos (hp 0)).ne') hε (by linarith)
      exact ⟨h0, h1⟩

/-- (Internal helper, not a book item.) -/
theorem aux_cesLimit_leontief_close {P Q a b w η ε : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hbud : P * a + Q * b ≤ w) (ha : w / (P + Q) - η ≤ a) (hb : w / (P + Q) - η ≤ b)
    (hη : (P + Q) * η < ε * min P Q) (hε : 0 < ε) :
    |a - w / (P + Q)| < ε ∧ |b - w / (P + Q)| < ε := by
  obtain ⟨m, hm⟩ : ∃ m, m = w / (P + Q) := ⟨_, rfl⟩
  rw [← hm] at ha hb ⊢
  have hPQm : P * m + Q * m = w := by
    rw [hm]
    exact aux_leontief_budget_eq w (add_pos hP hQ).ne'
  have hPa : P * (m - η) ≤ P * a := mul_le_mul_of_nonneg_left ha hP.le
  have hQb : Q * (m - η) ≤ Q * b := mul_le_mul_of_nonneg_left hb hQ.le
  have hη0 : 0 ≤ η := by nlinarith
  have hPη : 0 ≤ P * η := mul_nonneg hP.le hη0
  have hQη : 0 ≤ Q * η := mul_nonneg hQ.le hη0
  have hε1 : ε * min P Q ≤ ε * P := mul_le_mul_of_nonneg_left (min_le_left P Q) hε.le
  have hε2 : ε * min P Q ≤ ε * Q := mul_le_mul_of_nonneg_left (min_le_right P Q) hε.le
  refine ⟨abs_sub_lt_iff.mpr ⟨?_, ?_⟩, abs_sub_lt_iff.mpr ⟨?_, ?_⟩⟩
  · have h : P * (a - m) < P * ε := by linarith
    exact lt_of_mul_lt_mul_left h hP.le
  · have h : P * (m - a) < P * ε := by linarith
    exact lt_of_mul_lt_mul_left h hP.le
  · have h : Q * (b - m) < Q * ε := by linarith
    exact lt_of_mul_lt_mul_left h hQ.le
  · have h : Q * (m - b) < Q * ε := by linarith
    exact lt_of_mul_lt_mul_left h hQ.le

/-- (Internal helper, not a book item.) -/
theorem aux_cesLimit_one_div_ge {ρ c : ℝ} (hc : 0 < c) (hρ : ρ ≤ -1 / c) :
    ρ < 0 ∧ -c ≤ 1 / ρ := by
  have hneg : -1 / c < 0 := div_neg_of_neg_of_pos (by norm_num) hc
  refine ⟨hρ.trans_lt hneg, ?_⟩
  have h := one_div_le_one_div_of_neg_of_le hneg hρ
  rwa [one_div_div, div_neg, div_one] at h

/-- (Internal helper, not a book item.) -/
theorem aux_cesLimit_demand_near_one {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k) {w : ℝ} (hw : 0 < w) :
    ∀ ε > 0, ∃ δ > 0, ∀ ρ : ℝ, ρ ≠ 1 → |ρ - 1| < δ →
      (walrasianDemand (cesUtility ρ) p w).Nonempty ∧
      ∀ x ∈ walrasianDemand (cesUtility ρ) p w, ∃ y ∈ walrasianDemand (cesUtility 1) p w,
        |x.val 0 - y.val 0| < ε ∧ |x.val 1 - y.val 1| < ε := by
  intro ε hε
  obtain ⟨η, hη, hclose⟩ := aux_cesLimit_linear_close hp hw hε
  obtain ⟨V, hVdef⟩ : ∃ V, V = w / min (p 0) (p 1) := ⟨_, rfl⟩
  have hV : 0 < V := by
    rw [hVdef]
    exact div_pos hw (lt_min (hp 0) (hp 1))
  refine ⟨min (1 / 2) (η / (2 * V)), lt_min (by norm_num) (div_pos hη (by positivity)),
    fun ρ hρ1 hρδ => ?_⟩
  obtain ⟨-, hρb⟩ := abs_sub_lt_iff.mp hρδ
  have hδ1 := min_le_left (1 / 2) (η / (2 * V))
  have hδ2 := min_le_right (1 / 2) (η / (2 * V))
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    linarith
  refine ⟨aux_cesLimit_nonempty hρ0 hp hw, fun x hx => ?_⟩
  rcases hρ1.lt_or_gt with hlt | hgt
  · have hρhalf : 1 / 2 ≤ ρ := by linarith
    have hxB := (aux_ces_mem_budgetSet_iff p w x).mp hx.1
    obtain ⟨hlow, -⟩ := aux_cesLimit_value_bounds_near_one hρhalf hlt hp hw
      (aux_isUMPValue_of_mem_walrasianDemand hx)
    have hup := aux_cesLimit_cesUtility_le_near_one hρhalf hlt x
    have hs := aux_cesLimit_add_le_div_min hp hxB
    rw [← hVdef] at hlow hs
    have hgap : (1 - ρ) * (2 * V) < η := by
      have h := lt_of_lt_of_le hρb hδ2
      rwa [lt_div_iff₀ (by positivity)] at h
    have hmul : (1 - ρ) * (x.val 0 + x.val 1) ≤ (1 - ρ) * V :=
      mul_le_mul_of_nonneg_left hs (by linarith)
    apply hclose x hxB
    rw [← hVdef]
    nlinarith
  · exact ⟨x, aux_cesLimit_mem_one_of_one_lt hgt hp hw hx, by rw [sub_self, abs_zero]; exact hε,
      by rw [sub_self, abs_zero]; exact hε⟩

/-- (Internal helper, not a book item.) -/
theorem aux_cesLimit_value_near_one {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k) {w : ℝ} (hw : 0 < w) :
    ∃ v₁ : ℝ, IsUMPValue (cesUtility 1) p w v₁ ∧
      ∀ ε > 0, ∃ δ > 0, ∀ ρ : ℝ, ρ ≠ 1 → |ρ - 1| < δ →
        ∃ v : ℝ, IsUMPValue (cesUtility ρ) p w v ∧ |v - v₁| < ε := by
  obtain ⟨V, hVdef⟩ : ∃ V, V = w / min (p 0) (p 1) := ⟨_, rfl⟩
  have hV : 0 < V := by
    rw [hVdef]
    exact div_pos hw (lt_min (hp 0) (hp 1))
  have e1 : cesIndirectUtility 1 p w = V := by
    rw [hVdef]
    exact if_neg (lt_irrefl 1)
  refine ⟨cesIndirectUtility 1 p w,
    (isUMPValue_cesUtility_iff_eq_cesIndirectUtility 1 one_ne_zero p hp w hw _).mpr rfl,
    fun ε hε => ?_⟩
  refine ⟨min (1 / 2) (ε / (2 * V)), lt_min (by norm_num) (div_pos hε (by positivity)),
    fun ρ hρ1 hρδ => ?_⟩
  obtain ⟨-, hρb⟩ := abs_sub_lt_iff.mp hρδ
  have hδ1 := min_le_left (1 / 2) (ε / (2 * V))
  have hδ2 := min_le_right (1 / 2) (ε / (2 * V))
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    linarith
  have hv := (isUMPValue_cesUtility_iff_eq_cesIndirectUtility ρ hρ0 p hp w hw _).mpr rfl
  refine ⟨cesIndirectUtility ρ p w, hv, ?_⟩
  rw [e1]
  rcases hρ1.lt_or_gt with hlt | hgt
  · obtain ⟨hlow, hup⟩ := aux_cesLimit_value_bounds_near_one (by linarith) hlt hp hw hv
    rw [← hVdef] at hlow hup
    have hgap : (1 - ρ) * (2 * V) < ε := by
      have h := lt_of_lt_of_le hρb hδ2
      rwa [lt_div_iff₀ (by positivity)] at h
    rw [abs_sub_lt_iff]
    constructor <;> nlinarith
  · have e2 : cesIndirectUtility ρ p w = V := by
      rw [hVdef]
      exact if_neg (not_lt.mpr hgt.le)
    rw [e2, sub_self, abs_zero]
    exact hε

/-- (Internal helper, not a book item.) -/
theorem aux_cesLimit_demand_neg {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k) {w : ℝ} (hw : 0 < w) :
    ∀ ε > 0, ∃ M : ℝ, ∀ ρ ≤ M,
      (walrasianDemand (cesUtility ρ) p w).Nonempty ∧
      ∀ x ∈ walrasianDemand (cesUtility ρ) p w, ∃ y ∈ walrasianDemand leontiefUtility p w,
        |x.val 0 - y.val 0| < ε ∧ |x.val 1 - y.val 1| < ε := by
  intro ε hε
  have hs : 0 < p 0 + p 1 := add_pos (hp 0) (hp 1)
  have hμ : 0 < min (p 0) (p 1) := lt_min (hp 0) (hp 1)
  obtain ⟨m, hmdef⟩ : ∃ m, m = w / (p 0 + p 1) := ⟨_, rfl⟩
  have hm : 0 < m := by
    rw [hmdef]
    exact div_pos hw hs
  obtain ⟨η, hηdef⟩ : ∃ η, η = ε * min (p 0) (p 1) / (2 * (p 0 + p 1)) := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηdef]
    positivity
  have hηlt : (p 0 + p 1) * η < ε * min (p 0) (p 1) := by
    have hs' : p 0 + p 1 ≠ 0 := hs.ne'
    have e : (p 0 + p 1) * η = ε * min (p 0) (p 1) / 2 := by
      rw [hηdef]
      field_simp
    rw [e]
    linarith [mul_pos hε hμ]
  refine ⟨-1 / (η / m), fun ρ hρM => ?_⟩
  obtain ⟨hρ, hρc⟩ := aux_cesLimit_one_div_ge (div_pos hη hm) hρM
  refine ⟨aux_cesLimit_nonempty hρ.ne hp hw, fun x hx => ?_⟩
  refine ⟨auxCesBundle _ _ hm.le hm.le, ?_, ?_⟩
  · exact (mem_walrasianDemand_leontiefUtility_iff_mem_leontiefDemand p hp w hw _).mpr
      ⟨hmdef, hmdef⟩
  · have hxB := (aux_ces_mem_budgetSet_iff p w x).mp hx.1
    obtain ⟨hlow, -⟩ := aux_cesLimit_value_bounds_neg hρ hp hw
      (aux_isUMPValue_of_mem_walrasianDemand hx)
    rw [← hmdef] at hlow
    have hmin := aux_cesLimit_cesUtility_le_min hρ x
    have hcm : η / m * m = η := div_mul_cancel₀ η hm.ne'
    have hkey : m - η ≤ min (x.val 0) (x.val 1) := by
      nlinarith [mul_le_mul_of_nonneg_right hρc hm.le]
    have hclose := aux_cesLimit_leontief_close (hp 0) (hp 1) hxB
      (by rw [← hmdef]; exact hkey.trans (min_le_left _ _))
      (by rw [← hmdef]; exact hkey.trans (min_le_right _ _)) hηlt hε
    rw [← hmdef] at hclose
    exact hclose

/-- (Internal helper, not a book item.) -/
theorem aux_cesLimit_value_neg {p : Fin 2 → ℝ} (hp : ∀ k, 0 < p k) {w : ℝ} (hw : 0 < w) :
    ∃ v₁ : ℝ, IsUMPValue leontiefUtility p w v₁ ∧
      ∀ ε > 0, ∃ M : ℝ, ∀ ρ ≤ M, ∃ v : ℝ, IsUMPValue (cesUtility ρ) p w v ∧ |v - v₁| < ε := by
  obtain ⟨m, hmdef⟩ : ∃ m, m = w / (p 0 + p 1) := ⟨_, rfl⟩
  have hm : 0 < m := by
    rw [hmdef]
    exact div_pos hw (add_pos (hp 0) (hp 1))
  refine ⟨leontiefIndirectUtility p w,
    (isUMPValue_leontiefUtility_iff_eq_leontiefIndirectUtility p hp w hw _).mpr rfl,
    fun ε hε => ?_⟩
  refine ⟨-1 / (ε / (2 * m)), fun ρ hρM => ?_⟩
  obtain ⟨hρ, hρc⟩ := aux_cesLimit_one_div_ge (div_pos hε (by positivity)) hρM
  have hv := (isUMPValue_cesUtility_iff_eq_cesIndirectUtility ρ hρ.ne p hp w hw _).mpr rfl
  refine ⟨cesIndirectUtility ρ p w, hv, ?_⟩
  obtain ⟨hlow, hup⟩ := aux_cesLimit_value_bounds_neg hρ hp hw hv
  rw [← hmdef] at hlow hup
  change |cesIndirectUtility ρ p w - w / (p 0 + p 1)| < ε
  rw [← hmdef]
  have hm' : m ≠ 0 := hm.ne'
  have hcm : ε / (2 * m) * m = ε / 2 := by
    field_simp
  rw [abs_sub_lt_iff]
  constructor
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_right hρc hm.le]

/-- **MWG Exercise 3.D.5(c), second sentence** — MIT 14.121 Problem Set 3, Question 1,
sub-target `T3`. At prices `p` with every entry positive and at wealth `w > 0`: as `ρ` approaches
`1`, the Walrasian demand and the utility value of the UMP of the CES utility function approach
those of the linear utility `cesUtility 1`; as `ρ` approaches `−∞`, they approach those of the
Leontief utility `leontiefUtility`.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P1-T3`; the readings of *approach* are the elections disclosed at that entry's
`— (conclusion) —` row. -/
theorem ces_approaches_linear_and_leontief (p : Fin 2 → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ)
    (hw : 0 < w) :
    (∀ ε > 0, ∃ δ > 0, ∀ ρ : ℝ, ρ ≠ 1 → |ρ - 1| < δ →
      (walrasianDemand (cesUtility ρ) p w).Nonempty ∧
      ∀ x ∈ walrasianDemand (cesUtility ρ) p w, ∃ y ∈ walrasianDemand (cesUtility 1) p w,
        |x.val 0 - y.val 0| < ε ∧ |x.val 1 - y.val 1| < ε) ∧
    (∃ v₁ : ℝ, IsUMPValue (cesUtility 1) p w v₁ ∧
      ∀ ε > 0, ∃ δ > 0, ∀ ρ : ℝ, ρ ≠ 1 → |ρ - 1| < δ →
        ∃ v : ℝ, IsUMPValue (cesUtility ρ) p w v ∧ |v - v₁| < ε) ∧
    (∀ ε > 0, ∃ M : ℝ, ∀ ρ ≤ M,
      (walrasianDemand (cesUtility ρ) p w).Nonempty ∧
      ∀ x ∈ walrasianDemand (cesUtility ρ) p w, ∃ y ∈ walrasianDemand leontiefUtility p w,
        |x.val 0 - y.val 0| < ε ∧ |x.val 1 - y.val 1| < ε) ∧
    (∃ v₁ : ℝ, IsUMPValue leontiefUtility p w v₁ ∧
      ∀ ε > 0, ∃ M : ℝ, ∀ ρ ≤ M, ∃ v : ℝ, IsUMPValue (cesUtility ρ) p w v ∧ |v - v₁| < ε) := by
  exact ⟨aux_cesLimit_demand_near_one hp hw, aux_cesLimit_value_near_one hp hw,
    aux_cesLimit_demand_neg hp hw, aux_cesLimit_value_neg hp hw⟩

end Exams.MIT14121.PS3
