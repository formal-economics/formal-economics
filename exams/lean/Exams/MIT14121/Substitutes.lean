/-
`exams/pdf/mit-14121/MIT14121-PS5.pdf` (sha256 `2404d780…`) — MIT 14.121 Problem Set 5,
Question 2: goods that are substitutes at a price vector and a utility level. Externally authored
problem set; not a Rubinstein book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS5.md`, entry
`MIT5-P2-T1`.
-/

import Exams.MIT14121.DeadweightLoss

namespace Exams.MIT14121.PS5

/-- **Goods `i` and `j` are substitutes at `p`, for the price-indexed set of bundles `D`**: at
every price `r` of good `j` within some `δ > 0` of `p j`, the other prices fixed at `p`, `D`
holds exactly one bundle `g r`, and the `i`-th coordinate of `g` has a derivative `c` at `p j`
with `0 ≤ c`. Printed text: `ledger/exam-reference/MIT14121-PS5.md`, entry `MIT5-P2-T1`, the
`— (definiens) —` row for `AreSubstitutes`. -/
def AreSubstitutes {L : ℕ} (D : (Fin L → ℝ) → Set ↥(Rubinstein.Lecture04.nonnegOrthant L))
    (p : Fin L → ℝ) (i j : Fin L) : Prop :=
  ∃ g : ℝ → ↥(Rubinstein.Lecture04.nonnegOrthant L),
    (∃ δ > 0, ∀ r, |r - p j| < δ → D (Function.update p j r) = {g r}) ∧
      ∃ c, HasDerivAt (fun r => (g r).val i) c (p j) ∧ 0 ≤ c

/-- (Internal helper, not a book item.) -/
noncomputable def aux_subst_F (a b : ℝ) : ℝ := a * b * (a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2)

/-- (Internal helper, not a book item.) -/
theorem aux_subst_F_antisymm (a b : ℝ) : aux_subst_F b a = -aux_subst_F a b := by
  unfold aux_subst_F
  rw [show b ^ 2 + a ^ 2 = a ^ 2 + b ^ 2 by ring, ← neg_div]; ring_nf

/-- (Internal helper, not a book item.) -/
theorem aux_subst_F_rem0 (a b t : ℝ) :
    |aux_subst_F a b - t * b| ≤ 3 / 2 * ((a - t) ^ 2 + b ^ 2) := by
  rcases eq_or_ne (a ^ 2 + b ^ 2) 0 with h | h
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    subst ha; subst hb
    have h00 : |aux_subst_F 0 0 - t * 0| = 0 := by simp [aux_subst_F]
    rw [h00]; positivity
  · have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    have hid : aux_subst_F a b - t * b = b * (a - t) - 2 * a * b ^ 3 / (a ^ 2 + b ^ 2) := by
      unfold aux_subst_F; field_simp; ring
    have h1 : |b * (a - t)| ≤ ((a - t) ^ 2 + b ^ 2) / 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (b + (a - t)), sq_nonneg (b - (a - t))]
    have h2 : |2 * a * b ^ 3 / (a ^ 2 + b ^ 2)| ≤ b ^ 2 := by
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_le]
      constructor
      · nlinarith [mul_nonneg (sq_nonneg b) (sq_nonneg (a + b))]
      · nlinarith [mul_nonneg (sq_nonneg b) (sq_nonneg (a - b))]
    rw [hid]
    calc _ ≤ |b * (a - t)| + |2 * a * b ^ 3 / (a ^ 2 + b ^ 2)| := abs_sub _ _
      _ ≤ _ := by nlinarith [sq_nonneg (a - t), sq_nonneg b]

/-- (Internal helper, not a book item.) -/
theorem aux_subst_F_rem1 (a b s : ℝ) :
    |aux_subst_F a b + s * a| ≤ 3 / 2 * (a ^ 2 + (b - s) ^ 2) := by
  have := aux_subst_F_rem0 b a s
  rw [aux_subst_F_antisymm, show -aux_subst_F a b - s * a = -(aux_subst_F a b + s * a) by ring,
    abs_neg] at this
  linarith

/-- (Internal helper, not a book item.) -/
noncomputable def aux_subst_psi (q : ℝ × ℝ) : ℝ :=
  3 * (q.1 - 1) + 3 * (q.2 - 1) - aux_subst_F (q.1 - 1) (q.2 - 1) -
    2 * ((q.1 - 1) ^ 2 + (q.2 - 1) ^ 2)

/-- (Internal helper, not a book item.) -/
theorem aux_subst_psi_line0 (t : ℝ) (q : ℝ × ℝ) :
    aux_subst_psi q ≤ aux_subst_psi (1 + t, 1) + (3 - 4 * t) * (q.1 - (1 + t)) +
        (3 - t) * (q.2 - 1) - ((q.1 - (1 + t)) ^ 2 + (q.2 - 1) ^ 2) / 2 ∧
      aux_subst_psi (1 + t, 1) + (3 - 4 * t) * (q.1 - (1 + t)) + (3 - t) * (q.2 - 1) -
        7 / 2 * ((q.1 - (1 + t)) ^ 2 + (q.2 - 1) ^ 2) ≤ aux_subst_psi q := by
  have h := aux_subst_F_rem0 (q.1 - 1) (q.2 - 1) t
  have h0 : aux_subst_F t 0 = 0 := by simp [aux_subst_F]
  rw [abs_le] at h
  simp only [aux_subst_psi, add_sub_cancel_left, sub_self, h0]
  constructor <;> nlinarith [h.1, h.2]

/-- (Internal helper, not a book item.) -/
theorem aux_subst_psi_line1 (s : ℝ) (q : ℝ × ℝ) :
    aux_subst_psi q ≤ aux_subst_psi (1, 1 + s) + (3 + s) * (q.1 - 1) +
        (3 - 4 * s) * (q.2 - (1 + s)) - ((q.1 - 1) ^ 2 + (q.2 - (1 + s)) ^ 2) / 2 ∧
      aux_subst_psi (1, 1 + s) + (3 + s) * (q.1 - 1) + (3 - 4 * s) * (q.2 - (1 + s)) -
        7 / 2 * ((q.1 - 1) ^ 2 + (q.2 - (1 + s)) ^ 2) ≤ aux_subst_psi q := by
  have h := aux_subst_F_rem1 (q.1 - 1) (q.2 - 1) s
  have h0 : aux_subst_F 0 s = 0 := by simp [aux_subst_F]
  rw [abs_le] at h
  simp only [aux_subst_psi, add_sub_cancel_left, sub_self, h0]
  constructor <;> nlinarith [h.1, h.2]

/-- (Internal helper, not a book item.) -/
theorem aux_subst_obj_lower (x0 x1 : ℝ) (q : ℝ × ℝ) :
    x0 + x1 - ((x0 - 3) ^ 2 + (x1 - 3) ^ 2) / 2 ≤ q.1 * x0 + q.2 * x1 - aux_subst_psi q := by
  have h := (aux_subst_psi_line0 0 q).1
  have h0 : aux_subst_psi (1 + 0, 1) = 0 := by simp [aux_subst_psi, aux_subst_F]
  rw [h0] at h
  nlinarith [sq_nonneg (q.1 - 1 + (x0 - 3)), sq_nonneg (q.2 - 1 + (x1 - 3))]

/-- (Internal helper, not a book item.) -/
noncomputable def aux_subst_v (x0 x1 : ℝ) : ℝ :=
  ⨅ q : ℝ × ℝ, q.1 * x0 + q.2 * x1 - aux_subst_psi q

/-- (Internal helper, not a book item.) -/
theorem aux_subst_v_le (x0 x1 : ℝ) (q : ℝ × ℝ) :
    aux_subst_v x0 x1 ≤ q.1 * x0 + q.2 * x1 - aux_subst_psi q :=
  ciInf_le ⟨_, by rintro _ ⟨q', rfl⟩; exact aux_subst_obj_lower x0 x1 q'⟩ q

/-- (Internal helper, not a book item.) -/
theorem aux_subst_v_ge (y0 y1 : ℝ) (q : ℝ × ℝ)
    (h : ∀ q' : ℝ × ℝ,
      aux_subst_psi q' ≤ aux_subst_psi q + y0 * (q'.1 - q.1) + y1 * (q'.2 - q.2)) :
    q.1 * y0 + q.2 * y1 - aux_subst_psi q ≤ aux_subst_v y0 y1 :=
  le_ciInf fun q' => by linarith [h q']


/-- (Internal helper, not a book item.) -/
noncomputable def aux_subst_u (x : ↥(Rubinstein.Lecture04.nonnegOrthant 3)) : ℝ :=
  x.val 2 + aux_subst_v (x.val 0) (x.val 1)

/-- (Internal helper, not a book item.) -/
theorem aux_subst_hicks_mem (Q : Fin 3 → ℝ) (q G : ℝ × ℝ)
    (hQ : ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 3),
      ∑ k, Q k * x.val k = q.1 * x.val 0 + q.2 * x.val 1 + x.val 2)
    (hup : ∀ q' : ℝ × ℝ,
      aux_subst_psi q' ≤ aux_subst_psi q + G.1 * (q'.1 - q.1) + G.2 * (q'.2 - q.2))
    (b : ↥(Rubinstein.Lecture04.nonnegOrthant 3)) (hb0 : b.val 0 = G.1) (hb1 : b.val 1 = G.2)
    (hb2 : b.val 2 = 10 + aux_subst_psi q - q.1 * G.1 - q.2 * G.2) :
    IsHicksianDemand aux_subst_u Q 10 b := by
  have hv := aux_subst_v_ge G.1 G.2 q hup
  refine ⟨?_, isMinOn_iff.2 fun x hx => ?_⟩
  · simp only [aux_subst_u, hb0, hb1, hb2]; linarith
  · have hx' : (10 : ℝ) ≤ aux_subst_u x := hx
    have hvx := aux_subst_v_le (x.val 0) (x.val 1) q
    simp only [aux_subst_u] at hx'
    simp only [hQ, hb0, hb1, hb2]
    linarith

/-- (Internal helper, not a book item.) -/
theorem aux_subst_hicks_unique (Q : Fin 3 → ℝ) (q G : ℝ × ℝ)
    (hQ : ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 3),
      ∑ k, Q k * x.val k = q.1 * x.val 0 + q.2 * x.val 1 + x.val 2)
    (hup : ∀ q' : ℝ × ℝ,
      aux_subst_psi q' ≤ aux_subst_psi q + G.1 * (q'.1 - q.1) + G.2 * (q'.2 - q.2))
    (hlow : ∀ q' : ℝ × ℝ,
      aux_subst_psi q + G.1 * (q'.1 - q.1) + G.2 * (q'.2 - q.2) -
        7 / 2 * ((q'.1 - q.1) ^ 2 + (q'.2 - q.2) ^ 2) ≤ aux_subst_psi q')
    (b : ↥(Rubinstein.Lecture04.nonnegOrthant 3)) (hb0 : b.val 0 = G.1) (hb1 : b.val 1 = G.2)
    (hb2 : b.val 2 = 10 + aux_subst_psi q - q.1 * G.1 - q.2 * G.2)
    (y : ↥(Rubinstein.Lecture04.nonnegOrthant 3)) (hy : IsHicksianDemand aux_subst_u Q 10 y) :
    y = b := by
  have hb := aux_subst_hicks_mem Q q G hQ hup b hb0 hb1 hb2
  have hcost := isMinOn_iff.1 hy.2 b hb.1
  simp only [hQ, hb0, hb1, hb2] at hcost
  have hu : (10 : ℝ) ≤ aux_subst_u y := hy.1
  simp only [aux_subst_u] at hu
  have hsup : ∀ q' : ℝ × ℝ, aux_subst_psi q' ≤
      aux_subst_psi q + y.val 0 * (q'.1 - q.1) + y.val 1 * (q'.2 - q.2) := fun q' => by
    linarith [aux_subst_v_le (y.val 0) (y.val 1) q']
  set d0 := G.1 - y.val 0 with hd0
  set d1 := G.2 - y.val 1 with hd1
  have key := (hlow (q.1 + d0 / 7, q.2 + d1 / 7)).trans (hsup (q.1 + d0 / 7, q.2 + d1 / 7))
  simp only [add_sub_cancel_left] at key
  have hsq : d0 ^ 2 + d1 ^ 2 ≤ 0 := by nlinarith [key]
  have e0 : d0 = 0 := by nlinarith [sq_nonneg d0, sq_nonneg d1]
  have e1 : d1 = 0 := by nlinarith [sq_nonneg d0, sq_nonneg d1]
  have y0 : y.val 0 = b.val 0 := by rw [hb0]; linarith
  have y1 : y.val 1 = b.val 1 := by rw [hb1]; linarith
  have y2 : y.val 2 = b.val 2 := by
    have := aux_subst_v_le (y.val 0) (y.val 1) q
    rw [hb2]
    have g0 : y.val 0 = G.1 := by linarith
    have g1 : y.val 1 = G.2 := by linarith
    simp only [g0, g1] at this hcost hu
    linarith
  apply Subtype.ext; funext k; fin_cases k
  · exact y0
  · exact y1
  · exact y2


/-- (Internal helper, not a book item.) -/
theorem aux_subst_psi_axis0 (t : ℝ) : aux_subst_psi (1 + t, 1) = 3 * t - 2 * t ^ 2 := by
  simp [aux_subst_psi, aux_subst_F]

/-- (Internal helper, not a book item.) -/
theorem aux_subst_psi_axis1 (s : ℝ) : aux_subst_psi (1, 1 + s) = 3 * s - 2 * s ^ 2 := by
  simp [aux_subst_psi, aux_subst_F]

/-- (Internal helper, not a book item.) -/
noncomputable def aux_subst_bun0 (r : ℝ) : ↥(Rubinstein.Lecture04.nonnegOrthant 3) :=
  ⟨![max 0 (7 - 4 * r), max 0 (4 - r), max 0 (2 * r ^ 2 + r + 1)], by
    intro k; fin_cases k <;> simp⟩

/-- (Internal helper, not a book item.) -/
noncomputable def aux_subst_bun1 (r : ℝ) : ↥(Rubinstein.Lecture04.nonnegOrthant 3) :=
  ⟨![max 0 (r + 2), max 0 (7 - 4 * r), max 0 (2 * r ^ 2 - r + 3)], by
    intro k; fin_cases k <;> simp⟩

/-- (Internal helper, not a book item.) -/
theorem aux_subst_line0 (r : ℝ) (hr : |r - 1| < 1 / 2) :
    {x | IsHicksianDemand aux_subst_u (Function.update ![1, 1, 1] 0 r) 10 x} =
      {aux_subst_bun0 r} := by
  rw [abs_lt] at hr
  have hQ : ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 3),
      ∑ k, Function.update (![1, 1, 1] : Fin 3 → ℝ) 0 r k * x.val k =
        (1 + (r - 1), (1 : ℝ)).1 * x.val 0 + (1 + (r - 1), (1 : ℝ)).2 * x.val 1 + x.val 2 := by
    intro x; simp [Fin.sum_univ_three, Function.update_apply]
  have hb0 : (aux_subst_bun0 r).val 0 = (3 - 4 * (r - 1), 3 - (r - 1)).1 := by
    simp only [aux_subst_bun0]; simp only [Fin.isValue, Matrix.cons_val_zero]
    rw [max_eq_right (by linarith)]; ring
  have hb1 : (aux_subst_bun0 r).val 1 = (3 - 4 * (r - 1), 3 - (r - 1)).2 := by
    simp only [aux_subst_bun0]; simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [max_eq_right (by linarith)]; ring
  have hb2 : (aux_subst_bun0 r).val 2 = 10 + aux_subst_psi (1 + (r - 1), 1) -
      (1 + (r - 1), (1 : ℝ)).1 * (3 - 4 * (r - 1), 3 - (r - 1)).1 -
      (1 + (r - 1), (1 : ℝ)).2 * (3 - 4 * (r - 1), 3 - (r - 1)).2 := by
    rw [aux_subst_psi_axis0]
    simp only [aux_subst_bun0];
    simp only [Fin.isValue, Matrix.cons_val, add_sub_cancel, one_mul]
    rw [max_eq_right (by nlinarith)]; ring
  have hup := fun q' => (aux_subst_psi_line0 (r - 1) q').1
  have hlow := fun q' => (aux_subst_psi_line0 (r - 1) q').2
  have hup' : ∀ q' : ℝ × ℝ, aux_subst_psi q' ≤ aux_subst_psi (1 + (r - 1), 1) +
      (3 - 4 * (r - 1), 3 - (r - 1)).1 * (q'.1 - (1 + (r - 1), (1 : ℝ)).1) +
      (3 - 4 * (r - 1), 3 - (r - 1)).2 * (q'.2 - (1 + (r - 1), (1 : ℝ)).2) := fun q' => by
    have := hup q'
    have := sq_nonneg (q'.1 - (1 + (r - 1)))
    have := sq_nonneg (q'.2 - 1)
    dsimp only; linarith
  have hlow' : ∀ q' : ℝ × ℝ, aux_subst_psi (1 + (r - 1), 1) +
      (3 - 4 * (r - 1), 3 - (r - 1)).1 * (q'.1 - (1 + (r - 1), (1 : ℝ)).1) +
      (3 - 4 * (r - 1), 3 - (r - 1)).2 * (q'.2 - (1 + (r - 1), (1 : ℝ)).2) -
      7 / 2 * ((q'.1 - (1 + (r - 1), (1 : ℝ)).1) ^ 2 +
        (q'.2 - (1 + (r - 1), (1 : ℝ)).2) ^ 2) ≤
      aux_subst_psi q' := fun q' => hlow q'
  refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun y hy => ?_⟩
  · exact aux_subst_hicks_mem _ _ _ hQ hup' _ hb0 hb1 hb2
  · exact aux_subst_hicks_unique _ _ _ hQ hup' hlow' _ hb0 hb1 hb2 y hy

/-- (Internal helper, not a book item.) -/
theorem aux_subst_line1 (r : ℝ) (hr : |r - 1| < 1 / 2) :
    {x | IsHicksianDemand aux_subst_u (Function.update ![1, 1, 1] 1 r) 10 x} =
      {aux_subst_bun1 r} := by
  rw [abs_lt] at hr
  have hQ : ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 3),
      ∑ k, Function.update (![1, 1, 1] : Fin 3 → ℝ) 1 r k * x.val k =
        ((1 : ℝ), 1 + (r - 1)).1 * x.val 0 + ((1 : ℝ), 1 + (r - 1)).2 * x.val 1 + x.val 2 := by
    intro x; simp [Fin.sum_univ_three, Function.update_apply]
  have hb0 : (aux_subst_bun1 r).val 0 = (3 + (r - 1), 3 - 4 * (r - 1)).1 := by
    simp only [aux_subst_bun1]; simp only [Fin.isValue, Matrix.cons_val_zero]
    rw [max_eq_right (by linarith)]; ring
  have hb1 : (aux_subst_bun1 r).val 1 = (3 + (r - 1), 3 - 4 * (r - 1)).2 := by
    simp only [aux_subst_bun1]; simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [max_eq_right (by linarith)]; ring
  have hb2 : (aux_subst_bun1 r).val 2 = 10 + aux_subst_psi (1, 1 + (r - 1)) -
      ((1 : ℝ), 1 + (r - 1)).1 * (3 + (r - 1), 3 - 4 * (r - 1)).1 -
      ((1 : ℝ), 1 + (r - 1)).2 * (3 + (r - 1), 3 - 4 * (r - 1)).2 := by
    rw [aux_subst_psi_axis1]
    simp only [aux_subst_bun1];
    simp only [Fin.isValue, Matrix.cons_val, one_mul, add_sub_cancel]
    rw [max_eq_right (by nlinarith)]; ring
  have hup := fun q' => (aux_subst_psi_line1 (r - 1) q').1
  have hlow := fun q' => (aux_subst_psi_line1 (r - 1) q').2
  have hup' : ∀ q' : ℝ × ℝ, aux_subst_psi q' ≤ aux_subst_psi (1, 1 + (r - 1)) +
      (3 + (r - 1), 3 - 4 * (r - 1)).1 * (q'.1 - ((1 : ℝ), 1 + (r - 1)).1) +
      (3 + (r - 1), 3 - 4 * (r - 1)).2 * (q'.2 - ((1 : ℝ), 1 + (r - 1)).2) := fun q' => by
    have := hup q'
    have := sq_nonneg (q'.1 - 1)
    have := sq_nonneg (q'.2 - (1 + (r - 1)))
    dsimp only; linarith
  have hlow' : ∀ q' : ℝ × ℝ, aux_subst_psi (1, 1 + (r - 1)) +
      (3 + (r - 1), 3 - 4 * (r - 1)).1 * (q'.1 - ((1 : ℝ), 1 + (r - 1)).1) +
      (3 + (r - 1), 3 - 4 * (r - 1)).2 * (q'.2 - ((1 : ℝ), 1 + (r - 1)).2) -
      7 / 2 * ((q'.1 - ((1 : ℝ), 1 + (r - 1)).1) ^ 2 +
        (q'.2 - ((1 : ℝ), 1 + (r - 1)).2) ^ 2) ≤
      aux_subst_psi q' := fun q' => hlow q'
  refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun y hy => ?_⟩
  · exact aux_subst_hicks_mem _ _ _ hQ hup' _ hb0 hb1 hb2
  · exact aux_subst_hicks_unique _ _ _ hQ hup' hlow' _ hb0 hb1 hb2 y hy


open Filter Topology in
/-- (Internal helper, not a book item.) -/
theorem aux_subst_subst_0_1 :
    AreSubstitutes (fun q : Fin 3 → ℝ => {x | IsHicksianDemand aux_subst_u q 10 x}) ![1, 1, 1]
      0 1 := by
  refine ⟨aux_subst_bun1, ⟨1 / 2, by norm_num, fun r hr => ?_⟩, 1, ?_, zero_le_one⟩
  · exact aux_subst_line1 r (by simpa using hr)
  · have hev : (fun r : ℝ => r + 2) =ᶠ[𝓝 1] fun r => (aux_subst_bun1 r).val 0 := by
      filter_upwards [Ioi_mem_nhds (show (-2 : ℝ) < 1 by norm_num)] with r hr
      simp only [aux_subst_bun1]
      simp [max_eq_right (show (0 : ℝ) ≤ r + 2 by simp at hr; linarith)]
    simpa using ((hasDerivAt_id' (1 : ℝ)).add_const 2).congr_of_eventuallyEq hev.symm

open Filter Topology in
/-- (Internal helper, not a book item.) -/
theorem aux_subst_not_subst_1_0 :
    ¬ AreSubstitutes (fun q : Fin 3 → ℝ => {x | IsHicksianDemand aux_subst_u q 10 x})
      ![1, 1, 1] 1 0 := by
  rintro ⟨g, ⟨δ, hδ, hD⟩, c, hc, hc0⟩
  have hp : (![1, 1, 1] : Fin 3 → ℝ) 0 = 1 := rfl
  rw [hp] at hc hD
  have hev : (fun r => (g r).val 1) =ᶠ[𝓝 1] fun r : ℝ => 4 - r := by
    have hm : (0 : ℝ) < min δ (1 / 2) := lt_min hδ (by norm_num)
    filter_upwards [Metric.ball_mem_nhds (1 : ℝ) hm] with r hr
    rw [Metric.mem_ball, Real.dist_eq, lt_min_iff] at hr
    have h1 := hD r hr.1
    beta_reduce at h1
    rw [aux_subst_line0 r hr.2, Set.singleton_eq_singleton_iff] at h1
    rw [← h1]
    have : -(1 / 2 : ℝ) < r - 1 ∧ r - 1 < 1 / 2 := abs_lt.1 hr.2
    simp only [aux_subst_bun0]
    simp [max_eq_right (show (0 : ℝ) ≤ 4 - r by linarith)]
  have hd : HasDerivAt (fun r : ℝ => 4 - r) (-1) 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).const_sub 4
  have := hc.unique (hd.congr_of_eventuallyEq hev)
  linarith

/-- **MIT5-P2-T1.** Not every pair of goods `i`, `j` that are substitutes at a price vector `p`
and a level `ū`, for the Hicksian demand of a utility function `u`, are substitutes in the order
`j`, `i` at that `p` and `ū`. Printed text and hypothesis correspondence:
`ledger/exam-reference/MIT14121-PS5.md`, entry `MIT5-P2-T1`; the elections of this rendering are
disclosed at that entry's `p`, `ū`, `i j` and `— (conclusion) —` rows and at its
`— (definiens) —` row for `AreSubstitutes`. -/
theorem not_forall_areSubstitutes_symm :
    ¬ (∀ {L : ℕ} (u : ↥(Rubinstein.Lecture04.nonnegOrthant L) → ℝ) (p : Fin L → ℝ) (ū : ℝ)
      (i j : Fin L),
      AreSubstitutes (fun q : Fin L → ℝ => {x | IsHicksianDemand u q ū x}) p i j →
        AreSubstitutes (fun q : Fin L → ℝ => {x | IsHicksianDemand u q ū x}) p j i) := fun h =>
  aux_subst_not_subst_1_0 (h aux_subst_u ![1, 1, 1] 10 0 1 aux_subst_subst_0_1)

/-- (Internal helper, not a book item.) -/
noncomputable def aux_subst2_psi (q : ℝ × ℝ) : ℝ :=
  4 * q.1 + 16 * q.2 - 3 / 2 * (q.1 ^ 2 + q.2 ^ 2) + q.1 * q.2 - (max 0 (q.1 + q.2 - 3)) ^ 2

/-- (Internal helper, not a book item.) -/
noncomputable def aux_subst2_G (q : ℝ × ℝ) : ℝ × ℝ :=
  (4 - 3 * q.1 + q.2 - 2 * max 0 (q.1 + q.2 - 3), 16 - 3 * q.2 + q.1 - 2 * max 0 (q.1 + q.2 - 3))

/-- (Internal helper, not a book item.) -/
theorem aux_subst2_m_lower (s t : ℝ) :
    (max 0 (s - 3)) ^ 2 + 2 * max 0 (s - 3) * (t - s) ≤ (max 0 (t - 3)) ^ 2 := by
  rcases le_total 0 (s - 3) with h | h <;> rcases le_total 0 (t - 3) with h' | h' <;>
    simp [h, h'] <;> nlinarith [sq_nonneg (t - s)]

/-- (Internal helper, not a book item.) -/
theorem aux_subst2_m_upper (s t : ℝ) :
    (max 0 (t - 3)) ^ 2 ≤ (max 0 (s - 3)) ^ 2 + 2 * max 0 (s - 3) * (t - s) + (t - s) ^ 2 := by
  rcases le_total 0 (s - 3) with h | h <;> rcases le_total 0 (t - 3) with h' | h' <;>
    simp [h, h'] <;> nlinarith [sq_nonneg (t - s)]

/-- (Internal helper, not a book item.) -/
theorem aux_subst2_psi_up (q q' : ℝ × ℝ) :
    aux_subst2_psi q' ≤ aux_subst2_psi q + (aux_subst2_G q).1 * (q'.1 - q.1) +
      (aux_subst2_G q).2 * (q'.2 - q.2) - ((q'.1 - q.1) ^ 2 + (q'.2 - q.2) ^ 2) := by
  have := aux_subst2_m_lower (q.1 + q.2) (q'.1 + q'.2)
  unfold aux_subst2_psi aux_subst2_G
  nlinarith [sq_nonneg (q'.1 - q.1 - (q'.2 - q.2))]

/-- (Internal helper, not a book item.) -/
theorem aux_subst2_psi_low (q q' : ℝ × ℝ) :
    aux_subst2_psi q + (aux_subst2_G q).1 * (q'.1 - q.1) + (aux_subst2_G q).2 * (q'.2 - q.2) -
      4 * ((q'.1 - q.1) ^ 2 + (q'.2 - q.2) ^ 2) ≤ aux_subst2_psi q' := by
  have := aux_subst2_m_upper (q.1 + q.2) (q'.1 + q'.2)
  unfold aux_subst2_psi aux_subst2_G
  nlinarith [sq_nonneg (q'.1 - q.1 + (q'.2 - q.2)), sq_nonneg (q'.1 - q.1 - (q'.2 - q.2))]

/-- (Internal helper, not a book item.) -/
theorem aux_subst2_obj_lower (x0 x1 : ℝ) (q : ℝ × ℝ) :
    x0 + x1 - 18 - ((x0 - 2) ^ 2 + (x1 - 14) ^ 2) / 4 ≤
      q.1 * x0 + q.2 * x1 - aux_subst2_psi q := by
  have h := aux_subst2_psi_up (1, 1) q
  have h18 : aux_subst2_psi (1, 1) = 18 := by norm_num [aux_subst2_psi]
  have hG : aux_subst2_G (1, 1) = (2, 14) := by norm_num [aux_subst2_G]
  rw [h18, hG] at h
  dsimp only at h
  nlinarith [sq_nonneg (2 * (q.1 - 1) + (x0 - 2)), sq_nonneg (2 * (q.2 - 1) + (x1 - 14))]

/-- (Internal helper, not a book item.) -/
noncomputable def aux_subst2_v (x0 x1 : ℝ) : ℝ :=
  ⨅ q : ℝ × ℝ, q.1 * x0 + q.2 * x1 - aux_subst2_psi q

/-- (Internal helper, not a book item.) -/
theorem aux_subst2_v_le (x0 x1 : ℝ) (q : ℝ × ℝ) :
    aux_subst2_v x0 x1 ≤ q.1 * x0 + q.2 * x1 - aux_subst2_psi q :=
  ciInf_le ⟨_, by rintro _ ⟨q', rfl⟩; exact aux_subst2_obj_lower x0 x1 q'⟩ q

/-- (Internal helper, not a book item.) -/
theorem aux_subst2_v_ge (y0 y1 : ℝ) (q : ℝ × ℝ)
    (h : ∀ q' : ℝ × ℝ,
      aux_subst2_psi q' ≤ aux_subst2_psi q + y0 * (q'.1 - q.1) + y1 * (q'.2 - q.2)) :
    q.1 * y0 + q.2 * y1 - aux_subst2_psi q ≤ aux_subst2_v y0 y1 :=
  le_ciInf fun q' => by linarith [h q']

/-- (Internal helper, not a book item.) -/
noncomputable def aux_subst2_u (x : ↥(Rubinstein.Lecture04.nonnegOrthant 3)) : ℝ :=
  x.val 2 + aux_subst2_v (x.val 0) (x.val 1)

/-- (Internal helper, not a book item.) -/
theorem aux_subst2_hicks_mem (Q : Fin 3 → ℝ) (q : ℝ × ℝ)
    (hQ : ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 3),
      ∑ k, Q k * x.val k = q.1 * x.val 0 + q.2 * x.val 1 + x.val 2)
    (b : ↥(Rubinstein.Lecture04.nonnegOrthant 3)) (hb0 : b.val 0 = (aux_subst2_G q).1)
    (hb1 : b.val 1 = (aux_subst2_G q).2)
    (hb2 : b.val 2 = aux_subst2_psi q - q.1 * (aux_subst2_G q).1 - q.2 * (aux_subst2_G q).2) :
    IsHicksianDemand aux_subst2_u Q 0 b := by
  have hv := aux_subst2_v_ge (aux_subst2_G q).1 (aux_subst2_G q).2 q fun q' => by
    nlinarith [aux_subst2_psi_up q q', sq_nonneg (q'.1 - q.1), sq_nonneg (q'.2 - q.2)]
  refine ⟨?_, isMinOn_iff.2 fun x hx => ?_⟩
  · simp only [aux_subst2_u, hb0, hb1, hb2]; linarith
  · have hx' : (0 : ℝ) ≤ aux_subst2_u x := hx
    have hvx := aux_subst2_v_le (x.val 0) (x.val 1) q
    simp only [aux_subst2_u] at hx'
    simp only [hQ, hb0, hb1, hb2]
    linarith

/-- (Internal helper, not a book item.) -/
theorem aux_subst2_hicks_unique (Q : Fin 3 → ℝ) (q : ℝ × ℝ)
    (hQ : ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 3),
      ∑ k, Q k * x.val k = q.1 * x.val 0 + q.2 * x.val 1 + x.val 2)
    (b : ↥(Rubinstein.Lecture04.nonnegOrthant 3)) (hb0 : b.val 0 = (aux_subst2_G q).1)
    (hb1 : b.val 1 = (aux_subst2_G q).2)
    (hb2 : b.val 2 = aux_subst2_psi q - q.1 * (aux_subst2_G q).1 - q.2 * (aux_subst2_G q).2)
    (y : ↥(Rubinstein.Lecture04.nonnegOrthant 3)) (hy : IsHicksianDemand aux_subst2_u Q 0 y) :
    y = b := by
  have hb := aux_subst2_hicks_mem Q q hQ b hb0 hb1 hb2
  have hcost := isMinOn_iff.1 hy.2 b hb.1
  simp only [hQ, hb0, hb1, hb2] at hcost
  have hu : (0 : ℝ) ≤ aux_subst2_u y := hy.1
  simp only [aux_subst2_u] at hu
  have hsup : ∀ q' : ℝ × ℝ, aux_subst2_psi q' ≤
      aux_subst2_psi q + y.val 0 * (q'.1 - q.1) + y.val 1 * (q'.2 - q.2) := fun q' => by
    linarith [aux_subst2_v_le (y.val 0) (y.val 1) q']
  set d0 := (aux_subst2_G q).1 - y.val 0 with hd0
  set d1 := (aux_subst2_G q).2 - y.val 1 with hd1
  have key := (aux_subst2_psi_low q (q.1 + d0 / 8, q.2 + d1 / 8)).trans
    (hsup (q.1 + d0 / 8, q.2 + d1 / 8))
  simp only [add_sub_cancel_left] at key
  have hsq : d0 ^ 2 + d1 ^ 2 ≤ 0 := by nlinarith [key]
  have e0 : d0 = 0 := by nlinarith [sq_nonneg d0, sq_nonneg d1]
  have e1 : d1 = 0 := by nlinarith [sq_nonneg d0, sq_nonneg d1]
  have y0 : y.val 0 = b.val 0 := by rw [hb0]; linarith
  have y1 : y.val 1 = b.val 1 := by rw [hb1]; linarith
  have y2 : y.val 2 = b.val 2 := by
    have := aux_subst2_v_le (y.val 0) (y.val 1) q
    rw [hb2]
    have g0 : y.val 0 = (aux_subst2_G q).1 := by linarith
    have g1 : y.val 1 = (aux_subst2_G q).2 := by linarith
    simp only [g0, g1] at this hcost hu
    linarith
  apply Subtype.ext; funext k; fin_cases k
  · exact y0
  · exact y1
  · exact y2

/-- (Internal helper, not a book item.) -/
noncomputable def aux_subst2_bun (r : ℝ) : ↥(Rubinstein.Lecture04.nonnegOrthant 3) :=
  ⟨![max 0 (aux_subst2_G (1, r)).1, max 0 (aux_subst2_G (1, r)).2,
    max 0 (aux_subst2_psi (1, r) - 1 * (aux_subst2_G (1, r)).1 - r * (aux_subst2_G (1, r)).2)],
    by intro k; fin_cases k <;> simp⟩

/-- (Internal helper, not a book item.) -/
theorem aux_subst2_line (Q : Fin 3 → ℝ) (r : ℝ)
    (hQ : ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 3),
      ∑ k, Q k * x.val k = 1 * x.val 0 + r * x.val 1 + x.val 2)
    (h0 : 0 ≤ (aux_subst2_G (1, r)).1) (h1 : 0 ≤ (aux_subst2_G (1, r)).2)
    (h2 : 0 ≤ aux_subst2_psi (1, r) - 1 * (aux_subst2_G (1, r)).1 -
      r * (aux_subst2_G (1, r)).2) :
    {x | IsHicksianDemand aux_subst2_u Q 0 x} = {aux_subst2_bun r} := by
  have hb0 : (aux_subst2_bun r).val 0 = (aux_subst2_G (1, r)).1 := by
    simp only [aux_subst2_bun, Fin.isValue, Matrix.cons_val_zero]; exact max_eq_right h0
  have hb1 : (aux_subst2_bun r).val 1 = (aux_subst2_G (1, r)).2 := by
    simp only [aux_subst2_bun, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact max_eq_right h1
  have hb2 : (aux_subst2_bun r).val 2 = aux_subst2_psi (1, r) - (1, r).1 * (aux_subst2_G (1, r)).1 -
      (1, r).2 * (aux_subst2_G (1, r)).2 := by
    simp only [aux_subst2_bun, Fin.isValue, Matrix.cons_val]; exact max_eq_right h2
  have hQ' : ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 3),
      ∑ k, Q k * x.val k = ((1 : ℝ), r).1 * x.val 0 + ((1 : ℝ), r).2 * x.val 1 + x.val 2 := hQ
  refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun y hy => ?_⟩
  · exact aux_subst2_hicks_mem _ _ hQ' _ hb0 hb1 hb2
  · exact aux_subst2_hicks_unique _ _ hQ' _ hb0 hb1 hb2 y hy

/-- (Internal helper, not a book item.) -/
theorem aux_subst2_G_lo (r : ℝ) (hr : r ≤ 2) :
    aux_subst2_G (1, r) = (1 + r, 17 - 3 * r) := by
  simp only [aux_subst2_G, max_eq_left (show (1 : ℝ) + r - 3 ≤ 0 by linarith)]
  ext <;> dsimp only <;> ring

/-- (Internal helper, not a book item.) -/
theorem aux_subst2_G_hi (r : ℝ) (hr : 2 ≤ r) :
    aux_subst2_G (1, r) = (5 - r, 21 - 5 * r) := by
  simp only [aux_subst2_G, max_eq_right (show (0 : ℝ) ≤ 1 + r - 3 by linarith)]
  ext <;> dsimp only <;> ring

/-- (Internal helper, not a book item.) -/
theorem aux_subst2_psi_lo (r : ℝ) (hr : r ≤ 2) :
    aux_subst2_psi (1, r) = 4 + 16 * r - 3 / 2 * (1 + r ^ 2) + r := by
  simp only [aux_subst2_psi, max_eq_left (show (1 : ℝ) + r - 3 ≤ 0 by linarith)]; ring

/-- (Internal helper, not a book item.) -/
theorem aux_subst2_psi_hi (r : ℝ) (hr : 2 ≤ r) :
    aux_subst2_psi (1, r) = 4 + 16 * r - 3 / 2 * (1 + r ^ 2) + r - (r - 2) ^ 2 := by
  simp only [aux_subst2_psi, max_eq_right (show (0 : ℝ) ≤ 1 + r - 3 by linarith)]; ring

/-- (Internal helper, not a book item.) -/
theorem aux_subst2_hQ (r : ℝ) (P : Fin 3 → ℝ) (hP0 : P 0 = 1) (hP2 : P 2 = 1)
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 3)) :
    ∑ k, Function.update P 1 r k * x.val k = 1 * x.val 0 + r * x.val 1 + x.val 2 := by
  simp [Fin.sum_univ_three, Function.update_apply, hP0, hP2]

open Filter Topology in
/-- (Internal helper, not a book item.) -/
theorem aux_subst2_subst_at_p :
    AreSubstitutes (fun q : Fin 3 → ℝ => {x | IsHicksianDemand aux_subst2_u q 0 x}) ![1, 1, 1]
      0 1 := by
  refine ⟨aux_subst2_bun, ⟨1 / 2, by norm_num, fun r hr => ?_⟩, 1, ?_, zero_le_one⟩
  · have hr' : |r - 1| < 1 / 2 := by simpa using hr
    rw [abs_lt] at hr'
    have hG := aux_subst2_G_lo r (by linarith)
    have hψ := aux_subst2_psi_lo r (by linarith)
    refine aux_subst2_line _ r (aux_subst2_hQ r _ rfl rfl) ?_ ?_ ?_
    · rw [hG]; dsimp only; linarith
    · rw [hG]; dsimp only; linarith
    · rw [hG, hψ]; dsimp only; nlinarith [sq_nonneg (r - 1 / 3)]
  · have hev : (fun r : ℝ => 1 + r) =ᶠ[𝓝 1] fun r => (aux_subst2_bun r).val 0 := by
      filter_upwards [Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num),
        Ioi_mem_nhds (show (-1 : ℝ) < 1 by norm_num)] with r hr hr'
      simp only [Set.mem_Iio, Set.mem_Ioi] at hr hr'
      simp only [aux_subst2_bun, Fin.isValue, Matrix.cons_val_zero, aux_subst2_G_lo r hr.le]
      rw [max_eq_right (by linarith)]
    simpa using ((hasDerivAt_id' (1 : ℝ)).const_add 1).congr_of_eventuallyEq hev.symm

open Filter Topology in
/-- (Internal helper, not a book item.) -/
theorem aux_subst2_strict_at_p' :
    ∃ g : ℝ → ↥(Rubinstein.Lecture04.nonnegOrthant 3),
      (∃ δ > 0, ∀ r, |r - (![1, 3, 1] : Fin 3 → ℝ) 1| < δ →
        {x | IsHicksianDemand aux_subst2_u (Function.update ![1, 3, 1] 1 r) 0 x} = {g r}) ∧
        ∃ c, HasDerivAt (fun r => (g r).val 0) c ((![1, 3, 1] : Fin 3 → ℝ) 1) ∧ c < 0 := by
  have hp : (![1, 3, 1] : Fin 3 → ℝ) 1 = 3 := rfl
  rw [hp]
  refine ⟨aux_subst2_bun, ⟨1 / 2, by norm_num, fun r hr => ?_⟩, -1, ?_, by norm_num⟩
  · rw [abs_lt] at hr
    have hG := aux_subst2_G_hi r (by linarith)
    have hψ := aux_subst2_psi_hi r (by linarith)
    refine aux_subst2_line _ r (aux_subst2_hQ r _ rfl rfl) ?_ ?_ ?_
    · rw [hG]; dsimp only; linarith
    · rw [hG]; dsimp only; linarith
    · rw [hG, hψ]; dsimp only; nlinarith
  · have hev : (fun r : ℝ => 5 - r) =ᶠ[𝓝 3] fun r => (aux_subst2_bun r).val 0 := by
      filter_upwards [Ioo_mem_nhds (show (2 : ℝ) < 3 by norm_num)
        (show (3 : ℝ) < 5 by norm_num)] with r hr
      simp only [Set.mem_Ioo] at hr
      simp only [aux_subst2_bun, Fin.isValue, Matrix.cons_val_zero, aux_subst2_G_hi r hr.1.le]
      rw [max_eq_right (by linarith)]
    simpa using ((hasDerivAt_id' (3 : ℝ)).const_sub 5).congr_of_eventuallyEq hev.symm

/-- **MIT5-P2-T2.** There are a utility function `u`, a level `ū`, two goods `i ≠ j` and two
price vectors `p ≠ p'` such that, for the Hicksian demand of `u` at `ū`, the goods `i`, `j` are
substitutes at `p`, and at every price `r` of good `j` within some `δ > 0` of `p' j`, the other
prices fixed at `p'`, the demand holds exactly one bundle `g r`, and the `i`-th coordinate of `g`
has a derivative `c` at `p' j` with `c < 0`. Printed text and hypothesis correspondence:
`ledger/exam-reference/MIT14121-PS5.md`, entry `MIT5-P2-T2`; the elections of this rendering, and
the printed qualifier it does not render, are disclosed at that entry's `— (conclusion) —` row and
*Modeling* bullet. -/
theorem exists_areSubstitutes_and_not_areSubstitutes :
    ∃ (L : ℕ) (u : ↥(Rubinstein.Lecture04.nonnegOrthant L) → ℝ) (ū : ℝ) (i j : Fin L)
      (p p' : Fin L → ℝ), i ≠ j ∧ p ≠ p' ∧
      AreSubstitutes (fun q : Fin L → ℝ => {x | IsHicksianDemand u q ū x}) p i j ∧
      ∃ g : ℝ → ↥(Rubinstein.Lecture04.nonnegOrthant L),
        (∃ δ > 0, ∀ r, |r - p' j| < δ →
          {x | IsHicksianDemand u (Function.update p' j r) ū x} = {g r}) ∧
          ∃ c, HasDerivAt (fun r => (g r).val i) c (p' j) ∧ c < 0 :=
  ⟨3, aux_subst2_u, 0, 0, 1, ![1, 1, 1], ![1, 3, 1], by decide,
    fun h => by have := congrFun h 1; norm_num at this,
    aux_subst2_subst_at_p, aux_subst2_strict_at_p'⟩

end Exams.MIT14121.PS5
