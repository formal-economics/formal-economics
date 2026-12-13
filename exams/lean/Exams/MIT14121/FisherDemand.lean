/-
`exams/pdf/mit-14121/MIT14121-PS3.pdf` — MIT 14.121 Problem Set 3, Question 2: Mas-Colell,
Whinston and Green, *Microeconomic Theory*, Exercise 3.G.6 — a consumer of three goods whose
demand functions for goods 1 and 2 are given. Externally authored problem set; not a Rubinstein
book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entries
`MIT3-P2-T1`, `MIT3-P2-T2` and `MIT3-P2-T3`.
-/

import Exams.MIT14121.CESDemand

namespace Exams.MIT14121.PS3

/-- **The printed demand function for good 1**, at the constants `β` and `δ`, prices `p` and
wealth `w`; the price of good `ℓ` is `p (ℓ - 1)`. Printed text:
`ledger/exam-reference/MIT14121-PS3.md`, entry `MIT3-P2-T1`, the `— (definiens) —` row for
`fisherDemand1`. -/
noncomputable def fisherDemand1 (β δ : ℝ) (p : Fin 3 → ℝ) (w : ℝ) : ℝ :=
  100 - 5 * (p 0 / p 2) + β * (p 1 / p 2) + δ * (w / p 2)

/-- **The printed demand function for good 2**, at the constants `α`, `β`, `γ` and `δ`, prices
`p` and wealth `w`; the price of good `ℓ` is `p (ℓ - 1)`. Printed text:
`ledger/exam-reference/MIT14121-PS3.md`, entry `MIT3-P2-T1`, the `— (definiens) —` row for
`fisherDemand2`. -/
noncomputable def fisherDemand2 (α β γ δ : ℝ) (p : Fin 3 → ℝ) (w : ℝ) : ℝ :=
  α + β * (p 0 / p 2) + γ * (p 1 / p 2) + δ * (w / p 2)

/-- **Local nonsatiation** of the preference relation the utility function `u` represents: for
every bundle `x` and every `ε > 0` there is a bundle `y` at Euclidean distance at most `ε` from
`x` with `u x < u y`. Printed text: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P2-T1`, the `— (definiens) —` row for `IsLocallyNonsatiated`. -/
def IsLocallyNonsatiated {K : ℕ} (u : ↥(Rubinstein.Lecture04.nonnegOrthant K) → ℝ) : Prop :=
  ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant K), ∀ ε : ℝ, 0 < ε →
    ∃ y : ↥(Rubinstein.Lecture04.nonnegOrthant K),
      Real.sqrt (∑ k, (y.val k - x.val k) ^ 2) ≤ ε ∧ u x < u y

/-- **The demand for good 3 read off the demand functions `d₁` and `d₂` for goods 1 and 2**: at
prices `p` and wealth `w`, the wealth `w` less the spending `p 0 * d₁ p w + p 1 * d₂ p w` on
goods 1 and 2, divided by the price `p 2` of good 3.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the source's.

Printed text: `ledger/exam-reference/MIT14121-PS3.md`, entry `MIT3-P2-T1`, the
`— (answer form F) —` row. -/
noncomputable def walrasResidual (d₁ d₂ : (Fin 3 → ℝ) → ℝ → ℝ) (p : Fin 3 → ℝ) (w : ℝ) : ℝ :=
  (w - p 0 * d₁ p w - p 1 * d₂ p w) / p 2

/-- (Internal helper, not a book item.) -/
theorem aux_fisher_le_sqrt_sum_sq {K : ℕ} (a : Fin K → ℝ) (k : Fin K) :
    a k ≤ Real.sqrt (∑ j, a j ^ 2) :=
  Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (f := fun j => a j ^ 2) (fun i _ => sq_nonneg (a i)) (Finset.mem_univ k))

/-- (Internal helper, not a book item.) -/
theorem aux_fisher_sum_mul_le_add {K : ℕ} (p x y : Fin K → ℝ) (ε : ℝ) (hp : ∀ k, 0 ≤ p k)
    (hyx : Real.sqrt (∑ k, (y k - x k) ^ 2) ≤ ε) :
    ∑ k, p k * y k ≤ ∑ k, p k * x k + (∑ k, p k) * ε := by
  have hk : ∀ k, y k ≤ x k + ε := fun k => by
    have h : y k - x k ≤ Real.sqrt (∑ j, (y j - x j) ^ 2) :=
      aux_fisher_le_sqrt_sum_sq (fun j => y j - x j) k
    linarith
  calc ∑ k, p k * y k ≤ ∑ k, p k * (x k + ε) :=
        Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hk k) (hp k))
    _ = ∑ k, p k * x k + (∑ k, p k) * ε := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]

/-- (Internal helper, not a book item.) -/
theorem aux_fisher_sum_mul_eq_of_mem_walrasianDemand {K : ℕ}
    {u : ↥(Rubinstein.Lecture04.nonnegOrthant K) → ℝ} (hlns : IsLocallyNonsatiated u)
    {p : Fin K → ℝ} (hp : ∀ k, 0 ≤ p k) {w : ℝ}
    {x : ↥(Rubinstein.Lecture04.nonnegOrthant K)} (hx : x ∈ walrasianDemand u p w) :
    ∑ k, p k * x.val k = w := by
  have h1 : ∑ k, p k * x.val k ≤ w := hx.1
  refine le_antisymm h1 (not_lt.mp fun hlt => ?_)
  have hP : 0 ≤ ∑ k, p k := Finset.sum_nonneg (fun k _ => hp k)
  have hs : 0 < w - ∑ k, p k * x.val k := sub_pos.mpr hlt
  have hε : 0 < (w - ∑ k, p k * x.val k) / (∑ k, p k + 1) := div_pos hs (by linarith)
  obtain ⟨y, hyd, huy⟩ := hlns x _ hε
  have hy : y ∈ Rubinstein.Lecture05.budgetSet p w := by
    have h2 := aux_fisher_sum_mul_le_add p x.val y.val _ hp hyd
    have h3 : (∑ k, p k + 1) * ((w - ∑ k, p k * x.val k) / (∑ k, p k + 1)) =
        w - ∑ k, p k * x.val k :=
      mul_div_cancel₀ _ (ne_of_gt (by linarith))
    change ∑ k, p k * y.val k ≤ w
    linarith
  exact absurd (hx.2 y hy) (not_le.mpr huy)

/-- (Internal helper, not a book item.) -/
theorem aux_fisher_val_two_eq_walrasResidual
    {u : ↥(Rubinstein.Lecture04.nonnegOrthant 3) → ℝ} (hlns : IsLocallyNonsatiated u)
    {p : Fin 3 → ℝ} (hp : ∀ k, 0 < p k) {w : ℝ} (d₁ d₂ : (Fin 3 → ℝ) → ℝ → ℝ)
    {x : ↥(Rubinstein.Lecture04.nonnegOrthant 3)} (hx : x ∈ walrasianDemand u p w)
    (h0 : x.val 0 = d₁ p w) (h1 : x.val 1 = d₂ p w) :
    x.val 2 = walrasResidual d₁ d₂ p w := by
  have hb := aux_fisher_sum_mul_eq_of_mem_walrasianDemand hlns (fun k => (hp k).le) hx
  rw [Fin.sum_univ_three, h0, h1] at hb
  rw [walrasResidual, eq_div_iff (hp 2).ne']
  linarith

/-- **MWG Exercise 3.G.6(a), the demand for good 3** — MIT 14.121 Problem Set 3, Question 2,
sub-target `T1`. For a utility function `u` on `ℝ³₊` satisfying `IsLocallyNonsatiated`, at prices
`p` with every entry positive and at wealth `w > 0` at which the demands for goods 1 and 2 are the
single values `fisherDemand1 β δ p w` and `fisherDemand2 α β γ δ p w`, a real `t` is a demand for
good 3 exactly when it is `walrasResidual (fisherDemand1 β δ) (fisherDemand2 α β γ δ) p w`.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P2-T1`; the price–wealth situation at which the printed demand functions are read is the
election disclosed at that entry's `h₁` row, and the scope of the quantifier over the constants the
election disclosed at its `(α β γ δ : ℝ)` row. -/
theorem mem_image_walrasianDemand_iff_eq_walrasResidual (α β γ δ : ℝ) (hα : α ≠ 0)
    (hβ : β ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (u : ↥(Rubinstein.Lecture04.nonnegOrthant 3) → ℝ) (hlns : IsLocallyNonsatiated u)
    (p : Fin 3 → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w)
    (h₁ : (fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 3) => x.val 0) ''
      walrasianDemand u p w = {fisherDemand1 β δ p w})
    (h₂ : (fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 3) => x.val 1) ''
      walrasianDemand u p w = {fisherDemand2 α β γ δ p w})
    (t : ℝ) :
    t ∈ (fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 3) => x.val 2) '' walrasianDemand u p w ↔
      t = walrasResidual (fisherDemand1 β δ) (fisherDemand2 α β γ δ) p w := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact aux_fisher_val_two_eq_walrasResidual hlns hp (fisherDemand1 β δ)
      (fisherDemand2 α β γ δ) hx
      ((Set.eq_singleton_iff_unique_mem.mp h₁).2 _ (Set.mem_image_of_mem _ hx))
      ((Set.eq_singleton_iff_unique_mem.mp h₂).2 _ (Set.mem_image_of_mem _ hx))
  · rintro rfl
    obtain ⟨x, hx, hx0⟩ := (Set.mem_image _ _ _).mp (Set.eq_singleton_iff_unique_mem.mp h₁).1
    exact ⟨x, hx, aux_fisher_val_two_eq_walrasResidual hlns hp (fisherDemand1 β δ)
      (fisherDemand2 α β γ δ) hx hx0
      ((Set.eq_singleton_iff_unique_mem.mp h₂).2 _ (Set.mem_image_of_mem _ hx))⟩

/-- (Internal helper, not a book item.) -/
theorem aux_fisher_demand1_scale (β δ : ℝ) (p : Fin 3 → ℝ) (w lam : ℝ) (hlam : lam ≠ 0) :
    fisherDemand1 β δ (fun k => lam * p k) (lam * w) = fisherDemand1 β δ p w := by
  simp only [fisherDemand1, mul_div_mul_left _ _ hlam]

/-- (Internal helper, not a book item.) -/
theorem aux_fisher_demand2_scale (α β γ δ : ℝ) (p : Fin 3 → ℝ) (w lam : ℝ) (hlam : lam ≠ 0) :
    fisherDemand2 α β γ δ (fun k => lam * p k) (lam * w) = fisherDemand2 α β γ δ p w := by
  simp only [fisherDemand2, mul_div_mul_left _ _ hlam]

/-- **MWG Exercise 3.G.6(b), homogeneity of the demand functions for goods 1 and 2** — MIT 14.121
Problem Set 3, Question 2, sub-target `T2`. For any nonzero constants `α`, `β`, `γ` and `δ`, each
of `fisherDemand1 β δ` and `fisherDemand2 α β γ δ` takes at prices `fun k => lam * p k` and wealth
`lam * w` the value it takes at prices `p` and wealth `w`, for every price vector `p` with every
entry positive, every `w > 0` and every `lam > 0`.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P2-T2`; the reading of *appropriately homogeneous* and the price–wealth situations the
homogeneity ranges over are the elections disclosed at that entry's `— (conclusion) —` row, and
the scope of the quantifier over the constants the election disclosed at its `(α β γ δ : ℝ)` row. -/
theorem fisherDemand_homogeneous_degree_zero (α β γ δ : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    (∀ p : Fin 3 → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w → ∀ lam : ℝ, 0 < lam →
      fisherDemand1 β δ (fun k => lam * p k) (lam * w) = fisherDemand1 β δ p w) ∧
    (∀ p : Fin 3 → ℝ, (∀ k, 0 < p k) → ∀ w : ℝ, 0 < w → ∀ lam : ℝ, 0 < lam →
      fisherDemand2 α β γ δ (fun k => lam * p k) (lam * w) = fisherDemand2 α β γ δ p w) := by
  exact ⟨fun p _ w _ lam hlam => aux_fisher_demand1_scale β δ p w lam hlam.ne',
    fun p _ w _ lam hlam => aux_fisher_demand2_scale α β γ δ p w lam hlam.ne'⟩

/-- (Internal helper, not a book item.) -/
theorem aux_fisher_support (A K τ : ℝ) (hA : 0 < A) :
    -A * Real.exp (K / A - 1) ≤ Real.exp τ * (τ * A - K) := by
  obtain ⟨s, hs⟩ : ∃ s, s = τ - K / A + 1 := ⟨_, rfl⟩
  have hτ : τ = s + (K / A - 1) := by rw [hs]; ring
  have hK : τ * A - K = A * (s - 1) := by
    rw [hτ]; field_simp; ring
  have hexp : Real.exp τ = Real.exp s * Real.exp (K / A - 1) := by
    rw [hτ, Real.exp_add]
  rw [hK, hexp]
  have h1 : 1 - s ≤ Real.exp (-s) := Real.one_sub_le_exp_neg s
  have h3 : -1 ≤ Real.exp s * (s - 1) := by
    have hpos : 0 < Real.exp s := Real.exp_pos s
    have h2 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_left h1 hpos.le]
  have hE : 0 < Real.exp (K / A - 1) := Real.exp_pos _
  nlinarith [mul_le_mul_of_nonneg_left h3 (mul_pos hA hE).le]

/-- (Internal helper, not a book item.) -/
theorem aux_fisher_support_strict (A K τ : ℝ) (hA : 0 < A) (hne : τ ≠ K / A - 1) :
    -A * Real.exp (K / A - 1) < Real.exp τ * (τ * A - K) := by
  obtain ⟨s, hs⟩ : ∃ s, s = τ - K / A + 1 := ⟨_, rfl⟩
  have hs0 : s ≠ 0 := by intro h; apply hne; rw [hs] at h; linarith
  have hτ : τ = s + (K / A - 1) := by rw [hs]; ring
  have hK : τ * A - K = A * (s - 1) := by
    rw [hτ]; field_simp; ring
  have hexp : Real.exp τ = Real.exp s * Real.exp (K / A - 1) := by
    rw [hτ, Real.exp_add]
  rw [hK, hexp]
  have h1 : 1 - s < Real.exp (-s) := Real.one_sub_lt_exp_neg hs0
  have h3 : -1 < Real.exp s * (s - 1) := by
    have hpos : 0 < Real.exp s := Real.exp_pos s
    have h2 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_lt_mul_of_pos_left h1 hpos]
  have hE : 0 < Real.exp (K / A - 1) := Real.exp_pos _
  nlinarith [mul_lt_mul_of_pos_left h3 (mul_pos hA hE)]

/-- (Internal helper, not a book item.) -/
noncomputable def auxFisherG (δ y z : ℝ) : ℝ :=
  -(5 - δ * y) * Real.exp ((5 - 100 * δ - δ ^ 2 * z) / (5 - δ * y))

/-- (Internal helper, not a book item.) -/
theorem aux_fisherG_le_affine (δ π y z : ℝ) (hy : 0 < 5 - δ * y) :
    auxFisherG δ y z ≤
      Real.exp 1 * Real.exp (-(δ * π)) *
        (δ ^ 2 * (π * y + z) - 5 * δ * π + 100 * δ - 5) := by
  have key := aux_fisher_support (5 - δ * y) (5 - 100 * δ - δ ^ 2 * z) (-(δ * π)) hy
  have hsplit : Real.exp ((5 - 100 * δ - δ ^ 2 * z) / (5 - δ * y)) =
      Real.exp 1 * Real.exp ((5 - 100 * δ - δ ^ 2 * z) / (5 - δ * y) - 1) := by
    rw [← Real.exp_add]; ring_nf
  have hlin : -(δ * π) * (5 - δ * y) - (5 - 100 * δ - δ ^ 2 * z) =
      δ ^ 2 * (π * y + z) - 5 * δ * π + 100 * δ - 5 := by ring
  unfold auxFisherG
  rw [hsplit, ← hlin]
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith [mul_le_mul_of_nonneg_left key he.le]

/-- (Internal helper, not a book item.) -/
theorem aux_fisherG_le_affine_strict (δ π y z : ℝ) (hy : 0 < 5 - δ * y)
    (hne : -(δ * π) ≠ (5 - 100 * δ - δ ^ 2 * z) / (5 - δ * y) - 1) :
    auxFisherG δ y z <
      Real.exp 1 * Real.exp (-(δ * π)) *
        (δ ^ 2 * (π * y + z) - 5 * δ * π + 100 * δ - 5) := by
  have key := aux_fisher_support_strict (5 - δ * y) (5 - 100 * δ - δ ^ 2 * z) (-(δ * π)) hy hne
  have hsplit : Real.exp ((5 - 100 * δ - δ ^ 2 * z) / (5 - δ * y)) =
      Real.exp 1 * Real.exp ((5 - 100 * δ - δ ^ 2 * z) / (5 - δ * y) - 1) := by
    rw [← Real.exp_add]; ring_nf
  have hlin : -(δ * π) * (5 - δ * y) - (5 - 100 * δ - δ ^ 2 * z) =
      δ ^ 2 * (π * y + z) - 5 * δ * π + 100 * δ - 5 := by ring
  unfold auxFisherG
  rw [hsplit, ← hlin]
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith [mul_lt_mul_of_pos_left key he]

/-- (Internal helper, not a book item.) -/
theorem aux_fisherG_star (δ π m : ℝ) (hys : 0 < 5 - δ * (100 - 5 * π + δ * m)) :
    auxFisherG δ (100 - 5 * π + δ * m) (m - π * (100 - 5 * π + δ * m)) =
      Real.exp 1 * Real.exp (-(δ * π)) * (δ ^ 2 * m - 5 * δ * π + 100 * δ - 5) := by
  have hratio : (5 - 100 * δ - δ ^ 2 * (m - π * (100 - 5 * π + δ * m))) /
      (5 - δ * (100 - 5 * π + δ * m)) = 1 + -(δ * π) := by
    rw [div_eq_iff hys.ne']; ring
  unfold auxFisherG
  rw [hratio, Real.exp_add]
  ring

/-- (Internal helper, not a book item.) -/
theorem aux_fisherG_max (δ π m y z : ℝ) (hy : 0 < 5 - δ * y) (hb : π * y + z ≤ m)
    (hys : 0 < 5 - δ * (100 - 5 * π + δ * m)) :
    auxFisherG δ y z ≤ auxFisherG δ (100 - 5 * π + δ * m) (m - π * (100 - 5 * π + δ * m)) := by
  rw [aux_fisherG_star δ π m hys]
  refine le_trans (aux_fisherG_le_affine δ π y z hy) ?_
  have hpos : 0 < Real.exp 1 * Real.exp (-(δ * π)) := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hd : δ ^ 2 * (π * y + z) ≤ δ ^ 2 * m := mul_le_mul_of_nonneg_left hb (sq_nonneg δ)
  nlinarith

/-- (Internal helper, not a book item.) -/
theorem aux_fisherG_unique (δ π m y z : ℝ) (hδ : δ ≠ 0) (hy : 0 < 5 - δ * y)
    (hb : π * y + z ≤ m) (hys : 0 < 5 - δ * (100 - 5 * π + δ * m))
    (hge : auxFisherG δ (100 - 5 * π + δ * m) (m - π * (100 - 5 * π + δ * m)) ≤
      auxFisherG δ y z) :
    y = 100 - 5 * π + δ * m ∧ z = m - π * (100 - 5 * π + δ * m) := by
  rw [aux_fisherG_star δ π m hys] at hge
  have hpos : 0 < Real.exp 1 * Real.exp (-(δ * π)) := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hbind : π * y + z = m := by
    by_contra hne
    have hlt : π * y + z < m := lt_of_le_of_ne hb hne
    have h1 := aux_fisherG_le_affine δ π y z hy
    have h2 : δ ^ 2 * (π * y + z) < δ ^ 2 * m := mul_lt_mul_of_pos_left hlt hδ2
    nlinarith
  have htan : -(δ * π) = (5 - 100 * δ - δ ^ 2 * z) / (5 - δ * y) - 1 := by
    by_contra hne
    have := aux_fisherG_le_affine_strict δ π y z hy hne
    rw [hbind] at this
    linarith
  have hz : z = m - π * y := by linarith
  have hy' : y = 100 - 5 * π + δ * m := by
    rw [eq_sub_iff_add_eq, eq_div_iff hy.ne', hz] at htan
    have h3 : δ * y = δ * (100 - 5 * π + δ * m) := by linear_combination -htan
    exact mul_left_cancel₀ hδ h3
  exact ⟨hy', by rw [hz, hy']⟩

/-- (Internal helper, not a book item.) -/
theorem aux_fisher_demand_singleton (U : ℝ → ℝ → ℝ)
    (r : ↥(Rubinstein.Lecture04.nonnegOrthant 3) → ℝ) (p : Fin 3 → ℝ) (hp : ∀ k, 0 < p k)
    (w ys zs : ℝ) (hys : 0 ≤ ys) (hzs : 0 ≤ zs) (hbud : (p 0 + p 1) * ys + p 2 * zs = w)
    (hr0 : ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 3), r x ≤ x.val 0)
    (hr1 : ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 3), r x ≤ x.val 1)
    (hrstar : ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 3),
      x.val 0 = ys → x.val 1 = ys → r x = ys)
    (hmax : ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 3),
      (p 0 + p 1) * r x + p 2 * x.val 2 ≤ w → U (r x) (x.val 2) ≤ U ys zs)
    (huniq : ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 3),
      (p 0 + p 1) * r x + p 2 * x.val 2 ≤ w → U ys zs ≤ U (r x) (x.val 2) →
        r x = ys ∧ x.val 2 = zs) :
    ∃ s : ↥(Rubinstein.Lecture04.nonnegOrthant 3),
      walrasianDemand (fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 3) => U (r x) (x.val 2))
        p w = {s} ∧ s.val 0 = ys ∧ s.val 1 = ys := by
  let v : Fin 3 → ℝ := ![ys, ys, zs]
  have hv : v ∈ Rubinstein.Lecture04.nonnegOrthant 3 := by
    intro k; fin_cases k <;> simp [v, hys, hzs]
  let s : ↥(Rubinstein.Lecture04.nonnegOrthant 3) := ⟨v, hv⟩
  have hs0 : s.val 0 = ys := rfl
  have hs1 : s.val 1 = ys := rfl
  have hs2 : s.val 2 = zs := rfl
  have hrs : r s = ys := hrstar s hs0 hs1
  have hsB : s ∈ Rubinstein.Lecture05.budgetSet p w := by
    change ∑ k, p k * s.val k ≤ w
    rw [Fin.sum_univ_three, hs0, hs1, hs2]; linarith
  have hred : ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 3),
      x ∈ Rubinstein.Lecture05.budgetSet p w → (p 0 + p 1) * r x + p 2 * x.val 2 ≤ w := by
    intro x hx
    have hx' : ∑ k, p k * x.val k ≤ w := hx
    rw [Fin.sum_univ_three] at hx'
    have h0 := mul_le_mul_of_nonneg_left (hr0 x) (hp 0).le
    have h1 := mul_le_mul_of_nonneg_left (hr1 x) (hp 1).le
    nlinarith
  refine ⟨s, ?_, hs0, hs1⟩
  ext x
  constructor
  · intro hx
    have hxB : x ∈ Rubinstein.Lecture05.budgetSet p w := hx.1
    have hle : U (r s) (s.val 2) ≤ U (r x) (x.val 2) := hx.2 s hsB
    rw [hrs, hs2] at hle
    obtain ⟨hrx, hx2⟩ := huniq x (hred x hxB) hle
    have hx' : ∑ k, p k * x.val k ≤ w := hxB
    rw [Fin.sum_univ_three] at hx'
    have hx0 : ys ≤ x.val 0 := hrx ▸ hr0 x
    have hx1 : ys ≤ x.val 1 := hrx ▸ hr1 x
    have ha : 0 ≤ p 0 * (x.val 0 - ys) := mul_nonneg (hp 0).le (by linarith)
    have hb : 0 ≤ p 1 * (x.val 1 - ys) := mul_nonneg (hp 1).le (by linarith)
    have hsum : p 0 * (x.val 0 - ys) + p 1 * (x.val 1 - ys) ≤ 0 := by
      rw [hx2] at hx'; nlinarith
    have hx0' : x.val 0 = ys := by
      have : p 0 * (x.val 0 - ys) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (hp 0).ne'
      · linarith
    have hx1' : x.val 1 = ys := by
      have : p 1 * (x.val 1 - ys) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (hp 1).ne'
      · linarith
    rw [Set.mem_singleton_iff]
    apply Subtype.ext
    funext k
    fin_cases k
    · exact hx0'
    · exact hx1'
    · exact hx2
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨hsB, fun y hy => ?_⟩
    have := hmax y (hred y hy)
    simpa [hrs, hs2] using this

/-- (Internal helper, not a book item.) -/
theorem aux_fisher_five_sub_pos (δ r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1 / (|δ| + 1)) :
    0 < 5 - δ * r := by
  have ha : δ * r ≤ |δ| * r := mul_le_mul_of_nonneg_right (le_abs_self δ) h0
  have hb : |δ| * r ≤ |δ| * (1 / (|δ| + 1)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg δ)
  have hc : |δ| * (1 / (|δ| + 1)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]; linarith
  linarith

/-- (Internal helper, not a book item.) -/
noncomputable def auxFisherUtil (δ : ℝ) (x : ↥(Rubinstein.Lecture04.nonnegOrthant 3)) : ℝ :=
  auxFisherG δ (min (min (x.val 0) (x.val 1)) (1 / (|δ| + 1))) (x.val 2)

/-- (Internal helper, not a book item.) -/
def auxFisherRegion (δ : ℝ) : Set ((Fin 3 → ℝ) × ℝ) :=
  {pw | 0 < pw.1 0 ∧ 0 < pw.1 1 ∧ 0 < pw.1 2 ∧ 0 < pw.2 ∧
    0 < 100 * pw.1 2 - 5 * pw.1 0 - 5 * pw.1 1 + δ * pw.2 ∧
    100 * pw.1 2 - 5 * pw.1 0 - 5 * pw.1 1 + δ * pw.2 < 1 / (|δ| + 1) * pw.1 2 ∧
    0 < pw.2 * pw.1 2 -
      (pw.1 0 + pw.1 1) * (100 * pw.1 2 - 5 * pw.1 0 - 5 * pw.1 1 + δ * pw.2)}

/-- (Internal helper, not a book item.) -/
theorem aux_fisherRegion_isOpen (δ : ℝ) : IsOpen (auxFisherRegion δ) := by
  have c0 : Continuous fun pw : (Fin 3 → ℝ) × ℝ => pw.1 0 := by fun_prop
  have c1 : Continuous fun pw : (Fin 3 → ℝ) × ℝ => pw.1 1 := by fun_prop
  have c2 : Continuous fun pw : (Fin 3 → ℝ) × ℝ => pw.1 2 := by fun_prop
  have cw : Continuous fun pw : (Fin 3 → ℝ) × ℝ => pw.2 := by fun_prop
  have cy : Continuous fun pw : (Fin 3 → ℝ) × ℝ =>
      100 * pw.1 2 - 5 * pw.1 0 - 5 * pw.1 1 + δ * pw.2 := by fun_prop
  have cc : Continuous fun pw : (Fin 3 → ℝ) × ℝ => 1 / (|δ| + 1) * pw.1 2 := by fun_prop
  have cz : Continuous fun pw : (Fin 3 → ℝ) × ℝ => pw.2 * pw.1 2 -
      (pw.1 0 + pw.1 1) * (100 * pw.1 2 - 5 * pw.1 0 - 5 * pw.1 1 + δ * pw.2) := by
    fun_prop
  simp only [auxFisherRegion, Set.setOf_and]
  exact (isOpen_lt continuous_const c0).inter ((isOpen_lt continuous_const c1).inter
    ((isOpen_lt continuous_const c2).inter ((isOpen_lt continuous_const cw).inter
    ((isOpen_lt continuous_const cy).inter ((isOpen_lt cy cc).inter
    (isOpen_lt continuous_const cz))))))

/-- (Internal helper, not a book item.) -/
theorem aux_fisherRegion_nonempty (δ : ℝ) (hδ : δ ≠ 0) : (auxFisherRegion δ).Nonempty := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / (|δ| + 1) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcd : |δ| * c < 1 := by
    rw [hc, mul_one_div, div_lt_one (by positivity)]; linarith
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by positivity)]; linarith [abs_nonneg δ]
  rcases lt_or_gt_of_ne hδ with hneg | hpos
  · have habs : |δ| = -δ := abs_of_neg hneg
    have hnd : 0 < -δ := neg_pos.mpr hneg
    have hw : δ * ((95 - c / 2) / -δ) = -(95 - c / 2) := by
      field_simp
    refine ⟨(![1 / 2, 1 / 2, 1], (95 - c / 2) / -δ), ?_⟩
    simp only [auxFisherRegion, Set.mem_setOf_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ← hc, hw]
    have hwpos : 0 < (95 - c / 2) / -δ := div_pos (by linarith) hnd
    have hZ : c / 2 < (95 - c / 2) / -δ := by
      rw [lt_div_iff₀ hnd]; rw [habs] at hcd; nlinarith
    refine ⟨by norm_num, by norm_num, by norm_num, hwpos, by linarith, by linarith, ?_⟩
    nlinarith
  · have habs : |δ| = δ := abs_of_pos hpos
    have hw : δ * ((c / 2 + 25) / δ) = c / 2 + 25 := by
      field_simp
    refine ⟨(![25 / 2, 25 / 2, 1], (c / 2 + 25) / δ), ?_⟩
    simp only [auxFisherRegion, Set.mem_setOf_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ← hc, hw]
    have hwpos : 0 < (c / 2 + 25) / δ := div_pos (by linarith) hpos
    have hZ : 25 * (c / 2) < (c / 2 + 25) / δ := by
      rw [lt_div_iff₀ hpos]; rw [habs] at hcd; nlinarith
    refine ⟨by norm_num, by norm_num, by norm_num, hwpos, by linarith, by linarith, ?_⟩
    nlinarith

/-- (Internal helper, not a book item.) -/
theorem aux_fisher_match_of_mem_region (δ : ℝ) (hδ : δ ≠ 0) (p : Fin 3 → ℝ) (w : ℝ)
    (hD : (p, w) ∈ auxFisherRegion δ) :
    (∀ k, 0 < p k) ∧ 0 < w ∧
      (fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 3) => x.val 0) ''
        walrasianDemand (auxFisherUtil δ) p w = {fisherDemand1 (-5) δ p w} ∧
      (fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 3) => x.val 1) ''
        walrasianDemand (auxFisherUtil δ) p w = {fisherDemand2 100 (-5) (-5) δ p w} := by
  obtain ⟨h0, h1, h2, hw, hy, hyc, hz⟩ := hD
  have hp : ∀ k, 0 < p k := by intro k; fin_cases k <;> assumption
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / (|δ| + 1) := ⟨_, rfl⟩
  rw [← hc] at hyc
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨π, hπ⟩ : ∃ π : ℝ, π = (p 0 + p 1) / p 2 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = w / p 2 := ⟨_, rfl⟩
  obtain ⟨ys, hys_def⟩ : ∃ ys : ℝ, ys = 100 - 5 * π + δ * m := ⟨_, rfl⟩
  obtain ⟨zs, hzs_def⟩ : ∃ zs : ℝ, zs = m - π * ys := ⟨_, rfl⟩
  have hp2 : p 2 ≠ 0 := h2.ne'
  have hys_eq : ys = (100 * p 2 - 5 * p 0 - 5 * p 1 + δ * w) / p 2 := by
    rw [hys_def, hπ, hm]; field_simp; ring
  have hys : 0 ≤ ys := by rw [hys_eq]; exact (div_pos hy h2).le
  have hysc : ys ≤ c := by
    rw [hys_eq, div_le_iff₀ h2]; linarith
  have hzs_eq : zs = (w * p 2 - (p 0 + p 1) * (100 * p 2 - 5 * p 0 - 5 * p 1 + δ * w)) /
      (p 2 * p 2) := by
    rw [hzs_def, hys_eq, hπ, hm]; field_simp
  have hzs : 0 ≤ zs := by rw [hzs_eq]; exact (div_pos hz (mul_pos h2 h2)).le
  have hbud : (p 0 + p 1) * ys + p 2 * zs = w := by
    rw [hzs_def, hπ, hm]; field_simp; ring
  have hf1 : fisherDemand1 (-5) δ p w = ys := by
    rw [hys_def, hπ, hm]; simp only [fisherDemand1]; field_simp; ring
  have hf2 : fisherDemand2 100 (-5) (-5) δ p w = ys := by
    rw [hys_def, hπ, hm]; simp only [fisherDemand2]; field_simp; ring
  have hred : ∀ y z : ℝ, (p 0 + p 1) * y + p 2 * z ≤ w → π * y + z ≤ m := by
    intro y z h
    rw [hπ, hm, div_mul_eq_mul_div, div_add' _ _ _ hp2, div_le_div_iff_of_pos_right h2]
    linarith
  have hys5 : 0 < 5 - δ * (100 - 5 * π + δ * m) := by
    rw [← hys_def]; exact aux_fisher_five_sub_pos δ ys hys (hc ▸ hysc)
  have hrange : ∀ x : ↥(Rubinstein.Lecture04.nonnegOrthant 3),
      0 < 5 - δ * min (min (x.val 0) (x.val 1)) c := fun x =>
    aux_fisher_five_sub_pos δ _ (le_min (le_min (x.2 0) (x.2 1)) hc0.le)
      (hc ▸ min_le_right _ _)
  obtain ⟨s, hs, hs0, hs1⟩ := aux_fisher_demand_singleton (auxFisherG δ)
    (fun x => min (min (x.val 0) (x.val 1)) c) p hp w ys zs hys hzs hbud
    (fun x => le_trans (min_le_left _ _) (min_le_left _ _))
    (fun x => le_trans (min_le_left _ _) (min_le_right _ _))
    (fun x hx0 hx1 => by simp only [hx0, hx1, min_self]; exact min_eq_left hysc)
    (fun x hb => by
      rw [hzs_def, hys_def]
      exact aux_fisherG_max δ π m _ _ (hrange x) (hred _ _ hb) hys5)
    (fun x hb hge => by
      rw [hzs_def, hys_def] at hge ⊢
      exact aux_fisherG_unique δ π m _ _ hδ (hrange x) (hred _ _ hb) hys5 hge)
  have hu : walrasianDemand (auxFisherUtil δ) p w = {s} := by
    rw [← hs, hc]; rfl
  refine ⟨hp, hw, ?_, ?_⟩
  · rw [hu, Set.image_singleton, hf1, hs0]
  · rw [hu, Set.image_singleton, hf2, hs1]

/-- (Internal helper, not a book item.) -/
theorem aux_fisher_exists_of_restrictions (δ : ℝ) (hδ : δ ≠ 0) :
    ∃ u : ↥(Rubinstein.Lecture04.nonnegOrthant 3) → ℝ, ∃ D : Set ((Fin 3 → ℝ) × ℝ),
      IsOpen D ∧ D.Nonempty ∧ ∀ p w, (p, w) ∈ D → (∀ k, 0 < p k) ∧ 0 < w ∧
        (fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 3) => x.val 0) ''
          walrasianDemand u p w = {fisherDemand1 (-5) δ p w} ∧
        (fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 3) => x.val 1) ''
          walrasianDemand u p w = {fisherDemand2 100 (-5) (-5) δ p w} :=
  ⟨auxFisherUtil δ, auxFisherRegion δ, aux_fisherRegion_isOpen δ, aux_fisherRegion_nonempty δ hδ,
    fun p w h => aux_fisher_match_of_mem_region δ hδ p w h⟩

/-- (Internal helper, not a book item.) -/
def auxFisherX1 (β δ : ℝ) (P : ℝ × ℝ × ℝ) : ℝ := 100 - 5 * P.1 + β * P.2.1 + δ * P.2.2

/-- (Internal helper, not a book item.) -/
def auxFisherX2 (α β γ δ : ℝ) (P : ℝ × ℝ × ℝ) : ℝ := α + β * P.1 + γ * P.2.1 + δ * P.2.2

/-- (Internal helper, not a book item.) -/
def auxFisherLink (α β γ δ : ℝ) (P P' : ℝ × ℝ × ℝ) : Prop :=
  P'.2.2 + (P.1 - P'.1) * auxFisherX1 β δ P' + (P.2.1 - P'.2.1) * auxFisherX2 α β γ δ P' ≤ P.2.2

/-- (Internal helper, not a book item.) -/
def auxFisherRP (α β γ δ : ℝ) (S : Set (ℝ × ℝ × ℝ)) (V : ℝ × ℝ × ℝ → ℝ) : Prop :=
  ∀ P ∈ S, ∀ P' ∈ S, auxFisherLink α β γ δ P P' →
    V P' ≤ V P ∧ (V P ≤ V P' →
      auxFisherX1 β δ P = auxFisherX1 β δ P' ∧ auxFisherX2 α β γ δ P = auxFisherX2 α β γ δ P')

/-- (Internal helper, not a book item.) -/
def auxFisherChart (ρ : ℝ) (v : ℝ × ℝ × ℝ) : (Fin 3 → ℝ) × ℝ :=
  (![ρ * v.1, ρ * v.2.1, ρ], ρ * v.2.2)

/-- (Internal helper, not a book item.) -/
theorem aux_fisherChart_continuous (ρ : ℝ) : Continuous (auxFisherChart ρ) := by
  unfold auxFisherChart; fun_prop

/-- (Internal helper, not a book item.) -/
theorem aux_fisherChart_demand1 (β δ ρ : ℝ) (hρ : ρ ≠ 0) (v : ℝ × ℝ × ℝ) :
    fisherDemand1 β δ (auxFisherChart ρ v).1 (auxFisherChart ρ v).2 = auxFisherX1 β δ v := by
  simp [auxFisherChart, fisherDemand1, auxFisherX1, mul_div_cancel_left₀ _ hρ]

/-- (Internal helper, not a book item.) -/
theorem aux_fisherChart_demand2 (α β γ δ ρ : ℝ) (hρ : ρ ≠ 0) (v : ℝ × ℝ × ℝ) :
    fisherDemand2 α β γ δ (auxFisherChart ρ v).1 (auxFisherChart ρ v).2 =
      auxFisherX2 α β γ δ v := by
  simp [auxFisherChart, fisherDemand2, auxFisherX2, mul_div_cancel_left₀ _ hρ]

/-- (Internal helper, not a book item.) -/
theorem aux_fisherChart_mem_budgetSet_iff (ρ : ℝ) (v : ℝ × ℝ × ℝ)
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant 3)) :
    x ∈ Rubinstein.Lecture05.budgetSet (auxFisherChart ρ v).1 (auxFisherChart ρ v).2 ↔
      ρ * v.1 * x.val 0 + ρ * v.2.1 * x.val 1 + ρ * x.val 2 ≤ ρ * v.2.2 := by
  change (∑ k, (auxFisherChart ρ v).1 k * x.val k ≤ (auxFisherChart ρ v).2) ↔ _
  rw [Fin.sum_univ_three]
  simp [auxFisherChart]

/-- (Internal helper, not a book item.) -/
theorem aux_fisher_demand_pinned {u : ↥(Rubinstein.Lecture04.nonnegOrthant 3) → ℝ}
    {p : Fin 3 → ℝ} {w t₀ t₁ : ℝ}
    (h₀ : (fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 3) => x.val 0) ''
      walrasianDemand u p w = {t₀})
    (h₁ : (fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 3) => x.val 1) ''
      walrasianDemand u p w = {t₁}) :
    (walrasianDemand u p w).Nonempty ∧
      ∀ x ∈ walrasianDemand u p w, x.val 0 = t₀ ∧ x.val 1 = t₁ := by
  refine ⟨Set.image_nonempty.mp (h₀ ▸ Set.singleton_nonempty t₀), fun x hx => ⟨?_, ?_⟩⟩
  · exact (Set.eq_singleton_iff_unique_mem.mp h₀).2 _ (Set.mem_image_of_mem _ hx)
  · exact (Set.eq_singleton_iff_unique_mem.mp h₁).2 _ (Set.mem_image_of_mem _ hx)

/-- (Internal helper, not a book item.) -/
theorem aux_fisherValue_eq {u : ↥(Rubinstein.Lecture04.nonnegOrthant 3) → ℝ}
    {p : Fin 3 → ℝ} {w : ℝ} {x : ↥(Rubinstein.Lecture04.nonnegOrthant 3)}
    (hx : x ∈ walrasianDemand u p w) :
    sSup (u '' Rubinstein.Lecture05.budgetSet p w) = u x :=
  IsGreatest.csSup_eq ⟨Set.mem_image_of_mem u hx.1, mem_upperBounds.mpr
    (Set.forall_mem_image.mpr hx.2)⟩

/-- (Internal helper, not a book item.) -/
theorem aux_fisher_rp_chart (α β γ δ : ℝ) (u : ↥(Rubinstein.Lecture04.nonnegOrthant 3) → ℝ)
    (D : Set ((Fin 3 → ℝ) × ℝ))
    (hD : ∀ p w, (p, w) ∈ D → (∀ k, 0 < p k) ∧ 0 < w ∧
      (fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 3) => x.val 0) ''
        walrasianDemand u p w = {fisherDemand1 β δ p w} ∧
      (fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 3) => x.val 1) ''
        walrasianDemand u p w = {fisherDemand2 α β γ δ p w})
    (ρ : ℝ) (hρ : 0 < ρ) :
    auxFisherRP α β γ δ (auxFisherChart ρ ⁻¹' D)
      (fun v => sSup (u '' Rubinstein.Lecture05.budgetSet (auxFisherChart ρ v).1
        (auxFisherChart ρ v).2)) := by
  intro P hP P' hP' hlink
  obtain ⟨-, -, hP0, hP1⟩ := hD (auxFisherChart ρ P).1 (auxFisherChart ρ P).2 hP
  obtain ⟨-, -, hQ0, hQ1⟩ := hD (auxFisherChart ρ P').1 (auxFisherChart ρ P').2 hP'
  rw [aux_fisherChart_demand1 β δ ρ hρ.ne'] at hP0 hQ0
  rw [aux_fisherChart_demand2 α β γ δ ρ hρ.ne'] at hP1 hQ1
  obtain ⟨⟨x, hx⟩, hxpin⟩ := aux_fisher_demand_pinned hP0 hP1
  obtain ⟨⟨x', hx'⟩, hx'pin⟩ := aux_fisher_demand_pinned hQ0 hQ1
  obtain ⟨hx'0, hx'1⟩ := hx'pin x' hx'
  have hx'B := (aux_fisherChart_mem_budgetSet_iff ρ P' x').mp hx'.1
  have hx'P : x' ∈ Rubinstein.Lecture05.budgetSet (auxFisherChart ρ P).1
      (auxFisherChart ρ P).2 := by
    rw [aux_fisherChart_mem_budgetSet_iff]
    unfold auxFisherLink at hlink
    rw [hx'0, hx'1] at hx'B ⊢
    have := mul_le_mul_of_nonneg_left hlink hρ.le
    nlinarith
  have hV : (fun v => sSup (u '' Rubinstein.Lecture05.budgetSet (auxFisherChart ρ v).1
      (auxFisherChart ρ v).2)) P = u x := aux_fisherValue_eq hx
  have hV' : (fun v => sSup (u '' Rubinstein.Lecture05.budgetSet (auxFisherChart ρ v).1
      (auxFisherChart ρ v).2)) P' = u x' := aux_fisherValue_eq hx'
  rw [hV, hV']
  refine ⟨hx.2 x' hx'P, fun hle => ?_⟩
  have hx'dem : x' ∈ walrasianDemand u (auxFisherChart ρ P).1 (auxFisherChart ρ P).2 :=
    ⟨hx'P, fun y hy => (hx.2 y hy).trans hle⟩
  obtain ⟨h0, h1⟩ := hxpin x' hx'dem
  exact ⟨h0.symm.trans hx'0, h1.symm.trans hx'1⟩

/-- (Internal helper, not a book item.) -/
theorem aux_fisher_affine_vanish (α β γ δ : ℝ) (S : Set (ℝ × ℝ × ℝ)) (hS : IsOpen S)
    (hne : S.Nonempty) (hg : ∀ P ∈ S, auxFisherX1 β δ P = auxFisherX2 α β γ δ P) :
    α = 100 ∧ β = -5 ∧ γ = -5 := by
  obtain ⟨P, hP⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hS P hP
  have ht : 0 < r / 2 := by positivity
  have hA : (P.1 + r / 2, P.2.1, P.2.2) ∈ S := hball (by
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [add_sub_cancel_left, sub_self, abs_zero, max_self]
    rw [abs_of_pos ht]
    exact max_lt (by linarith) hr)
  have hB : (P.1, P.2.1 + r / 2, P.2.2) ∈ S := hball (by
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [add_sub_cancel_left, sub_self, abs_zero]
    rw [abs_of_pos ht]
    exact max_lt hr (max_lt (by linarith) hr))
  have g0 := hg P hP
  have gA := hg _ hA
  have gB := hg _ hB
  simp only [auxFisherX1, auxFisherX2] at g0 gA gB
  have hβ : β = -5 := by
    have h : (-5 - β) * (r / 2) = 0 := by linear_combination gA - g0
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · exact absurd h ht.ne'
  have hγ : γ = β := by
    have h : (β - γ) * (r / 2) = 0 := by linear_combination gB - g0
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · exact absurd h ht.ne'
  subst hβ
  subst hγ
  refine ⟨?_, rfl, rfl⟩
  linear_combination -g0

/-- (Internal helper, not a book item.) -/
noncomputable def auxFisherLeg (α β γ : ℝ) (P : ℝ × ℝ × ℝ) (s : ℝ) (k : ℕ) : ℝ × ℝ × ℝ :=
  (P.1 + k * s, P.2.1 - k * s,
    P.2.2 + k * s * ((100 - α) + (-5 - β) * P.1 + (β - γ) * P.2.1) +
      (-5 - 2 * β + γ) * s ^ 2 * (k * (k + 1) / 2))

/-- (Internal helper, not a book item.) -/
noncomputable def auxFisherTurn (α β γ δ : ℝ) (Q : ℝ × ℝ × ℝ) (H : ℝ) : ℝ × ℝ × ℝ :=
  (Q.1, Q.2.1 + H, (Q.2.2 + H * (α + β * Q.1 + γ * (Q.2.1 + H))) / (1 - δ * H))

/-- (Internal helper, not a book item.) -/
theorem aux_fisherLeg_zero (α β γ : ℝ) (P : ℝ × ℝ × ℝ) (s : ℝ) :
    auxFisherLeg α β γ P s 0 = P := by
  simp [auxFisherLeg]

/-- (Internal helper, not a book item.) -/
theorem aux_fisherLeg_step_zero (α β γ : ℝ) (P : ℝ × ℝ × ℝ) (k : ℕ) :
    auxFisherLeg α β γ P 0 k = P := by
  simp [auxFisherLeg]

/-- (Internal helper, not a book item.) -/
theorem aux_fisherTurn_zero (α β γ δ : ℝ) (Q : ℝ × ℝ × ℝ) :
    auxFisherTurn α β γ δ Q 0 = Q := by
  simp [auxFisherTurn]

/-- (Internal helper, not a book item.) -/
theorem aux_fisherLeg_link (α β γ δ : ℝ) (P : ℝ × ℝ × ℝ) (s : ℝ) (k : ℕ) :
    auxFisherLink α β γ δ (auxFisherLeg α β γ P s k) (auxFisherLeg α β γ P s (k + 1)) := by
  unfold auxFisherLink auxFisherLeg auxFisherX1 auxFisherX2
  push_cast
  apply le_of_eq
  ring

/-- (Internal helper, not a book item.) -/
theorem aux_fisherTurn_link (α β γ δ : ℝ) (Q : ℝ × ℝ × ℝ) (H : ℝ) (hH : 1 - δ * H ≠ 0) :
    auxFisherLink α β γ δ Q (auxFisherTurn α β γ δ Q H) := by
  have hH' : 1 - H * δ ≠ 0 := by rwa [mul_comm] at hH
  unfold auxFisherLink auxFisherTurn auxFisherX1 auxFisherX2
  apply le_of_eq
  field_simp
  ring

/-- (Internal helper, not a book item.) -/
theorem aux_fisher_chain (α β γ δ : ℝ) (S : Set (ℝ × ℝ × ℝ)) (V : ℝ × ℝ × ℝ → ℝ)
    (hRP : auxFisherRP α β γ δ S V) (Q : ℕ → ℝ × ℝ × ℝ) (n : ℕ)
    (hQ : ∀ k, k ≤ n → Q k ∈ S) (hL : ∀ k, k < n → auxFisherLink α β γ δ (Q k) (Q (k + 1))) :
    ∀ j, j ≤ n → V (Q n) ≤ V (Q j) := by
  have h : ∀ k, k < n → V (Q (k + 1)) ≤ V (Q k) := fun k hk =>
    (hRP (Q k) (hQ k hk.le) (Q (k + 1)) (hQ (k + 1) hk) (hL k hk)).1
  intro j hj
  have hA : AntitoneOn (fun k => V (Q k)) (Set.Iic n) :=
    antitoneOn_of_add_one_le Set.ordConnected_Iic
      (fun a _ _ ha1 => h a (Nat.lt_of_succ_le ha1))
  exact hA (Set.mem_Iic.mpr hj) (Set.mem_Iic.mpr le_rfl) hj

/-- (Internal helper, not a book item.) -/
theorem aux_fisher_closing (α β γ δ : ℝ) (P : ℝ × ℝ × ℝ) (ε μ : ℝ) (N : ℕ) (hN : (N : ℝ) ≠ 0)
    (hden : 1 - δ * (μ * ε) ≠ 0) :
    (auxFisherLeg α β γ (auxFisherTurn α β γ δ (auxFisherLeg α β γ P (ε / N) N) (μ * ε))
        (-(ε / N)) N).1 = P.1 ∧
    (auxFisherLeg α β γ (auxFisherTurn α β γ δ (auxFisherLeg α β γ P (ε / N) N) (μ * ε))
        (-(ε / N)) N).2.1 = P.2.1 + μ * ε ∧
    ((auxFisherLeg α β γ (auxFisherTurn α β γ δ (auxFisherLeg α β γ P (ε / N) N) (μ * ε))
        (-(ε / N)) N).2.2 - P.2.2 - μ * ε * auxFisherX2 α β γ δ P) * (1 - δ * (μ * ε)) =
      ε ^ 2 * ((δ * (auxFisherX1 β δ P - auxFisherX2 α β γ δ P) * μ +
          (γ + δ * auxFisherX2 α β γ δ P) * μ ^ 2 + (-5 - 2 * β + γ) / N) +
        ε * (δ * (β - γ) * μ ^ 2 + (-5 - 2 * β + γ) * δ * μ * (N - 1) / (2 * N))) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [auxFisherLeg, auxFisherTurn]; ring
  · simp only [auxFisherLeg, auxFisherTurn]; ring
  · have hden' : 1 - ε * μ * δ ≠ 0 := by
      rwa [show 1 - ε * μ * δ = 1 - δ * (μ * ε) by ring]
    simp only [auxFisherLeg, auxFisherTurn, auxFisherX1, auxFisherX2]
    field_simp
    ring

/-- (Internal helper, not a book item.) -/
theorem aux_fisher_rect_nondegenerate (α β γ δ : ℝ) (hδ : δ ≠ 0) (P : ℝ × ℝ × ℝ) (t : ℝ)
    (ht : t ≠ 0) (Q T : ℝ × ℝ × ℝ) (H : ℝ) (hH : H ≠ 0) (hT1 : T.1 = Q.1)
    (hT2 : T.2.1 = Q.2.1 + H)
    (e1 : auxFisherX1 β δ P = auxFisherX1 β δ (auxFisherLeg α β γ P t 1))
    (e2 : auxFisherX2 α β γ δ P = auxFisherX2 α β γ δ (auxFisherLeg α β γ P t 1))
    (e3 : auxFisherX1 β δ Q = auxFisherX1 β δ T)
    (e4 : auxFisherX2 α β γ δ Q = auxFisherX2 α β γ δ T) :
    auxFisherX1 β δ P = auxFisherX2 α β γ δ P := by
  simp only [auxFisherX1, auxFisherX2, auxFisherLeg, hT1, hT2] at e1 e2 e3 e4
  push_cast at e1 e2
  have hγ : γ = β := by
    have h : (β - γ) * H = 0 := by linear_combination e4 - e3
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · exact absurd h hH
  subst hγ
  have hA : t * (-5 - γ + δ * ((100 - α) + (-5 - γ) * P.1) + δ * (-5 - γ) * t) = 0 := by
    linear_combination -e1
  have hB : t * (δ * ((100 - α) + (-5 - γ) * P.1) + δ * (-5 - γ) * t) = 0 := by
    linear_combination -e2
  have hA' := (mul_eq_zero.mp hA).resolve_left ht
  have hB' := (mul_eq_zero.mp hB).resolve_left ht
  have hβ : γ = -5 := by linarith
  subst hβ
  have hC : δ * (100 - α) = 0 := by linear_combination hB'
  have hα : 100 - α = 0 := (mul_eq_zero.mp hC).resolve_left hδ
  unfold auxFisherX1 auxFisherX2
  linear_combination hα

/-- (Internal helper, not a book item.) -/
theorem aux_fisher_eventually_mem_of_continuousAt {F : ℝ → ℝ × ℝ × ℝ} {S : Set (ℝ × ℝ × ℝ)}
    (hS : IsOpen S) {P : ℝ × ℝ × ℝ} (hP : P ∈ S) (hF : ContinuousAt F 0) (hF0 : F 0 = P) :
    ∀ᶠ ε in nhds 0, F ε ∈ S :=
  hF.eventually_mem (by rw [hF0]; exact hS.mem_nhds hP)

open Filter Topology in
/-- (Internal helper, not a book item.) -/
theorem aux_fisher_rect_eventually (α β γ δ : ℝ) (S : Set (ℝ × ℝ × ℝ)) (hS : IsOpen S)
    (P : ℝ × ℝ × ℝ) (hP : P ∈ S) (N : ℕ) (μ A₂ A₃ : ℝ) (hA₂ : 0 < A₂) :
    ∃ ε : ℝ, 0 < ε ∧ 0 < 1 - δ * (μ * ε) ∧ 0 < A₂ + ε * A₃ ∧
      (∀ k, k ≤ N → auxFisherLeg α β γ P (ε / N) k ∈ S) ∧
      (∀ k, k ≤ N → auxFisherLeg α β γ
        (auxFisherTurn α β γ δ (auxFisherLeg α β γ P (ε / N) N) (μ * ε)) (-(ε / N)) k ∈ S) := by
  have hleg : ∀ k, Continuous (fun x : (ℝ × ℝ × ℝ) × ℝ => auxFisherLeg α β γ x.1 x.2 k) := by
    intro k; unfold auxFisherLeg; fun_prop
  have hturn : ContinuousAt (fun x : (ℝ × ℝ × ℝ) × ℝ => auxFisherTurn α β γ δ x.1 x.2)
      (P, 0) := by
    unfold auxFisherTurn; fun_prop (disch := simp)
  have hfront : ∀ k, Continuous (fun ε : ℝ => auxFisherLeg α β γ P (ε / N) k) := fun k =>
    (hleg k).comp (continuous_const.prodMk (continuous_id.div_const _))
  have hpair : Continuous (fun ε : ℝ => (auxFisherLeg α β γ P (ε / N) N, μ * ε)) :=
    (hfront N).prodMk (continuous_const.mul continuous_id)
  have hT : ContinuousAt (fun ε : ℝ =>
      auxFisherTurn α β γ δ (auxFisherLeg α β γ P (ε / N) N) (μ * ε)) 0 :=
    ContinuousAt.comp_of_eq hturn hpair.continuousAt (by simp [aux_fisherLeg_step_zero])
  have hback : ∀ k, ContinuousAt (fun ε : ℝ => auxFisherLeg α β γ
      (auxFisherTurn α β γ δ (auxFisherLeg α β γ P (ε / N) N) (μ * ε)) (-(ε / N)) k) 0 :=
    fun k => (hleg k).continuousAt.comp
      (hT.prodMk (continuous_id.div_const _).neg.continuousAt)
  have hev1 : ∀ k ∈ {i | i ≤ N}, ∀ᶠ ε in 𝓝 (0 : ℝ), auxFisherLeg α β γ P (ε / N) k ∈ S :=
    fun k _ => aux_fisher_eventually_mem_of_continuousAt hS hP (hfront k).continuousAt
      (by simp [aux_fisherLeg_step_zero])
  have hev2 : ∀ k ∈ {i | i ≤ N}, ∀ᶠ ε in 𝓝 (0 : ℝ), auxFisherLeg α β γ
      (auxFisherTurn α β γ δ (auxFisherLeg α β γ P (ε / N) N) (μ * ε)) (-(ε / N)) k ∈ S :=
    fun k _ => aux_fisher_eventually_mem_of_continuousAt hS hP (hback k)
      (by simp [aux_fisherLeg_step_zero, aux_fisherTurn_zero])
  have hev3 : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < 1 - δ * (μ * ε) :=
    Filter.Tendsto.eventually_const_lt (by simp)
      (by fun_prop : ContinuousAt (fun ε : ℝ => 1 - δ * (μ * ε)) 0).tendsto
  have hev4 : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < A₂ + ε * A₃ :=
    Filter.Tendsto.eventually_const_lt (by simpa using hA₂)
      (by fun_prop : ContinuousAt (fun ε : ℝ => A₂ + ε * A₃) 0).tendsto
  have hall := (((Set.finite_le_nat N).eventually_all.mpr hev1).and
    ((Set.finite_le_nat N).eventually_all.mpr hev2)).and (hev3.and hev4)
  obtain ⟨ε, hε, ⟨h1, h2⟩, h3, h4⟩ :=
    ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0)).and
      (eventually_nhdsWithin_of_eventually_nhds hall)).exists
  exact ⟨ε, hε, h3, h4, fun k hk => h1 k hk, fun k hk => h2 k hk⟩

/-- (Internal helper, not a book item.) -/
theorem aux_fisher_cycle_kernel (α β γ δ : ℝ) (hδ : δ ≠ 0) (S : Set (ℝ × ℝ × ℝ))
    (hS : IsOpen S) (V : ℝ × ℝ × ℝ → ℝ) (hRP : auxFisherRP α β γ δ S V)
    (P : ℝ × ℝ × ℝ) (hP : P ∈ S) : auxFisherX1 β δ P = auxFisherX2 α β γ δ P := by
  by_contra hne
  obtain ⟨g₀, hg₀def⟩ : ∃ g₀ : ℝ, g₀ = auxFisherX1 β δ P - auxFisherX2 α β γ δ P := ⟨_, rfl⟩
  have hg₀ : g₀ ≠ 0 := by rw [hg₀def]; exact sub_ne_zero.mpr hne
  obtain ⟨s₂₂, hs₂₂⟩ : ∃ s : ℝ, s = γ + δ * auxFisherX2 α β γ δ P := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = -5 - 2 * β + γ := ⟨_, rfl⟩
  have hdg : δ * g₀ ≠ 0 := mul_ne_zero hδ hg₀
  have hd2 : 0 < 2 * (|s₂₂| + 1) := by positivity
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = δ * g₀ / (2 * (|s₂₂| + 1)) := ⟨_, rfl⟩
  have hμ0 : μ ≠ 0 := by rw [hμ]; exact div_ne_zero hdg hd2.ne'
  have hκ : δ * g₀ * μ = 2 * (|s₂₂| + 1) * μ ^ 2 := by
    rw [hμ]; field_simp
  have hκpos : 0 < δ * g₀ * μ := by rw [hκ]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max (4 * |c| / (δ * g₀ * μ)) 1)
  have hN1 : (1 : ℝ) < N := lt_of_le_of_lt (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hN1' : 1 ≤ N := by exact_mod_cast hN1.le
  have hcN : 4 * |c| < N * (δ * g₀ * μ) := by
    have h := lt_of_le_of_lt (le_max_left _ _) hN
    rwa [div_lt_iff₀ hκpos] at h
  obtain ⟨A₂, hA₂def⟩ : ∃ A : ℝ, A = δ * g₀ * μ + s₂₂ * μ ^ 2 + c / N := ⟨_, rfl⟩
  have hA₂ : 0 < A₂ := by
    have h1 : -|s₂₂| * μ ^ 2 ≤ s₂₂ * μ ^ 2 :=
      mul_le_mul_of_nonneg_right (neg_abs_le s₂₂) (sq_nonneg μ)
    have h2 : -(δ * g₀ * μ) / 4 < c / N := by
      rw [lt_div_iff₀ hNpos]; nlinarith [neg_abs_le c]
    rw [hA₂def]; nlinarith
  obtain ⟨A₃, hA₃def⟩ : ∃ A : ℝ, A = δ * (β - γ) * μ ^ 2 + c * δ * μ * (N - 1) / (2 * N) :=
    ⟨_, rfl⟩
  obtain ⟨ε, hε, hden, hA, hfront, hback⟩ :=
    aux_fisher_rect_eventually α β γ δ S hS P hP N μ A₂ A₃ hA₂
  obtain ⟨T, hT⟩ : ∃ T : ℝ × ℝ × ℝ,
      T = auxFisherTurn α β γ δ (auxFisherLeg α β γ P (ε / N) N) (μ * ε) := ⟨_, rfl⟩
  rw [← hT] at hback
  have hLQ : ∀ k, k < N → auxFisherLink α β γ δ (auxFisherLeg α β γ P (ε / N) k)
      (auxFisherLeg α β γ P (ε / N) (k + 1)) := fun k _ => aux_fisherLeg_link α β γ δ P _ k
  have hLR : ∀ k, k < N → auxFisherLink α β γ δ (auxFisherLeg α β γ T (-(ε / N)) k)
      (auxFisherLeg α β γ T (-(ε / N)) (k + 1)) := fun k _ => aux_fisherLeg_link α β γ δ T _ k
  have hLT : auxFisherLink α β γ δ (auxFisherLeg α β γ P (ε / N) N) T := by
    rw [hT]; exact aux_fisherTurn_link α β γ δ _ _ hden.ne'
  obtain ⟨hZ1, hZ2, hZ3⟩ := aux_fisher_closing α β γ δ P ε μ N hNpos.ne' hden.ne'
  rw [← hT] at hZ1 hZ2 hZ3
  have hkey : ((auxFisherLeg α β γ T (-(ε / N)) N).2.2 - P.2.2 -
      μ * ε * auxFisherX2 α β γ δ P) * (1 - δ * (μ * ε)) = ε ^ 2 * (A₂ + ε * A₃) := by
    rw [hA₂def, hA₃def, hg₀def, hs₂₂, hc]; exact hZ3
  have hslack : 0 < (auxFisherLeg α β γ T (-(ε / N)) N).2.2 - P.2.2 -
      μ * ε * auxFisherX2 α β γ δ P := by
    have h : 0 * (1 - δ * (μ * ε)) < ((auxFisherLeg α β γ T (-(ε / N)) N).2.2 - P.2.2 -
        μ * ε * auxFisherX2 α β γ δ P) * (1 - δ * (μ * ε)) := by
      rw [zero_mul, hkey]; positivity
    exact lt_of_mul_lt_mul_right h hden.le
  have hLZ : auxFisherLink α β γ δ (auxFisherLeg α β γ T (-(ε / N)) N) P := by
    unfold auxFisherLink
    rw [hZ1, hZ2]
    have e1 : (P.1 - P.1) * auxFisherX1 β δ P = 0 := by ring
    have e2 : (P.2.1 + μ * ε - P.2.1) * auxFisherX2 α β γ δ P =
        μ * ε * auxFisherX2 α β γ δ P := by ring
    rw [e1, e2]
    linarith
  have hQ0 : auxFisherLeg α β γ P (ε / N) 0 = P := aux_fisherLeg_zero α β γ P _
  have hR0 : auxFisherLeg α β γ T (-(ε / N)) 0 = T := aux_fisherLeg_zero α β γ T _
  have hTmem : T ∈ S := by rw [← hR0]; exact hback 0 (Nat.zero_le N)
  have c1 : V (auxFisherLeg α β γ P (ε / N) N) ≤ V (auxFisherLeg α β γ P (ε / N) 1) :=
    aux_fisher_chain α β γ δ S V hRP _ N hfront hLQ 1 hN1'
  have c0 : V (auxFisherLeg α β γ P (ε / N) 1) ≤ V P := by
    have h := aux_fisher_chain α β γ δ S V hRP _ 1 (fun k hk => hfront k (hk.trans hN1'))
      (fun k hk => hLQ k (lt_of_lt_of_le hk hN1')) 0 (Nat.zero_le 1)
    rwa [hQ0] at h
  have cT : V T ≤ V (auxFisherLeg α β γ P (ε / N) N) :=
    (hRP _ (hfront N le_rfl) T hTmem hLT).1
  have cR : V (auxFisherLeg α β γ T (-(ε / N)) N) ≤ V T := by
    have h := aux_fisher_chain α β γ δ S V hRP _ N hback hLR 0 (Nat.zero_le N)
    rwa [hR0] at h
  have cZ : V P ≤ V (auxFisherLeg α β γ T (-(ε / N)) N) :=
    (hRP _ (hback N le_rfl) P hP hLZ).1
  have hP1 : auxFisherLeg α β γ P (ε / N) 1 ∈ S := hfront 1 hN1'
  have hL0 : auxFisherLink α β γ δ P (auxFisherLeg α β γ P (ε / N) 1) := by
    have h0 := hLQ 0 (by omega)
    rw [hQ0] at h0
    exact h0
  have e0 := (hRP P hP _ hP1 hL0).2 (by linarith)
  have eN := (hRP _ (hfront N le_rfl) T hTmem hLT).2 (by linarith)
  have ht : ε / N ≠ 0 := (div_pos hε hNpos).ne'
  have hH : μ * ε ≠ 0 := mul_ne_zero hμ0 hε.ne'
  exact hne (aux_fisher_rect_nondegenerate α β γ δ hδ P (ε / N) ht
    (auxFisherLeg α β γ P (ε / N) N) T (μ * ε) hH (by rw [hT]; rfl) (by rw [hT]; rfl)
    e0.1 e0.2 eN.1 eN.2)

/-- (Internal helper, not a book item.) -/
theorem aux_fisher_restrictions_of_exists (α β γ δ : ℝ) (hδ : δ ≠ 0)
    (h : ∃ u : ↥(Rubinstein.Lecture04.nonnegOrthant 3) → ℝ, ∃ D : Set ((Fin 3 → ℝ) × ℝ),
      IsOpen D ∧ D.Nonempty ∧ ∀ p w, (p, w) ∈ D → (∀ k, 0 < p k) ∧ 0 < w ∧
        (fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 3) => x.val 0) ''
          walrasianDemand u p w = {fisherDemand1 β δ p w} ∧
        (fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 3) => x.val 1) ''
          walrasianDemand u p w = {fisherDemand2 α β γ δ p w}) :
    α = 100 ∧ β = -5 ∧ γ = -5 := by
  obtain ⟨u, D, hDo, ⟨⟨p₀, w₀⟩, hpw₀⟩, hD⟩ := h
  have hρ : 0 < p₀ 2 := (hD p₀ w₀ hpw₀).1 2
  have hSo : IsOpen (auxFisherChart (p₀ 2) ⁻¹' D) :=
    hDo.preimage (aux_fisherChart_continuous _)
  have hRP := aux_fisher_rp_chart α β γ δ u D hD (p₀ 2) hρ
  have hP₀ : (p₀ 0 / p₀ 2, p₀ 1 / p₀ 2, w₀ / p₀ 2) ∈ auxFisherChart (p₀ 2) ⁻¹' D := by
    have hE : auxFisherChart (p₀ 2) (p₀ 0 / p₀ 2, p₀ 1 / p₀ 2, w₀ / p₀ 2) = (p₀, w₀) := by
      refine Prod.ext ?_ (mul_div_cancel₀ _ hρ.ne')
      funext i
      fin_cases i <;> simp [auxFisherChart, mul_div_cancel₀ _ hρ.ne']
    rw [Set.mem_preimage, hE]
    exact hpw₀
  exact aux_fisher_affine_vanish α β γ δ _ hSo ⟨_, hP₀⟩
    (fun P hP => aux_fisher_cycle_kernel α β γ δ hδ _ hSo _ hRP P hP)

/-- **The restrictions on the constants `α`, `β` and `γ`**: `α = 100`, `β = -5` and `γ = -5`.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the source's.

Printed text: `ledger/exam-reference/MIT14121-PS3.md`, entry `MIT3-P2-T3`, the
`— (answer form F) —` row. -/
def FisherRestrictions (α β γ : ℝ) : Prop :=
  α = 100 ∧ β = -5 ∧ γ = -5

/-- **MWG Exercise 3.G.6(c), the restrictions on the constants implied by utility maximization** —
MIT 14.121 Problem Set 3, Question 2, sub-target `T3`. For any nonzero constants `α`, `β`, `γ` and
`δ`: there are a utility function `u` on `ℝ³₊` and a nonempty open set `D` of price–wealth
situations, each with every price positive and positive wealth, such that at every situation
`(p, w)` of `D` the demands of `u` for goods 1 and 2 are the single values `fisherDemand1 β δ p w`
and `fisherDemand2 α β γ δ p w`, exactly when `FisherRestrictions α β γ` holds.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS3.md`, entry
`MIT3-P2-T3`; the shape of the registered statement and the price–wealth situations at which the
printed demand functions are read are the elections disclosed at that entry's `— (conclusion) —`
row, and the scope of the quantifier over the constants the election disclosed at its
`(α β γ δ : ℝ)` row. -/
theorem exists_utility_fisherDemand_iff_fisherRestrictions (α β γ δ : ℝ) (hα : α ≠ 0)
    (hβ : β ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    (∃ u : ↥(Rubinstein.Lecture04.nonnegOrthant 3) → ℝ, ∃ D : Set ((Fin 3 → ℝ) × ℝ),
      IsOpen D ∧ D.Nonempty ∧ ∀ p w, (p, w) ∈ D → (∀ k, 0 < p k) ∧ 0 < w ∧
        (fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 3) => x.val 0) ''
          walrasianDemand u p w = {fisherDemand1 β δ p w} ∧
        (fun x : ↥(Rubinstein.Lecture04.nonnegOrthant 3) => x.val 1) ''
          walrasianDemand u p w = {fisherDemand2 α β γ δ p w}) ↔
      FisherRestrictions α β γ := by
  constructor
  · exact aux_fisher_restrictions_of_exists α β γ δ hδ
  · rintro ⟨rfl, rfl, rfl⟩
    exact aux_fisher_exists_of_restrictions δ hδ

end Exams.MIT14121.PS3
