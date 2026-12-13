/-
`exams/pdf/mit-14121/MIT14121-PS5.pdf` (sha256 `2404d780…`) — MIT 14.121 Problem Set 5,
Question 2, sub-part (c): every good has at least one substitute. Externally authored problem set;
not a Rubinstein book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS5.md`, entries
`MIT5-P2-T4` and `MIT5-P2-T4-book`.
-/

import Exams.MIT14121.Substitutes

namespace Exams.MIT14121.PS5

open Filter Topology

/-- (Internal helper, not a book item.) -/
theorem aux_subex_isHicksianDemand_smul_iff {L : ℕ}
    (u : ↥(Rubinstein.Lecture04.nonnegOrthant L) → ℝ) (q : Fin L → ℝ) (ū t : ℝ) (ht : 0 < t)
    (x : ↥(Rubinstein.Lecture04.nonnegOrthant L)) :
    IsHicksianDemand u (t • q) ū x ↔ IsHicksianDemand u q ū x := by
  have hs : ∀ y : ↥(Rubinstein.Lecture04.nonnegOrthant L),
      ∑ k, (t • q) k * y.val k = t * ∑ k, q k * y.val k := by
    intro y
    simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  unfold IsHicksianDemand
  simp only [isMinOn_iff, hs, mul_le_mul_iff_of_pos_left ht]

/-- (Internal helper, not a book item.) -/
theorem aux_subex_sum_update {L : ℕ} (p : Fin L → ℝ) (i : Fin L) (r r' : ℝ) (x : Fin L → ℝ) :
    ∑ k, Function.update p i r' k * x k =
      ∑ k, Function.update p i r k * x k + (r' - r) * x i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h : ∀ k ∈ Finset.univ.erase i,
      Function.update p i r' k * x k = Function.update p i r k * x k := by
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
      Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [Finset.sum_congr rfl h]
  simp
  ring

/-- (Internal helper, not a book item.) -/
theorem aux_subex_own_price {L : ℕ} (u : ↥(Rubinstein.Lecture04.nonnegOrthant L) → ℝ)
    (p : Fin L → ℝ) (ū : ℝ) (i : Fin L) (r r' : ℝ)
    (x x' : ↥(Rubinstein.Lecture04.nonnegOrthant L))
    (hx : IsHicksianDemand u (Function.update p i r) ū x)
    (hx' : IsHicksianDemand u (Function.update p i r') ū x') :
    (r' - r) * (x'.val i - x.val i) ≤ 0 := by
  obtain ⟨hu, hmin⟩ := hx
  obtain ⟨hu', hmin'⟩ := hx'
  have h1 := (isMinOn_iff.mp hmin) x' hu'
  have h2 := (isMinOn_iff.mp hmin') x hu
  have e1 := aux_subex_sum_update p i r r' x.val
  have e2 := aux_subex_sum_update p i r r' x'.val
  nlinarith

/-- (Internal helper, not a book item.) -/
theorem aux_subex_hasDerivAt_update {L : ℕ} (p : Fin L → ℝ) (k : Fin L) (r : ℝ) :
    HasDerivAt (fun s => Function.update p k s) (Pi.single k 1) r := by
  have he : (fun s => Function.update p k s) = fun s => p + (s - p k) • Pi.single k (1 : ℝ) := by
    funext s m
    by_cases hm : m = k
    · subst hm; simp
    · simp [hm]
  rw [he]
  simpa using (((hasDerivAt_id' r).sub_const (p k)).smul_const (Pi.single k (1 : ℝ))).const_add p

/-- (Internal helper, not a book item.) -/
theorem aux_subex_line_hasDerivAt {L : ℕ} (φ : (Fin L → ℝ) → ℝ) (p : Fin L → ℝ)
    (hφ : DifferentiableAt ℝ φ p) (k : Fin L) :
    HasDerivAt (fun r => φ (Function.update p k r)) (fderiv ℝ φ p (Pi.single k 1)) (p k) := by
  have := hφ.hasFDerivAt.comp_hasDerivAt_of_eq (p k) (aux_subex_hasDerivAt_update p k (p k))
    (Function.update_eq_self k p).symm
  simpa [Function.comp_def] using this

/-- (Internal helper, not a book item.) -/
theorem aux_subex_exists_ne_nonneg {L : ℕ} (hL : 2 ≤ L) (p c : Fin L → ℝ) (hp : ∀ k, 0 < p k)
    (i : Fin L) (hci : c i ≤ 0) (hsum : ∑ j, p j * c j = 0) :
    ∃ j, j ≠ i ∧ 0 ≤ c j := by
  by_contra hcon
  push Not at hcon
  have hne : (Finset.univ.erase i).Nonempty := by
    haveI : Nontrivial (Fin L) := Fin.nontrivial_iff_two_le.mpr hL
    exact (Finset.univ_nontrivial_iff.mpr inferInstance).erase_nonempty
  have hneg : ∑ j ∈ Finset.univ.erase i, p j * c j < 0 := by
    refine Finset.sum_neg (fun j hj => ?_) hne
    exact mul_neg_of_pos_of_neg (hp j) (hcon j (Finset.ne_of_mem_erase hj))
  have hsplit := Finset.add_sum_erase Finset.univ (fun j => p j * c j) (Finset.mem_univ i)
  have hi : p i * c i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hp i).le hci
  linarith

/-- (Internal helper, not a book item.) -/
theorem aux_subex_slope_nonpos {f : ℝ → ℝ} {a d : ℝ} (hd : HasDerivAt f d a)
    (h : ∀ᶠ r in 𝓝 a, (r - a) * (f r - f a) ≤ 0) : d ≤ 0 := by
  refine le_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hd) ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h, self_mem_nhdsWithin] with r hr hne
  rw [slope_def_field]
  have hne' : r - a ≠ 0 := sub_ne_zero.mpr hne
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact div_nonpos_of_nonneg_of_nonpos (by nlinarith) hlt.le
  · exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hgt.le

/-- (Internal helper, not a book item.) -/
theorem aux_subex_fderiv_ray {L : ℕ} (φ : (Fin L → ℝ) → ℝ) (p : Fin L → ℝ)
    (hφ : DifferentiableAt ℝ φ p) (hc : ∀ᶠ t in 𝓝 (1 : ℝ), φ (t • p) = φ p) :
    ∑ j, p j * fderiv ℝ φ p (Pi.single j 1) = 0 := by
  have hd : HasDerivAt (fun t : ℝ => φ (t • p)) (fderiv ℝ φ p p) 1 := by
    have hray : HasDerivAt (fun s : ℝ => s • p) p 1 := by
      simpa using (hasDerivAt_id' (1 : ℝ)).smul_const p
    simpa [Function.comp_def] using
      hφ.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) hray (by simp)
  have h0 : fderiv ℝ φ p p = 0 :=
    hd.unique ((hasDerivAt_const (1 : ℝ) (φ p)).congr_of_eventuallyEq hc)
  have hexp : ∀ l : (Fin L → ℝ) →L[ℝ] ℝ, l p = ∑ j, p j * l (Pi.single j 1) := by
    intro l
    conv_lhs => rw [pi_eq_sum_univ' p]
    simp [map_sum, smul_eq_mul]
  rw [← hexp, h0]

/-- **Every good has a substitute** — sub-part (c) of Question 2, our corrected self-set target:
at two or more goods, a price vector `p` with every price positive, and a level `ū` at which the
Hicksian demand of `u` is a single bundle `H q` at every price vector `q` near `p`, each
coordinate of `H` differentiable at `p`, every good `i` has a good `j ≠ i` such that `i`, `j` are
substitutes at `p` and `ū`.

**Added conditions, stated openly:** `hL`, at least two goods; `hp`, every price positive; and
`hH`, the Hicksian demand at `ū` a single bundle `H q` at every price vector `q` near `p`, each
coordinate of `H` differentiable at `p` — conditions the printed sentence does not carry; without
each the statement is false — entry `MIT5-P2-T4`, its three `BOOK-ISSUE` rows. The printed
sentence stays registered untouched as `exists_ne_areSubstitutes_book` below (entry
`MIT5-P2-T4-book`). -/
theorem exists_ne_areSubstitutes {L : ℕ} (u : ↥(Rubinstein.Lecture04.nonnegOrthant L) → ℝ)
    (p : Fin L → ℝ) (ū : ℝ) (hL : 2 ≤ L) (hp : ∀ k, 0 < p k)
    (hH : ∃ H : (Fin L → ℝ) → ↥(Rubinstein.Lecture04.nonnegOrthant L),
      (∀ᶠ q in nhds p, {x | IsHicksianDemand u q ū x} = {H q}) ∧
        ∀ k, DifferentiableAt ℝ (fun q => (H q).val k) p)
    (i : Fin L) :
    ∃ j, j ≠ i ∧
      AreSubstitutes (fun q : Fin L → ℝ => {x | IsHicksianDemand u q ū x}) p i j := by
  obtain ⟨H, hev, hdiff⟩ := hH
  set φ : (Fin L → ℝ) → ℝ := fun q => (H q).val i with hφdef
  -- demand along a coordinate line is eventually the singleton `H (update p k r)`
  have hline : ∀ k, ∀ᶠ r in 𝓝 (p k),
      {x | IsHicksianDemand u (Function.update p k r) ū x} = {H (Function.update p k r)} := by
    intro k
    have hcont : Tendsto (fun r => Function.update p k r) (𝓝 (p k)) (𝓝 p) := by
      have := (aux_subex_hasDerivAt_update p k (p k)).continuousAt.tendsto
      simpa using this
    exact hcont.eventually hev
  -- own-price effect
  have hown : fderiv ℝ φ p (Pi.single i 1) ≤ 0 := by
    have hd := aux_subex_line_hasDerivAt φ p (hdiff i) i
    refine aux_subex_slope_nonpos hd ?_
    have hbase := (hline i).self_of_nhds
    filter_upwards [hline i] with r hr
    have hmem : ∀ q : Fin L → ℝ, {x | IsHicksianDemand u q ū x} = {H q} →
        IsHicksianDemand u q ū (H q) := fun q hq => by
      have : H q ∈ {x | IsHicksianDemand u q ū x} := by rw [hq]; rfl
      exact this
    have := aux_subex_own_price u p ū i (p i) r _ _ (hmem _ hbase) (hmem _ hr)
    simpa [hφdef, Function.update_eq_self] using this
  -- homogeneity of degree zero along the ray
  have hray : ∀ᶠ t in 𝓝 (1 : ℝ), φ (t • p) = φ p := by
    have hcont : Tendsto (fun t : ℝ => t • p) (𝓝 1) (𝓝 p) := by
      simpa using ((continuous_id.smul continuous_const).tendsto (1 : ℝ) :
        Tendsto (fun t : ℝ => t • p) (𝓝 1) (𝓝 ((1 : ℝ) • p)))
    filter_upwards [hcont.eventually hev, lt_mem_nhds (zero_lt_one' ℝ)] with t ht htpos
    have hset : {x | IsHicksianDemand u (t • p) ū x} = {x | IsHicksianDemand u p ū x} :=
      Set.ext fun x => aux_subex_isHicksianDemand_smul_iff u p ū t htpos x
    rw [hset, hev.self_of_nhds] at ht
    simp [hφdef, Set.singleton_eq_singleton_iff.mp ht]
  have hsum := aux_subex_fderiv_ray φ p (hdiff i) hray
  obtain ⟨j, hji, hcj⟩ :=
    aux_subex_exists_ne_nonneg hL p (fun j => fderiv ℝ φ p (Pi.single j 1)) hp i hown hsum
  refine ⟨j, hji, fun r => H (Function.update p j r), ?_, ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hline j)
    exact ⟨δ, hδ, fun r hr => hball (by rwa [Real.dist_eq])⟩
  · exact ⟨_, aux_subex_line_hasDerivAt φ p (hdiff i) j, hcj⟩

/-- **Every good has a substitute, as printed** — sub-part (c) of Question 2, the book-literal
record: for every utility function `u`, price vector `p`, level `ū` and good `i`, there is a good
`j ≠ i` such that `i`, `j` are substitutes at `p` and `ū` for the Hicksian demand of `u`. It is
false as registered: at two goods, the utility function constant at `0`, the level `1` and
`p = (1, 1)`, the Hicksian demand is empty at every price vector, so no pair of goods is
substitutes. Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS5.md`,
entry `MIT5-P2-T4-book`; the elections of this rendering are disclosed at that entry's
`— (conclusion) —` row. -/
theorem exists_ne_areSubstitutes_book {L : ℕ}
    (u : ↥(Rubinstein.Lecture04.nonnegOrthant L) → ℝ) (p : Fin L → ℝ) (ū : ℝ) (i : Fin L) :
    ∃ j, j ≠ i ∧
      AreSubstitutes (fun q : Fin L → ℝ => {x | IsHicksianDemand u q ū x}) p i j := by
  sorry

end Exams.MIT14121.PS5
