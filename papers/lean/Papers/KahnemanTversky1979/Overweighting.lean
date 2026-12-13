/-
Kahneman & Tversky (1979), "Prospect Theory: An Analysis of Decision under Risk" — full
reference in `papers/README.md`. Section 3 ("Theory"), subsection "The Weighting Function",
printed p. 281: overweighting, and Problems 14 and 14′ (catalogue item `KT79-12`).
-/

import Papers.KahnemanTversky1979.Evaluation
import Papers.KahnemanTversky1979.ValueFunction
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.NormNum

namespace Papers.KahnemanTversky1979

/-! ### Overweighting -/

/-- **The probability `p` is overweighted** (catalogue item `KT79-12`).

The printed text this renders is transcribed at one host: the entry `KT79-12` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Overweighted` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
def Overweighted (π : unitInterval → ℝ) (p : unitInterval) : Prop :=
  π p > (p : ℝ)

/-- **Small probabilities are overweighted** (catalogue item `KT79-12`).

The printed text this renders is named at one host: the entry `KT79-12` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `SmallProbabilitiesOverweighted`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The elections this rendering makes are disclosed in full at that host**, filed under precedent
keys `P-185` and `P-82` of `ledger/book-reference/_precedents.md`. Written out in full: *for small
p* is rendered as every `p` with `0 < p < ε`, for some real `ε > 0`; the hedge *generally* is
rendered by no condition. The readings not taken are separated from this one by the instances
written at that row. -/
def SmallProbabilitiesOverweighted (π : unitInterval → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < ε → Overweighted π p

/-! ### Problems 14 and 14′

The printed problems this section renders are transcribed at one host: the entry `KT79-12` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `— (definiens) —` rows of these
declarations (CLAUDE.md §2.10, the durable-prose contract, rule 1). -/

/-- **Problem 14's first prospect** (catalogue item `KT79-12`). -/
def Problem14.A : Prospect ℝ := Prospect.withNull 5000 0.001 (by norm_num) (by norm_num)

/-- **Problem 14's second prospect** (catalogue item `KT79-12`). -/
def Problem14.B : Prospect ℝ := Prospect.sure 5

/-- **Problem 14′'s first prospect** (catalogue item `KT79-12`). -/
def Problem14'.A : Prospect ℝ := Prospect.withNull (-5000) 0.001 (by norm_num) (by norm_num)

/-- **Problem 14′'s second prospect** (catalogue item `KT79-12`). -/
def Problem14'.B : Prospect ℝ := Prospect.sure (-5)

/-! ### The modal preferences of Problems 14 and 14′ under the theory -/

/-- (Internal helper, not a book item.) **Under `Equation1`,
`V Problem14.A = π(.001) * v 5000`.** -/
theorem aux_overweighting_value_problem14A {V : Prospect ℝ → ℝ} {π : unitInterval → ℝ}
    {v : ℝ → ℝ} (h1 : Equation1 V π v) :
    V Problem14.A = π ⟨0.001, by norm_num, by norm_num⟩ * v 5000 :=
  aux_valueFunction_value_withNull h1 5000 0.001 _ _

/-- (Internal helper, not a book item.) **Under `Equation1`,
`V Problem14'.A = π(.001) * v (-5000)`.** -/
theorem aux_overweighting_value_problem14'A {V : Prospect ℝ → ℝ} {π : unitInterval → ℝ}
    {v : ℝ → ℝ} (h1 : Equation1 V π v) :
    V Problem14'.A = π ⟨0.001, by norm_num, by norm_num⟩ * v (-5000) :=
  aux_valueFunction_value_withNull h1 (-5000) 0.001 _ _

/-- (Internal helper, not a book item.) **With `v 0 = 0`, `v` concave on `Set.Ici 0` and
strictly concave on `Set.Ioi 0`: `0.001 * v 5000 < v 5`.** -/
theorem aux_overweighting_chord_gains {v : ℝ → ℝ} (h0 : v 0 = 0)
    (hconc : StrictConcaveOn ℝ (Set.Ioi 0) v) (hconc0 : ConcaveOn ℝ (Set.Ici 0) v) :
    0.001 * v 5000 < v 5 := by
  have hw := hconc0.2 (Set.mem_Ici.mpr (by norm_num : (0:ℝ) ≤ 5000)) Set.self_mem_Ici
    (show (0:ℝ) ≤ 1 / 5000 by norm_num) (show (0:ℝ) ≤ 4999 / 5000 by norm_num)
    (show (1:ℝ) / 5000 + 4999 / 5000 = 1 by norm_num)
  have hs := hconc.2 (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < 1))
    (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < 5000)) (by norm_num : (1:ℝ) ≠ 5000)
    (show (0:ℝ) < 4995 / 4999 by norm_num) (show (0:ℝ) < 4 / 4999 by norm_num)
    (show (4995:ℝ) / 4999 + 4 / 4999 = 1 by norm_num)
  simp only [smul_eq_mul] at hw hs
  norm_num [h0] at hw hs ⊢
  linarith

/-- (Internal helper, not a book item.) **With `v 0 = 0`, `v` convex on `Set.Iic 0` and
strictly convex on `Set.Iio 0`: `v (-5) < 0.001 * v (-5000)`.** -/
theorem aux_overweighting_chord_losses {v : ℝ → ℝ} (h0 : v 0 = 0)
    (hconv : StrictConvexOn ℝ (Set.Iio 0) v) (hconv0 : ConvexOn ℝ (Set.Iic 0) v) :
    v (-5) < 0.001 * v (-5000) := by
  have hw := hconv0.2 (Set.mem_Iic.mpr (by norm_num : (-5000:ℝ) ≤ 0)) Set.self_mem_Iic
    (show (0:ℝ) ≤ 1 / 5000 by norm_num) (show (0:ℝ) ≤ 4999 / 5000 by norm_num)
    (show (1:ℝ) / 5000 + 4999 / 5000 = 1 by norm_num)
  have hs := hconv.2 (Set.mem_Iio.mpr (by norm_num : (-1:ℝ) < 0))
    (Set.mem_Iio.mpr (by norm_num : (-5000:ℝ) < 0)) (by norm_num : (-1:ℝ) ≠ -5000)
    (show (0:ℝ) < 4995 / 4999 by norm_num) (show (0:ℝ) < 4 / 4999 by norm_num)
    (show (4995:ℝ) / 4999 + 4 / 4999 = 1 by norm_num)
  simp only [smul_eq_mul] at hw hs
  norm_num [h0] at hw hs ⊢
  linarith

/-- (Internal helper, not a book item.) **With `v 0 = 0`, `v` concave on `Set.Ioi 0` and
nonnegative at every `t > 0`: `s * v y ≤ v (s * y)` for `0 ≤ s ≤ 1` and `0 ≤ y`.** -/
theorem aux_overweighting_chord_origin {v : ℝ → ℝ} (h0 : v 0 = 0)
    (hconc : ConcaveOn ℝ (Set.Ioi 0) v) (hpos : ∀ t : ℝ, 0 < t → 0 ≤ v t) {s y : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hy : 0 ≤ y) : s * v y ≤ v (s * y) := by
  rcases hy.eq_or_lt with rfl | hy
  · simp [h0]
  rcases hs0.eq_or_lt with rfl | hs0
  · simp [h0]
  rcases hs1.eq_or_lt with rfl | hs1
  · simp
  have hsy : 0 < s * y := mul_pos hs0 hy
  have hsyy : s * y < y := by nlinarith
  have key : ∀ ε ∈ Set.Ioo 0 (s * y), (s * y - ε) / (y - ε) * v y ≤ v (s * y) := by
    rintro ε ⟨hε0, hε1⟩
    have hyε : 0 < y - ε := by linarith
    have ha : 0 ≤ (y - s * y) / (y - ε) := div_nonneg (by linarith) hyε.le
    have hb : 0 ≤ (s * y - ε) / (y - ε) := div_nonneg (by linarith) hyε.le
    have hab : (y - s * y) / (y - ε) + (s * y - ε) / (y - ε) = 1 := by
      field_simp
      ring
    have h := hconc.2 (Set.mem_Ioi.mpr hε0) (Set.mem_Ioi.mpr hy) ha hb hab
    simp only [smul_eq_mul] at h
    have hpt : (y - s * y) / (y - ε) * ε + (s * y - ε) / (y - ε) * y = s * y := by
      field_simp
      ring
    rw [hpt] at h
    have := mul_nonneg ha (hpos ε hε0)
    linarith
  have hy0 : y ≠ 0 := hy.ne'
  have hc : ContinuousAt (fun ε : ℝ => (s * y - ε) / (y - ε) * v y) 0 := by
    fun_prop (disch := simpa using hy0)
  have hlim : Filter.Tendsto (fun ε : ℝ => (s * y - ε) / (y - ε) * v y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((s * y - 0) / (y - 0) * v y)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  have hle := le_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT hsy] with ε hε using key ε hε)
  rwa [sub_zero, sub_zero, mul_div_cancel_right₀ s hy0] at hle

/-- (Internal helper, not a book item.) **With `v 0 = 0`, `v` concave on `Set.Ioi 0` and
nonnegative at every `t > 0`: `v` is concave on `Set.Ici 0`.** -/
theorem aux_overweighting_concaveOn_Ici {v : ℝ → ℝ} (h0 : v 0 = 0)
    (hconc : ConcaveOn ℝ (Set.Ioi 0) v) (hpos : ∀ t : ℝ, 0 < t → 0 ≤ v t) :
    ConcaveOn ℝ (Set.Ici 0) v := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rcases (Set.mem_Ici.mp hx).eq_or_lt with rfl | hx'
  · simp only [h0, mul_zero, zero_add]
    exact aux_overweighting_chord_origin h0 hconc hpos hb (by linarith) (Set.mem_Ici.mp hy)
  rcases (Set.mem_Ici.mp hy).eq_or_lt with rfl | hy'
  · simp only [h0, mul_zero, add_zero]
    exact aux_overweighting_chord_origin h0 hconc hpos ha (by linarith) (Set.mem_Ici.mp hx)
  simpa only [smul_eq_mul] using
    hconc.2 (Set.mem_Ioi.mpr hx') (Set.mem_Ioi.mpr hy') ha hb hab

/-- (Internal helper, not a book item.) **If `v` is convex on `Set.Iio 0`, then
`fun t => -v (-t)` is concave on `Set.Ioi 0`.** -/
theorem aux_overweighting_reflect {v : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Iio 0) v) :
    ConcaveOn ℝ (Set.Ioi 0) (fun t => -v (-t)) := by
  have h := hconv.comp_affineMap (-AffineMap.id ℝ ℝ)
  have hs : ((-AffineMap.id ℝ ℝ : ℝ →ᵃ[ℝ] ℝ)) ⁻¹' Set.Iio 0 = Set.Ioi 0 := by ext t; simp
  rw [hs] at h
  exact neg_concaveOn_iff.mpr h

/-- (Internal helper, not a book item.) **With `v 0 = 0`, `v` convex on `Set.Iio 0` and
nonpositive at every `t < 0`: `v` is convex on `Set.Iic 0`.** -/
theorem aux_overweighting_convexOn_Iic {v : ℝ → ℝ} (h0 : v 0 = 0)
    (hconv : ConvexOn ℝ (Set.Iio 0) v) (hneg : ∀ t : ℝ, t < 0 → v t ≤ 0) :
    ConvexOn ℝ (Set.Iic 0) v := by
  have hw : ConcaveOn ℝ (Set.Ici 0) (fun t => -v (-t)) :=
    aux_overweighting_concaveOn_Ici (by simp [h0]) (aux_overweighting_reflect hconv)
      (fun t ht => by simpa using hneg (-t) (by linarith))
  have h := hw.comp_affineMap (-AffineMap.id ℝ ℝ)
  have hs : ((-AffineMap.id ℝ ℝ : ℝ →ᵃ[ℝ] ℝ)) ⁻¹' Set.Ici 0 = Set.Iic 0 := by ext t; simp
  rw [hs] at h
  have he : ((fun t => -v (-t)) ∘ ⇑(-AffineMap.id ℝ ℝ : ℝ →ᵃ[ℝ] ℝ)) = -v := by
    ext t
    simp
  rw [he] at h
  exact neg_concaveOn_iff.mp h

/-- **The modal preference of Problem 14 under the theory, with `v` positive at every gain**
(catalogue item `KT79-12`, entry `KT79-12(W)`).

The printed text this renders is named at one host: the entry `KT79-12(W)` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `problem14_overweighting`
`— (conclusion) —` row, which transcribes it (CLAUDE.md §2.10, the durable-prose contract,
rule 1). The row of `hgain` is the `hgain` row of that entry.

**The elections this statement makes are disclosed in full at that entry** — its `hpref` row,
filed under precedent key `P-81`, its `hconc` row, filed under precedent key `P-186`, and its
`hgain` row, filed under precedent key `P-1111`, of `ledger/book-reference/_precedents.md`.
Written out in full: a preference for `P` over `Q` gives `V Q < V P`, no converse imposed; *the
value function for gains is concave* is `StrictConcaveOn ℝ (Set.Ioi 0) v`; the value of a gain is
positive, `0 < v t` at every `t > 0`. The readings not taken are separated from this one by the
instances written at those rows. -/
theorem problem14_overweighting (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ) (v : ℝ → ℝ)
    (prefers : Prospect ℝ → Prospect ℝ → Prop) (h1 : Equation1 V π v)
    (hsure : SureProspectsCoincide V v)
    (hpref : ∀ P Q : Prospect ℝ, prefers P Q → V P > V Q)
    (hconc : StrictConcaveOn ℝ (Set.Ioi 0) v) (hgain : ∀ t : ℝ, 0 < t → 0 < v t) :
    prefers Problem14.A Problem14.B →
      π ⟨0.001, by norm_num, by norm_num⟩ * v 5000 > v 5 ∧
        π ⟨0.001, by norm_num, by norm_num⟩ > v 5 / v 5000 ∧ v 5 / v 5000 > 0.001 := by
  intro hp
  have hV := hpref _ _ hp
  rw [aux_overweighting_value_problem14A h1, Problem14.B, (hsure 5).2] at hV
  have hv : 0 < v 5000 := hgain 5000 (by norm_num)
  have hconc0 : ConcaveOn ℝ (Set.Ici 0) v :=
    aux_overweighting_concaveOn_Ici h1.1 hconc.concaveOn (fun t ht => (hgain t ht).le)
  exact ⟨hV, (div_lt_iff₀ hv).mpr hV,
    (lt_div_iff₀ hv).mpr (aux_overweighting_chord_gains h1.1 hconc hconc0)⟩

/-- **The modal preference of Problem 14′ under the theory, with `v` negative at every loss**
(catalogue item `KT79-12`, entry `KT79-12(W)`).

The printed text this renders is named at one host: the entry `KT79-12(W)` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `problem14'_overweighting`
`— (conclusion) —` row, which transcribes it (CLAUDE.md §2.10, the durable-prose contract,
rule 1). The row of `hlosses` is the `hlosses` row of `problem14'_overweighting` in that entry.

**The elections this statement makes are disclosed in full at that entry** — its `hpref` row,
filed under precedent key `P-81`, its `hconv` row, filed under precedent key `P-186`, its
`hlosses` row, filed under precedent key `P-1111`, and its `problem14'_overweighting`
`— (conclusion) —` row, filed under precedent key `P-187`, of
`ledger/book-reference/_precedents.md`. Written out in full: a preference for `P` over `Q`
gives `V Q < V P`, no converse imposed; *the value function for losses is convex* is
`StrictConvexOn ℝ (Set.Iio 0) v`; the value of a loss is negative, `v t < 0` at every `t < 0`;
*the same conclusion* is the last two conjuncts of the conclusion of `problem14_overweighting`
with `5` and `5000` replaced by `-5` and `-5000`. The readings not taken are separated from this
one by the instances written at those rows. -/
theorem problem14'_overweighting (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ) (v : ℝ → ℝ)
    (prefers : Prospect ℝ → Prospect ℝ → Prop) (h1 : Equation1 V π v)
    (hsure : SureProspectsCoincide V v)
    (hpref : ∀ P Q : Prospect ℝ, prefers P Q → V P > V Q)
    (hconv : StrictConvexOn ℝ (Set.Iio 0) v) (hlosses : ∀ t : ℝ, t < 0 → v t < 0) :
    prefers Problem14'.B Problem14'.A →
      π ⟨0.001, by norm_num, by norm_num⟩ > v (-5) / v (-5000) ∧
        v (-5) / v (-5000) > 0.001 := by
  intro hp
  have hV := hpref _ _ hp
  rw [aux_overweighting_value_problem14'A h1, Problem14'.B, (hsure (-5)).2] at hV
  have hv : v (-5000) < 0 := hlosses (-5000) (by norm_num)
  have hconv0 : ConvexOn ℝ (Set.Iic 0) v :=
    aux_overweighting_convexOn_Iic h1.1 hconv.convexOn (fun t ht => (hlosses t ht).le)
  exact ⟨(div_lt_iff_of_neg hv).mpr hV,
    (lt_div_iff_of_neg hv).mpr (aux_overweighting_chord_losses h1.1 hconv hconv0)⟩

end Papers.KahnemanTversky1979
