/-
Kahneman & Tversky (1979), "Prospect Theory: An Analysis of Decision under Risk" — full
reference in `papers/README.md`. Section 4 ("Discussion"), subsection *Shifts of Reference*,
printed pp. 286–287: a negative translation of a just acceptable risky prospect (catalogue item
`KT79-19`).
-/

import Papers.KahnemanTversky1979.Subcertainty
import Papers.KahnemanTversky1979.RiskAversion
import Papers.KahnemanTversky1979.ValueFunction
import Mathlib.Analysis.Convex.Function

namespace Papers.KahnemanTversky1979

/-- (Internal helper, not a book item.) **If `f` is concave on `Set.Ioi 0` and `0 ≤ f u` for every
`u > 0`, then `s / c * f c ≤ f s` for `0 < s ≤ c`.** -/
theorem aux_shiftRef_chord {f : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ioi 0) f)
    (hpos : ∀ u : ℝ, 0 < u → 0 ≤ f u) {s c : ℝ} (hs : 0 < s) (hsc : s ≤ c) :
    s / c * f c ≤ f s := by
  rcases eq_or_lt_of_le hsc with rfl | hsc
  · rw [div_self hs.ne', one_mul]
  have hc : 0 < c := lt_trans hs hsc
  have key : ∀ ε ∈ Set.Ioo 0 s, (s - ε) / (c - ε) * f c ≤ f s := by
    rintro ε ⟨hε0, hε1⟩
    have hcε : 0 < c - ε := by linarith
    have ha : 0 ≤ (c - s) / (c - ε) := div_nonneg (by linarith) hcε.le
    have hb : 0 ≤ (s - ε) / (c - ε) := div_nonneg (by linarith) hcε.le
    have hab : (c - s) / (c - ε) + (s - ε) / (c - ε) = 1 := by
      field_simp
      ring
    have h := hconc.2 (Set.mem_Ioi.mpr hε0) (Set.mem_Ioi.mpr hc) ha hb hab
    simp only [smul_eq_mul] at h
    have hpt : (c - s) / (c - ε) * ε + (s - ε) / (c - ε) * c = s := by
      field_simp
      ring
    rw [hpt] at h
    have := mul_nonneg ha (hpos ε hε0)
    linarith
  have hc0 : c ≠ 0 := hc.ne'
  have hcont : ContinuousAt (fun ε : ℝ => (s - ε) / (c - ε) * f c) 0 := by
    fun_prop (disch := simpa using hc0)
  have hlim : Filter.Tendsto (fun ε : ℝ => (s - ε) / (c - ε) * f c)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((s - 0) / (c - 0) * f c)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hle := le_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT hs] with ε hε using key ε hε)
  rwa [sub_zero, sub_zero] at hle

/-- (Internal helper, not a book item.) **If `f` is concave on `Set.Ioi 0` and `0 ≤ f u` for every
`u > 0`, then `f (a + b) ≤ f a + f b` for `0 < a` and `0 < b`.** -/
theorem aux_shiftRef_subadd {f : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ioi 0) f)
    (hpos : ∀ u : ℝ, 0 < u → 0 ≤ f u) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    f (a + b) ≤ f a + f b := by
  have hab : 0 < a + b := add_pos ha hb
  have h1 := aux_shiftRef_chord hconc hpos ha (by linarith : a ≤ a + b)
  have h2 := aux_shiftRef_chord hconc hpos hb (by linarith : b ≤ a + b)
  have hsum : a / (a + b) * f (a + b) + b / (a + b) * f (a + b) = f (a + b) := by
    field_simp
  linarith

/-- (Internal helper, not a book item.) **If `f` is concave on `Set.Ioi 0` and `0 ≤ f u` for every
`u > 0`, then `f s ≤ f t` for `0 < s ≤ t`.** -/
theorem aux_shiftRef_mono {f : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ioi 0) f)
    (hpos : ∀ u : ℝ, 0 < u → 0 ≤ f u) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : f s ≤ f t := by
  rcases eq_or_lt_of_le hst with h | h
  · rw [h]
  by_contra hlt
  rw [not_le] at hlt
  have ht : 0 < t := lt_trans hs h
  have hft : 0 ≤ f t := hpos t ht
  set k : ℝ := f t / (f s - f t) + 1 with hk
  have hd : 0 < f s - f t := by linarith
  have hk0 : 0 < k := by positivity
  have hkd : f t < k * (f s - f t) := by
    rw [hk, add_mul, div_mul_cancel₀ _ hd.ne']; linarith
  set u : ℝ := t + k * (t - s) with hu
  have hu0 : 0 < u := by have := mul_pos hk0 (sub_pos.mpr h); linarith
  have hk1 : (0 : ℝ) < k + 1 := by linarith
  have key := hconc.2 (Set.mem_Ioi.mpr hs) (Set.mem_Ioi.mpr hu0)
    (div_nonneg hk0.le hk1.le) (div_nonneg zero_le_one hk1.le)
    (by field_simp)
  have hpt : (k / (k + 1)) • s + (1 / (k + 1)) • u = t := by
    have e1 : k * s + u = (k + 1) * t := by rw [hu]; ring
    have e2 : k / (k + 1) * s + 1 / (k + 1) * u = (k * s + u) / (k + 1) := by ring
    rw [smul_eq_mul, smul_eq_mul, e2, e1, mul_div_cancel_left₀ _ hk1.ne']
  rw [hpt] at key
  simp only [smul_eq_mul] at key
  have hfu := hpos u hu0
  have key2 : k * f s + f u ≤ (k + 1) * f t := by
    have := mul_le_mul_of_nonneg_left key hk1.le
    have e : (k + 1) * (k / (k + 1) * f s + 1 / (k + 1) * f u) = k * f s + f u := by
      field_simp
    linarith
  nlinarith

/-- (Internal helper, not a book item.) **If `v` is convex on `Set.Iio 0`, then
`fun t => -v (-t)` is concave on `Set.Ioi 0`.** -/
theorem aux_shiftRef_reflect {v : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Iio 0) v) :
    ConcaveOn ℝ (Set.Ioi 0) (fun t => -v (-t)) := by
  have h := hconv.comp_affineMap (-AffineMap.id ℝ ℝ)
  have hs : ((-AffineMap.id ℝ ℝ : ℝ →ᵃ[ℝ] ℝ)) ⁻¹' Set.Iio 0 = Set.Ioi 0 := by ext t; simp
  rw [hs] at h
  exact neg_concaveOn_iff.mpr h

/-- (Internal helper, not a book item.) **If `Prospect.simple x p (-y) (unitInterval.symm p) _` is
risky, then `0 < p` and `p < 1`.** -/
theorem aux_shiftRef_prob_of_isRisky {x y : ℝ} (p : unitInterval)
    (hpq : (p : ℝ) + (unitInterval.symm p : ℝ) ≤ 1)
    (h : (Prospect.simple x p (-y) (unitInterval.symm p) hpq).IsRisky) :
    0 < (p : ℝ) ∧ (p : ℝ) < 1 := by
  have h1 : (p : ℝ) + (unitInterval.symm p : ℝ) = 1 := by
    rw [unitInterval.coe_symm_eq]; ring
  unfold Prospect.IsRisky Prospect.simple at h
  simp only [h1, ↓reduceIte] at h
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
    forall_eq_or_imp, forall_eq, unitInterval.coe_symm_eq] at h
  refine ⟨lt_of_le_of_ne p.2.1 ?_, lt_of_le_of_ne p.2.2 ?_⟩
  · intro h0; exact h ⟨-y, fun _ => h0.symm, fun hne => absurd rfl hne⟩
  · intro h0; exact h ⟨x, fun hne => absurd rfl hne, fun _ => by rw [h0]; ring⟩

/-- (Internal helper, not a book item.) **Real arithmetic: under the listed inequalities,
`a * Xs + b * Ys > Zn`.** -/
theorem aux_shiftRef_real_core (a b X Y Xs Ys Z Zn : ℝ) (hX : 0 ≤ X) (hY : Y < 0) (hZ : 0 ≤ Z)
    (hloss : Z < -Zn) (hsubadd : X ≤ Xs + Z) (hsupadd : Y + Zn ≤ Ys) (hmX : Xs ≤ X)
    (hmY : Ys ≤ Y) (hA : a * X + b * Y = 0) (hab : a + b < 1) : a * Xs + b * Ys > Zn := by
  have hZn : Zn < 0 := by linarith
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · nlinarith [mul_le_mul_of_nonneg_left hsubadd ha, mul_le_mul_of_nonneg_left hsupadd hb,
      mul_le_mul_of_nonneg_left hloss.le ha]
  · have hb0 : b = 0 := by
      nlinarith [mul_nonneg ha hX, mul_nonneg_of_nonpos_of_nonpos hb hY.le]
    subst hb0
    nlinarith [mul_le_mul_of_nonneg_left hsubadd ha, mul_le_mul_of_nonneg_left hloss.le ha]
  · have hb0 : b = 0 := by
      nlinarith [mul_nonpos_of_nonpos_of_nonneg ha hX, mul_nonpos_of_nonneg_of_nonpos hb hY.le]
    subst hb0
    nlinarith [mul_le_mul_of_nonpos_left hmX ha]
  · nlinarith [mul_le_mul_of_nonpos_left hmX ha, mul_le_mul_of_nonpos_left hmY hb]

/-- **If a risky prospect `(x, p; −y, 1 − p)` is just acceptable, then `(x − z, p; −y − z, 1 − p)`
is preferred over `(−z)`, for `x, y, z > 0` with `x > z`, under `hconc`, `hconv`, `hloss`, `hsub`
and `hgain`** (catalogue item `KT79-19`).

The printed sentences this renders are transcribed at one host: the entry `KT79-19` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `— (conclusion) —` row; the printed proof at
its row of the binder `hpref` (CLAUDE.md §2.10, the durable-prose contract, rule 1). The rows of
`hconc`, `hconv`, `hloss`, `hsub` and `hgain` are the rows of those binders in that entry.

**The elections this statement makes are disclosed in full at the entry `KT79-19`** — its rows of
the binders `hpref`, `hacc` and `hgain`. Written out in full: a prospect of
strictly higher overall value `V` is preferred, the link `hpref`; the sign of `v`
at the gains is `0 < v t` at every `t > 0` (precedent key `P-1111`); and *just acceptable* is the
equation `V(x, p; −y, 1 − p) = 0`, the first display of the printed proof read with the minus sign
of the printed statement. The readings not taken are separated from these by the instances written
at those rows. The outcomes are amounts of money typed `ℝ`, under precedent key `P-51` of
`ledger/book-reference/_precedents.md`, as at the entry `KT79-09`'s row of the binders `(x : ℝ)`,
`(y : ℝ)`. -/
theorem shifted_preferred_over_sure_of_justAcceptable
    (prefers : Prospect ℝ → Prospect ℝ → Prop) (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ)
    (v : ℝ → ℝ) (h1 : Equation1 V π v) (hsure : SureProspectsCoincide V v)
    (hpref : ∀ P Q : Prospect ℝ, V P > V Q → prefers P Q)
    (hconc : ConcaveForGains v) (hconv : ConvexForLosses v)
    (hloss : ∀ t : ℝ, 0 < t → v t < -v (-t)) (hsub : Subcertainty π)
    (hgain : ∀ t : ℝ, 0 < t → 0 < v t)
    (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hxz : x > z) (p : unitInterval)
    (hrisky : (Prospect.simple x p (-y) (unitInterval.symm p)
        (by rw [unitInterval.coe_symm_eq]; linarith)).IsRisky)
    (hacc : V (Prospect.simple x p (-y) (unitInterval.symm p)
        (by rw [unitInterval.coe_symm_eq]; linarith)) = 0) :
    prefers (Prospect.simple (x - z) p (-y - z) (unitInterval.symm p)
        (by rw [unitInterval.coe_symm_eq]; linarith)) (Prospect.sure (-z)) := by
  apply hpref
  have hconcW : ConcaveOn ℝ (Set.Ioi 0) v := hconc.1
  have hconvW : ConvexOn ℝ (Set.Iio 0) v := hconv.1
  have hgain_nonneg : ∀ t : ℝ, 0 < t → 0 ≤ v t := fun t ht => (hgain t ht).le
  obtain ⟨hp0, hp1⟩ := aux_shiftRef_prob_of_isRisky p _ hrisky
  rw [aux_evaluation_value_simple_of_nonneg_of_nonpos h1 hx.le (by linarith) p
    (unitInterval.symm p)] at hacc
  rw [aux_evaluation_value_simple_of_nonneg_of_nonpos h1 (by linarith) (by linarith) p
    (unitInterval.symm p), (hsure (-z)).2]
  set w : ℝ → ℝ := fun t => -v (-t) with hw
  have hwconc : ConcaveOn ℝ (Set.Ioi 0) w := aux_shiftRef_reflect hconvW
  have hwpos : ∀ u : ℝ, 0 < u → 0 ≤ w u := fun u hu => by
    have := hloss u hu; have := hgain u hu; simp only [hw]; linarith
  have hsubadd : v x ≤ v (x - z) + v z := by
    have := aux_shiftRef_subadd hconcW hgain_nonneg (sub_pos.mpr hxz) hz
    rwa [sub_add_cancel] at this
  have hsupadd : v (-y) + v (-z) ≤ v (-y - z) := by
    have := aux_shiftRef_subadd hwconc hwpos hy hz
    simp only [hw, neg_add] at this
    rw [sub_eq_add_neg]; linarith
  have hmX : v (x - z) ≤ v x :=
    aux_shiftRef_mono hconcW hgain_nonneg (sub_pos.mpr hxz) (by linarith)
  have hmY : v (-y - z) ≤ v (-y) := by
    have := aux_shiftRef_mono hwconc hwpos hy (by linarith : y ≤ y + z)
    simp only [hw, neg_add] at this
    rw [sub_eq_add_neg]; linarith
  have hY : v (-y) < 0 := by have := hloss y hy; have := hgain y hy; linarith
  exact aux_shiftRef_real_core _ _ _ _ _ _ _ _ (hgain_nonneg x hx) hY (hgain_nonneg z hz)
    (hloss z hz) hsubadd hsupadd hmX hmY hacc (hsub p hp0 hp1)

end Papers.KahnemanTversky1979
