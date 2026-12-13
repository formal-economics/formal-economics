/-
Kahneman & Tversky (1979), "Prospect Theory: An Analysis of Decision under Risk" — full
reference in `papers/README.md`. Section 3 ("Theory"), subsection "The Weighting Function",
printed p. 282: subproportionality, its two claims, and the shape of the weighting function the
four properties of the passage entail (catalogue item `KT79-14`).
-/

import Papers.KahnemanTversky1979.WeightingFunction
import Papers.KahnemanTversky1979.Overweighting
import Papers.KahnemanTversky1979.Subcertainty
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Papers.KahnemanTversky1979

/-! ### Subproportionality -/

/-- **Subproportionality** (catalogue item `KT79-14`).

The printed text this renders is transcribed at one host: the entry `KT79-14` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Subproportionality` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The elections this rendering makes are disclosed in full at that host.** Written out in full:
the property is the printed display `π(pq)/π(p) ≤ π(pqr)/π(pr)`, each quotient term for term,
registered as its own definition; it is asserted at every `p`, `q`, `r` with `0 < p, q, r ≤ 1`,
the range printed with the rule the display is derived from. The readings not taken are separated
from this one by the instances written at that row. -/
def Subproportionality (π : unitInterval → ℝ) : Prop :=
  ∀ p q r : unitInterval, 0 < (p : ℝ) → 0 < (q : ℝ) → 0 < (r : ℝ) →
    π (p * q) / π p ≤ π (p * q * r) / π (p * r)

/-! ### Subproportionality and the convexity of `log π` in `log p` -/

/-- (Internal helper, not a book item.) **For `f` convex on `s`, `x, y ∈ s`, `0 ≤ a`, `0 ≤ b`
and `a + b = 1`: `f (a * x + b * y) ≤ a * f x + b * f y`.** -/
theorem aux_subprop_convexOn_chord {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f) {x y : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    f (a * x + b * y) ≤ a * f x + b * f y := by
  simpa only [smul_eq_mul] using hf.2 hx hy ha hb hab

/-- (Internal helper, not a book item.) **For `f` convex on `Set.Iic 0` and `x, a, b ≤ 0`:
`f (x + a) + f (x + b) ≤ f x + f (x + a + b)`.** -/
theorem aux_subprop_convexOn_Iic_add_add {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Iic 0) f)
    {x a b : ℝ} (hx : x ≤ 0) (ha : a ≤ 0) (hb : b ≤ 0) :
    f (x + a) + f (x + b) ≤ f x + f (x + a + b) := by
  rcases eq_or_lt_of_le (add_nonpos ha hb) with hab | hab
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0
    simp
  · set l : ℝ := a / (a + b) with hl
    have hl0 : 0 ≤ l := div_nonneg_of_nonpos ha hab.le
    have hl1 : l ≤ 1 := by rw [hl, div_le_one_of_neg hab]; linarith
    have hla : l * (a + b) = a := by rw [hl]; exact div_mul_cancel₀ a hab.ne
    have hxab : x + a + b ∈ Set.Iic (0:ℝ) := by simp only [Set.mem_Iic]; linarith
    have hx' : x ∈ Set.Iic (0:ℝ) := hx
    have h1 := aux_subprop_convexOn_chord hf hxab hx' hl0 (by linarith : 0 ≤ 1 - l) (by ring)
    have h2 := aux_subprop_convexOn_chord hf hxab hx' (by linarith : 0 ≤ 1 - l) hl0 (by ring)
    have e1 : l * (x + a + b) + (1 - l) * x = x + a := by linear_combination hla
    have e2 : (1 - l) * (x + a + b) + l * x = x + b := by linear_combination -hla
    rw [e1] at h1
    rw [e2] at h2
    linarith

/-- (Internal helper, not a book item.) **If `B ≤ D σ` and
`D σ + D τ ≤ 2 * D ((σ + τ) / 2)` for all `σ, τ ∈ [0, 1]`, and `0 ≤ D 0`, `0 ≤ D 1`, then
`0 ≤ D σ` for every `σ ∈ [0, 1]`.** -/
theorem aux_subprop_nonneg_of_midpoint_concave {D : ℝ → ℝ} {B : ℝ}
    (hB : ∀ σ, 0 ≤ σ → σ ≤ 1 → B ≤ D σ)
    (hmid : ∀ σ τ, 0 ≤ σ → σ ≤ 1 → 0 ≤ τ → τ ≤ 1 → D σ + D τ ≤ 2 * D ((σ + τ) / 2))
    (h0 : 0 ≤ D 0) (h1 : 0 ≤ D 1) : ∀ σ, 0 ≤ σ → σ ≤ 1 → 0 ≤ D σ := by
  set S : Set ℝ := D '' Set.Icc 0 1 with hS
  have hne : S.Nonempty := ⟨D 0, 0, ⟨le_refl _, zero_le_one⟩, rfl⟩
  have hbdd : BddBelow S := ⟨B, by rintro _ ⟨σ, ⟨h0σ, h1σ⟩, rfl⟩; exact hB σ h0σ h1σ⟩
  have hinf : ∀ σ, 0 ≤ σ → σ ≤ 1 → sInf S ≤ D σ := fun σ h0σ h1σ =>
    csInf_le hbdd ⟨σ, ⟨h0σ, h1σ⟩, rfl⟩
  by_cases hm : 0 ≤ sInf S
  · exact fun σ h0σ h1σ => hm.trans (hinf σ h0σ h1σ)
  · push Not at hm
    exfalso
    obtain ⟨_, ⟨τ, ⟨hτ0, hτ1⟩, rfl⟩, hτ⟩ := exists_lt_of_csInf_lt hne
      (by linarith : sInf S < sInf S / 2)
    set h := min τ (1 - τ) with hh
    have hh0 : 0 ≤ h := le_min hτ0 (by linarith)
    have hhτ : h ≤ τ := min_le_left _ _
    have hh1 : h ≤ 1 - τ := min_le_right _ _
    have hm2 := hmid (τ - h) (τ + h) (by linarith) (by linarith) (by linarith) (by linarith)
    rw [show (τ - h + (τ + h)) / 2 = τ by ring] at hm2
    have hA := hinf (τ - h) (by linarith) (by linarith)
    have hC := hinf (τ + h) (by linarith) (by linarith)
    rcases min_choice τ (1 - τ) with he | he
    · rw [← hh] at he
      rw [he, sub_self] at hm2 hA
      rw [he] at hC
      linarith
    · rw [← hh] at he
      rw [he, show τ + (1 - τ) = 1 by ring] at hm2 hC
      rw [he] at hA
      linarith

/-- (Internal helper, not a book item.) **On a convex `s ⊆ ℝ`, a function `f` with
`f ((x + y) / 2) ≤ (f x + f y) / 2` for all `x, y ∈ s`, monotone on `s`, is convex on `s`.** -/
theorem aux_subprop_convexOn_of_midpoint_of_monotoneOn {f : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hmid : ∀ x ∈ s, ∀ y ∈ s, f ((x + y) / 2) ≤ (f x + f y) / 2)
    (hmono : MonotoneOn f s) : ConvexOn ℝ s f := by
  refine ⟨hs, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  set z : ℝ → ℝ := fun σ => (1 - σ) * x + σ * y with hz
  have hzs : ∀ σ, 0 ≤ σ → σ ≤ 1 → z σ ∈ s := fun σ h0 h1 => by
    have := hs hx hy (by linarith : 0 ≤ 1 - σ) h0 (by ring)
    simpa only [smul_eq_mul] using this
  set D : ℝ → ℝ := fun σ => (1 - σ) * f x + σ * f y - f (z σ) with hD
  have hmax : max x y ∈ s := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; exact hy
    · rw [max_eq_left h]; exact hx
  have hzle : ∀ σ, 0 ≤ σ → σ ≤ 1 → z σ ≤ max x y := fun σ h0 h1 => by
    simp only [hz]
    have := le_max_left x y
    have := le_max_right x y
    nlinarith
  have hB : ∀ σ, 0 ≤ σ → σ ≤ 1 → min (f x) (f y) - f (max x y) ≤ D σ := fun σ h0 h1 => by
    have hf := hmono (hzs σ h0 h1) hmax (hzle σ h0 h1)
    have := min_le_left (f x) (f y)
    have := min_le_right (f x) (f y)
    simp only [hD]
    nlinarith
  have hmidD : ∀ σ τ, 0 ≤ σ → σ ≤ 1 → 0 ≤ τ → τ ≤ 1 →
      D σ + D τ ≤ 2 * D ((σ + τ) / 2) := fun σ τ h0σ h1σ h0τ h1τ => by
    have hm := hmid (z σ) (hzs σ h0σ h1σ) (z τ) (hzs τ h0τ h1τ)
    have hzm : (z σ + z τ) / 2 = z ((σ + τ) / 2) := by simp only [hz]; ring
    rw [hzm] at hm
    simp only [hD]
    linarith
  have hD0 : 0 ≤ D 0 := by simp [hD, hz]
  have hD1 : 0 ≤ D 1 := by simp [hD, hz]
  have := aux_subprop_nonneg_of_midpoint_concave hB hmidD hD0 hD1 b hb (by linarith)
  have ha' : a = 1 - b := by linarith
  simp only [hD, hz] at this
  rw [ha']
  linarith

/-- (Internal helper, not a book item.) **For `t ≤ 0`, the coercion to `ℝ` of
`Set.projIcc 0 1 zero_le_one (Real.exp t)` is `Real.exp t`.** -/
theorem aux_subprop_coe_projIcc_exp {t : ℝ} (ht : t ≤ 0) :
    ((Set.projIcc (0:ℝ) 1 zero_le_one (Real.exp t) : unitInterval) : ℝ) = Real.exp t := by
  rw [Set.projIcc_of_mem _ ⟨(Real.exp_pos t).le, Real.exp_le_one_iff.mpr ht⟩]

/-- (Internal helper, not a book item.) **For `s, t ≤ 0`, `Set.projIcc 0 1 zero_le_one` sends
`Real.exp (s + t)` to the product of its values at `Real.exp s` and `Real.exp t`.** -/
theorem aux_subprop_projIcc_exp_add {s t : ℝ} (hs : s ≤ 0) (ht : t ≤ 0) :
    (Set.projIcc (0:ℝ) 1 zero_le_one (Real.exp (s + t)) : unitInterval) =
      Set.projIcc (0:ℝ) 1 zero_le_one (Real.exp s) *
        Set.projIcc (0:ℝ) 1 zero_le_one (Real.exp t) := by
  apply Subtype.ext
  rw [Set.Icc.coe_mul, aux_subprop_coe_projIcc_exp (add_nonpos hs ht),
    aux_subprop_coe_projIcc_exp hs, aux_subprop_coe_projIcc_exp ht, Real.exp_add]

/-- (Internal helper, not a book item.) **For `0 < p`,
`Set.projIcc 0 1 zero_le_one (Real.exp (Real.log p)) = p`.** -/
theorem aux_subprop_projIcc_exp_log (p : unitInterval) (hp : 0 < (p : ℝ)) :
    (Set.projIcc (0:ℝ) 1 zero_le_one (Real.exp (Real.log p)) : unitInterval) = p := by
  rw [Real.exp_log hp, Set.projIcc_val]

/-- **Subproportionality holds if and only if `log π` is a convex function of `log p`, for a
weighting function positive and monotone at the positive probabilities** (catalogue item
`KT79-14(36)`) — our corrected self-set target, paired with the book-literal record
`KT79-14(36)-book`.

The printed text this renders is named at one host: the entry `KT79-14(36)` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `— (conclusion) —` row, which points at the
row of `KT79-14(36)-book` that transcribes it (CLAUDE.md §2.10, the durable-prose contract,
rule 1).

**The added conditions, stated openly:** `hpos : ∀ p : unitInterval, 0 < (p : ℝ) → 0 < π p` and
`hmono : MonotoneOn π {p | 0 < (p : ℝ)}`, which the printed sentence does not carry. Their rows
are the `hpos` and `hmono` rows of the entry `KT79-14(36)`, each `BOOK-ISSUE`, with the
counterexample that makes it load-bearing.

**The elections this statement makes are disclosed in full at that entry**, at its
`— (conclusion) —` row. Written out in full: *log π is a convex function of log p* is
`ConvexOn ℝ (Set.Iic 0)` of `t ↦ log π(exp t)` — the natural logarithm, convexity weak, on the
logarithms `t ≤ 0` of the probabilities `0 < p ≤ 1`; *subproportionality* is
`Subproportionality`, whose elections are disclosed at the entry `KT79-14`. The readings not taken
are separated from this one by the instances written at that row. -/
theorem subproportionality_iff_convexOn_log_log (π : unitInterval → ℝ)
    (hpos : ∀ p : unitInterval, 0 < (p : ℝ) → 0 < π p)
    (hmono : MonotoneOn π {p | 0 < (p : ℝ)}) :
    Subproportionality π ↔
      ConvexOn ℝ (Set.Iic 0)
        (fun t : ℝ => Real.log (π (Set.projIcc 0 1 zero_le_one (Real.exp t)))) := by
  set f : ℝ → ℝ := fun t : ℝ => Real.log (π (Set.projIcc 0 1 zero_le_one (Real.exp t)))
    with hf
  have hepos : ∀ t : ℝ, t ≤ 0 →
      0 < ((Set.projIcc (0:ℝ) 1 zero_le_one (Real.exp t) : unitInterval) : ℝ) := fun t ht => by
    rw [aux_subprop_coe_projIcc_exp ht]; exact Real.exp_pos t
  have hπe : ∀ t : ℝ, t ≤ 0 → 0 < π (Set.projIcc (0:ℝ) 1 zero_le_one (Real.exp t)) :=
    fun t ht => hpos _ (hepos t ht)
  constructor
  · intro hS
    apply aux_subprop_convexOn_of_midpoint_of_monotoneOn (convex_Iic 0)
    · intro u hu w hw
      simp only [Set.mem_Iic] at hu hw
      set M := max u w with hM
      set m := min u w with hm
      have hM0 : M ≤ 0 := max_le hu hw
      have hm0 : m ≤ 0 := min_le_of_left_le hu
      have hmM : m ≤ M := min_le_max
      set h := (m - M) / 2 with hh
      have hh0 : h ≤ 0 := by rw [hh]; linarith
      have hsum : m + M = u + w := min_add_max u w
      have hmid1 : M + h = (u + w) / 2 := by rw [hh]; linarith
      have hmid2 : (u + w) / 2 + h = m := by rw [hh]; linarith
      have key := hS (Set.projIcc 0 1 zero_le_one (Real.exp M))
        (Set.projIcc 0 1 zero_le_one (Real.exp h)) (Set.projIcc 0 1 zero_le_one (Real.exp h))
        (hepos M hM0) (hepos h hh0) (hepos h hh0)
      rw [← aux_subprop_projIcc_exp_add hM0 hh0,
        ← aux_subprop_projIcc_exp_add (add_nonpos hM0 hh0) hh0, hmid1, hmid2] at key
      have hpM := hπe M hM0
      have hpmid := hπe ((u + w) / 2) (by linarith)
      have hpm := hπe m hm0
      rw [div_le_div_iff₀ hpM hpmid] at key
      have hlog := Real.log_le_log (mul_pos hpmid hpmid) key
      rw [Real.log_mul hpmid.ne' hpmid.ne', Real.log_mul hpm.ne' hpM.ne'] at hlog
      have hfu : f m + f M = f u + f w := by
        simp only [hm, hM]
        rcases le_total u w with huw | huw
        · rw [min_eq_left huw, max_eq_right huw]
        · rw [min_eq_right huw, max_eq_left huw, add_comm]
      simp only [hf] at hfu ⊢
      linarith
    · intro s hs t ht hst
      simp only [Set.mem_Iic] at hs ht
      simp only [hf]
      apply Real.log_le_log (hπe s hs)
      apply hmono (hepos s hs) (hepos t ht)
      exact Set.monotone_projIcc _ (Real.exp_le_exp.mpr hst)
  · intro hconv p q r hp hq hr
    have hlp := Real.log_nonpos (unitInterval.nonneg p) (unitInterval.le_one p)
    have hlq := Real.log_nonpos (unitInterval.nonneg q) (unitInterval.le_one q)
    have hlr := Real.log_nonpos (unitInterval.nonneg r) (unitInterval.le_one r)
    have hW := aux_subprop_convexOn_Iic_add_add hconv hlp hlq hlr
    have e1 : (Set.projIcc (0:ℝ) 1 zero_le_one (Real.exp (Real.log p + Real.log q)) :
        unitInterval) = p * q := by
      rw [aux_subprop_projIcc_exp_add hlp hlq, aux_subprop_projIcc_exp_log p hp,
        aux_subprop_projIcc_exp_log q hq]
    have e2 : (Set.projIcc (0:ℝ) 1 zero_le_one (Real.exp (Real.log p + Real.log r)) :
        unitInterval) = p * r := by
      rw [aux_subprop_projIcc_exp_add hlp hlr, aux_subprop_projIcc_exp_log p hp,
        aux_subprop_projIcc_exp_log r hr]
    have e3 : (Set.projIcc (0:ℝ) 1 zero_le_one
        (Real.exp (Real.log p + Real.log q + Real.log r)) : unitInterval) = p * q * r := by
      rw [aux_subprop_projIcc_exp_add (add_nonpos hlp hlq) hlr, e1,
        aux_subprop_projIcc_exp_log r hr]
    simp only [hf] at hW
    rw [e1, e2, e3, aux_subprop_projIcc_exp_log p hp] at hW
    have hpq : 0 < ((p * q : unitInterval) : ℝ) := by rw [Set.Icc.coe_mul]; positivity
    have hpr : 0 < ((p * r : unitInterval) : ℝ) := by rw [Set.Icc.coe_mul]; positivity
    have hpqr : 0 < ((p * q * r : unitInterval) : ℝ) := by
      rw [Set.Icc.coe_mul, Set.Icc.coe_mul]; positivity
    have h1 := hpos p hp
    have h2 := hpos _ hpq
    have h3 := hpos _ hpr
    have h4 := hpos _ hpqr
    rw [← Real.log_mul h2.ne' h3.ne', ← Real.log_mul h1.ne' h4.ne'] at hW
    have := (Real.log_le_log_iff (mul_pos h2 h3) (mul_pos h1 h4)).mp hW
    rw [div_le_div_iff₀ h1 h3]
    linarith

set_option linter.style.longLine false in
/-! ### The printed sentence on subproportionality and `log π` — the book-literal record `KT79-14(36)-book`

RECORD-SHAPE: NO DECLARATION — the paper defines no "convex function" at this object type; nothing is registered under this ID.

The printed sentence is transcribed, with its page, in the ledger entry `KT79-14(36)-book`
(`ledger/paper-reference/KahnemanTversky1979.md`), which also carries the vocabulary test that
puts this record in the declaration-free shape of `ledger/book-reference/_format.md`'s
*undetermined-content* exception — trigger B. The theorem above is the corrected self-set target
paired with that record.
-/

/-! ### Overweighting, subproportionality and subadditivity -/

/-- (Internal helper, not a book item.) **With `π 1 = 1` and subproportionality, for
`0 < x`, `0 < y` and `0 < π y`: `π x * π y ≤ π (x * y)`.** -/
theorem aux_subprop_mul_le {π : unitInterval → ℝ} (h1 : π 1 = 1)
    (hS : Subproportionality π) {x y : unitInterval} (hx : 0 < (x : ℝ)) (hy : 0 < (y : ℝ))
    (hπy : 0 < π y) : π x * π y ≤ π (x * y) := by
  have := hS 1 x y (by simp) hx hy
  rw [one_mul, one_mul, h1, div_one, le_div_iff₀ hπy] at this
  exact this

/-- (Internal helper, not a book item.) **With `π` monotone on `Set.Ioo 0 1`, `π 1 = 1` and
subproportionality, if some `p` with `0 < p < 1` has `p < π p`, then `0 < π z` at every
`z` with `0 < z`.** -/
theorem aux_subprop_pos {π : unitInterval → ℝ}
    (hmono : MonotoneOn π (Set.Ioo 0 1)) (h1 : π 1 = 1) (hS : Subproportionality π)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hpp : (p : ℝ) < π p)
    (z : unitInterval) (hz : 0 < (z : ℝ)) : 0 < π z := by
  have hπp : 0 < π p := hp0.trans hpp
  have hpIoo : p ∈ Set.Ioo (0 : unitInterval) 1 := ⟨hp0, hp1⟩
  have base : ∀ z : unitInterval, (p : ℝ) ≤ z → 0 < π z := fun z hz => by
    rcases eq_or_lt_of_le (unitInterval.le_one z) with h | h
    · have : z = 1 := Subtype.ext h
      rw [this, h1]; exact one_pos
    · exact hπp.trans_le (hmono hpIoo ⟨hp0.trans_le hz, h⟩ hz)
  have key : ∀ n : ℕ, ∀ z : unitInterval, (p : ℝ) ^ (n + 1) ≤ z → 0 < π z := by
    intro n
    induction n with
    | zero => intro z hz; exact base z (by simpa using hz)
    | succ n ih =>
      intro z hz
      by_cases hzp : (p : ℝ) ≤ z
      · exact base z hzp
      · push Not at hzp
        have hpn : 0 < (p : ℝ) ^ (n + 1) := pow_pos hp0 _
        have hz0 : 0 < (z : ℝ) := by
          have : 0 < (p : ℝ) ^ (n + 1 + 1) := pow_pos hp0 _
          linarith
        let w : unitInterval := ⟨(z : ℝ) / p, (div_pos hz0 hp0).le,
          (div_le_one hp0).mpr hzp.le⟩
        have hw : (w : ℝ) = (z : ℝ) / p := rfl
        have hwge : (p : ℝ) ^ (n + 1) ≤ w := by
          rw [hw, le_div_iff₀ hp0, ← pow_succ]; exact hz
        have hpw : p * w = z := by
          apply Subtype.ext
          rw [Set.Icc.coe_mul, hw]
          field_simp
        have hπw := ih w hwge
        have hsup := aux_subprop_mul_le h1 hS hp0 (hpn.trans_le hwge) hπw
        rw [hpw] at hsup
        exact lt_of_lt_of_le (mul_pos hπp hπw) hsup
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hz hp1
  refine key n z ?_
  have : (p : ℝ) ^ (n + 1) ≤ (p : ℝ) ^ n := pow_le_pow_of_le_one hp0.le hp1.le (Nat.le_succ n)
  linarith

/-- (Internal helper, not a book item.) **For `f` convex on `Set.Iic 0` with `f 0 = 0`, and
`s < 0`, `s < f s`, `u < 0`: `f s + u < f (s + u)`.** -/
theorem aux_subprop_convexOn_Iic_add_lt {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Iic 0) f)
    (hf0 : f 0 = 0) {s u : ℝ} (hs : s < 0) (hfs : s < f s) (hu : u < 0) :
    f s + u < f (s + u) := by
  have hsu : s + u < 0 := by linarith
  set l : ℝ := s / (s + u) with hl
  have hl0 : 0 ≤ l := div_nonneg_of_nonpos hs.le hsu.le
  have hl1 : l ≤ 1 := by rw [hl, div_le_one_of_neg hsu]; linarith
  have hla : l * (s + u) = s := by rw [hl]; exact div_mul_cancel₀ s hsu.ne
  have hmem : s + u ∈ Set.Iic (0:ℝ) := by simp only [Set.mem_Iic]; linarith
  have hmem0 : (0:ℝ) ∈ Set.Iic (0:ℝ) := Set.mem_Iic.mpr le_rfl
  have hc := aux_subprop_convexOn_chord hf hmem hmem0 hl0 (by linarith : 0 ≤ 1 - l) (by ring)
  rw [mul_zero, add_zero, hla, hf0, mul_zero, add_zero] at hc
  have hmul : f s * (s + u) ≥ l * f (s + u) * (s + u) := by nlinarith
  have hmul' : l * f (s + u) * (s + u) = s * f (s + u) := by
    rw [mul_comm l, mul_assoc, hla]; ring
  rw [hmul'] at hmul
  by_contra hcon
  push Not at hcon
  nlinarith [mul_le_mul_of_nonpos_left hcon hs.le, mul_pos (neg_pos.mpr hu) (sub_pos.mpr hfs)]

/-- **If `π(p) > p` and subproportionality holds, then `π(rp) > rπ(p)` for `0 < r < 1`, for a
weighting function monotone and continuous over `(0, 1)` with `π(1) = 1`** (catalogue item
`KT79-14(37)`) — our corrected self-set target, paired with the book-literal record
`KT79-14(37)-book`.

The printed text this renders is named at one host: the entry `KT79-14(37)` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `— (conclusion) —` row, which points at the
rows of `KT79-14(37)-book` that transcribe it (CLAUDE.md §2.10, the durable-prose contract,
rule 1).

**The added condition, stated openly:** `h1 : π 1 = 1`, which the printed sentences do not carry.
Its row is the `h1` row of the entry `KT79-14(37)`, `BOOK-ISSUE`, with the counterexample that
makes it load-bearing.

**The elections this statement makes are disclosed in full at that entry**, at its `hmono`, `hS`
and `— (conclusion) —` rows. Written out in full: *monotone … over (0, 1)* is
`MonotoneOn π (Set.Ioo 0 1)`, weak and non-decreasing; *subproportionality holds* is
`Subproportionality π`; the claim is asserted at each probability `p`, its premise `π(p) > p` and
its conclusion `SubadditiveOn π {p}` at that `p`. The readings not taken are separated from this
one, or entailed by it, as written at those rows. -/
theorem subadditiveOn_of_overweighted_of_subproportionality (π : unitInterval → ℝ)
    (hmono : MonotoneOn π (Set.Ioo 0 1)) (hcont : ContinuousOn π (Set.Ioo 0 1))
    (h1 : π 1 = 1) (p : unitInterval) (hp : Overweighted π p) (hS : Subproportionality π) :
    SubadditiveOn π {p} := by
  intro p' hp' r hr0 hr1
  rw [Set.mem_singleton_iff] at hp'
  subst hp'
  unfold Overweighted at hp
  rcases eq_or_lt_of_le (unitInterval.nonneg p') with h0 | h0
  · have hp0 : p' = 0 := Subtype.ext h0.symm
    subst hp0
    rw [mul_zero]
    have : (0 : ℝ) < π 0 := by simpa using hp
    exact mul_lt_of_lt_one_left this hr1
  rcases eq_or_lt_of_le (unitInterval.le_one p') with h1' | h1'
  · have hp1 : p' = 1 := Subtype.ext h1'
    subst hp1
    rw [h1] at hp
    simp at hp
  have hposz := aux_subprop_pos hmono h1 hS h0 h1' hp
  have hle1 : ∀ x : unitInterval, 0 < (x : ℝ) → (x : ℝ) < 1 → π x ≤ 1 := fun x hx0 hx1 => by
    have hπx := hposz x hx0
    have hsup := aux_subprop_mul_le h1 hS hx0 hx0 hπx
    have hxx0 : 0 < ((x * x : unitInterval) : ℝ) := by rw [Set.Icc.coe_mul]; positivity
    have hxxle : x * x ≤ x := unitInterval.mul_le_left
    have hm := hmono ⟨hxx0, (hxxle.trans_lt (show x < 1 from hx1))⟩ ⟨hx0, hx1⟩ hxxle
    nlinarith
  have hmono' : MonotoneOn π {p | 0 < (p : ℝ)} := by
    intro a ha b hb hab
    simp only [Set.mem_setOf_eq] at ha hb
    rcases eq_or_lt_of_le (unitInterval.le_one b) with hb1 | hb1
    · have : b = 1 := Subtype.ext hb1
      subst this
      rw [h1]
      rcases eq_or_lt_of_le (unitInterval.le_one a) with ha1 | ha1
      · have : a = 1 := Subtype.ext ha1
        subst this
        rw [h1]
      · exact hle1 a ha ha1
    · exact hmono ⟨ha, (show a < 1 from (lt_of_le_of_lt (show (a:ℝ) ≤ b from hab) hb1))⟩
        ⟨hb, hb1⟩ hab
  have hconv := (subproportionality_iff_convexOn_log_log π hposz hmono').mp hS
  set f : ℝ → ℝ := fun t : ℝ => Real.log (π (Set.projIcc 0 1 zero_le_one (Real.exp t)))
    with hf
  have hf0 : f 0 = 0 := by
    have he1 : (Set.projIcc (0:ℝ) 1 zero_le_one (Real.exp 0) : unitInterval) = 1 := by
      apply Subtype.ext
      rw [aux_subprop_coe_projIcc_exp le_rfl, Real.exp_zero]
      rfl
    simp only [hf]
    rw [he1, h1, Real.log_one]
  have hlp : Real.log p' < 0 := Real.log_neg h0 h1'
  have hlr : Real.log r < 0 := Real.log_neg hr0 hr1
  have hπp := hposz p' h0
  have hfs : Real.log p' < f (Real.log p') := by
    simp only [hf]
    rw [aux_subprop_projIcc_exp_log p' h0]
    exact Real.log_lt_log h0 hp
  have hgain := aux_subprop_convexOn_Iic_add_lt hconv hf0 hlp hfs hlr
  simp only [hf] at hgain
  rw [aux_subprop_projIcc_exp_add hlp.le hlr.le, aux_subprop_projIcc_exp_log p' h0,
    aux_subprop_projIcc_exp_log r hr0] at hgain
  have hpr0 : 0 < ((p' * r : unitInterval) : ℝ) := by rw [Set.Icc.coe_mul]; positivity
  have hπpr := hposz _ hpr0
  rw [← Real.log_mul hπp.ne' hr0.ne'] at hgain
  have := (Real.log_lt_log_iff (mul_pos hπp hr0) hπpr).mp hgain
  rw [mul_comm r p']
  linarith

set_option linter.style.longLine false in
/-! ### The printed sentences on overweighting, subproportionality and subadditivity — the book-literal record `KT79-14(37)-book`

RECORD-SHAPE: NO DECLARATION — the paper defines no "monotone" at this object type; nothing is registered under this ID.

The printed sentences are transcribed, with their page, in the ledger entry `KT79-14(37)-book`
(`ledger/paper-reference/KahnemanTversky1979.md`), which also carries the vocabulary test that
puts this record in the declaration-free shape of `ledger/book-reference/_format.md`'s
*undetermined-content* exception — trigger B. The theorem above is the corrected self-set target
paired with that record.
-/

/-! ### The shape of the weighting function -/

/-- (Internal helper, not a book item.) **`n ↦ 1 / (n + 2)` tends to `0` along `ℕ`.** -/
theorem aux_subprop_tendsto_one_div_add_two :
    Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
  have := (Filter.tendsto_add_atTop_iff_nat (f := fun n : ℕ => 1 / ((n : ℝ) + 1)) 1).mpr
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine this.congr ?_
  intro n; push_cast; ring_nf

/-- **Overweighting and subadditivity for small values of `p`, subcertainty and
subproportionality, of a weighting function with `π(0) = 0` and `π(1) = 1` that is affine inside
`(0, 1)`, entail that it is regressive with respect to `p` and discontinuous at `0` and at `1`**
(catalogue item `KT79-14(63)`) — our corrected self-set target, paired with the book-literal
record `KT79-14(63)-book`.

The printed text this renders is named at one host: the entry `KT79-14(63)` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `— (conclusion) —` row, which points at the
row of `KT79-14(63)-book` that transcribes it (CLAUDE.md §2.10, the durable-prose contract,
rule 1).

**The added condition, stated openly:**
`haff : ∃ a b : ℝ, ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 → π p = a + b * p`, which the
printed sentence does not carry. Its row is the `haff` row of the entry `KT79-14(63)`,
`BOOK-ISSUE`, with the counterexample that makes it load-bearing.

**The elections this statement makes are disclosed in full at that entry**, at its `hP2`, `hP3`,
`hP4`, `h0` and `— (conclusion) —` rows. Written out in full: the claim is asserted of every
weighting function; *subadditivity for small values of p* is subadditivity at every `p` with
`0 < p < ε`, for some real `ε > 0` (precedent key `P-185` of
`ledger/book-reference/_precedents.md`); *for small values of p* reaches overweighting and
subadditivity alone, not subcertainty and subproportionality; *where π(0) = 0 and π(1) = 1* is the
premises `h0` and `h1`; *relatively shallow in the open interval* is `Regressive π`; *changes
abruptly near the end-points* is `¬ ContinuousAt π 0 ∧ ¬ ContinuousAt π 1`. The readings not taken
are separated from this one by the instances written at those rows. -/
theorem regressive_not_continuousAt_endpoints_of_affine (π : unitInterval → ℝ)
    (hP1 : SmallProbabilitiesOverweighted π)
    (hP2 : ∃ ε : ℝ, 0 < ε ∧ SubadditiveOn π {p | 0 < (p : ℝ) ∧ (p : ℝ) < ε})
    (hP3 : Subcertainty π) (hP4 : Subproportionality π) (h0 : π 0 = 0) (h1 : π 1 = 1)
    (haff : ∃ a b : ℝ, ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 → π p = a + b * p) :
    Regressive π ∧ ¬ ContinuousAt π 0 ∧ ¬ ContinuousAt π 1 := by
  obtain ⟨a, b, hab⟩ := haff
  obtain ⟨ε, hε, hOW⟩ := hP1
  have hA1 : 2 * a + b < 1 := by
    let h : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have hh : ((h : unitInterval) : ℝ) = 1 / 2 := rfl
    have hs : ((unitInterval.symm h : unitInterval) : ℝ) = 1 / 2 := by
      rw [unitInterval.coe_symm_eq, hh]; norm_num
    have hsub := hP3 h (by rw [hh]; norm_num) (by rw [hh]; norm_num)
    rw [hab h (by rw [hh]; norm_num) (by rw [hh]; norm_num),
      hab (unitInterval.symm h) (by rw [hs]; norm_num) (by rw [hs]; norm_num), hh, hs] at hsub
    linarith
  have hA2 : 0 < a := by
    set t₀ : ℝ := min ε (1 / 2) / 2 with ht₀
    have hm0 : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
    have hm1 : min ε (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have hmε : min ε (1 / 2) ≤ ε := min_le_left _ _
    have ht0 : 0 < t₀ := by rw [ht₀]; linarith
    have ht1 : t₀ < 1 / 2 := by rw [ht₀]; linarith
    have htε : t₀ < ε := by rw [ht₀]; linarith
    let t : unitInterval := ⟨t₀, ht0.le, by linarith⟩
    have htt : ((t : unitInterval) : ℝ) = t₀ := rfl
    have hov := hOW t (by rw [htt]; exact ht0) (by rw [htt]; exact htε)
    unfold Overweighted at hov
    rw [hab t (by rw [htt]; exact ht0) (by rw [htt]; linarith), htt] at hov
    nlinarith
  have hb1 : b < 1 := by linarith
  have hab1 : a + b < 1 := by linarith
  have h2 := aux_subprop_tendsto_one_div_add_two
  have hI : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 2) ∧ 1 / ((n : ℝ) + 2) < 1 := fun n =>
    ⟨by positivity, by
      rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p q hp hpq hq
    rw [hab q (hp.trans hpq) hq, hab p hp (hpq.trans hq)]
    have hslope := mul_lt_of_lt_one_left (sub_pos.mpr hpq) hb1
    linarith
  · intro hc
    let x : ℕ → unitInterval := fun n => ⟨1 / ((n : ℝ) + 2), (hI n).1.le, (hI n).2.le⟩
    have hx : Filter.Tendsto x Filter.atTop (nhds 0) := by
      rw [tendsto_subtype_rng]
      exact h2
    have hlim : Filter.Tendsto (fun n => π (x n)) Filter.atTop (nhds a) := by
      have hconv := (h2.const_mul b).const_add a
      rw [mul_zero, add_zero] at hconv
      refine hconv.congr ?_
      intro n
      exact (hab (x n) (hI n).1 (hI n).2).symm
    have heq := tendsto_nhds_unique hlim (hc.tendsto.comp hx)
    rw [h0] at heq
    linarith
  · intro hc
    let x : ℕ → unitInterval := fun n => ⟨1 - 1 / ((n : ℝ) + 2), by linarith [(hI n).2], by
      linarith [(hI n).1]⟩
    have hx : Filter.Tendsto x Filter.atTop (nhds 1) := by
      rw [tendsto_subtype_rng]
      have := h2.const_sub (1 : ℝ)
      rw [sub_zero] at this
      exact this
    have hlim : Filter.Tendsto (fun n => π (x n)) Filter.atTop (nhds (a + b)) := by
      have hconv := ((h2.const_sub (1 : ℝ)).const_mul b).const_add a
      rw [sub_zero, mul_one] at hconv
      refine hconv.congr ?_
      intro n
      exact (hab (x n) (by change (0:ℝ) < 1 - 1 / ((n : ℝ) + 2); linarith [(hI n).2])
        (by change 1 - 1 / ((n : ℝ) + 2) < (1:ℝ); linarith [(hI n).1])).symm
    have heq := tendsto_nhds_unique hlim (hc.tendsto.comp hx)
    rw [h1] at heq
    linarith

set_option linter.style.longLine false in
/-! ### The printed sentence on the shape of the weighting function — the book-literal record `KT79-14(63)-book`

RECORD-SHAPE: NO DECLARATION — the paper defines no "relatively shallow" at this object type; nothing is registered under this ID.

The printed sentence is transcribed, with its page, in the ledger entry `KT79-14(63)-book`
(`ledger/paper-reference/KahnemanTversky1979.md`), which also carries the vocabulary test that
puts this record in the declaration-free shape of `ledger/book-reference/_format.md`'s
*undetermined-content* exception — trigger B. The theorem above is the corrected self-set target
paired with that record.
-/

end Papers.KahnemanTversky1979
