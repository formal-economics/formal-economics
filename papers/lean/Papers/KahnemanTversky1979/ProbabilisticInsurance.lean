/-
Kahneman & Tversky (1979), "Prospect Theory: An Analysis of Decision under Risk" — full
reference in `papers/README.md`. Section 2 ("Critique"), printed pp. 269–270: probabilistic
insurance under expected utility theory (catalogue item `KT79-06`). Section 4 ("Discussion"),
subsection *Risk Attitudes*, printed p. 285: regular insurance over probabilistic insurance under
prospect theory (catalogue item `KT79-17`).
-/

import Papers.KahnemanTversky1979.Evaluation
import Papers.KahnemanTversky1979.Overweighting
import Papers.KahnemanTversky1979.WeightingFunction
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic

namespace Papers.KahnemanTversky1979

/-- (Internal helper, not a book item.) **If `p * a + (1 - p) * b = c`, then
`(1 - r) * p * a + r * p * c + (1 - p) * d - c = (1 - p) * (d - (r * c + (1 - r) * b))`.** -/
theorem aux_probabilisticInsurance_identity (a b c d p r : ℝ)
    (h : p * a + (1 - p) * b = c) :
    (1 - r) * p * a + r * p * c + (1 - p) * d - c =
      (1 - p) * (d - (r * c + (1 - r) * b)) := by
  linear_combination (1 - r) * h

/-- (Internal helper, not a book item.) **If `u` is strictly concave on `ℝ`, `y ≠ 0` and
`0 < r < 1`, then `r * u (w - y) + (1 - r) * u w < u (w - r * y)`.** -/
theorem aux_strictConcaveOn_premium_chord (u : ℝ → ℝ) (hu : StrictConcaveOn ℝ Set.univ u)
    (w y r : ℝ) (hy : y ≠ 0) (hr₀ : 0 < r) (hr₁ : r < 1) :
    r * u (w - y) + (1 - r) * u w < u (w - r * y) := by
  have hne : w - y ≠ w := fun hw => hy (sub_eq_self.mp hw)
  have key := hu.2 (Set.mem_univ (w - y)) (Set.mem_univ w) hne hr₀ (sub_pos.mpr hr₁) (by ring)
  simp only [smul_eq_mul] at key
  rw [show r * (w - y) + (1 - r) * w = w - r * y by ring] at key
  exact key

/-- **Probabilistic insurance over regular insurance, for a strictly concave `u` and `p ≠ 1`**
(catalogue item `KT79-06`) — **our corrected self-set target**, paired with the book-literal
record `KT79-06-book`, which registers the printed sentences untouched, `BOOK-ISSUE`.

The printed sentences this renders are transcribed at one host: the entry `KT79-06-book` of
`ledger/paper-reference/KahnemanTversky1979.md`, its row **[B1]** (CLAUDE.md §2.10, the
durable-prose contract, rule 1).

**The added condition, stated openly:** `hp_ne_one : p ≠ 1`, which the printed sentences do not
carry. Its row is the `hp_ne_one` row of the entry `KT79-06`, `BOOK-ISSUE`, with the
counterexample that makes it load-bearing.

**The elections this statement makes are disclosed in full at the entry `KT79-06` of
`ledger/paper-reference/KahnemanTversky1979.md`** — its `u` row, filed under precedent key `P-51`
of `ledger/book-reference/_precedents.md`, and its `hu` row, filed under `P-52`. Written out in
full: the domain of `u` is typed `ℝ`, amounts of money; and the printed *concave* is strict
concavity on `ℝ`. The readings not taken — an interval of `ℝ` and tenet (ii)'s final states for
the domain of `u`, and *concave* read weakly or as tenet (iii)'s `RiskAversion` — are separated
from this one by the instances written at those rows. -/
theorem probabilisticInsurance_superior (u : ℝ → ℝ) (hu : StrictConcaveOn ℝ Set.univ u)
    (w x y p r : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hry : r * y < y) (hrp : (1 - r) * p < p) (hp_ne_one : p ≠ 1)
    (h : p * u (w - x) + (1 - p) * u w = u (w - y)) :
    (1 - r) * p * u (w - x) + r * p * u (w - y) + (1 - p) * u (w - r * y) > u (w - y) := by
  have hy : y ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hry
    exact lt_irrefl 0 hry
  have hp : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp₁ hp_ne_one)
  have hchord := aux_strictConcaveOn_premium_chord u hu w y r hy hr₀ hr₁
  have hid := aux_probabilisticInsurance_identity (u (w - x)) (u w) (u (w - y))
    (u (w - r * y)) p r h
  rw [gt_iff_lt, ← sub_pos, hid]
  exact mul_pos hp (sub_pos.mpr hchord)

set_option linter.style.longLine false in
/-!
### The printed sentences on probabilistic insurance — the book-literal record `KT79-06-book`

RECORD-SHAPE: NO DECLARATION — the paper defines no "superior" at this object type; nothing is registered under this ID.

The printed sentences are transcribed, with their page, in the ledger entry `KT79-06-book`
(`ledger/paper-reference/KahnemanTversky1979.md`), which also carries the vocabulary test that
puts this record in the declaration-free shape of `ledger/book-reference/_format.md`'s
*undetermined-content* exception — trigger B. The theorem above is the corrected self-set target
paired with that record.
-/

/-! ### Regular insurance over probabilistic insurance under prospect theory -/

/-- **The probabilistic insurance `(−x, p/2; −y, p/2; −y/2, 1 − p)`** (catalogue item
`KT79-17`).

The printed prospect this renders is named at one host: the entry `KT79-17` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Prospect.probabilisticInsurance`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
noncomputable def Prospect.probabilisticInsurance (x y : ℝ) (p : unitInterval) : Prospect ℝ where
  pairs := {(-x, (p : ℝ) / 2), (-y, (p : ℝ) / 2), (-y / 2, 1 - (p : ℝ))}
  prob_nonneg := by
    have h0 := p.2.1
    have h1 := p.2.2
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro q (rfl | rfl | rfl) <;> simp only <;> linarith
  sum_prob := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton]
    ring

/-- (Internal helper, not a book item.) **If `0 < P`, `P * a = b`, `b ≤ 0`, `P / 2 ≤ q`,
`q ≤ 1 / 2` and `c ≤ b / 2`, then `c + q * (b - c) + q * (a - c) ≤ b`.** -/
theorem aux_probabilisticInsurance_pt_kernel (a b c P q : ℝ) (hP : 0 < P) (hind : P * a = b)
    (hb : b ≤ 0) (hsub : P / 2 ≤ q) (hhalf : q ≤ 1 / 2) (hc : c ≤ b / 2) :
    c + q * (b - c) + q * (a - c) ≤ b := by
  have ha : a ≤ 0 := nonpos_of_mul_nonpos_right (hind ▸ hb) hP
  have h₁ : (q - P / 2) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hsub) ha
  have h₂ : 0 ≤ (1 - 2 * q) * (b / 2 - c) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr hc)
  nlinarith

/-- (Internal helper, not a book item.) **If `0 < P`, `P ≤ 1`, `P * a = b`, `P / 2 ≤ q`,
`c ≤ b / 2` and `b ≤ c`, then `c + q * (b - c) + q * (a - c) ≤ b`.** -/
theorem aux_probabilisticInsurance_pt_kernel_of_mono (a b c P q : ℝ) (hP : 0 < P) (hP1 : P ≤ 1)
    (hind : P * a = b) (hsub : P / 2 ≤ q) (hc : c ≤ b / 2) (hbc : b ≤ c) :
    c + q * (b - c) + q * (a - c) ≤ b := by
  have hb : b ≤ 0 := by linarith
  rcases le_or_gt q (1 / 2) with hhalf | hhalf
  · exact aux_probabilisticInsurance_pt_kernel a b c P q hP hind hb hsub hhalf hc
  · have ha : a ≤ 0 := nonpos_of_mul_nonpos_right (hind ▸ hb) hP
    have h₀ : (1 - P) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hP1) ha
    have h₁ : q * (a - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have h₂ : (1 - 2 * q) * (c - b) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hbc)
    linarith

/-- (Internal helper, not a book item.) **If `v` is convex on `Set.Iic 0` and `v t < 0` at every
`t < 0`, then `v` is monotone on `Set.Iic 0`.** -/
theorem aux_probabilisticInsurance_monotoneOn_losses {v : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Iic 0) v) (hlosses : ∀ t : ℝ, t < 0 → v t < 0) :
    MonotoneOn v (Set.Iic 0) := by
  intro s _ t ht hst
  refine not_lt.mp fun hlt => ?_
  have hst' : s < t := lt_of_le_of_ne hst (by rintro rfl; exact lt_irrefl _ hlt)
  have ht0 : t ≤ 0 := Set.mem_Iic.mp ht
  have hvs : v s < 0 := hlosses s (hst'.trans_le ht0)
  have hD : 0 < v s - v t := sub_pos.mpr hlt
  set u := s - (t - s) * (-v s) / (v s - v t) with hu
  have hus : u < s := by
    have : 0 < (t - s) * (-v s) / (v s - v t) :=
      div_pos (mul_pos (sub_pos.mpr hst') (neg_pos.mpr hvs)) hD
    linarith
  have hu0 : u < 0 := hus.trans (hst'.trans_le ht0)
  have key := hconv.secant_mono_aux1 (Set.mem_Iic.mpr hu0.le) ht hus hst'
  have hsu : (s - u) * (v s - v t) = (t - s) * (-v s) := by
    rw [hu, sub_sub_cancel]
    exact div_mul_cancel₀ _ hD.ne'
  have hvu : v u < 0 := hlosses u hu0
  nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hst') hvu]

/-- **If `(−x, p)` is indifferent to `(−y)`, then `(−y)` is preferred to
`(−x, p/2; −y, p/2; −y/2, 1 − p)`, provided the probability `p` is overweighted, under `hinc`,
`hlosses`, `hsub` and `hy`** (catalogue item `KT79-17`).

The printed sentences this renders are transcribed at one host: the entry `KT79-17` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `— (conclusion) —` row; the printed proof at
its row of the binder `hpref` (CLAUDE.md §2.10, the durable-prose contract, rule 1). The rows of
`hinc`, `hlosses`, `hsub` and `hy` are the rows of those binders in that entry.

**The elections this statement makes are disclosed in full at the entry `KT79-17`** — its rows of
the binders `hpref`, `hconv`, `hlosses`, `hover`, `hext` and `hind`, the row of `hconv` filed
under precedent key `P-186`, the row of `hlosses` under `P-1111` and the row of `hpref` under
`P-81` of `ledger/book-reference/_precedents.md`. Written out in full: *the natural extension of
equation 2* gives the prospect `(−x, p/2; −y, p/2; −y/2, 1 − p)` the value
`v(−y/2) + π(p/2)[v(−y) − v(−y/2)] + π(p/2)[v(−x) − v(−y/2)]`; a prospect whose
overall value `V` is at least that of another is preferred to it, the link `hpref`; *the value
function for losses is convex* is `ConvexOn ℝ (Set.Iic 0) v`; the value of a loss is negative,
`v t < 0` at every `t < 0`; *the probability of loss is overweighted* is `Overweighted π p`; and
*indifferent* is the equality of the overall values `V`. The readings not taken are separated from
these by the instances written at those rows. The outcomes are amounts of money typed `ℝ`, under
precedent key `P-51`, as at the entry `KT79-09`'s row of the binders `(x : ℝ)`, `(y : ℝ)`. -/
theorem regularInsurance_preferred_of_indifferent
    (prefers : Prospect ℝ → Prospect ℝ → Prop) (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ)
    (v : ℝ → ℝ) (h1 : Equation1 V π v) (hsure : SureProspectsCoincide V v)
    (hpref : ∀ P Q : Prospect ℝ, V P ≥ V Q → prefers P Q)
    (hconv : ConvexOn ℝ (Set.Iic 0) v) (hinc : IncreasingNormalized π)
    (hlosses : ∀ t : ℝ, t < 0 → v t < 0) (x y : ℝ) (p : unitInterval)
    (hover : Overweighted π p)
    (hext : V (Prospect.probabilisticInsurance x y p) =
      v (-y / 2) +
        π ⟨(p : ℝ) / 2, div_nonneg p.2.1 zero_le_two, (div_le_self p.2.1 one_le_two).trans p.2.2⟩ *
          (v (-y) - v (-y / 2)) +
        π ⟨(p : ℝ) / 2, div_nonneg p.2.1 zero_le_two, (div_le_self p.2.1 one_le_two).trans p.2.2⟩ *
          (v (-x) - v (-y / 2)))
    (hind : V (Prospect.withNull (-x) (p : ℝ) p.2.1 p.2.2) = V (Prospect.sure (-y)))
    (hsub : π p / 2 ≤
      π ⟨(p : ℝ) / 2, div_nonneg p.2.1 zero_le_two, (div_le_self p.2.1 one_le_two).trans p.2.2⟩)
    (hy : 0 ≤ y) :
    prefers (Prospect.sure (-y)) (Prospect.probabilisticInsurance x y p) := by
  have hVU : V (Prospect.withNull (-x) (p : ℝ) p.2.1 p.2.2) = π p * v (-x) :=
    aux_valueFunction_value_withNull h1 (-x) (p : ℝ) p.2.1 p.2.2
  have hVR : V (Prospect.sure (-y)) = v (-y) := (hsure (-y)).2
  have hPa : π p * v (-x) = v (-y) := by rw [← hVU, ← hVR, hind]
  have hP : 0 < π p := lt_of_le_of_lt p.2.1 hover
  have hP1 : π p ≤ 1 := (hinc.1.monotone unitInterval.le_one').trans hinc.2.2.le
  have hy0 : -y ∈ Set.Iic (0 : ℝ) := Set.mem_Iic.mpr (neg_nonpos.mpr hy)
  have hmid : v (-y / 2) ≤ v (-y) / 2 := by
    have key := hconv.2 hy0 Set.self_mem_Iic
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul, mul_zero, add_zero, h1.1] at key
    rw [show (1 / 2 : ℝ) * -y = -y / 2 by ring] at key
    linarith
  have hbc : v (-y) ≤ v (-y / 2) :=
    aux_probabilisticInsurance_monotoneOn_losses hconv hlosses hy0
      (Set.mem_Iic.mpr (by linarith)) (by linarith)
  apply hpref
  rw [hVR, hext, ge_iff_le]
  exact aux_probabilisticInsurance_pt_kernel_of_mono (v (-x)) (v (-y)) (v (-y / 2)) (π p) _ hP
    hP1 hPa hsub hmid hbc

end Papers.KahnemanTversky1979
