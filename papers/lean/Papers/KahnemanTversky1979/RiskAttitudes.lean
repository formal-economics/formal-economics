/-
Kahneman & Tversky (1979), "Prospect Theory: An Analysis of Decision under Risk" — full
reference in `papers/README.md`. Section 4 ("Discussion"), subsection "Risk Attitudes", printed
p. 285: the choice between the gamble `(x, p)` and its expected value `(px)` (catalogue item
`KT79-18`, catalogue entries #44 and #64).
-/

import Papers.KahnemanTversky1979.Overweighting
import Mathlib.Analysis.Convex.Function

namespace Papers.KahnemanTversky1979

/-! ### Risk seeking and risk aversion in the choice between `(x, p)` and `(px)` -/

/-- **Risk seeking in the choice between the gamble `(x, p)` and its expected value `(px)`**
(catalogue item `KT79-18`).

The printed text this renders is transcribed at one host: the entry `KT79-18` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `RiskSeekingChoice` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**Election, disclosed** (precedent key `P-110` of `ledger/book-reference/_precedents.md`): risk
seeking in this choice is the choice of the gamble `(x, p)`, `Prospect.withNull x p`, over the
sure prospect `(px)`, `Prospect.sure (p * x)`, by the choice rule `IsProspectOfHighestValue`
(entry `KT79-09`), at the `x` and `p` of this one choice. -/
def RiskSeekingChoice (V : Prospect ℝ → ℝ) (x : ℝ) (p : unitInterval) : Prop :=
  IsProspectOfHighestValue V
    {Prospect.withNull x p p.2.1 p.2.2, Prospect.sure ((p : ℝ) * x)}
    (Prospect.withNull x p p.2.1 p.2.2)

/-- **Risk aversion in the choice between the gamble `(x, p)` and its expected value `(px)`**
(catalogue item `KT79-18`).

The printed text this renders is named at one host: the entry `KT79-18` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `RiskAverseChoice` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**Election, disclosed** (precedent key `P-110` of `ledger/book-reference/_precedents.md`): risk
aversion in this choice is the choice of the sure prospect `(px)`, `Prospect.sure (p * x)`, over
the gamble `(x, p)`, `Prospect.withNull x p`, by the choice rule `IsProspectOfHighestValue`
(entry `KT79-09`), at the `x` and `p` of this one choice. -/
def RiskAverseChoice (V : Prospect ℝ → ℝ) (x : ℝ) (p : unitInterval) : Prop :=
  IsProspectOfHighestValue V
    {Prospect.withNull x p p.2.1 p.2.2, Prospect.sure ((p : ℝ) * x)}
    (Prospect.sure ((p : ℝ) * x))

/-! ### Internal helpers: the choice between `(x, p)` and `(px)` -/

/-- (Internal helper, not a book item.) **The gamble `(x, p)` is not a sure prospect.** -/
theorem aux_riskAttitudes_withNull_ne_sure (x : ℝ) (p : unitInterval) (y : ℝ) :
    Prospect.withNull x p p.2.1 p.2.2 ≠ Prospect.sure y := by
  intro h
  have := congrArg (fun P : Prospect ℝ => Multiset.card P.pairs) h
  simp [Prospect.withNull, Prospect.sure] at this

/-- (Internal helper, not a book item.) **`RiskSeekingChoice V x p` holds iff
`V (px) < V (x, p)`.** -/
theorem aux_riskAttitudes_riskSeekingChoice_iff (V : Prospect ℝ → ℝ) (x : ℝ)
    (p : unitInterval) :
    RiskSeekingChoice V x p ↔
      V (Prospect.sure ((p : ℝ) * x)) < V (Prospect.withNull x p p.2.1 p.2.2) := by
  constructor
  · rintro ⟨-, h⟩
    exact h _ (Set.mem_insert_of_mem _ rfl) (aux_riskAttitudes_withNull_ne_sure x p _).symm
  · intro h
    refine ⟨Set.mem_insert _ _, fun P hP hne => ?_⟩
    rcases hP with rfl | hP
    · exact absurd rfl hne
    · rw [Set.mem_singleton_iff.mp hP]; exact h

/-- (Internal helper, not a book item.) **`RiskAverseChoice V x p` holds iff
`V (x, p) < V (px)`.** -/
theorem aux_riskAttitudes_riskAverseChoice_iff (V : Prospect ℝ → ℝ) (x : ℝ)
    (p : unitInterval) :
    RiskAverseChoice V x p ↔
      V (Prospect.withNull x p p.2.1 p.2.2) < V (Prospect.sure ((p : ℝ) * x)) := by
  constructor
  · rintro ⟨-, h⟩
    exact h _ (Set.mem_insert _ _) (aux_riskAttitudes_withNull_ne_sure x p _)
  · intro h
    refine ⟨Set.mem_insert_of_mem _ rfl, fun P hP hne => ?_⟩
    rcases hP with rfl | hP
    · exact h
    · exact absurd (Set.mem_singleton_iff.mp hP) hne

/-- (Internal helper, not a book item.) **Under `Equation1` and `SureProspectsCoincide`,
`RiskSeekingChoice V x p` holds iff `v (p * x) < π p * v x`.** -/
theorem aux_riskAttitudes_riskSeekingChoice_iff_value {V : Prospect ℝ → ℝ}
    {π : unitInterval → ℝ} {v : ℝ → ℝ} (h1 : Equation1 V π v)
    (hsure : SureProspectsCoincide V v) (x : ℝ) (p : unitInterval) :
    RiskSeekingChoice V x p ↔ v ((p : ℝ) * x) < π p * v x := by
  have hG : V (Prospect.withNull x p p.2.1 p.2.2) = π p * v x :=
    aux_valueFunction_value_withNull h1 x p p.2.1 p.2.2
  rw [aux_riskAttitudes_riskSeekingChoice_iff, hG, (hsure _).2]

/-- (Internal helper, not a book item.) **Under `Equation1` and `SureProspectsCoincide`,
`RiskAverseChoice V x p` holds iff `π p * v x < v (p * x)`.** -/
theorem aux_riskAttitudes_riskAverseChoice_iff_value {V : Prospect ℝ → ℝ}
    {π : unitInterval → ℝ} {v : ℝ → ℝ} (h1 : Equation1 V π v)
    (hsure : SureProspectsCoincide V v) (x : ℝ) (p : unitInterval) :
    RiskAverseChoice V x p ↔ π p * v x < v ((p : ℝ) * x) := by
  have hG : V (Prospect.withNull x p p.2.1 p.2.2) = π p * v x :=
    aux_valueFunction_value_withNull h1 x p p.2.1 p.2.2
  rw [aux_riskAttitudes_riskAverseChoice_iff, hG, (hsure _).2]

/-! ### Internal helpers: chords through the origin -/

/-- (Internal helper, not a book item.) **If `v` is concave on `Set.Ici 0` and `v 0 = 0`, then
`t * v z ≤ v (t * z)` for `0 ≤ t ≤ 1` and `0 ≤ z`.** -/
theorem aux_riskAttitudes_concave_chord {v : ℝ → ℝ} (hconc0 : ConcaveOn ℝ (Set.Ici 0) v)
    (hv0 : v 0 = 0) {t z : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hz : 0 ≤ z) :
    t * v z ≤ v (t * z) := by
  have h := hconc0.2 (Set.mem_Ici.mpr hz) Set.self_mem_Ici ht0 (sub_nonneg.mpr ht1)
    (add_sub_cancel t 1)
  simpa only [smul_eq_mul, mul_zero, add_zero, hv0] using h

/-- (Internal helper, not a book item.) **If `v` is convex on `Set.Iic 0` and `v 0 = 0`, then
`v (t * z) ≤ t * v z` for `0 ≤ t ≤ 1` and `z ≤ 0`.** -/
theorem aux_riskAttitudes_convex_chord {v : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Iic 0) v)
    (hv0 : v 0 = 0) {t z : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hz : z ≤ 0) :
    v (t * z) ≤ t * v z := by
  have h := hconv.2 (Set.mem_Iic.mpr hz) Set.self_mem_Iic ht0 (sub_nonneg.mpr ht1)
    (add_sub_cancel t 1)
  simpa only [smul_eq_mul, mul_zero, add_zero, hv0] using h

/-- (Internal helper, not a book item.) **If `v 0 = 0`, `v` is concave on `Set.Ici 0` and
strictly concave on `Set.Ioi 0`, then `t * v z < v (t * z)` for `0 < t < 1` and `0 < z`.** -/
theorem aux_riskAttitudes_strict_chord {v : ℝ → ℝ} (hv0 : v 0 = 0)
    (hconc0 : ConcaveOn ℝ (Set.Ici 0) v) (hconc : StrictConcaveOn ℝ (Set.Ioi 0) v) {t z : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hz : 0 < z) : t * v z < v (t * z) := by
  have ht2 : t ^ 2 < 1 := by nlinarith
  -- the chord through the origin at the weight `t ^ 2`
  have hA : t ^ 2 * v z ≤ v (t ^ 2 * z) :=
    aux_riskAttitudes_concave_chord hconc0 hv0 (by positivity) ht2.le hz.le
  -- strict concavity between `t ^ 2 * z` and `z`, with weights `1 / (1 + t)` and `t / (1 + t)`
  have h1t : 0 < 1 + t := by linarith
  have hne : t ^ 2 * z ≠ z := by
    intro h
    have := mul_lt_mul_of_pos_right ht2 hz
    linarith
  have hB := hconc.2 (Set.mem_Ioi.mpr (by positivity : 0 < t ^ 2 * z)) (Set.mem_Ioi.mpr hz) hne
    (by positivity : (0 : ℝ) < 1 / (1 + t)) (by positivity : (0 : ℝ) < t / (1 + t))
    (by field_simp)
  have hpt : (1 / (1 + t)) • (t ^ 2 * z) + (t / (1 + t)) • z = t * z := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [hpt] at hB
  simp only [smul_eq_mul] at hB
  have key : t * v z ≤ (1 / (1 + t)) * v (t ^ 2 * z) + (t / (1 + t)) * v z := by
    rw [← sub_nonneg]
    have : (1 / (1 + t)) * v (t ^ 2 * z) + (t / (1 + t)) * v z - t * v z =
        (v (t ^ 2 * z) - t ^ 2 * v z) / (1 + t) := by
      field_simp
      ring
    rw [this]
    exact div_nonneg (by linarith) h1t.le
  linarith

/-! ### Internal helpers: a model of equation (1) -/

/-- (Internal helper, not a book item.) **The value `Σ w(pᵢ) v(xᵢ)` over the pairs of a
prospect.** -/
noncomputable def aux_riskAttitudes_modelValue (w v : ℝ → ℝ) (P : Prospect ℝ) : ℝ :=
  (P.pairs.map fun r => w r.2 * v r.1).sum

/-- (Internal helper, not a book item.) **`aux_riskAttitudes_modelValue w v` satisfies
`Equation1` when `w 0 = 0`, `w 1 = 1` and `v 0 = 0`.** -/
theorem aux_riskAttitudes_modelValue_equation1 (w v : ℝ → ℝ) (hw0 : w 0 = 0) (hw1 : w 1 = 1)
    (hv0 : v 0 = 0) : Equation1 (aux_riskAttitudes_modelValue w v) (fun q => w q) v := by
  refine ⟨hv0, by simpa using hw0, by simpa using hw1, fun x p y q hpq _ => ?_⟩
  unfold aux_riskAttitudes_modelValue Prospect.simple
  split_ifs <;> simp [Multiset.insert_eq_cons, hv0]

/-- (Internal helper, not a book item.) **`aux_riskAttitudes_modelValue w v` satisfies
`SureProspectsCoincide` when `w 0 = 0`, `w 1 = 1` and `v 0 = 0`.** -/
theorem aux_riskAttitudes_modelValue_sure (w v : ℝ → ℝ) (hw0 : w 0 = 0) (hw1 : w 1 = 1)
    (hv0 : v 0 = 0) : SureProspectsCoincide (aux_riskAttitudes_modelValue w v) v := by
  intro x
  simp [aux_riskAttitudes_modelValue, Prospect.withNull, Prospect.sure, hw0, hw1, hv0]

/-- (Internal helper, not a book item.) **The probability `1/2` as a point of `unitInterval`.** -/
noncomputable def aux_riskAttitudes_half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-! ### Overweighting is not sufficient -/

/-- **Overweighting is not sufficient for risk seeking in the domain of gains** (catalogue item
`KT79-18`, catalogue entry #44).

The printed text this renders is named at one host: the entry `KT79-18` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row, which
points at the row of `KT79-18(C)-book` that transcribes it (CLAUDE.md §2.10, the durable-prose
contract, rule 1).

**Elections, disclosed:** *the value function for gains is
concave* is `StrictConcaveOn ℝ (Set.Ioi 0) v`, carried from the preceding sentence by the printed
*Hence* (precedent key `P-186`; entry `KT79-18(C)`, its `hconc` rows); *risk seeking* is
`RiskSeekingChoice` (precedent key `P-110`). -/
theorem overweighted_not_sufficient_riskSeekingChoice :
    ¬ ∀ (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ) (v : ℝ → ℝ) (x : ℝ) (p : unitInterval),
      Equation1 V π v → SureProspectsCoincide V v → 0 < x →
        StrictConcaveOn ℝ (Set.Ioi 0) v → Overweighted π p → RiskSeekingChoice V x p := by
  intro h
  -- the model: `π q = (3q - q²)/2`, `v t = 2t - t²`, at `x = 1` and `p = 1/2`
  set w : ℝ → ℝ := fun q => (3 * q - q ^ 2) / 2 with hw
  set u : ℝ → ℝ := fun t => 2 * t - t ^ 2 with hu
  have hw0 : w 0 = 0 := by simp [hw]
  have hw1 : w 1 = 1 := by norm_num [hw]
  have hu0 : u 0 = 0 := by simp [hu]
  have h1 := aux_riskAttitudes_modelValue_equation1 w u hw0 hw1 hu0
  have hsure := aux_riskAttitudes_modelValue_sure w u hw0 hw1 hu0
  have hconc : StrictConcaveOn ℝ (Set.Ioi 0) u := by
    refine ⟨convex_Ioi 0, fun a _ b _ hab s r hs hr hsr => ?_⟩
    simp only [smul_eq_mul, hu]
    have hr' : r = 1 - s := by linarith
    subst hr'
    have hne : (a - b) ^ 2 > 0 := by
      have : a - b ≠ 0 := sub_ne_zero.mpr hab
      positivity
    nlinarith [mul_pos (mul_pos hs hr) hne]
  have hover : Overweighted (fun q => w q) aux_riskAttitudes_half := by
    simp only [Overweighted, aux_riskAttitudes_half, hw]
    norm_num
  have hrs := h _ _ _ 1 aux_riskAttitudes_half h1 hsure one_pos hconc hover
  rw [aux_riskAttitudes_riskSeekingChoice_iff_value h1 hsure] at hrs
  simp only [aux_riskAttitudes_half, hw, hu] at hrs
  norm_num at hrs

/-- **Overweighting is not sufficient for risk aversion when `x < 0`** (catalogue item
`KT79-18`, catalogue entry #44).

The printed text this renders is named at one host: the entry `KT79-18` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row, which
points at the row of `KT79-18(C)-book` that transcribes it (CLAUDE.md §2.10, the durable-prose
contract, rule 1).

**Elections, disclosed:** *the same condition* is
overweighting, `Overweighted π p` (precedent key `P-1801`; entry `KT79-18`, its row of the
antecedent `Overweighted π p`); *risk aversion* is `RiskAverseChoice` (precedent key `P-110`). -/
theorem overweighted_not_sufficient_riskAverseChoice :
    ¬ ∀ (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ) (v : ℝ → ℝ) (x : ℝ) (p : unitInterval),
      Equation1 V π v → SureProspectsCoincide V v → x < 0 → Overweighted π p →
        RiskAverseChoice V x p := by
  intro h
  -- the model: `π q = (3q - q²)/2`, `v t = 2t + t²`, at `x = -1` and `p = 1/2`
  set w : ℝ → ℝ := fun q => (3 * q - q ^ 2) / 2 with hw
  set u : ℝ → ℝ := fun t => 2 * t + t ^ 2 with hu
  have hw0 : w 0 = 0 := by simp [hw]
  have hw1 : w 1 = 1 := by norm_num [hw]
  have hu0 : u 0 = 0 := by simp [hu]
  have h1 := aux_riskAttitudes_modelValue_equation1 w u hw0 hw1 hu0
  have hsure := aux_riskAttitudes_modelValue_sure w u hw0 hw1 hu0
  have hover : Overweighted (fun q => w q) aux_riskAttitudes_half := by
    simp only [Overweighted, aux_riskAttitudes_half, hw]
    norm_num
  have hra := h _ _ _ (-1) aux_riskAttitudes_half h1 hsure (by norm_num) hover
  rw [aux_riskAttitudes_riskAverseChoice_iff_value h1 hsure] at hra
  simp only [aux_riskAttitudes_half, hw, hu] at hra
  norm_num at hra

/-! ### The entry `KT79-18(C)` -/

/-- **Risk seeking is implied whenever `π(p) > v(px)/v(x)`, for `x > 0`** (catalogue item
`KT79-18`, entry `KT79-18(C)`, catalogue entry #44).

The printed text this renders is named at one host: the entry `KT79-18(C)` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row, which
points at the row of `KT79-18(C)-book` that transcribes it (CLAUDE.md §2.10, the durable-prose
contract, rule 1).

**Elections, disclosed:** *risk seeking* is `RiskSeekingChoice` (precedent key `P-110`); the sign
of `v` at the gains is `0 < v t` at every `t > 0` (precedent key `P-1111`). Their rows are this
theorem's `— (conclusion) —` and `hv` rows in the entry `KT79-18(C)`. -/
theorem riskSeekingChoice_of_lt_weight (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ)
    (v : ℝ → ℝ) (x : ℝ) (p : unitInterval) (h1 : Equation1 V π v)
    (hsure : SureProspectsCoincide V v) (hx : 0 < x) (hv : ∀ t : ℝ, 0 < t → 0 < v t)
    (hπ : π p > v (p * x) / v x) : RiskSeekingChoice V x p := by
  exact (aux_riskAttitudes_riskSeekingChoice_iff_value h1 hsure x p).mpr
    ((div_lt_iff₀ (hv x hx)).mp hπ)

/-- **`v(px)/v(x)` is greater than `p` if the value function for gains is concave, for `x > 0`
and `0 < p < 1`** (catalogue item `KT79-18`, entry `KT79-18(C)`, catalogue entry #44) — **our
corrected self-set target**, paired with the book-literal record `KT79-18(C)-book`, which
registers the printed sentences untouched, `BOOK-ISSUE`.

The printed text this renders is named at one host: the entry `KT79-18(C)` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row, which
points at the row of `KT79-18(C)-book` that transcribes it (CLAUDE.md §2.10, the durable-prose
contract, rule 1).

**The added conditions, stated openly:** `hp0 : 0 < (p : ℝ)` and `hp1 : (p : ℝ) < 1`, which the
printed sentence does not carry. Their rows are the `hp0` and `hp1` rows of `ratio_gt_of_concave`
in the entry `KT79-18(C)`, `BOOK-ISSUE`, each with the counterexample that makes it load-bearing.

**Elections, disclosed:** the antecedent of the printed *which* is `v(px)/v(x)`; *the value
function for gains is concave* is `StrictConcaveOn ℝ (Set.Ioi 0) v` (precedent key `P-186`); the
sign of `v` at the gains is `0 < v t` at every `t > 0` (precedent key `P-1111`). Their rows are
this theorem's `— (conclusion) —`, `hconc` and `hv` rows in the entry `KT79-18(C)`. -/
theorem ratio_gt_of_concave (v : ℝ → ℝ) (x : ℝ) (p : unitInterval)
    (hx : 0 < x) (hconc : StrictConcaveOn ℝ (Set.Ioi 0) v) (hv : ∀ t : ℝ, 0 < t → 0 < v t)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    v (p * x) / v x > p := by
  -- `w` is `v` with its value at `0` replaced by `0`
  set w : ℝ → ℝ := Function.update v 0 0
  have hw0 : w 0 = 0 := Function.update_self 0 0 v
  have hvw : Set.EqOn v w (Set.Ioi 0) := fun t ht =>
    (Function.update_of_ne (ne_of_gt (Set.mem_Ioi.mp ht)) 0 v).symm
  have hwconc : StrictConcaveOn ℝ (Set.Ioi 0) w := hconc.congr hvw
  have hconc0 : ConcaveOn ℝ (Set.Ici 0) w :=
    aux_overweighting_concaveOn_Ici hw0 hwconc.concaveOn
      (fun t ht => (hvw (Set.mem_Ioi.mpr ht)) ▸ (hv t ht).le)
  have h := aux_riskAttitudes_strict_chord hw0 hconc0 hwconc hp0 hp1 hx
  rw [← hvw (Set.mem_Ioi.mpr hx), ← hvw (Set.mem_Ioi.mpr (mul_pos hp0 hx))] at h
  exact (lt_div_iff₀ (hv x hx)).mpr h

/-- **Overweighting is necessary for risk seeking in the domain of gains** (catalogue item
`KT79-18`, entry `KT79-18(C)`, catalogue entries #44 and #64).

The printed text this renders is named at one host: the entry `KT79-18(C)` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row and its
catalogue entry #64 `— (conclusion) —` row, which point at the rows of `KT79-18(C)-book` that
transcribe it (CLAUDE.md §2.10, the durable-prose contract, rule 1).

**Elections, disclosed:** *the value function for gains is
concave* is `StrictConcaveOn ℝ (Set.Ioi 0) v`, carried from the preceding sentence by the printed
*Hence* (precedent key `P-186`); the sign of `v` at the gains is `0 < v t` at every `t > 0`
(precedent key `P-1111`); *risk seeking* is `RiskSeekingChoice` (precedent key `P-110`); *small
probabilities, where overweighting is expected to hold* (catalogue entry #64) are the
probabilities `p` at which `Overweighted π p`, the hedge *is expected to* rendered by no
condition. -/
theorem overweighted_of_riskSeekingChoice (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ)
    (v : ℝ → ℝ) (x : ℝ) (p : unitInterval) (h1 : Equation1 V π v)
    (hsure : SureProspectsCoincide V v) (hx : 0 < x) (hconc : StrictConcaveOn ℝ (Set.Ioi 0) v)
    (hv : ∀ t : ℝ, 0 < t → 0 < v t) (hrs : RiskSeekingChoice V x p) :
    Overweighted π p := by
  have hlt : v ((p : ℝ) * x) < π p * v x :=
    (aux_riskAttitudes_riskSeekingChoice_iff_value h1 hsure x p).mp hrs
  rcases eq_or_lt_of_le p.2.1 with hp0 | hp0
  · -- `p = 0`: both sides vanish, so there is no risk seeking
    have hp : p = 0 := Set.Icc.coe_eq_zero.mp hp0.symm
    rw [← hp0, zero_mul, h1.1, hp, h1.2.1, zero_mul] at hlt
    exact absurd hlt (lt_irrefl 0)
  rcases eq_or_lt_of_le p.2.2 with hp1 | hp1
  · -- `p = 1`: both sides equal `v x`, so there is no risk seeking
    have hp : p = 1 := Set.Icc.coe_eq_one.mp hp1
    rw [hp1, one_mul, hp, h1.2.2.1, one_mul] at hlt
    exact absurd hlt (lt_irrefl _)
  -- `0 < p < 1`: `π p > v (p * x) / v x > p`
  have hratio := ratio_gt_of_concave v x p hx hconc hv hp0 hp1
  have hπ : v ((p : ℝ) * x) / v x < π p := (div_lt_iff₀ (hv x hx)).mpr hlt
  exact lt_trans hratio hπ

/-- **Overweighting is necessary for risk aversion when `x < 0`** (catalogue item `KT79-18`, entry
`KT79-18(C)`, catalogue entries #44 and #64).

The printed text this renders is named at one host: the entry `KT79-18(C)` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row and its
catalogue entry #64 `— (conclusion) —` row, which point at the rows of `KT79-18(C)-book` that
transcribe it (CLAUDE.md §2.10, the durable-prose contract, rule 1).

**Elections, disclosed:** *risk aversion* is
`RiskAverseChoice` (precedent key `P-110`); *the same condition* is overweighting,
`Overweighted π p` (precedent key `P-1801`); the sign of `v` at the losses is `v t < 0` at every
`t < 0` (precedent key `P-1111`); *small probabilities, where overweighting is expected to hold*
(catalogue entry #64) are the probabilities `p` at which `Overweighted π p`, the hedge *is
expected to* rendered by no condition. -/
theorem overweighted_of_riskAverseChoice (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ)
    (v : ℝ → ℝ) (x : ℝ) (p : unitInterval) (h1 : Equation1 V π v)
    (hsure : SureProspectsCoincide V v) (hx : x < 0) (hv : ∀ t : ℝ, t < 0 → v t < 0)
    (hconv : ConvexForLosses v) (hra : RiskAverseChoice V x p) :
    Overweighted π p := by
  have hlt : π p * v x < v ((p : ℝ) * x) :=
    (aux_riskAttitudes_riskAverseChoice_iff_value h1 hsure x p).mp hra
  have hconv0 : ConvexOn ℝ (Set.Iic 0) v :=
    aux_overweighting_convexOn_Iic h1.1 hconv.1 (fun t ht => (hv t ht).le)
  have hchord : v ((p : ℝ) * x) ≤ p * v x :=
    aux_riskAttitudes_convex_chord hconv0 h1.1 p.2.1 p.2.2 hx.le
  exact (mul_lt_mul_right_of_neg (hv x hx)).mp (lt_of_lt_of_le hlt hchord)

set_option linter.style.longLine false in
/-!
### The printed sentences of p. 285 — the book-literal record `KT79-18(C)-book`

RECORD-SHAPE: NO DECLARATION — the paper defines no "risk seeking" at this object type; nothing is registered under this ID.

The printed sentences are transcribed, with their page, in the ledger entry `KT79-18(C)-book`
(`ledger/paper-reference/KahnemanTversky1979.md`), which also carries the vocabulary test that
puts this record in the declaration-free shape of `ledger/book-reference/_format.md`'s
*undetermined-content* exception — trigger B.

The record's audit-log provenance: the entry *2026-12-13 — AUDIT-FINDINGS of the re-filing under
`OWNER RULING 2026-12-12b`* at commit `80a20927` and the entry *2026-12-13 — AUDIT-VERDICT of the
re-filing under `OWNER RULING 2026-12-12b`* at commit `c714394c`, both of the tracked slice
`ledger/audit-log/KahnemanTversky1979.md`.
-/

end Papers.KahnemanTversky1979
