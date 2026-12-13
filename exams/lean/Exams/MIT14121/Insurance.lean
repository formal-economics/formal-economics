/-
Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 1.

Insurance demand of a von Neumann-Morgenstern consumer who faces a two-state monetary
loss and may buy partial coverage: the objective, optimality of a coverage, the
characterization asked for in sub-part (a), and both cases of sub-part (b).

Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`.
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic

namespace Exams.MIT14121.PS2

/-- **Expected utility as a function of the coverage `q`.**
`u` — the consumer's von Neumann-Morgenstern utility index over money; `w` — initial
wealth; `p` — the probability of the loss; `L` — the amount lost; `π` — the premium per
dollar of coverage; `q` — the coverage, paid out in the loss state only.

Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 1.
Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P1(a)`. -/
noncomputable def coverageExpectedUtility (u : ℝ → ℝ) (w p L π q : ℝ) : ℝ :=
  (1 - p) * u (w - π * q) + p * u (w - L + q - π * q)

/-- **`q` is an optimal coverage**: no coverage yields more expected utility than `q`.

Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 1(a).
Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P1(a)`. -/
def IsOptimalCoverage (u : ℝ → ℝ) (w p L π q : ℝ) : Prop :=
  ∀ r : ℝ, coverageExpectedUtility u w p L π r ≤ coverageExpectedUtility u w p L π q

/-- **Marginal-value balance at the coverage `q`** — the answer form `F` for MIT 14.121
Problem Set 2, Question 1(a). `sx` is a supporting slope of `u` at the no-loss wealth
`w - π * q`, `sy` one at the loss wealth `w - L + q - π * q`, and the two balance as
`p * (1 - π) * sy = π * (1 - p) * sx`.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the document's.

Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 1(a).
Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P1(a)`. -/
def IsMarginalValueBalanced (u : ℝ → ℝ) (w p L π q : ℝ) : Prop :=
  ∃ sx sy : ℝ,
    (∀ t : ℝ, u t ≤ u (w - π * q) + sx * (t - (w - π * q))) ∧
    (∀ t : ℝ, u t ≤ u (w - L + q - π * q) + sy * (t - (w - L + q - π * q))) ∧
    p * (1 - π) * sy = π * (1 - p) * sx

/-- (Internal helper for MIT2-P1(a), not a registered item.) A nonnegative multiple of a
concave function precomposed with an affine map of `ℝ` is again concave. -/
lemma aux_concaveOn_affine_scale {u : ℝ → ℝ} (hu : ConcaveOn ℝ (Set.univ : Set ℝ) u)
    (lam z α : ℝ) (hlam : 0 ≤ lam) :
    ConcaveOn ℝ (Set.univ : Set ℝ) (fun h => lam * u (z + α * h)) := by
  refine ⟨convex_univ, ?_⟩
  intro a _ b _ s t hs ht hst
  have h := hu.2 (Set.mem_univ (z + α * a)) (Set.mem_univ (z + α * b)) hs ht hst
  simp only [smul_eq_mul] at h ⊢
  have harg : s * (z + α * a) + t * (z + α * b) = z + α * (s * a + t * b) := by
    linear_combination z * hst
  rw [harg] at h
  nlinarith [mul_le_mul_of_nonneg_left h hlam]

/-- (Internal helper for MIT2-P1(a), not a registered item.) A function concave on all of
`ℝ` admits a supporting line at every point: some slope `s` with
`u t ≤ u z + s * (t - z)` for every `t`. The slope is the supremum of the difference
quotients to the right of `z`. -/
lemma aux_exists_supporting_slope {u : ℝ → ℝ} (hu : ConcaveOn ℝ (Set.univ : Set ℝ) u)
    (z : ℝ) : ∃ s : ℝ, ∀ t : ℝ, u t ≤ u z + s * (t - z) := by
  have hanti : ∀ {a b : ℝ}, a ≠ z → b ≠ z → a ≤ b →
      (u b - u z) / (b - z) ≤ (u a - u z) / (a - z) := by
    intro a b ha hb hab
    have h := hu.slope_anti (Set.mem_univ z) (a := a) (b := b)
      ⟨Set.mem_univ a, ha⟩ ⟨Set.mem_univ b, hb⟩ hab
    simpa [slope_def_field] using h
  have hne : ((fun t => (u t - u z) / (t - z)) '' Set.Ioi z).Nonempty :=
    ⟨_, ⟨z + 1, by simp, rfl⟩⟩
  have hbdd : BddAbove ((fun t => (u t - u z) / (t - z)) '' Set.Ioi z) := by
    refine ⟨(u (z - 1) - u z) / ((z - 1) - z), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have htz : z < t := ht
    exact hanti (by intro hc; linarith [hc.ge, hc.le]) (ne_of_gt htz) (by linarith)
  refine ⟨sSup ((fun t => (u t - u z) / (t - z)) '' Set.Ioi z), ?_⟩
  intro t
  rcases lt_trichotomy t z with h | h | h
  · have hle : sSup ((fun t => (u t - u z) / (t - z)) '' Set.Ioi z)
        ≤ (u t - u z) / (t - z) := by
      refine csSup_le hne ?_
      rintro _ ⟨t', ht', rfl⟩
      have ht'z : z < t' := ht'
      exact hanti (ne_of_lt h) (ne_of_gt ht'z) (by linarith)
    have hneg : t - z < 0 := by linarith
    have hmul := mul_le_mul_of_nonpos_right hle hneg.le
    rw [div_mul_cancel₀ _ (ne_of_lt hneg)] at hmul
    linarith
  · subst h; simp
  · have hle : (u t - u z) / (t - z)
        ≤ sSup ((fun t => (u t - u z) / (t - z)) '' Set.Ioi z) :=
      le_csSup hbdd ⟨t, h, rfl⟩
    have hpos : 0 < t - z := by linarith
    have hmul := mul_le_mul_of_nonneg_right hle hpos.le
    rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at hmul
    linarith

/-- (Internal helper for MIT2-P1(a), not a registered item.) If `F` and `G` are concave on
`ℝ` and `F + G` attains a maximum at `0`, then a single constant `c` splits that maximum:
`-c` supports `F` at `0` and `c` supports `G` at `0`. -/
lemma aux_concave_max_split {F G : ℝ → ℝ}
    (hF : ConcaveOn ℝ (Set.univ : Set ℝ) F) (hG : ConcaveOn ℝ (Set.univ : Set ℝ) G)
    (hmax : ∀ h : ℝ, F h + G h ≤ F 0 + G 0) :
    ∃ c : ℝ, (∀ h : ℝ, F h ≤ F 0 - c * h) ∧ (∀ h : ℝ, G h ≤ G 0 + c * h) := by
  have hFa : ∀ {a b : ℝ}, a ≠ 0 → b ≠ 0 → a ≤ b →
      (F b - F 0) / b ≤ (F a - F 0) / a := by
    intro a b ha hb hab
    have h := hF.slope_anti (Set.mem_univ (0 : ℝ)) (a := a) (b := b)
      ⟨Set.mem_univ a, ha⟩ ⟨Set.mem_univ b, hb⟩ hab
    simpa [slope_def_field] using h
  have hGa : ∀ {a b : ℝ}, a ≠ 0 → b ≠ 0 → a ≤ b →
      (G b - G 0) / b ≤ (G a - G 0) / a := by
    intro a b ha hb hab
    have h := hG.slope_anti (Set.mem_univ (0 : ℝ)) (a := a) (b := b)
      ⟨Set.mem_univ a, ha⟩ ⟨Set.mem_univ b, hb⟩ hab
    simpa [slope_def_field] using h
  have hsumpos : ∀ {h : ℝ}, 0 < h → (F h - F 0) / h + (G h - G 0) / h ≤ 0 := by
    intro h hh
    have e : (F h - F 0) / h + (G h - G 0) / h = ((F h - F 0) + (G h - G 0)) / h := by
      ring
    rw [e, div_le_iff₀ hh]
    linarith [hmax h]
  have hsumneg : ∀ {h : ℝ}, h < 0 → 0 ≤ (F h - F 0) / h + (G h - G 0) / h := by
    intro h hh
    have e : (F h - F 0) / h + (G h - G 0) / h = ((F h - F 0) + (G h - G 0)) / h := by
      ring
    rw [e, le_div_iff_of_neg hh]
    linarith [hmax h]
  have hub1 : ∀ {a b : ℝ}, 0 < a → 0 < b → (G b - G 0) / b ≤ -((F a - F 0) / a) := by
    intro a b ha hb
    have hm : 0 < min a b := lt_min ha hb
    have h1 : (G b - G 0) / b ≤ (G (min a b) - G 0) / (min a b) :=
      hGa (ne_of_gt hm) (ne_of_gt hb) (min_le_right a b)
    have h2 : (F a - F 0) / a ≤ (F (min a b) - F 0) / (min a b) :=
      hFa (ne_of_gt hm) (ne_of_gt ha) (min_le_left a b)
    have h3 := hsumpos hm
    linarith
  have hub2 : ∀ {a b : ℝ}, 0 < a → b < 0 →
      -((F b - F 0) / b) ≤ -((F a - F 0) / a) := by
    intro a b ha hb
    have h1 := hFa (ne_of_lt hb) (ne_of_gt ha) (by linarith)
    linarith
  have hub3 : ∀ {a b : ℝ}, a < 0 → 0 < b → (G b - G 0) / b ≤ (G a - G 0) / a := by
    intro a b ha hb
    exact hGa (ne_of_lt ha) (ne_of_gt hb) (by linarith)
  have hub4 : ∀ {a b : ℝ}, a < 0 → b < 0 → -((F b - F 0) / b) ≤ (G a - G 0) / a := by
    intro a b ha hb
    have hM : max a b < 0 := max_lt ha hb
    have h1 : (F (max a b) - F 0) / (max a b) ≤ (F b - F 0) / b :=
      hFa (ne_of_lt hb) (ne_of_lt hM) (le_max_right a b)
    have h2 : (G (max a b) - G 0) / (max a b) ≤ (G a - G 0) / a :=
      hGa (ne_of_lt ha) (ne_of_lt hM) (le_max_left a b)
    have h3 := hsumneg hM
    linarith
  set T : Set ℝ :=
    (fun h => (G h - G 0) / h) '' Set.Ioi 0 ∪ (fun h => -((F h - F 0) / h)) '' Set.Iio 0
    with hT
  have hTne : T.Nonempty := ⟨_, Or.inl ⟨1, by norm_num, rfl⟩⟩
  have hub : ∀ {a : ℝ}, 0 < a → ∀ r ∈ T, r ≤ -((F a - F 0) / a) := by
    rintro a ha r (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact hub1 ha hb
    · exact hub2 ha hb
  have hub' : ∀ {a : ℝ}, a < 0 → ∀ r ∈ T, r ≤ (G a - G 0) / a := by
    rintro a ha r (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact hub3 ha hb
    · exact hub4 ha hb
  have hTbdd : BddAbove T := ⟨-((F 1 - F 0) / 1), hub (by norm_num)⟩
  refine ⟨sSup T, ?_, ?_⟩
  · intro h
    rcases lt_trichotomy h 0 with hh | hh | hh
    · have hmem : -((F h - F 0) / h) ∈ T := Or.inr ⟨h, hh, rfl⟩
      have h1 : -((F h - F 0) / h) ≤ sSup T := le_csSup hTbdd hmem
      have h2 : -sSup T ≤ (F h - F 0) / h := by linarith
      have hmul := mul_le_mul_of_nonpos_right h2 hh.le
      rw [div_mul_cancel₀ _ (ne_of_lt hh)] at hmul
      linarith
    · subst hh; simp
    · have h1 : sSup T ≤ -((F h - F 0) / h) := csSup_le hTne (hub hh)
      have h2 : (F h - F 0) / h ≤ -sSup T := by linarith
      have hmul := mul_le_mul_of_nonneg_right h2 hh.le
      rw [div_mul_cancel₀ _ (ne_of_gt hh)] at hmul
      linarith
  · intro h
    rcases lt_trichotomy h 0 with hh | hh | hh
    · have h1 : sSup T ≤ (G h - G 0) / h := csSup_le hTne (hub' hh)
      have hmul := mul_le_mul_of_nonpos_right h1 hh.le
      rw [div_mul_cancel₀ _ (ne_of_lt hh)] at hmul
      linarith
    · subst hh; simp
    · have hmem : (G h - G 0) / h ∈ T := Or.inl ⟨h, hh, rfl⟩
      have h1 : (G h - G 0) / h ≤ sSup T := le_csSup hTbdd hmem
      have hmul := mul_le_mul_of_nonneg_right h1 hh.le
      rw [div_mul_cancel₀ _ (ne_of_gt hh)] at hmul
      linarith

/-- (Internal helper for MIT2-P1(a), not a registered item.) An affine bound on
`h ↦ lam * u (z + α * h)` with constant `c` yields a supporting slope `s` of `u` at `z`
with `lam * α * s = c`. When `lam * α = 0` the bound forces `c = 0`, and any supporting
slope serves. -/
lemma aux_supporting_slope_of_bound {u : ℝ → ℝ}
    (hu : ConcaveOn ℝ (Set.univ : Set ℝ) u) (z lam α c : ℝ) (hlam : 0 ≤ lam)
    (hb : ∀ h : ℝ, lam * u (z + α * h) ≤ lam * u z + c * h) :
    ∃ s : ℝ, (∀ t : ℝ, u t ≤ u z + s * (t - z)) ∧ lam * α * s = c := by
  by_cases hla : lam * α = 0
  · have hc : c = 0 := by
      have h1 := hb 1
      have h2 := hb (-1)
      rcases mul_eq_zero.mp hla with hl | ha
      · rw [hl] at h1 h2; simp at h1 h2; linarith
      · rw [ha] at h1 h2; simp at h1 h2; linarith
    obtain ⟨s, hs⟩ := aux_exists_supporting_slope hu z
    exact ⟨s, hs, by rw [hla, hc]; ring⟩
  · have hl : lam ≠ 0 := fun hz => hla (by rw [hz]; ring)
    have ha : α ≠ 0 := fun hz => hla (by rw [hz]; ring)
    have hlpos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hl)
    refine ⟨c / (lam * α), ?_, ?_⟩
    · intro t
      have h := hb ((t - z) / α)
      rw [mul_div_cancel₀ _ ha] at h
      have hz : z + (t - z) = t := by ring
      rw [hz] at h
      have key : lam * u t ≤ lam * (u z + c / (lam * α) * (t - z)) := by
        refine h.trans_eq ?_
        field_simp
      exact le_of_mul_le_mul_left key hlpos
    · field_simp

/-- (Internal helper for MIT2-P1(a), not a registered item.) The first-order condition in
two-point form: if `h ↦ lam * u (x + α * h) + mu * u (y + β * h)` is maximized at `h = 0`,
then `u` has supporting slopes `sx` at `x` and `sy` at `y` whose weighted sum
`lam * α * sx + mu * β * sy` vanishes. -/
lemma aux_two_point_balance {u : ℝ → ℝ} (hu : ConcaveOn ℝ (Set.univ : Set ℝ) u)
    (x y lam mu α β : ℝ) (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hopt : ∀ h : ℝ,
      lam * u (x + α * h) + mu * u (y + β * h) ≤ lam * u x + mu * u y) :
    ∃ sx sy : ℝ, (∀ t : ℝ, u t ≤ u x + sx * (t - x)) ∧
      (∀ t : ℝ, u t ≤ u y + sy * (t - y)) ∧ lam * α * sx + mu * β * sy = 0 := by
  have hF := aux_concaveOn_affine_scale hu lam x α hlam
  have hG := aux_concaveOn_affine_scale hu mu y β hmu
  have hmax : ∀ h : ℝ,
      (fun h => lam * u (x + α * h)) h + (fun h => mu * u (y + β * h)) h
        ≤ (fun h => lam * u (x + α * h)) 0 + (fun h => mu * u (y + β * h)) 0 := by
    intro h
    simp only [mul_zero, add_zero]
    exact hopt h
  obtain ⟨c, hFc, hGc⟩ := aux_concave_max_split hF hG hmax
  simp only [mul_zero, add_zero] at hFc hGc
  obtain ⟨sx, hsx, hsxe⟩ :=
    aux_supporting_slope_of_bound hu x lam α (-c) hlam (fun h => by linarith [hFc h])
  obtain ⟨sy, hsy, hsye⟩ :=
    aux_supporting_slope_of_bound hu y mu β c hmu (fun h => hGc h)
  exact ⟨sx, sy, hsx, hsy, by linarith⟩

/-- A coverage `q` is optimal exactly when it balances marginal value.

Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 1(a).
Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P1(a)`. -/
theorem isOptimalCoverage_iff_isMarginalValueBalanced
    (u : ℝ → ℝ) (w p L π q : ℝ)
    (hu : StrictConcaveOn ℝ Set.univ u) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsOptimalCoverage u w p L π q ↔ IsMarginalValueBalanced u w p L π q := by
  constructor
  · intro hopt
    have hopt' : ∀ h : ℝ,
        (1 - p) * u ((w - π * q) + (-π) * h)
            + p * u ((w - L + q - π * q) + (1 - π) * h)
          ≤ (1 - p) * u (w - π * q) + p * u (w - L + q - π * q) := by
      intro h
      have e1 : (w - π * q) + (-π) * h = w - π * (q + h) := by ring
      have e2 : (w - L + q - π * q) + (1 - π) * h
          = w - L + (q + h) - π * (q + h) := by ring
      rw [e1, e2]
      simpa only [coverageExpectedUtility] using hopt (q + h)
    obtain ⟨sx, sy, hsx, hsy, hbal⟩ :=
      aux_two_point_balance hu.concaveOn (w - π * q) (w - L + q - π * q)
        (1 - p) p (-π) (1 - π) (by linarith) hp0 hopt'
    exact ⟨sx, sy, hsx, hsy, by linear_combination hbal⟩
  · rintro ⟨sx, sy, hsx, hsy, hbal⟩ r
    have h1 := hsx (w - π * r)
    have h2 := hsy (w - L + r - π * r)
    have h1p : (0 : ℝ) ≤ 1 - p := by linarith
    have key : (1 - p) * (sx * (w - π * r - (w - π * q)))
        + p * (sy * (w - L + r - π * r - (w - L + q - π * q))) = 0 := by
      linear_combination (r - q) * hbal
    simp only [coverageExpectedUtility]
    linarith [mul_le_mul_of_nonneg_left h1 h1p,
      mul_le_mul_of_nonneg_left h2 hp0, key]

/-! ### Question 1(b), first sentence — the actuarially fair case `π = p` -/

/-- **Full coverage, or a degenerate loss probability** — the answer form `F` for MIT
14.121 Problem Set 2, Question 1(b), first sentence: `q` is full coverage, `q = L`, or the
loss probability is degenerate, `p = 0` or `p = 1`.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the document's.

Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 1(b).
Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P1(b1)`. -/
def IsFullCoverageOrDegenerateProbability (p L q : ℝ) : Prop :=
  q = L ∨ p = 0 ∨ p = 1

/-- (Internal helper for MIT2-P1(b1), not a registered item.) At an actuarially fair
premium `π = p`, the `p`-weighted mean of the two state-contingent final wealths is
constant in the coverage `q`, equal to `w - p * L`. Buying coverage shifts wealth between
the two states without changing its mean. -/
lemma aux_fair_mean_const (w p L q : ℝ) :
    (1 - p) * (w - p * q) + p * (w - L + q - p * q) = w - p * L := by ring

/-- (Internal helper for MIT2-P1(b1), not a registered item.) At a fair premium, full
coverage `q = L` leaves the certain wealth `w - p * L` in both states, so the objective
collapses to `u` of that wealth. -/
lemma aux_fair_full_eq_certainty (u : ℝ → ℝ) (w p L : ℝ) :
    coverageExpectedUtility u w p L p L = u (w - p * L) := by
  simp only [coverageExpectedUtility]
  have e : w - L + L - p * L = w - p * L := by ring
  rw [e]
  ring

/-- (Internal helper for MIT2-P1(b1), not a registered item.) At `p = 0` and a fair
premium the objective does not depend on the coverage: the loss state carries no weight
and the premium costs nothing. -/
lemma aux_fair_obj_const_of_p_eq_zero (u : ℝ → ℝ) (w L q : ℝ) :
    coverageExpectedUtility u w 0 L 0 q = u w := by
  simp [coverageExpectedUtility]

/-- (Internal helper for MIT2-P1(b1), not a registered item.) At `p = 1` and a fair
premium the objective does not depend on the coverage: the no-loss state carries no
weight, and in the loss state the indemnity `q` exactly cancels the premium `1 * q`. -/
lemma aux_fair_obj_const_of_p_eq_one (u : ℝ → ℝ) (w L q : ℝ) :
    coverageExpectedUtility u w 1 L 1 q = u (w - L) := by
  simp [coverageExpectedUtility]

/-- (Internal helper for MIT2-P1(b1), not a registered item.) Consequently, at `p = 0`
**every** coverage is optimal — the consumer is indifferent across all of them. -/
lemma aux_fair_optimal_of_p_eq_zero (u : ℝ → ℝ) (w L q : ℝ) :
    IsOptimalCoverage u w 0 L 0 q := by
  intro r
  exact le_of_eq (by rw [aux_fair_obj_const_of_p_eq_zero, aux_fair_obj_const_of_p_eq_zero])

/-- (Internal helper for MIT2-P1(b1), not a registered item.) Likewise at `p = 1`: every
coverage is optimal. -/
lemma aux_fair_optimal_of_p_eq_one (u : ℝ → ℝ) (w L q : ℝ) :
    IsOptimalCoverage u w 1 L 1 q := by
  intro r
  exact le_of_eq (by rw [aux_fair_obj_const_of_p_eq_one, aux_fair_obj_const_of_p_eq_one])

/-- (Internal helper for MIT2-P1(b1), not a registered item.) Two-point Jensen at the
fair premium: whatever the coverage, the mean wealth is the same `w - p * L`, so
concavity bounds the objective by the utility of that certain wealth. No coverage beats
certainty. -/
lemma aux_fair_le_certainty (u : ℝ → ℝ) (hu : ConcaveOn ℝ (Set.univ : Set ℝ) u)
    (w p L q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    coverageExpectedUtility u w p L p q ≤ u (w - p * L) := by
  have h := hu.2 (Set.mem_univ (w - p * q)) (Set.mem_univ (w - L + q - p * q))
    (by linarith : (0:ℝ) ≤ 1 - p) hp0 (by ring)
  simp only [smul_eq_mul] at h
  rw [aux_fair_mean_const] at h
  simpa only [coverageExpectedUtility] using h

/-- (Internal helper for MIT2-P1(b1), not a registered item.) Full coverage attains that
bound, hence is optimal — for every `p` in the closed range `[0,1]`, and on weak
concavity alone. -/
lemma aux_fair_full_optimal (u : ℝ → ℝ) (hu : ConcaveOn ℝ (Set.univ : Set ℝ) u)
    (w p L : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsOptimalCoverage u w p L p L := by
  intro r
  exact le_of_le_of_eq (aux_fair_le_certainty u hu w p L r hp0 hp1)
    (aux_fair_full_eq_certainty u w p L).symm

/-- (Internal helper for MIT2-P1(b1), not a registered item.) On the interior
`0 < p < 1`, optimality forces full coverage. If `q ≠ L` the two state-contingent
wealths differ, so **strict** concavity puts the objective strictly below
`u (w - p * L)` — the value full coverage attains — contradicting optimality. -/
lemma aux_fair_optimal_forces_full (u : ℝ → ℝ)
    (hu : StrictConcaveOn ℝ (Set.univ : Set ℝ) u) (w p L q : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hopt : IsOptimalCoverage u w p L p q) :
    q = L := by
  by_contra hne
  have hxy : w - p * q ≠ w - L + q - p * q := fun h => hne (by linarith)
  have h := hu.2 (Set.mem_univ (w - p * q)) (Set.mem_univ (w - L + q - p * q)) hxy
    (by linarith : (0:ℝ) < 1 - p) hp0 (by ring)
  simp only [smul_eq_mul] at h
  rw [aux_fair_mean_const] at h
  have hL := hopt L
  rw [aux_fair_full_eq_certainty u w p L] at hL
  simp only [coverageExpectedUtility] at hL
  linarith

/-- At an actuarially fair premium `π = p`, a coverage `q` is optimal exactly when it is
full coverage or the loss probability is degenerate.

Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 1(b).
Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P1(b1)`. -/
theorem isOptimalCoverage_iff_isFullCoverageOrDegenerateProbability
    (u : ℝ → ℝ) (w p L π q : ℝ)
    (hu : StrictConcaveOn ℝ Set.univ u) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hfair : π = p) :
    IsOptimalCoverage u w p L π q ↔ IsFullCoverageOrDegenerateProbability p L q := by
  rw [hfair]
  simp only [IsFullCoverageOrDegenerateProbability]
  constructor
  · intro hopt
    rcases eq_or_lt_of_le hp0 with h0 | h0
    · exact Or.inr (Or.inl h0.symm)
    · rcases eq_or_lt_of_le hp1 with h1 | h1
      · exact Or.inr (Or.inr h1)
      · exact Or.inl (aux_fair_optimal_forces_full u hu w p L q h0 h1 hopt)
  · rintro (h | h | h)
    · rw [h]
      exact aux_fair_full_optimal u hu.concaveOn w p L hp0 hp1
    · rw [h]
      exact aux_fair_optimal_of_p_eq_zero u w L q
    · rw [h]
      exact aux_fair_optimal_of_p_eq_one u w L q


/-! ### Question 1(b), second sentence — the case `π > p` -/

/-- **Marginal-value balance together with bliss alignment** — the answer form `F` for MIT
14.121 Problem Set 2, Question 1(b), second sentence. `q` balances marginal value, the
answer form of sub-part (a); and `q` is *bliss-aligned* — it lies on the side of full
coverage fixed by where the wealth full coverage guarantees, `w - π * L`, stands relative
to a maximum of `u`: `q ≤ L` where `u` still takes a larger value above that wealth,
`q = L` where that wealth is a maximum of `u`, and `L ≤ q` where `u` takes a larger value
below it.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the document's.

Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 1(b).
Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P1(b2)`. -/
def IsMarginalValueBalancedAndBlissAligned (u : ℝ → ℝ) (w p L π q : ℝ) : Prop :=
  IsMarginalValueBalanced u w p L π q ∧
  ((∃ t : ℝ, w - π * L < t ∧ u (w - π * L) < u t) → q ≤ L) ∧
  ((∀ t : ℝ, u t ≤ u (w - π * L)) → q = L) ∧
  ((∃ t : ℝ, t < w - π * L ∧ u (w - π * L) < u t) → L ≤ q)

/-- (Internal helper for MIT2-P1(b2), not a registered item.) Full coverage `q = L`
leaves the certain wealth `w - π * L` in both states, so the objective collapses to `u`
of that wealth. -/
lemma aux_loaded_full_coverage_value (u : ℝ → ℝ) (w p L π : ℝ) :
    coverageExpectedUtility u w p L π L = u (w - π * L) := by
  simp only [coverageExpectedUtility]
  have e : w - L + L - π * L = w - π * L := by ring
  rw [e]
  ring

/-- (Internal helper for MIT2-P1(b2), not a registered item.) A strictly concave `u`
attains a global maximum at no more than one point: if `u` is maximized at `z`, every
other point takes a strictly smaller value. -/
lemma aux_bliss_unique {u : ℝ → ℝ} (hu : StrictConcaveOn ℝ (Set.univ : Set ℝ) u) {z : ℝ}
    (hbliss : ∀ t : ℝ, u t ≤ u z) {t : ℝ} (ht : t ≠ z) : u t < u z := by
  rcases lt_or_eq_of_le (hbliss t) with h | h
  · exact h
  · exact absurd (hu.eq_of_isMaxOn (isMaxOn_univ_iff.mpr fun x => (hbliss x).trans h.ge)
      (isMaxOn_univ_iff.mpr hbliss) (Set.mem_univ t) (Set.mem_univ z)) ht

/-- (Internal helper for MIT2-P1(b2), not a registered item.) Supporting slopes are
antitone in the base point: if `sx` supports `u` at `x` and `sy` supports it at a later
point `y`, then `sy ≤ sx`. -/
lemma aux_supporting_slope_antitone {u : ℝ → ℝ} {x y sx sy : ℝ}
    (hx : ∀ t : ℝ, u t ≤ u x + sx * (t - x)) (hy : ∀ t : ℝ, u t ≤ u y + sy * (t - y))
    (hxy : x < y) : sy ≤ sx := by
  nlinarith [hx y, hy x, sub_pos.mpr hxy]

/-- (Internal helper for MIT2-P1(b2), not a registered item.) If `u` takes a larger value
at some point above `z`, then every supporting slope of `u` at every point `v ≤ z` is
strictly positive. -/
lemma aux_slope_pos_of_rising {u : ℝ → ℝ} (hu : ConcaveOn ℝ (Set.univ : Set ℝ) u)
    {z t v s : ℝ} (hzt : z < t) (hlt : u z < u t) (hv : v ≤ z)
    (hs : ∀ r : ℝ, u r ≤ u v + s * (r - v)) : 0 < s := by
  have hvt : u v < u t := by
    rcases eq_or_lt_of_le hv with rfl | hvz
    · exact hlt
    · exact lt_trans (hu.strictMonoOn (Set.mem_univ t) hzt hlt
        ⟨Set.mem_univ v, hvz.le⟩ ⟨Set.mem_univ z, le_refl z⟩ hvz) hlt
  nlinarith [hs t, sub_pos.mpr (lt_of_le_of_lt hv hzt)]

/-- (Internal helper for MIT2-P1(b2), not a registered item.) The mirror: if `u` takes a
larger value at some point below `z`, then every supporting slope of `u` at every point
`v ≥ z` is strictly negative. -/
lemma aux_slope_neg_of_falling {u : ℝ → ℝ} (hu : ConcaveOn ℝ (Set.univ : Set ℝ) u)
    {z t v s : ℝ} (htz : t < z) (hlt : u z < u t) (hv : z ≤ v)
    (hs : ∀ r : ℝ, u r ≤ u v + s * (r - v)) : s < 0 := by
  have hvt : u v < u t := by
    rcases eq_or_lt_of_le hv with rfl | hzv
    · exact hlt
    · exact lt_trans (hu.strictAntiOn (Set.mem_univ t) htz hlt
        ⟨Set.mem_univ z, le_refl z⟩ ⟨Set.mem_univ v, hzv.le⟩ hzv) hlt
  nlinarith [hs t, sub_pos.mpr (lt_of_lt_of_le htz hv)]

/-- (Internal helper for MIT2-P1(b2), not a registered item.) When the wealth full
coverage guarantees, `w - π * L`, maximizes `u`, a loaded premium makes full coverage the
only optimal coverage. -/
lemma aux_bliss_optimal_forces_full (u : ℝ → ℝ)
    (hu : StrictConcaveOn ℝ (Set.univ : Set ℝ) u) (w p L π q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hlo : p < π)
    (hbliss : ∀ t : ℝ, u t ≤ u (w - π * L))
    (hopt : IsOptimalCoverage u w p L π q) : q = L := by
  by_contra hne
  have hpi : 0 < π := lt_of_le_of_lt hp0 hlo
  have hL := hopt L
  rw [aux_loaded_full_coverage_value] at hL
  have hxz : w - π * q ≠ w - π * L := by
    intro h
    exact hne (mul_left_cancel₀ (ne_of_gt hpi) (by linarith : π * q = π * L))
  have hux := aux_bliss_unique hu hbliss hxz
  have huy := hbliss (w - L + q - π * q)
  rcases eq_or_lt_of_le hp1 with h1 | h1
  · have hpi1 : (1:ℝ) < π := by rw [← h1]; exact hlo
    have hyz : w - L + q - π * q ≠ w - π * L := by
      intro h
      have key : (1 - π) * (q - L) = 0 := by linear_combination h
      have h1pi : (1:ℝ) - π ≠ 0 := by intro hc; linarith
      exact hne (by linarith [(mul_eq_zero.mp key).resolve_left h1pi])
    have huy' := aux_bliss_unique hu hbliss hyz
    simp only [coverageExpectedUtility] at hL
    rw [h1] at hL
    norm_num at hL
    linarith
  · simp only [coverageExpectedUtility] at hL
    nlinarith [hux, huy, hp0, h1]

/-- (Internal helper for MIT2-P1(b2), not a registered item.) When `u` takes a larger
value at some point above `w - π * L`, a loaded premium keeps every optimal coverage at
or below full coverage. -/
lemma aux_loaded_optimal_le_full_of_rising (u : ℝ → ℝ)
    (hu : StrictConcaveOn ℝ (Set.univ : Set ℝ) u) (w p L π q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hlo : p < π)
    (hrise : ∃ t : ℝ, w - π * L < t ∧ u (w - π * L) < u t)
    (hopt : IsOptimalCoverage u w p L π q) : q ≤ L := by
  by_contra hcon
  have hgt : L < q := not_le.mp hcon
  obtain ⟨t, hzt, hlt⟩ := hrise
  have hpi : 0 < π := lt_of_le_of_lt hp0 hlo
  obtain ⟨sx, sy, hsx, hsy, hbal⟩ :=
    (isOptimalCoverage_iff_isMarginalValueBalanced u w p L π q hu hp0 hp1).mp hopt
  have hxz : w - π * q ≤ w - π * L := by nlinarith
  have hsxpos : 0 < sx := aux_slope_pos_of_rising hu.concaveOn hzt hlt hxz hsx
  have hxy : w - π * q < w - L + q - π * q := by linarith
  by_cases hpi1 : π < 1
  · have hp1' : p < 1 := lt_trans hlo hpi1
    have h1p : (0:ℝ) < 1 - p := by linarith
    have hRpos : 0 < π * (1 - p) * sx := mul_pos (mul_pos hpi h1p) hsxpos
    have hLpos : 0 < p * (1 - π) * sy := by rw [hbal]; exact hRpos
    have hppos : 0 < p := by
      rcases eq_or_lt_of_le hp0 with h | h
      · exfalso; rw [← h] at hLpos; simp at hLpos
      · exact h
    have hone : (0:ℝ) < 1 - π := by linarith
    have hc : 0 < p * (1 - π) := mul_pos hppos hone
    have hsypos : 0 < sy := by
      rcases mul_pos_iff.mp hLpos with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · linarith
    have hanti := aux_supporting_slope_antitone hsx hsy hxy
    have hstep : p * (1 - π) * sy ≤ p * (1 - π) * sx := mul_le_mul_of_nonneg_left hanti hc.le
    have hkey : (π - p) * sx ≤ 0 := by nlinarith [hstep, hbal]
    linarith [mul_pos (sub_pos.mpr hlo) hsxpos, hkey]
  · have hpi1' : (1:ℝ) ≤ π := not_lt.mp hpi1
    have hyz : w - L + q - π * q ≤ w - π * L := by nlinarith
    have hsypos : 0 < sy := aux_slope_pos_of_rising hu.concaveOn hzt hlt hyz hsy
    rcases eq_or_lt_of_le hp1 with h1 | h1
    · have hpi1'' : (1:ℝ) < π := by rw [← h1]; exact hlo
      rw [h1] at hbal
      have hz0 : (1 - π) * sy = 0 := by linear_combination hbal
      nlinarith [hz0, mul_pos (sub_pos.mpr hpi1'') hsypos]
    · have h1p : (0:ℝ) < 1 - p := by linarith
      have hRpos : 0 < π * (1 - p) * sx := mul_pos (mul_pos hpi h1p) hsxpos
      have hLnp : p * (1 - π) * sy ≤ 0 := by
        have hml : (1:ℝ) - π ≤ 0 := by linarith
        have hpa : p * (1 - π) ≤ 0 := by nlinarith [hp0, hml]
        have hprod := mul_nonneg (neg_nonneg.mpr hpa) hsypos.le
        linarith [hprod]
      rw [hbal] at hLnp
      linarith

/-- (Internal helper for MIT2-P1(b2), not a registered item.) The mirror: when `u` takes
a larger value at some point below `w - π * L`, a loaded premium keeps every optimal
coverage at or above full coverage. -/
lemma aux_loaded_full_le_optimal_of_falling (u : ℝ → ℝ)
    (hu : StrictConcaveOn ℝ (Set.univ : Set ℝ) u) (w p L π q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hlo : p < π)
    (hfall : ∃ t : ℝ, t < w - π * L ∧ u (w - π * L) < u t)
    (hopt : IsOptimalCoverage u w p L π q) : L ≤ q := by
  by_contra hcon
  have hlt' : q < L := not_le.mp hcon
  obtain ⟨t, htz, hlt⟩ := hfall
  have hpi : 0 < π := lt_of_le_of_lt hp0 hlo
  obtain ⟨sx, sy, hsx, hsy, hbal⟩ :=
    (isOptimalCoverage_iff_isMarginalValueBalanced u w p L π q hu hp0 hp1).mp hopt
  have hxz : w - π * L ≤ w - π * q := by nlinarith
  have hsxneg : sx < 0 := aux_slope_neg_of_falling hu.concaveOn htz hlt hxz hsx
  have hyx : w - L + q - π * q < w - π * q := by linarith
  by_cases hpi1 : π < 1
  · have hp1' : p < 1 := lt_trans hlo hpi1
    have h1p : (0:ℝ) < 1 - p := by linarith
    have hRneg : π * (1 - p) * sx < 0 := mul_neg_of_pos_of_neg (mul_pos hpi h1p) hsxneg
    have hLneg : p * (1 - π) * sy < 0 := by rw [hbal]; exact hRneg
    have hppos : 0 < p := by
      rcases eq_or_lt_of_le hp0 with h | h
      · exfalso; rw [← h] at hLneg; simp at hLneg
      · exact h
    have hone : (0:ℝ) < 1 - π := by linarith
    have hc : 0 < p * (1 - π) := mul_pos hppos hone
    have hsyneg : sy < 0 := by
      rcases mul_neg_iff.mp hLneg with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · linarith
    have hanti := aux_supporting_slope_antitone hsy hsx hyx
    have hstep : p * (1 - π) * sx ≤ p * (1 - π) * sy := mul_le_mul_of_nonneg_left hanti hc.le
    have hkey : 0 ≤ (π - p) * sx := by nlinarith [hstep, hbal]
    nlinarith [hkey, hsxneg, sub_pos.mpr hlo]
  · have hpi1' : (1:ℝ) ≤ π := not_lt.mp hpi1
    have hyz : w - π * L ≤ w - L + q - π * q := by nlinarith
    have hsyneg : sy < 0 := aux_slope_neg_of_falling hu.concaveOn htz hlt hyz hsy
    rcases eq_or_lt_of_le hp1 with h1 | h1
    · have hpi1'' : (1:ℝ) < π := by rw [← h1]; exact hlo
      rw [h1] at hbal
      have hz0 : (1 - π) * sy = 0 := by linear_combination hbal
      nlinarith [hz0, mul_pos_of_neg_of_neg (by linarith : (1:ℝ) - π < 0) hsyneg]
    · have h1p : (0:ℝ) < 1 - p := by linarith
      have hRneg : π * (1 - p) * sx < 0 := mul_neg_of_pos_of_neg (mul_pos hpi h1p) hsxneg
      have hLnn : 0 ≤ p * (1 - π) * sy := by
        have hml : (1:ℝ) - π ≤ 0 := by linarith
        have hpa : p * (1 - π) ≤ 0 := by nlinarith [hp0, hml]
        have hprod := mul_nonneg (neg_nonneg.mpr hpa) (neg_nonneg.mpr hsyneg.le)
        linarith [hprod]
      rw [hbal] at hLnn
      linarith

/-- When the premium per dollar of coverage exceeds the loss probability, `π > p`, a
coverage `q` is optimal exactly when it balances marginal value and is bliss-aligned.

Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 1(b).
Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P1(b2)`. -/
theorem isOptimalCoverage_iff_isMarginalValueBalancedAndBlissAligned
    (u : ℝ → ℝ) (w p L π q : ℝ)
    (hu : StrictConcaveOn ℝ Set.univ u) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hload : π > p) :
    IsOptimalCoverage u w p L π q ↔
      IsMarginalValueBalancedAndBlissAligned u w p L π q := by
  constructor
  · intro hopt
    refine ⟨(isOptimalCoverage_iff_isMarginalValueBalanced u w p L π q hu hp0 hp1).mp hopt,
      ?_, ?_, ?_⟩
    · intro hrise
      exact aux_loaded_optimal_le_full_of_rising u hu w p L π q hp0 hp1 hload hrise hopt
    · intro hbliss
      exact aux_bliss_optimal_forces_full u hu w p L π q hp0 hp1 hload hbliss hopt
    · intro hfall
      exact aux_loaded_full_le_optimal_of_falling u hu w p L π q hp0 hp1 hload hfall hopt
  · rintro ⟨hbal, -⟩
    exact (isOptimalCoverage_iff_isMarginalValueBalanced u w p L π q hu hp0 hp1).mpr hbal

end Exams.MIT14121.PS2
