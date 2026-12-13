/-
Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 2.

The one-day feed-the-meter decision of a town of von Neumann-Morgenstern citizens who
share a utility index over wealth: the return to feeding the meter, the elasticity
vocabulary the question uses, the two elasticities asked for in sub-part (a) — with
respect to the probability that a violation is spotted, and with respect to the fine —
the comparison between them that sub-part (a) closes with, and the wealth threshold that
splits the population in sub-part (b).

Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`.
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic

namespace Exams.MIT14121.PS2

/-- **The elasticity of `g` at `x`** — the notion MIT 14.121 Problem Set 2, Question 2(a)
names.

Rendering elected: `x / g x * deriv g x`, unsigned — no absolute value is taken. Lean's
division is total, so this value is `0` wherever `g x = 0`, and likewise wherever `g` is
not differentiable at `x`.

This rendering is a named component of the answer form
`IsResponsivenessOrderedByReturnSign`, registered and frozen at entry `MIT2-P2(a3)` of the
faithfulness record below. `ledger/audit-log/MIT14121-PS2.md` records that this value equals
`x * logDeriv g x` for Mathlib's `logDeriv`, and the disposition of that record.

Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 2(a).
Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P2(a1)`. -/
noncomputable def elasticity (g : ℝ → ℝ) (x : ℝ) : ℝ := x / g x * deriv g x

/-- **Δ — the return to the agent from feeding the meter**: `u (w₀ - m)` is the utility of
paying the meter, the bracketed term the expected utility of not paying it, and the return
is their difference. `u` — the utility index over wealth that every citizen shares; `w₀` —
the citizen's initial wealth; `m` — the cost of the meter; `p` — the probability that a
violation is spotted; `f` — the fine levied when it is.

Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 2.
Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P2(a1)`. -/
noncomputable def meterFeedingReturn (u : ℝ → ℝ) (w₀ m p f : ℝ) : ℝ :=
  u (w₀ - m) - (p * u (w₀ - f) + (1 - p) * u w₀)

/-- **The expected utility cost of the fine, as a share of the return to feeding** — the
answer form `F` for MIT 14.121 Problem Set 2, Question 2(a), with respect to `p`. The
numerator `p * (u w₀ - u (w₀ - f))` is the expected utility cost of the fine; the
denominator is `meterFeedingReturn u w₀ m p f`.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the document's.

Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 2(a).
Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P2(a1)`. -/
noncomputable def expectedFineCostShare (u : ℝ → ℝ) (w₀ m p f : ℝ) : ℝ :=
  p * (u w₀ - u (w₀ - f)) / meterFeedingReturn u w₀ m p f

/-- **The fine times the expected marginal utility of post-fine wealth, as a share of the
return to feeding** — the answer form `F` for MIT 14.121 Problem Set 2, Question 2(a),
with respect to `f`. The numerator `p * f * deriv u (w₀ - f)` is the fine multiplied by
`p * deriv u (w₀ - f)`, which is the derivative of `meterFeedingReturn u w₀ m p` in its
fine argument; the denominator is `meterFeedingReturn u w₀ m p f`.

Under the binder `hsmooth` that the registered statements carry, `u` is differentiable, so
`deriv u (w₀ - f)` is a genuine derivative and not Lean's junk value.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the document's.

Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 2(a).
Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P2(a2)`. -/
noncomputable def expectedMarginalFineCostShare (u : ℝ → ℝ) (w₀ m p f : ℝ) : ℝ :=
  p * f * deriv u (w₀ - f) / meterFeedingReturn u w₀ m p f

/-- (Internal helper for MIT2-P2(a1), not a registered item.) `meterFeedingReturn` is
affine in its detection-probability argument: it is `u (w₀ - m) - u w₀` plus that
probability times `u w₀ - u (w₀ - f)`. -/
lemma aux_meterFeedingReturn_eq_affine (u : ℝ → ℝ) (w₀ m q f : ℝ) :
    meterFeedingReturn u w₀ m q f
      = (u (w₀ - m) - u w₀) + q * (u w₀ - u (w₀ - f)) := by
  simp only [meterFeedingReturn]
  ring

/-- (Internal helper for MIT2-P2(a1), not a registered item.) The same equality as an
equality of functions of the detection probability. -/
lemma aux_meterFeedingReturn_detectionProbability_eq_affine (u : ℝ → ℝ) (w₀ m f : ℝ) :
    (fun q : ℝ => meterFeedingReturn u w₀ m q f)
      = fun q : ℝ => (u (w₀ - m) - u w₀) + q * (u w₀ - u (w₀ - f)) := by
  funext q
  exact aux_meterFeedingReturn_eq_affine u w₀ m q f

/-- (Internal helper for MIT2-P2(a1), not a registered item.) At every point, the return
to feeding the meter has derivative `u w₀ - u (w₀ - f)` in the detection probability. -/
lemma aux_hasDerivAt_meterFeedingReturn_detectionProbability (u : ℝ → ℝ) (w₀ m f p : ℝ) :
    HasDerivAt (fun q : ℝ => meterFeedingReturn u w₀ m q f) (u w₀ - u (w₀ - f)) p := by
  rw [aux_meterFeedingReturn_detectionProbability_eq_affine, hasDerivAt_iff_hasFDerivAt]
  exact HasFDerivAt.const_add _
    (ContinuousLinearMap.hasFDerivAt
      (ContinuousLinearMap.toSpanSingleton ℝ (u w₀ - u (w₀ - f))))

/-- (Internal helper for MIT2-P2(a1), not a registered item.) That derivative is therefore
the value `deriv` takes there. -/
lemma aux_deriv_meterFeedingReturn_detectionProbability (u : ℝ → ℝ) (w₀ m f p : ℝ) :
    deriv (fun q : ℝ => meterFeedingReturn u w₀ m q f) p = u w₀ - u (w₀ - f) :=
  (aux_hasDerivAt_meterFeedingReturn_detectionProbability u w₀ m f p).deriv

/-- **The elasticity of the return to feeding the meter with respect to the probability
that a violation is spotted** — MIT 14.121 Problem Set 2, Question 2(a), first ask.

`contDiff_of_differentiable_iteratedDeriv` and `ContDiff.differentiable_iteratedDeriv`
carry `hsmooth` to and from `ContDiff ℝ ∞ u`.

Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 2(a).
Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P2(a1)`. -/
theorem elasticity_meterFeedingReturn_detectionProbability_eq_expectedFineCostShare
    (u : ℝ → ℝ) (hsmooth : ∀ n : ℕ, Differentiable ℝ (iteratedDeriv n u))
    (hmono : StrictMono u) (hconc : ConcaveOn ℝ (Set.univ : Set ℝ) u)
    (w₀ m p f : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    elasticity (fun q : ℝ => meterFeedingReturn u w₀ m q f) p
      = expectedFineCostShare u w₀ m p f := by
  simp only [elasticity, expectedFineCostShare,
    aux_deriv_meterFeedingReturn_detectionProbability]
  ring

/-- (Internal helper for MIT2-P2(a2), not a registered item.) As a function of the fine,
`meterFeedingReturn` is a constant minus `p` times `u (w₀ - ·)`. -/
lemma aux_meterFeedingReturn_fine_eq_shifted (u : ℝ → ℝ) (w₀ m p : ℝ) :
    (fun y : ℝ => meterFeedingReturn u w₀ m p y)
      = fun y : ℝ => (u (w₀ - m) - (1 - p) * u w₀) - p * u (w₀ - y) := by
  funext y
  rw [aux_meterFeedingReturn_eq_affine]
  ring

/-- (Internal helper for MIT2-P2(a2), not a registered item.) Where `u` is differentiable
at `w₀ - f`, the return to feeding the meter has derivative `p * deriv u (w₀ - f)` in the
fine at `f`. -/
lemma aux_hasDerivAt_meterFeedingReturn_fine (u : ℝ → ℝ) (w₀ m p f : ℝ)
    (hd : DifferentiableAt ℝ u (w₀ - f)) :
    HasDerivAt (fun y : ℝ => meterFeedingReturn u w₀ m p y) (p * deriv u (w₀ - f)) f := by
  have hin : HasFDerivAt (fun y : ℝ => w₀ - y) (-(ContinuousLinearMap.id ℝ ℝ)) f :=
    (ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.id ℝ ℝ)).const_sub w₀
  have hout : HasFDerivAt u
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv u (w₀ - f))) (w₀ - f) :=
    hd.hasDerivAt.hasFDerivAt
  have hsc := (HasFDerivAt.comp f hout hin).const_smul p
  have hfun : (p • fun y : ℝ => u ((fun z : ℝ => w₀ - z) y))
      = fun y : ℝ => p * u (w₀ - y) := by
    funext y
    simp [Pi.smul_apply, smul_eq_mul]
  rw [Function.comp_def, hfun] at hsc
  have hfd : HasFDerivAt (fun y : ℝ => (u (w₀ - m) - (1 - p) * u w₀) - p * u (w₀ - y))
      (ContinuousLinearMap.toSpanSingleton ℝ (p * deriv u (w₀ - f))) f :=
    (hsc.const_sub (u (w₀ - m) - (1 - p) * u w₀)).congr_fderiv
      (by ext; simp [ContinuousLinearMap.toSpanSingleton_apply])
  rw [aux_meterFeedingReturn_fine_eq_shifted]
  exact hasDerivAt_iff_hasFDerivAt.mpr hfd

/-- (Internal helper for MIT2-P2(a2), not a registered item.) That derivative is therefore
the value `deriv` takes there. -/
lemma aux_deriv_meterFeedingReturn_fine (u : ℝ → ℝ) (w₀ m p f : ℝ)
    (hd : DifferentiableAt ℝ u (w₀ - f)) :
    deriv (fun y : ℝ => meterFeedingReturn u w₀ m p y) f = p * deriv u (w₀ - f) :=
  (aux_hasDerivAt_meterFeedingReturn_fine u w₀ m p f hd).deriv

/-- **The elasticity of the return to feeding the meter with respect to the fine** — MIT
14.121 Problem Set 2, Question 2(a), second ask.

Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 2(a).
Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P2(a2)`. -/
theorem elasticity_meterFeedingReturn_fine_eq_expectedMarginalFineCostShare
    (u : ℝ → ℝ) (hsmooth : ∀ n : ℕ, Differentiable ℝ (iteratedDeriv n u))
    (hmono : StrictMono u) (hconc : ConcaveOn ℝ (Set.univ : Set ℝ) u)
    (w₀ m p f : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    elasticity (fun y : ℝ => meterFeedingReturn u w₀ m p y) f
      = expectedMarginalFineCostShare u w₀ m p f := by
  have hu : Differentiable ℝ u := by simpa [iteratedDeriv_zero] using hsmooth 0
  simp only [elasticity, expectedMarginalFineCostShare,
    aux_deriv_meterFeedingReturn_fine u w₀ m p f (hu (w₀ - f))]
  ring

/-- **The two elasticities are ordered by the sign of the return to feeding** — the answer
form `F` for MIT 14.121 Problem Set 2, Question 2(a), third ask. Where
`meterFeedingReturn u w₀ m p f` is positive the elasticity in the fine is the larger of the
two; where it is negative the elasticity in the detection probability is. At a zero return
neither conjunct applies and this form says nothing.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the document's.

Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 2(a).
Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P2(a3)`. -/
def IsResponsivenessOrderedByReturnSign (u : ℝ → ℝ) (w₀ m p f : ℝ) : Prop :=
  (0 < meterFeedingReturn u w₀ m p f →
      elasticity (fun q : ℝ => meterFeedingReturn u w₀ m q f) p
        ≤ elasticity (fun y : ℝ => meterFeedingReturn u w₀ m p y) f) ∧
  (meterFeedingReturn u w₀ m p f < 0 →
      elasticity (fun y : ℝ => meterFeedingReturn u w₀ m p y) f
        ≤ elasticity (fun q : ℝ => meterFeedingReturn u w₀ m q f) p)

/-- (Internal helper for MIT2-P2(a3), not a registered item.) For a concave `u`
differentiable at `w₀ - f`, the chord from `w₀ - f` to `w₀` lies below the tangent there:
`u w₀ - u (w₀ - f) ≤ f * deriv u (w₀ - f)`, at every sign of `f`. -/
lemma aux_responsiveness_tangent_gap (u : ℝ → ℝ)
    (hcv : ConcaveOn ℝ (Set.univ : Set ℝ) u) (w₀ f : ℝ)
    (hd : DifferentiableAt ℝ u (w₀ - f)) :
    u w₀ - u (w₀ - f) ≤ f * deriv u (w₀ - f) := by
  rcases lt_trichotomy f 0 with hf | hf | hf
  · have hlt : w₀ < w₀ - f := by linarith
    have h := hcv.deriv_le_slope (Set.mem_univ w₀) (Set.mem_univ (w₀ - f)) hlt hd
    rw [slope_def_field] at h
    have hpos : (0:ℝ) < -f := by linarith
    have h2 : deriv u (w₀ - f) * (-f) ≤ (u (w₀ - f) - u w₀) / (w₀ - f - w₀) * (-f) :=
      mul_le_mul_of_nonneg_right h hpos.le
    rw [show w₀ - f - w₀ = -f by ring, div_mul_cancel₀ _ (ne_of_gt hpos)] at h2
    linarith
  · subst hf
    simp
  · have hlt : w₀ - f < w₀ := by linarith
    have h := hcv.slope_le_deriv (Set.mem_univ (w₀ - f)) (Set.mem_univ w₀) hlt hd
    rw [slope_def_field] at h
    have h2 : (u w₀ - u (w₀ - f)) / (w₀ - (w₀ - f)) * f ≤ deriv u (w₀ - f) * f :=
      mul_le_mul_of_nonneg_right h hf.le
    rw [show w₀ - (w₀ - f) = f by ring, div_mul_cancel₀ _ (ne_of_gt hf)] at h2
    linarith

/-- (Internal helper for MIT2-P2(a3), not a registered item.) The tangent gap scaled by a
nonnegative `p`: the numerator of the elasticity in the detection probability is at most
the numerator of the elasticity in the fine. -/
lemma aux_responsiveness_numerator_le (u : ℝ → ℝ)
    (hcv : ConcaveOn ℝ (Set.univ : Set ℝ) u) (w₀ p f : ℝ) (hp : 0 ≤ p)
    (hd : DifferentiableAt ℝ u (w₀ - f)) :
    p * (u w₀ - u (w₀ - f)) ≤ p * f * deriv u (w₀ - f) := by
  have h := mul_le_mul_of_nonneg_left (aux_responsiveness_tangent_gap u hcv w₀ f hd) hp
  linarith [h]

/-- **Which policy change the citizens are more responsive to** — MIT 14.121 Problem Set 2,
Question 2(a), third ask.

Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 2(a).
Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P2(a3)`. -/
theorem responsiveness_ordered_by_return_sign
    (u : ℝ → ℝ) (hsmooth : ∀ n : ℕ, Differentiable ℝ (iteratedDeriv n u))
    (hmono : StrictMono u) (hconc : ConcaveOn ℝ (Set.univ : Set ℝ) u)
    (w₀ m p f : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsResponsivenessOrderedByReturnSign u w₀ m p f := by
  have hu : Differentiable ℝ u := by simpa [iteratedDeriv_zero] using hsmooth 0
  have hnum := aux_responsiveness_numerator_le u hconc w₀ p f hp0 (hu (w₀ - f))
  have eP := elasticity_meterFeedingReturn_detectionProbability_eq_expectedFineCostShare
    u hsmooth hmono hconc w₀ m p f hp0 hp1
  have eF := elasticity_meterFeedingReturn_fine_eq_expectedMarginalFineCostShare
    u hsmooth hmono hconc w₀ m p f hp0 hp1
  constructor
  · intro h
    rw [eP, eF]
    simp only [expectedFineCostShare, expectedMarginalFineCostShare]
    exact div_le_div_of_nonneg_right hnum h.le
  · intro h
    rw [eP, eF]
    simp only [expectedFineCostShare, expectedMarginalFineCostShare]
    exact div_le_div_of_nonpos_of_le h.le hnum

/-- **The population splits at a critical wealth** — the answer form `F` for MIT 14.121
Problem Set 2, Question 2(b), first ask. `wstar` lies in the wealth range; every citizen in
the range strictly poorer than `wstar` has a strictly positive return to feeding the meter,
and every citizen in the range strictly richer than `wstar` has a non-positive one. Nothing
is asserted at `wstar` itself, so no behaviour is assigned at a zero return.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the document's.

Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 2(b).
Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P2(b1)`. -/
def IsMeterFeedingWealthSplit (u : ℝ → ℝ) (m p f wlo whi wstar : ℝ) : Prop :=
  wstar ∈ Set.Icc wlo whi ∧
  (∀ w ∈ Set.Icc wlo whi, w < wstar → 0 < meterFeedingReturn u w m p f) ∧
  (∀ w ∈ Set.Icc wlo whi, wstar < w → meterFeedingReturn u w m p f ≤ 0)

/-- (Internal helper for MIT2-P2(b1), not a registered item.) Two wealths that both split
the population are equal. -/
lemma aux_meterFeedingWealthSplit_unique (u : ℝ → ℝ) (m p f wlo whi a b : ℝ)
    (ha : IsMeterFeedingWealthSplit u m p f wlo whi a)
    (hb : IsMeterFeedingWealthSplit u m p f wlo whi b) :
    a = b := by
  obtain ⟨haIcc, haLo, haHi⟩ := ha
  obtain ⟨hbIcc, hbLo, hbHi⟩ := hb
  rw [Set.mem_Icc] at haIcc hbIcc
  rcases lt_trichotomy a b with h | h | h
  · obtain ⟨c, hac, hcb⟩ := exists_between h
    have hc : c ∈ Set.Icc wlo whi := by
      rw [Set.mem_Icc]
      constructor <;> linarith [haIcc.1, haIcc.2, hbIcc.1, hbIcc.2]
    have h1 : meterFeedingReturn u c m p f ≤ 0 := haHi c hc hac
    have h2 : 0 < meterFeedingReturn u c m p f := hbLo c hc hcb
    linarith
  · exact h
  · obtain ⟨c, hbc, hca⟩ := exists_between h
    have hc : c ∈ Set.Icc wlo whi := by
      rw [Set.mem_Icc]
      constructor <;> linarith [haIcc.1, haIcc.2, hbIcc.1, hbIcc.2]
    have h1 : meterFeedingReturn u c m p f ≤ 0 := hbHi c hc hbc
    have h2 : 0 < meterFeedingReturn u c m p f := haLo c hc hca
    linarith

/-- (Internal helper for MIT2-P2(b1), not a registered item.) The supremum of the feeders
in range splits the population. -/
lemma aux_meterFeedingWealthSplit_sSup (u : ℝ → ℝ) (m p f wlo whi : ℝ)
    (hdec : AntitoneOn (fun w : ℝ => meterFeedingReturn u w m p f) (Set.Icc wlo whi))
    (hfeeder : ∃ w ∈ Set.Icc wlo whi, 0 < meterFeedingReturn u w m p f) :
    IsMeterFeedingWealthSplit u m p f wlo whi
      (sSup {w | w ∈ Set.Icc wlo whi ∧ 0 < meterFeedingReturn u w m p f}) := by
  set S : Set ℝ := {w | w ∈ Set.Icc wlo whi ∧ 0 < meterFeedingReturn u w m p f} with hS
  obtain ⟨w₀, hw₀Icc, hw₀pos⟩ := hfeeder
  have hne : S.Nonempty := ⟨w₀, hw₀Icc, hw₀pos⟩
  have hsub : S ⊆ Set.Icc wlo whi := fun x hx => hx.1
  have hbdd : BddAbove S := BddAbove.mono hsub bddAbove_Icc
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.mem_Icc]
    constructor
    · have h1 : wlo ≤ w₀ := (Set.mem_Icc.mp hw₀Icc).1
      have h2 : w₀ ≤ sSup S := le_csSup hbdd ⟨hw₀Icc, hw₀pos⟩
      linarith
    · exact csSup_le hne (fun x hx => (Set.mem_Icc.mp hx.1).2)
  · intro w hwIcc hlt
    obtain ⟨s, hsS, hws⟩ := exists_lt_of_lt_csSup hne hlt
    have hanti : meterFeedingReturn u s m p f ≤ meterFeedingReturn u w m p f :=
      hdec hwIcc hsS.1 (le_of_lt hws)
    linarith [hsS.2]
  · intro w hwIcc hgt
    by_contra hcon
    have hpos : 0 < meterFeedingReturn u w m p f := not_le.mp hcon
    have hle : w ≤ sSup S := le_csSup hbdd ⟨hwIcc, hpos⟩
    linarith

/-- **The expression that determines which group feeds meters and which parks illegally**
— MIT 14.121 Problem Set 2, Question 2(b), first ask. `wlo` and `whi` render the printed
endpoints of the wealth range, whose own symbols are not Lean identifiers.

Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 2(b).
Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P2(b1)`. -/
theorem existsUnique_meterFeedingWealthSplit
    (u : ℝ → ℝ) (hsmooth : ∀ n : ℕ, Differentiable ℝ (iteratedDeriv n u))
    (hmono : StrictMono u) (hconc : ConcaveOn ℝ (Set.univ : Set ℝ) u)
    (m p f : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (wlo whi : ℝ)
    (hdec : AntitoneOn (fun w : ℝ => meterFeedingReturn u w m p f) (Set.Icc wlo whi))
    (hfeeder : ∃ w ∈ Set.Icc wlo whi, 0 < meterFeedingReturn u w m p f)
    (hparker : ∃ w ∈ Set.Icc wlo whi, meterFeedingReturn u w m p f ≤ 0) :
    ∃! wstar : ℝ, IsMeterFeedingWealthSplit u m p f wlo whi wstar := by
  refine existsUnique_of_exists_of_unique
    ⟨_, aux_meterFeedingWealthSplit_sSup u m p f wlo whi hdec hfeeder⟩ ?_
  intro y₁ y₂ h₁ h₂
  exact aux_meterFeedingWealthSplit_unique u m p f wlo whi y₁ y₂ h₁ h₂

end Exams.MIT14121.PS2
