/-
Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 2.

The population of citizens the meter-feeding decision splits, what that split forces
on the parameters — sub-part (b)'s second ask — and how the set of citizens who feed
the meters moves with the parameters, which is sub-part (c)'s question. Question 2's
earlier results — the return to feeding, the elasticity vocabulary, sub-part (a)'s two
elasticities and their comparison,
and the wealth threshold of sub-part (b)'s first ask — are in `MeterFeeding.lean`, which
this file imports.

Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`.
-/
import Exams.MIT14121.MeterFeeding

namespace Exams.MIT14121.PS2

/-- **Both groups nonempty forces the meter to cost more than the expected fine** — MIT
14.121 Problem Set 2, Question 2(b), second ask, registered as the document prints it. The
hypotheses are sub-part (b)'s standing assumptions exactly as
`existsUnique_meterFeedingWealthSplit` carries them; the conclusion is the printed
inequality, with `p * f` rendering the document's own `pf`.

This is the **book-literal record** of the printed sentence and it is registered untouched.

READING: UNELECTED — the document assigns no behaviour at a zero return; every reading on which
the falsity certificate separates is registered as its own target and none is elected.

This record reads the printed "others parking illegally" as `meterFeedingReturn … ≤ 0`. A
compiling counterexample refutes **this statement, so read**; the verification of that artifact
is recorded in `ledger/audit-log/MIT14121-PS2.md`, the two `IN-ROUTE ARTIFACT VERIFICATION of
MIT2-P2 (MIT2-P2(b2))` entries of 2026-09-20, and that entry records the counterexample's parker
sitting at a zero return — so the certificate does not reach the sentence read with
`meterFeedingReturn … < 0`, which is registered separately at
`expectedFine_lt_meterCost_of_bothGroupsNonempty_of_strictParker` below. Our corrected version
for the reading registered here is
`expectedFine_lt_meterCost_of_bothGroupsNonempty_of_strictConcave` below, which adds the
condition `StrictConcaveOn ℝ Set.univ u` that the document does not print.

Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 2(b).
Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P2(b2)`. -/
theorem expectedFine_lt_meterCost_of_bothGroupsNonempty
    (u : ℝ → ℝ) (hsmooth : ∀ n : ℕ, Differentiable ℝ (iteratedDeriv n u))
    (hmono : StrictMono u) (hconc : ConcaveOn ℝ (Set.univ : Set ℝ) u)
    (m p f : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (wlo whi : ℝ)
    (hdec : AntitoneOn (fun w : ℝ => meterFeedingReturn u w m p f) (Set.Icc wlo whi))
    (hfeeder : ∃ w ∈ Set.Icc wlo whi, 0 < meterFeedingReturn u w m p f)
    (hparker : ∃ w ∈ Set.Icc wlo whi, meterFeedingReturn u w m p f ≤ 0) :
    p * f < m := by
  sorry

/-- (Internal helper for MIT2-P2(b2-strict), not a registered item.) A feeder and a parker
cannot both exist at a zero fine. -/
lemma aux_bothGroupsNonempty_fine_ne_zero (u : ℝ → ℝ) (hmono : StrictMono u)
    (m p f wlo whi : ℝ)
    (hfeeder : ∃ w ∈ Set.Icc wlo whi, 0 < meterFeedingReturn u w m p f)
    (hparker : ∃ w ∈ Set.Icc wlo whi, meterFeedingReturn u w m p f ≤ 0) :
    f ≠ 0 := by
  rintro rfl
  obtain ⟨a, -, ha⟩ := hfeeder
  obtain ⟨b, -, hb⟩ := hparker
  simp only [meterFeedingReturn, sub_zero] at ha hb
  have hA : u a < u (a - m) := by nlinarith [ha]
  have hB : u (b - m) ≤ u b := by nlinarith [hb]
  have h1 : a < a - m := hmono.lt_iff_lt.mp hA
  have h2 : b - m ≤ b := hmono.le_iff_le.mp hB
  linarith

/-- (Internal helper for MIT2-P2(b2-strict), not a registered item.) A feeder and a parker
cannot both exist at a zero detection probability. -/
lemma aux_bothGroupsNonempty_detectionProbability_pos (u : ℝ → ℝ) (hmono : StrictMono u)
    (m p f wlo whi : ℝ) (hp0 : 0 ≤ p)
    (hfeeder : ∃ w ∈ Set.Icc wlo whi, 0 < meterFeedingReturn u w m p f)
    (hparker : ∃ w ∈ Set.Icc wlo whi, meterFeedingReturn u w m p f ≤ 0) :
    0 < p := by
  rcases hp0.lt_or_eq with h | h
  · exact h
  · exfalso
    obtain ⟨a, -, ha⟩ := hfeeder
    obtain ⟨b, -, hb⟩ := hparker
    have ea : meterFeedingReturn u a m p f = u (a - m) - u a := by
      simp only [meterFeedingReturn, ← h]; ring
    have eb : meterFeedingReturn u b m p f = u (b - m) - u b := by
      simp only [meterFeedingReturn, ← h]; ring
    rw [ea] at ha
    rw [eb] at hb
    have h1 : a < a - m := hmono.lt_iff_lt.mp (by linarith)
    have h2 : b - m ≤ b := hmono.le_iff_le.mp (by linarith)
    linarith

/-- (Internal helper for MIT2-P2(b2-strict), not a registered item.) A feeder and a parker
cannot both exist at a detection probability of one. -/
lemma aux_bothGroupsNonempty_detectionProbability_lt_one (u : ℝ → ℝ) (hmono : StrictMono u)
    (m p f wlo whi : ℝ) (hp1 : p ≤ 1)
    (hfeeder : ∃ w ∈ Set.Icc wlo whi, 0 < meterFeedingReturn u w m p f)
    (hparker : ∃ w ∈ Set.Icc wlo whi, meterFeedingReturn u w m p f ≤ 0) :
    p < 1 := by
  rcases hp1.lt_or_eq with h | h
  · exact h
  · exfalso
    obtain ⟨a, -, ha⟩ := hfeeder
    obtain ⟨b, -, hb⟩ := hparker
    have ea : meterFeedingReturn u a m p f = u (a - m) - u (a - f) := by
      simp only [meterFeedingReturn, h]; ring
    have eb : meterFeedingReturn u b m p f = u (b - m) - u (b - f) := by
      simp only [meterFeedingReturn, h]; ring
    rw [ea] at ha
    rw [eb] at hb
    have h1 : a - f < a - m := hmono.lt_iff_lt.mp (by linarith)
    have h2 : b - m ≤ b - f := hmono.le_iff_le.mp (by linarith)
    linarith

/-- (Internal helper for MIT2-P2(b2-strict), not a registered item.) Under a strictly
concave index, a single parker at an interior detection probability and a nonzero fine
already forces the expected fine below the meter's cost. -/
lemma aux_strictConcave_expectedFine_lt_meterCost (u : ℝ → ℝ) (hmono : StrictMono u)
    (hsc : StrictConcaveOn ℝ (Set.univ : Set ℝ) u) (m p f w : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hf : f ≠ 0)
    (hpark : meterFeedingReturn u w m p f ≤ 0) :
    p * f < m := by
  have hne : w - f ≠ w := by intro hcon; exact hf (by linarith)
  have h := hsc.2 (Set.mem_univ (w - f)) (Set.mem_univ w) hne hp0
    (by linarith : (0:ℝ) < 1 - p) (by ring)
  simp only [smul_eq_mul] at h
  rw [show p * (w - f) + (1 - p) * w = w - p * f by ring] at h
  simp only [meterFeedingReturn] at hpark
  have hlt : u (w - m) < u (w - p * f) := by linarith
  have := hmono.lt_iff_lt.mp hlt
  linarith

/-- **Our corrected version**: under a *strictly* concave utility index, both groups
nonempty does force the meter to cost more than the expected fine — a self-set target, not
the document's printed claim.

READING: UNELECTED — the document assigns no behaviour at a zero return; every reading on which
the falsity certificate separates is registered as its own target and none is elected.

**Added condition, stated openly:** `(hsc : StrictConcaveOn ℝ Set.univ u)`. The document
prints "concave" with no strictness qualifier, so this condition is ours and not the
document's. It is load-bearing: without it the same statement is
`expectedFine_lt_meterCost_of_bothGroupsNonempty` above, which a compiling counterexample
refutes — see `ledger/audit-log/MIT14121-PS2.md`, the two `IN-ROUTE ARTIFACT VERIFICATION
of MIT2-P2 (MIT2-P2(b2))` entries of 2026-09-20. Every other binder is the registered one,
`hconc` included, so the difference from the record above is exactly this one binder — the
parker clause included, which this target reads as the record above reads it. The other
reading is registered at `expectedFine_lt_meterCost_of_bothGroupsNonempty_of_strictParker`
below, which carries no added condition at all.

Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 2(b).
Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P2(b2-strict)`. -/
theorem expectedFine_lt_meterCost_of_bothGroupsNonempty_of_strictConcave
    (u : ℝ → ℝ) (hsmooth : ∀ n : ℕ, Differentiable ℝ (iteratedDeriv n u))
    (hmono : StrictMono u) (hconc : ConcaveOn ℝ (Set.univ : Set ℝ) u)
    (hsc : StrictConcaveOn ℝ (Set.univ : Set ℝ) u)
    (m p f : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (wlo whi : ℝ)
    (hdec : AntitoneOn (fun w : ℝ => meterFeedingReturn u w m p f) (Set.Icc wlo whi))
    (hfeeder : ∃ w ∈ Set.Icc wlo whi, 0 < meterFeedingReturn u w m p f)
    (hparker : ∃ w ∈ Set.Icc wlo whi, meterFeedingReturn u w m p f ≤ 0) :
    p * f < m := by
  have hf : f ≠ 0 :=
    aux_bothGroupsNonempty_fine_ne_zero u hmono m p f wlo whi hfeeder hparker
  have hppos : 0 < p :=
    aux_bothGroupsNonempty_detectionProbability_pos u hmono m p f wlo whi hp0 hfeeder hparker
  have hplt : p < 1 :=
    aux_bothGroupsNonempty_detectionProbability_lt_one u hmono m p f wlo whi hp1 hfeeder hparker
  obtain ⟨w, -, hw⟩ := hparker
  exact aux_strictConcave_expectedFine_lt_meterCost u hmono hsc m p f w hppos hplt hf hw

/-- (Internal helper for MIT2-P2(b2-strictparker), not a registered item.) The weak
two-point concavity gap: the return to feeding the meter is at least the utility
difference between paying the meter and paying the expected fine. -/
lemma aux_meterFeedingReturn_jensen_gap (u : ℝ → ℝ)
    (hconc : ConcaveOn ℝ (Set.univ : Set ℝ) u) (m p f w : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    u (w - m) - u (w - p * f) ≤ meterFeedingReturn u w m p f := by
  have h := hconc.2 (Set.mem_univ (w - f)) (Set.mem_univ w) hp0
    (by linarith : (0:ℝ) ≤ 1 - p) (by ring)
  simp only [smul_eq_mul] at h
  rw [show p * (w - f) + (1 - p) * w = w - p * f by ring] at h
  simp only [meterFeedingReturn]
  linarith

/-- (Internal helper for MIT2-P2(b2-strictparker), not a registered item.) A single
strictly-preferring parker already forces the expected fine below the meter's cost, under
a merely concave index. -/
lemma aux_strictParker_expectedFine_lt_meterCost (u : ℝ → ℝ) (hmono : StrictMono u)
    (hconc : ConcaveOn ℝ (Set.univ : Set ℝ) u) (m p f w : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hpark : meterFeedingReturn u w m p f < 0) :
    p * f < m := by
  have hgap := aux_meterFeedingReturn_jensen_gap u hconc m p f w hp0 hp1
  have hlt : u (w - m) < u (w - p * f) := by linarith
  have hw := hmono.lt_iff_lt.mp hlt
  linarith

/-- **The printed sentence read with a strictly-preferring parker** — the same claim MIT 14.121
Problem Set 2, Question 2(b) prints, with "others parking illegally" read as
`meterFeedingReturn … < 0` instead of `… ≤ 0`. A self-set target registered beside the
book-literal record `expectedFine_lt_meterCost_of_bothGroupsNonempty` above, so that neither
reading of the unprinted tie-break is silently elected.

READING: UNELECTED — the document assigns no behaviour at a zero return; every reading on which
the falsity certificate separates is registered as its own target and none is elected.

Every binder is the record's, unchanged, except the parker clause, which is read strictly here;
**no condition is added**. The two readings differ at exactly one point, a citizen whose return
is zero, and the counterexample recorded against the record above has its parker there.

Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 2(b).
Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P2(b2-strictparker)`. -/
theorem expectedFine_lt_meterCost_of_bothGroupsNonempty_of_strictParker
    (u : ℝ → ℝ) (hsmooth : ∀ n : ℕ, Differentiable ℝ (iteratedDeriv n u))
    (hmono : StrictMono u) (hconc : ConcaveOn ℝ (Set.univ : Set ℝ) u)
    (m p f : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (wlo whi : ℝ)
    (hdec : AntitoneOn (fun w : ℝ => meterFeedingReturn u w m p f) (Set.Icc wlo whi))
    (hfeeder : ∃ w ∈ Set.Icc wlo whi, 0 < meterFeedingReturn u w m p f)
    (hparker : ∃ w ∈ Set.Icc wlo whi, meterFeedingReturn u w m p f < 0) :
    p * f < m := by
  obtain ⟨w, -, hw⟩ := hparker
  exact aux_strictParker_expectedFine_lt_meterCost u hmono hconc m p f w hp0 hp1 hw

/-- **The set of people who feed the meters** — the subject MIT 14.121 Problem Set 2,
Question 2(c) asks about: the citizens in the wealth range whose return to feeding the
meter is strictly positive.

The boundary is decided here and cannot be left unspoken as
`IsMeterFeedingWealthSplit` leaves it: a set holds every carrier point or none. `0 <` is
the side entries `MIT2-P2(b1)` and `MIT2-P2(b2)` of the faithfulness record already
register for a feeder, through the choice rule the extractor records as inferred. The
document assigns no behaviour at a zero return, so that is an election; it is adjudicated in
`ledger/audit-log/MIT14121-PS2.md`'s `AUDIT-VERDICT of MIT2-P2` of 2026-09-20 and in
`ledger/panel-rulings.md`'s `PANEL RULING on MIT2-P2` of the same date. It does not bite on
what the part-(c) targets below answer about this set: the same three comparative statics
hold of the set cut at `0 ≤`, on exactly their registered binders.

Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 2(c).
Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P2(c1)`. -/
def meterFeederSet (u : ℝ → ℝ) (m p f wlo whi : ℝ) : Set ℝ :=
  {w ∈ Set.Icc wlo whi | 0 < meterFeedingReturn u w m p f}

/-- **The feeder set grows as the fine rises** — the answer form `F` for MIT 14.121 Problem
Set 2, Question 2(c), for the parameter `f`. The growth is **weak**: `Monotone`, so no
citizen leaves the feeding group as the fine rises and some may join, and nothing is
claimed about any of them actually joining.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the document's.

Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 2(c).
Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P2(c1)`. -/
def IsFeederSetGrowingInFine (u : ℝ → ℝ) (m p wlo whi : ℝ) : Prop :=
  Monotone (fun f : ℝ => meterFeederSet u m p f wlo whi)

/-- (Internal helper for MIT2-P2(c1), not a registered item.) The return to feeding the
meter is monotone in the fine. -/
lemma aux_meterFeedingReturn_monotone_in_fine (u : ℝ → ℝ) (hu : Monotone u)
    (m p w : ℝ) (hp0 : 0 ≤ p) {f₁ f₂ : ℝ} (hf : f₁ ≤ f₂) :
    meterFeedingReturn u w m p f₁ ≤ meterFeedingReturn u w m p f₂ := by
  simp only [meterFeedingReturn]
  have h : u (w - f₂) ≤ u (w - f₁) := hu (by linarith)
  have hscaled : p * u (w - f₂) ≤ p * u (w - f₁) :=
    mul_le_mul_of_nonneg_left h hp0
  linarith

/-- **How the set of people who feed the meters changes with the fine** — MIT 14.121
Problem Set 2, Question 2(c), for the parameter `f`.

The fine is the parameter the question varies, so it is bound inside the conclusion and is
not a binder here. Sub-part (b)'s two standing assumptions on the return are likewise
absent, and their absence is recorded and reasoned in the faithfulness record's entry.

Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 2(c).
Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P2(c1)`. -/
theorem feederSet_growing_in_fine
    (u : ℝ → ℝ) (hsmooth : ∀ n : ℕ, Differentiable ℝ (iteratedDeriv n u))
    (hmono : StrictMono u) (hconc : ConcaveOn ℝ (Set.univ : Set ℝ) u)
    (m p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (wlo whi : ℝ) :
    IsFeederSetGrowingInFine u m p wlo whi := by
  intro f₁ f₂ hf w hw
  exact ⟨hw.1, lt_of_lt_of_le hw.2
    (aux_meterFeedingReturn_monotone_in_fine u hmono.monotone m p w hp0 hf)⟩

/-- **The feeder set shrinks as the meter costs more** — the answer form `F` for MIT 14.121
Problem Set 2, Question 2(c), for the parameter `m`. The shrinkage is **weak**: `Antitone`,
so no citizen joins the feeding group as the cost of the meter rises and some may leave, and
nothing is claimed about any of them actually leaving.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the document's.

Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 2(c).
Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P2(c2)`. -/
def IsFeederSetShrinkingInMeterCost (u : ℝ → ℝ) (p f wlo whi : ℝ) : Prop :=
  Antitone (fun m : ℝ => meterFeederSet u m p f wlo whi)

/-- (Internal helper for MIT2-P2(c2), not a registered item.) The return to feeding the
meter is antitone in the cost of the meter. -/
lemma aux_meterFeedingReturn_antitone_in_meterCost (u : ℝ → ℝ) (hu : Monotone u)
    (p f w : ℝ) {m₁ m₂ : ℝ} (hm : m₁ ≤ m₂) :
    meterFeedingReturn u w m₂ p f ≤ meterFeedingReturn u w m₁ p f := by
  simp only [meterFeedingReturn]
  have h : u (w - m₂) ≤ u (w - m₁) := hu (by linarith)
  linarith

/-- **How the set of people who feed the meters changes with the cost of the meter** — MIT
14.121 Problem Set 2, Question 2(c), for the parameter `m`.

The cost of the meter is the parameter the question varies, so it is bound inside the
conclusion and is not a binder here. Sub-part (b)'s two standing assumptions on the return
are likewise absent, and their absence is recorded and reasoned in the faithfulness record's
entry. The set this answers about is `meterFeederSet`, registered at that record's entry
`MIT2-P2(c1)` and reused unchanged.

Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 2(c).
Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P2(c2)`. -/
theorem feederSet_shrinking_in_meterCost
    (u : ℝ → ℝ) (hsmooth : ∀ n : ℕ, Differentiable ℝ (iteratedDeriv n u))
    (hmono : StrictMono u) (hconc : ConcaveOn ℝ (Set.univ : Set ℝ) u)
    (p f : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (wlo whi : ℝ) :
    IsFeederSetShrinkingInMeterCost u p f wlo whi := by
  intro m₁ m₂ hm w hw
  exact ⟨hw.1, lt_of_lt_of_le hw.2
    (aux_meterFeedingReturn_antitone_in_meterCost u hmono.monotone p f w hm)⟩

/-- **The feeder set moves with the detection probability according to the sign of the
fine** — the answer form `F` for MIT 14.121 Problem Set 2, Question 2(c), for the parameter
`p`. Where the fine is non-negative the set of meter-feeders grows as detection becomes more
likely; where it is non-positive it shrinks. Both movements are **weak**, and both are
asserted only over the printed range of the detection probability, `Set.Icc 0 1`. At a zero
fine both conjuncts apply and both hold: the return to feeding is then `u (w₀ - m) - u w₀`,
which does not mention the detection probability, so the set does not move at all.

ANSWER-FORM: OURS — the document prints only the question; F is ours, not the document's.

Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 2(c).
Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P2(c3)`. -/
def IsFeederSetMovingWithDetectionProbabilityByFineSign
    (u : ℝ → ℝ) (m f wlo whi : ℝ) : Prop :=
  (0 ≤ f → MonotoneOn (fun p : ℝ => meterFeederSet u m p f wlo whi) (Set.Icc 0 1)) ∧
  (f ≤ 0 → AntitoneOn (fun p : ℝ => meterFeederSet u m p f wlo whi) (Set.Icc 0 1))

/-- (Internal helper for MIT2-P2(c3), not a registered item.) Moving the detection
probability changes the return to feeding the meter by the displacement times
`u w - u (w - f)`. -/
lemma aux_meterFeedingReturn_detectionProbability_diff (u : ℝ → ℝ) (m f w p₁ p₂ : ℝ) :
    meterFeedingReturn u w m p₂ f - meterFeedingReturn u w m p₁ f
      = (p₂ - p₁) * (u w - u (w - f)) := by
  rw [aux_meterFeedingReturn_eq_affine, aux_meterFeedingReturn_eq_affine]
  ring

/-- (Internal helper for MIT2-P2(c3), not a registered item.) Where the fine is
non-negative, the return to feeding the meter is monotone in the detection probability. -/
lemma aux_meterFeedingReturn_monotone_in_detectionProbability (u : ℝ → ℝ) (hu : Monotone u)
    (m f w : ℝ) (hf : 0 ≤ f) {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) :
    meterFeedingReturn u w m p₁ f ≤ meterFeedingReturn u w m p₂ f := by
  have hslope : u (w - f) ≤ u w := hu (by linarith)
  have hprod : 0 ≤ (p₂ - p₁) * (u w - u (w - f)) :=
    mul_nonneg (by linarith) (by linarith)
  have hdiff := aux_meterFeedingReturn_detectionProbability_diff u m f w p₁ p₂
  linarith

/-- (Internal helper for MIT2-P2(c3), not a registered item.) Where the fine is
non-positive, the return to feeding the meter is antitone in the detection probability. -/
lemma aux_meterFeedingReturn_antitone_in_detectionProbability (u : ℝ → ℝ) (hu : Monotone u)
    (m f w : ℝ) (hf : f ≤ 0) {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) :
    meterFeedingReturn u w m p₂ f ≤ meterFeedingReturn u w m p₁ f := by
  have hslope : u w ≤ u (w - f) := hu (by linarith)
  have hprod : (p₂ - p₁) * (u w - u (w - f)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hdiff := aux_meterFeedingReturn_detectionProbability_diff u m f w p₁ p₂
  linarith

/-- **How the set of people who feed the meters changes with the detection probability** —
MIT 14.121 Problem Set 2, Question 2(c), for the parameter `p`.

The detection probability is the parameter the question varies, so it is bound inside the
conclusion and is not a binder here; the range the printed noun "probability" gives it is
carried at the conclusion instead, as the domain of the two scoped movements. The sign
condition on the fine likewise stands inside the answer form, never on a binder, and
sub-part (b)'s two standing assumptions on the return are absent; all three are recorded and
reasoned in the faithfulness record's entry. The set this answers about is `meterFeederSet`,
registered at that record's entry `MIT2-P2(c1)` and reused unchanged.

Source: `exams/pdf/mit-14121/MIT14121-PS2.pdf` — MIT 14.121 Problem Set 2, Question 2(c).
Faithfulness record: `ledger/exam-reference/MIT14121-PS2.md`, entry `MIT2-P2(c3)`. -/
theorem feederSet_moving_with_detectionProbability_by_fineSign
    (u : ℝ → ℝ) (hsmooth : ∀ n : ℕ, Differentiable ℝ (iteratedDeriv n u))
    (hmono : StrictMono u) (hconc : ConcaveOn ℝ (Set.univ : Set ℝ) u)
    (m f wlo whi : ℝ) :
    IsFeederSetMovingWithDetectionProbabilityByFineSign u m f wlo whi := by
  constructor
  · intro hf p₁ hp₁ p₂ hp₂ hp w hw
    exact ⟨hw.1, lt_of_lt_of_le hw.2
      (aux_meterFeedingReturn_monotone_in_detectionProbability u hmono.monotone m f w hf hp)⟩
  · intro hf p₁ hp₁ p₂ hp₂ hp w hw
    exact ⟨hw.1, lt_of_lt_of_le hw.2
      (aux_meterFeedingReturn_antitone_in_detectionProbability u hmono.monotone m f w hf hp)⟩

end Exams.MIT14121.PS2
