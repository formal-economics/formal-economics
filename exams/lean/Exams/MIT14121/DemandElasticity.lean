/-
`exams/pdf/mit-14121/MIT14121-PS6.pdf` — MIT 14.121 Problem Set 6, Question 2: price elasticity
of demand. Externally authored problem set; not a Rubinstein book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS6.md`, entries
`MIT6-P2-T1`, `MIT6-P2-T2`, `MIT6-P2-T3`, `MIT6-P2-T3-book`, `MIT6-P2-T5-N1` and `MIT6-P2-T5-N2`.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Mul

namespace Exams.MIT14121.PS6

-- (Internal helper, not a book item.)
theorem aux_abs_mul_div_eq_of_nonpos (d p q : ℝ) (hd : d ≤ 0) (hq : 0 < q) :
    |d * p / q| = |p| * (-(d / q)) := by
  rw [abs_div, abs_mul, abs_of_nonpos hd, abs_of_pos hq]
  ring

-- (Internal helper, not a book item.)
theorem aux_deriv_nonpos_of_antitoneOn {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : AntitoneOn f s) {x : ℝ} (hx : x ∈ s) : deriv f x ≤ 0 := by
  rw [← derivWithin_of_isOpen hs hx]
  exact hf.derivWithin_nonpos

-- (Internal helper, not a book item.)
theorem aux_nonneg_of_monotoneOn_hasDerivAt {F : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hF : MonotoneOn F s) {x c : ℝ} (hx : x ∈ s) (hd : HasDerivAt F c x) : 0 ≤ c := by
  rw [← hd.deriv, ← derivWithin_of_isOpen hs hx]
  exact hF.derivWithin_nonneg

-- (Internal helper, not a book item.)
theorem aux_le_of_hasDerivAt_nonneg_Ioo {F F' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x) (hnn : ∀ x ∈ Set.Ioo a b, 0 ≤ F' x) :
    F a ≤ F b := by
  have hmono : MonotoneOn F (Set.Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (HasDerivAt.continuousOn hd)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) (fun x hx => hnn x ?_)
    rwa [interior_Icc] at hx
  exact hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

-- (Internal helper, not a book item.)
theorem aux_monotoneOn_of_hasDerivAt_nonneg_of_ne {F F' : ℝ → ℝ} {s : Set ℝ} (c : ℝ)
    (hs : s.OrdConnected) (hd : ∀ x ∈ s, HasDerivAt F (F' x) x)
    (hnn : ∀ x ∈ s, x ≠ c → 0 ≤ F' x) : MonotoneOn F s := by
  intro a ha b hb hab
  have hsub : Set.Icc a b ⊆ s := hs.out ha hb
  rcases le_or_gt c a with hca | hac
  · exact aux_le_of_hasDerivAt_nonneg_Ioo hab (fun x hx => hd x (hsub hx))
      (fun x hx => hnn x (hsub (Set.Ioo_subset_Icc_self hx)) (ne_of_gt (lt_of_le_of_lt hca hx.1)))
  rcases le_or_gt b c with hbc | hcb
  · exact aux_le_of_hasDerivAt_nonneg_Ioo hab (fun x hx => hd x (hsub hx))
      (fun x hx => hnn x (hsub (Set.Ioo_subset_Icc_self hx)) (ne_of_lt (lt_of_lt_of_le hx.2 hbc)))
  have h1 : F a ≤ F c :=
    aux_le_of_hasDerivAt_nonneg_Ioo hac.le
      (fun x hx => hd x (hsub ⟨hx.1, hx.2.trans hcb.le⟩))
      (fun x hx => hnn x (hsub ⟨hx.1.le, hx.2.le.trans hcb.le⟩) (ne_of_lt hx.2))
  have h2 : F c ≤ F b :=
    aux_le_of_hasDerivAt_nonneg_Ioo hcb.le
      (fun x hx => hd x (hsub ⟨hac.le.trans hx.1, hx.2⟩))
      (fun x hx => hnn x (hsub ⟨hac.le.trans hx.1.le, hx.2.le⟩) (ne_of_gt hx.1))
  exact h1.trans h2

-- (Internal helper, not a book item.)
theorem aux_abs_elasticity_le_iff_monotoneOn_logDiff (f₀ f₁ : ℝ → ℝ) (s : Set ℝ)
    (hs : IsOpen s ∧ s.OrdConnected)
    (hdown₀ : AntitoneOn f₀ s) (hdown₁ : AntitoneOn f₁ s)
    (hdiff₀ : ∀ p ∈ s, DifferentiableAt ℝ f₀ p) (hdiff₁ : ∀ p ∈ s, DifferentiableAt ℝ f₁ p)
    (hpos₀ : ∀ p ∈ s, 0 < f₀ p) (hpos₁ : ∀ p ∈ s, 0 < f₁ p) :
    (∀ p ∈ s, |deriv f₁ p * p / f₁ p| ≤ |deriv f₀ p * p / f₀ p|) ↔
      MonotoneOn (fun x => Real.log (f₁ x) - Real.log (f₀ x)) s := by
  have hH : ∀ x ∈ s, HasDerivAt (fun x => Real.log (f₁ x) - Real.log (f₀ x))
      (deriv f₁ x / f₁ x - deriv f₀ x / f₀ x) x := fun x hx =>
    ((hdiff₁ x hx).hasDerivAt.log (hpos₁ x hx).ne').fun_sub
      ((hdiff₀ x hx).hasDerivAt.log (hpos₀ x hx).ne')
  have hE₀ : ∀ p ∈ s, |deriv f₀ p * p / f₀ p| = |p| * (-(deriv f₀ p / f₀ p)) := fun p hp =>
    aux_abs_mul_div_eq_of_nonpos _ _ _ (aux_deriv_nonpos_of_antitoneOn hs.1 hdown₀ hp)
      (hpos₀ p hp)
  have hE₁ : ∀ p ∈ s, |deriv f₁ p * p / f₁ p| = |p| * (-(deriv f₁ p / f₁ p)) := fun p hp =>
    aux_abs_mul_div_eq_of_nonpos _ _ _ (aux_deriv_nonpos_of_antitoneOn hs.1 hdown₁ hp)
      (hpos₁ p hp)
  constructor
  · intro h
    refine aux_monotoneOn_of_hasDerivAt_nonneg_of_ne 0 hs.2 hH (fun x hx hx0 => ?_)
    have hle := h x hx
    rw [hE₀ x hx, hE₁ x hx] at hle
    have hneg := le_of_mul_le_mul_left hle (abs_pos.mpr hx0)
    linarith
  · intro hm p hp
    have hnn := aux_nonneg_of_monotoneOn_hasDerivAt hs.1 hm hp (hH p hp)
    rw [hE₀ p hp, hE₁ p hp]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg p)

/-- **`exams/pdf/mit-14121/MIT14121-PS6.pdf` — MIT 14.121 Problem Set 6, Question 2(a).** Let `P`
be an open, order-connected set of prices and `Q : ℝ → ℝ → ℝ` a function such that, for every
`θ`, `x ↦ Q x θ` is antitone on `P`, differentiable at every point of `P` and positive on `P`.
Then: for every `p ∈ P`, `θ ↦ |deriv (fun x => Q x θ) p * p / Q p θ|` is antitone, if and only
if, for all `p ≤ p'` in `P`, `θ ↦ Real.log (Q p' θ) - Real.log (Q p θ)` is monotone.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS6.md`, entry
`MIT6-P2-T1`; the elections are disclosed at that entry's `(hP : …)`, `(hdown : …)`,
`(hdiff : …)` and `— (conclusion) —` rows. -/
theorem antitone_abs_elasticity_iff_increasingDifferences_log (Q : ℝ → ℝ → ℝ) (P : Set ℝ)
    (hP : IsOpen P ∧ P.OrdConnected)
    (hdown : ∀ θ : ℝ, AntitoneOn (fun x => Q x θ) P)
    (hdiff : ∀ θ : ℝ, ∀ p ∈ P, DifferentiableAt ℝ (fun x => Q x θ) p)
    (hpos : ∀ θ : ℝ, ∀ p ∈ P, 0 < Q p θ) :
    (∀ p ∈ P, Antitone (fun θ : ℝ => |deriv (fun x => Q x θ) p * p / Q p θ|)) ↔
      ∀ p ∈ P, ∀ p' ∈ P, p ≤ p' →
        Monotone (fun θ : ℝ => Real.log (Q p' θ) - Real.log (Q p θ)) := by
  have hK : ∀ θ θ' : ℝ,
      (∀ p ∈ P, |deriv (fun x => Q x θ') p * p / Q p θ'| ≤
        |deriv (fun x => Q x θ) p * p / Q p θ|) ↔
      MonotoneOn (fun x => Real.log (Q x θ') - Real.log (Q x θ)) P := fun θ θ' =>
    aux_abs_elasticity_le_iff_monotoneOn_logDiff (fun x => Q x θ) (fun x => Q x θ') P hP
      (hdown θ) (hdown θ') (hdiff θ) (hdiff θ') (hpos θ) (hpos θ')
  constructor
  · intro h p hp p' hp' hpp' θ θ' hθ
    have hm := (hK θ θ').mp (fun q hq => h q hq hθ) hp hp' hpp'
    dsimp only at hm ⊢
    linarith
  · intro h p hp θ θ' hθ
    refine (hK θ θ').mpr (fun q hq q' hq' hqq' => ?_) p hp
    have hm := h q hq q' hq' hqq' hθ
    dsimp only at hm ⊢
    linarith

set_option linter.style.longLine false in
/-- **`exams/pdf/mit-14121/MIT14121-PS6.pdf` — MIT 14.121 Problem Set 6, Question 2(b).**
`HasIncreasingDifferencesLog Q P` holds when, for all prices `p ≤ p'` in `P`,
`θ ↦ Real.log (Q p' θ) - Real.log (Q p θ)` is monotone.

`ANSWER-FORM: OURS — the document prints only the instruction to supply it; this object is ours, not the source's.`

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS6.md`, entry
`MIT6-P2-T2`, its `— (definiens) —` row. -/
def HasIncreasingDifferencesLog (Q : ℝ → ℝ → ℝ) (P : Set ℝ) : Prop :=
  ∀ p ∈ P, ∀ p' ∈ P, p ≤ p' → Monotone (fun θ : ℝ => Real.log (Q p' θ) - Real.log (Q p θ))

-- (Internal helper, not a book item.)
theorem aux_mul_le_mul_of_log_sub_le {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (h : Real.log a - Real.log b ≤ Real.log c - Real.log d) : a * d ≤ c * b := by
  rw [← Real.log_le_log_iff (mul_pos ha hd) (mul_pos hc hb), Real.log_mul ha.ne' hd.ne',
    Real.log_mul hc.ne' hb.ne']
  linarith

-- (Internal helper, not a book item.)
theorem aux_logSupermodular_of_hasIncreasingDifferencesLog {Q : ℝ → ℝ → ℝ} {P : Set ℝ}
    (hpos : ∀ θ : ℝ, ∀ p ∈ P, 0 < Q p θ) (hID : HasIncreasingDifferencesLog Q P)
    {q q' : ℝ} (hq : q ∈ P) (hq' : q' ∈ P) (hqq' : q ≤ q') {θ θ' : ℝ} (hθ : θ ≤ θ') :
    Q q' θ * Q q θ' ≤ Q q' θ' * Q q θ :=
  aux_mul_le_mul_of_log_sub_le (hpos θ q' hq') (hpos θ q hq) (hpos θ' q' hq') (hpos θ' q hq)
    (hID q hq q' hq' hqq' hθ)

-- (Internal helper, not a book item.)
theorem aux_profit_singleCrossing {Q : ℝ → ℝ → ℝ} {P : Set ℝ}
    (hdown : ∀ θ : ℝ, AntitoneOn (fun x => Q x θ) P) (hpos : ∀ θ : ℝ, ∀ p ∈ P, 0 < Q p θ)
    (hID : HasIncreasingDifferencesLog Q P) (c : ℝ) {θ θ' : ℝ} (hθ : θ ≤ θ') {q q' : ℝ}
    (hq : q ∈ P) (hq' : q' ∈ P) (hqq' : q ≤ q') (h : (q - c) * Q q θ ≤ (q' - c) * Q q' θ) :
    (q - c) * Q q θ' ≤ (q' - c) * Q q' θ' := by
  have hA : 0 < Q q θ := hpos θ q hq
  have hA' : 0 < Q q θ' := hpos θ' q hq
  rcases le_or_gt c q' with hcq' | hcq'
  · have h1 : (q - c) * Q q θ * Q q θ' ≤ (q' - c) * Q q' θ * Q q θ' :=
      mul_le_mul_of_nonneg_right h hA'.le
    have h2 : (q' - c) * (Q q' θ * Q q θ') ≤ (q' - c) * (Q q' θ' * Q q θ) :=
      mul_le_mul_of_nonneg_left
        (aux_logSupermodular_of_hasIncreasingDifferencesLog hpos hID hq hq' hqq' hθ)
        (sub_nonneg.mpr hcq')
    have h3 : Q q θ * ((q - c) * Q q θ') ≤ Q q θ * ((q' - c) * Q q' θ') := by linarith
    exact le_of_mul_le_mul_left h3 hA
  · have hB' : Q q' θ' ≤ Q q θ' := hdown θ' hq hq' hqq'
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_right hqq' c) hA'.le).trans
      (mul_le_mul_of_nonpos_left hB' (sub_nonpos.mpr hcq'.le))

-- (Internal helper, not a book item.)
theorem aux_le_of_isMaxOn_of_isGreatest_singleCrossing {f g : ℝ → ℝ} {s : Set ℝ}
    (hsc : ∀ q ∈ s, ∀ q' ∈ s, q ≤ q' → f q ≤ f q' → g q ≤ g q') {x x' : ℝ} (hx : x ∈ s)
    (hfx : IsMaxOn f s x) (hgx' : IsGreatest {y | y ∈ s ∧ IsMaxOn g s y} x') : x ≤ x' := by
  refine le_of_not_gt fun hlt => ?_
  have hg : g x' ≤ g x := hsc x' hgx'.1.1 x hx hlt.le (isMaxOn_iff.mp hfx x' hgx'.1.1)
  have hgx : IsMaxOn g s x := isMaxOn_iff.mpr fun y hy => (isMaxOn_iff.mp hgx'.1.2 y hy).trans hg
  exact (not_le.mpr hlt) (hgx'.2 ⟨hx, hgx⟩)

/-- **`exams/pdf/mit-14121/MIT14121-PS6.pdf` — MIT 14.121 Problem Set 6, Question 2(b).** Let `P`
be an open, order-connected set of prices, `Q : ℝ → ℝ → ℝ` a function such that, for every `θ`,
`x ↦ Q x θ` is antitone on `P`, differentiable at every point of `P` and positive on `P`, and `c`
a real number. If `HasIncreasingDifferencesLog Q P`, then for all `θ ≤ θ'`: if `p` is the greatest
maximizer over `P` of `x ↦ (x - c) * Q x θ` and `p'` the greatest maximizer over `P` of
`x ↦ (x - c) * Q x θ'`, then `p ≤ p'`.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS6.md`, entry
`MIT6-P2-T2`, its `— (conclusion) —` row for this theorem. -/
theorem greatest_maximizer_le_of_hasIncreasingDifferencesLog (Q : ℝ → ℝ → ℝ) (P : Set ℝ)
    (hP : IsOpen P ∧ P.OrdConnected)
    (hdown : ∀ θ : ℝ, AntitoneOn (fun x => Q x θ) P)
    (hdiff : ∀ θ : ℝ, ∀ p ∈ P, DifferentiableAt ℝ (fun x => Q x θ) p)
    (hpos : ∀ θ : ℝ, ∀ p ∈ P, 0 < Q p θ) (c : ℝ) :
    HasIncreasingDifferencesLog Q P →
      ∀ θ θ' : ℝ, θ ≤ θ' → ∀ p p' : ℝ,
        IsGreatest {x | x ∈ P ∧ IsMaxOn (fun x => (x - c) * Q x θ) P x} p →
        IsGreatest {x | x ∈ P ∧ IsMaxOn (fun x => (x - c) * Q x θ') P x} p' → p ≤ p' := by
  intro hID θ θ' hθ p p' hp hp'
  exact aux_le_of_isMaxOn_of_isGreatest_singleCrossing (f := fun x => (x - c) * Q x θ)
    (g := fun x => (x - c) * Q x θ')
    (fun q hq q' hq' hqq' h => aux_profit_singleCrossing hdown hpos hID c hθ hq hq' hqq' h)
    hp.1.1 hp.1.2 hp'

/-- **`exams/pdf/mit-14121/MIT14121-PS6.pdf` — MIT 14.121 Problem Set 6, Question 2(b).** Under
the hypotheses of `antitone_abs_elasticity_iff_increasingDifferences_log`,
`HasIncreasingDifferencesLog Q P` holds if and only if, for every `p ∈ P`,
`θ ↦ |deriv (fun x => Q x θ) p * p / Q p θ|` is antitone.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS6.md`, entry
`MIT6-P2-T2`, its `— (conclusion) —` row for this theorem. -/
theorem hasIncreasingDifferencesLog_iff_antitone_abs_elasticity (Q : ℝ → ℝ → ℝ) (P : Set ℝ)
    (hP : IsOpen P ∧ P.OrdConnected)
    (hdown : ∀ θ : ℝ, AntitoneOn (fun x => Q x θ) P)
    (hdiff : ∀ θ : ℝ, ∀ p ∈ P, DifferentiableAt ℝ (fun x => Q x θ) p)
    (hpos : ∀ θ : ℝ, ∀ p ∈ P, 0 < Q p θ) :
    HasIncreasingDifferencesLog Q P ↔
      ∀ p ∈ P, Antitone (fun θ : ℝ => |deriv (fun x => Q x θ) p * p / Q p θ|) := by
  exact (antitone_abs_elasticity_iff_increasingDifferences_log Q P hP hdown hdiff hpos).symm

set_option linter.style.longLine false in
/-!
## Sub-part (c) as printed — the book-literal record `MIT6-P2-T3-book`

RECORD-SHAPE: NO DECLARATION — the book defines no "profit function" at this object type; nothing is registered under this ID.

The printed sentences, the vocabulary test and the counterexample that earns the record its
`BOOK-ISSUE` are in `ledger/exam-reference/MIT14121-PS6.md`, entry `MIT6-P2-T3-book`.
`concaveOn_profit_of_concaveOn_demand` below is the corrected self-set target paired with it.

Artifact provenance: the tracked slice `ledger/audit-log/MIT14121-PS6.md`, the
*2026-10-11 — AUDIT-FINDINGS of `MIT6-P2`* entry (commit `aad155c8`) and the
*2026-10-11 — AUDIT-VERDICT of `MIT6-P2`* entry (commit `48d224d3`).
-/

/-- **`exams/pdf/mit-14121/MIT14121-PS6.pdf` — MIT 14.121 Problem Set 6, Question 2(c),
corrected.** Let `P` be an open, order-connected set of prices, `Q : ℝ → ℝ → ℝ` a function such
that, for every `θ`, `x ↦ Q x θ` is antitone on `P`, differentiable at every point of `P` and
positive on `P`, and `c` a real number at most every price of `P`. Then for every `θ`: if
`x ↦ Q x θ` is concave on `P`, so is `x ↦ (x - c) * Q x θ`.

Our corrected self-set target, paired with the book-literal record `MIT6-P2-T3-book`. **The
condition added to the printed sentence is `hc : ∀ p ∈ P, c ≤ p`** — every price of `P` is at
least `c` — stated openly here, at the `(hc : …)` row of the entry `MIT6-P2-T3`, and in the
item's `STATUS.md` note.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS6.md`, entries
`MIT6-P2-T3` and `MIT6-P2-T3-book`. -/
theorem concaveOn_profit_of_concaveOn_demand (Q : ℝ → ℝ → ℝ) (P : Set ℝ)
    (hP : IsOpen P ∧ P.OrdConnected)
    (hdown : ∀ θ : ℝ, AntitoneOn (fun x => Q x θ) P)
    (hdiff : ∀ θ : ℝ, ∀ p ∈ P, DifferentiableAt ℝ (fun x => Q x θ) p)
    (hpos : ∀ θ : ℝ, ∀ p ∈ P, 0 < Q p θ) (c : ℝ)
    (hc : ∀ p ∈ P, c ≤ p) :
    ∀ θ : ℝ, ConcaveOn ℝ P (fun x => Q x θ) → ConcaveOn ℝ P (fun x => (x - c) * Q x θ) := by
  intro θ hQ
  have hconv : Convex ℝ P := hP.2.convex
  exact ConcaveOn.mul ((concaveOn_id hconv).sub (convexOn_const c hconv)) hQ
    (fun x hx => sub_nonneg.mpr (hc x hx)) (fun x hx => (hpos θ x hx).le)
    (MonotoneOn.antivaryOn (fun _ _ _ _ hxy => sub_le_sub_right hxy c) (hdown θ))

/-- **`exams/pdf/mit-14121/MIT14121-PS6.pdf` — MIT 14.121 Problem Set 6, Question 2(c), fourth
sentence.** There is no function `Q : ℝ → ℝ → ℝ`, set of prices `P` and real number `c` such
that: `P` is open and order-connected; for every `θ`, `x ↦ Q x θ` is antitone on `P`,
differentiable at every point of `P` and positive on `P`; `HasIncreasingDifferencesLog Q P`
holds; for some `θ`, `x ↦ Q x θ` is not concave on `P`; and, for some `θ ≤ θ'`,
`x ↦ (x - c) * Q x θ` and `x ↦ (x - c) * Q x θ'` each have a greatest maximizer over `P`, the
first greater than the second.

`READING: OURS — [MIT14121-PS6] p. 1 prints only the question and no formula; R is ours,
not the source's.`

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS6.md`, entry
`MIT6-P2-T5-N1`, its `— (our reading R) —` and `— (conclusion) —` rows. -/
theorem not_exists_hasIncreasingDifferencesLog_not_concaveOn_demand_not_greatest_maximizer_le :
    ¬ ∃ (Q : ℝ → ℝ → ℝ) (P : Set ℝ) (c : ℝ),
      (IsOpen P ∧ P.OrdConnected) ∧
      (∀ θ : ℝ, AntitoneOn (fun x => Q x θ) P) ∧
      (∀ θ : ℝ, ∀ p ∈ P, DifferentiableAt ℝ (fun x => Q x θ) p) ∧
      (∀ θ : ℝ, ∀ p ∈ P, 0 < Q p θ) ∧
      HasIncreasingDifferencesLog Q P ∧
      ¬ (∀ θ : ℝ, ConcaveOn ℝ P (fun x => Q x θ)) ∧
      ¬ (∀ θ θ' : ℝ, θ ≤ θ' → ∀ p p' : ℝ,
          IsGreatest {x | x ∈ P ∧ IsMaxOn (fun x => (x - c) * Q x θ) P x} p →
          IsGreatest {x | x ∈ P ∧ IsMaxOn (fun x => (x - c) * Q x θ') P x} p' → p ≤ p') := by
  rintro ⟨Q, P, c, hP, hdown, hdiff, hpos, hID, -, hpred⟩
  exact hpred (greatest_maximizer_le_of_hasIncreasingDifferencesLog Q P hP hdown hdiff hpos c hID)

-- (Internal helper, not a book item.)
noncomputable def aux_expDemand (x θ : ℝ) : ℝ :=
  Real.exp (-(x * Real.exp (-θ)))

-- (Internal helper, not a book item.)
theorem aux_expDemand_antitoneOn (θ : ℝ) :
    AntitoneOn (fun x => aux_expDemand x θ) (Set.Ioi 0) := fun _ _ _ _ hab =>
  Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hab (Real.exp_pos _).le))

-- (Internal helper, not a book item.)
theorem aux_expDemand_differentiableAt (θ p : ℝ) :
    DifferentiableAt ℝ (fun x => aux_expDemand x θ) p :=
  ((differentiableAt_id.mul_const _).neg).exp

-- (Internal helper, not a book item.)
theorem aux_hasIncreasingDifferencesLog_expDemand :
    HasIncreasingDifferencesLog aux_expDemand (Set.Ioi 0) := by
  intro p _ p' _ hpp' θ θ' hθ
  simp only [aux_expDemand, Real.log_exp]
  have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hθ))
    (sub_nonneg.mpr hpp')
  linarith

-- (Internal helper, not a book item.)
theorem aux_not_concaveOn_expDemand_zero :
    ¬ ConcaveOn ℝ (Set.Ioi 0) (fun x => aux_expDemand x 0) := by
  intro hconc
  have h : (1 / 2 : ℝ) * aux_expDemand 1 0 + (1 / 2 : ℝ) * aux_expDemand 3 0 ≤
      aux_expDemand ((1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 3) 0 :=
    hconc.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (3 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hval : ∀ x : ℝ, aux_expDemand x 0 = Real.exp (-x) := fun x => by
    rw [aux_expDemand, neg_zero, Real.exp_zero, mul_one]
  rw [show (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 3 = 2 by norm_num, hval, hval, hval] at h
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hsplit : Real.exp (-1) = Real.exp 1 * Real.exp (-2) := by
    rw [← Real.exp_add]
    norm_num
  have h2 : 2 * Real.exp (-2) ≤ Real.exp (-1) := by
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
  linarith [Real.exp_pos (-3)]

/-- **`exams/pdf/mit-14121/MIT14121-PS6.pdf` — MIT 14.121 Problem Set 6, Question 2(c), fourth
sentence.** It is not the case that, for every function `Q : ℝ → ℝ → ℝ`, set of prices `P` and
real number `c` such that `P` is open and order-connected and, for every `θ`, `x ↦ Q x θ` is
antitone on `P`, differentiable at every point of `P` and positive on `P`: if, for all `θ ≤ θ'`,
whenever `x ↦ (x - c) * Q x θ` and `x ↦ (x - c) * Q x θ'` each have a greatest maximizer over
`P`, the first is at most the second, then `x ↦ Q x θ` is concave on `P` for every `θ`.

`READING: OURS — [MIT14121-PS6] p. 1 prints only the question and no formula; R is ours,
not the source's.`

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS6.md`, entry
`MIT6-P2-T5-N2`, its `— (our reading R) —` and `— (conclusion) —` rows. -/
theorem not_forall_concaveOn_demand_of_greatest_maximizer_le :
    ¬ ∀ (Q : ℝ → ℝ → ℝ) (P : Set ℝ) (hP : IsOpen P ∧ P.OrdConnected)
      (hdown : ∀ θ : ℝ, AntitoneOn (fun x => Q x θ) P)
      (hdiff : ∀ θ : ℝ, ∀ p ∈ P, DifferentiableAt ℝ (fun x => Q x θ) p)
      (hpos : ∀ θ : ℝ, ∀ p ∈ P, 0 < Q p θ) (c : ℝ),
      (∀ θ θ' : ℝ, θ ≤ θ' → ∀ p p' : ℝ,
          IsGreatest {x | x ∈ P ∧ IsMaxOn (fun x => (x - c) * Q x θ) P x} p →
          IsGreatest {x | x ∈ P ∧ IsMaxOn (fun x => (x - c) * Q x θ') P x} p' → p ≤ p') →
        ∀ θ : ℝ, ConcaveOn ℝ P (fun x => Q x θ) := by
  intro h
  have hP : IsOpen (Set.Ioi (0 : ℝ)) ∧ (Set.Ioi (0 : ℝ)).OrdConnected :=
    ⟨isOpen_Ioi, Set.ordConnected_Ioi⟩
  have hdiff : ∀ θ : ℝ, ∀ p ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (fun x => aux_expDemand x θ) p :=
    fun θ p _ => aux_expDemand_differentiableAt θ p
  have hpos : ∀ θ : ℝ, ∀ p ∈ Set.Ioi (0 : ℝ), 0 < aux_expDemand p θ :=
    fun _ _ _ => Real.exp_pos _
  exact aux_not_concaveOn_expDemand_zero
    (h aux_expDemand (Set.Ioi 0) hP aux_expDemand_antitoneOn hdiff hpos 0
      (greatest_maximizer_le_of_hasIncreasingDifferencesLog aux_expDemand (Set.Ioi 0) hP
        aux_expDemand_antitoneOn hdiff hpos 0 aux_hasIncreasingDifferencesLog_expDemand) 0)

end Exams.MIT14121.PS6
