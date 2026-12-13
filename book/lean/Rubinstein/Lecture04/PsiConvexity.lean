/-
Lecture 4 — Consumer Preferences: the Ψ-convexity characterization of standard convexity.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition).

This file concerns the **Claim** at the end of the subsection *Euclidean Space with
Algebraic Linear Orderings* of Lecture 4 (printed p. 56, PDF p. 66), which the book
states as a biconditional:

> **Claim:** Let `≿` be a continuous preference relation on `X = ℝ^K₊`. The
> preferences are convex by the standard definition if and only if they are
> Ψ-convex.

**Only one direction of the book's biconditional is true.**

* The **reverse** direction — Ψ-convex ⇒ convex — holds **unconditionally** (no
  continuity, no `0 < K`, no monotonicity; a purely algebraic argument). It is the
  registered `psiConvex_imp_isConvex1`.
* The **forward** direction — convex ⇒ Ψ-convex — fails under the recorded reading of the
  definition, both with the printed hypotheses (continuous + convex) and with
  strong monotonicity added. The file registers this
  as `isConvex1_psiConvex_forward_is_false`. The section docstring below documents the
  two counterexamples and the step of the printed proof that they break.

This is its own concept — the culminating characterization of the algebraic-linear-
orderings subsection, distinct from the definition of `Ψ` itself — so it lives in its
own concept file (CLAUDE.md §2.3, §3.1 — grow on demand). It reuses, unchanged, earlier
Lecture-4 concepts: standard convexity (`WeakPreference.IsConvex1` and its equivalents
`IsConvex2`/`IsConvex3`, mutually equivalent by `L04-C2` `isConvex_tfae`), Λ-convexity
(`WeakPreference.IsLambdaConvex`, `L04-D10`), the family `Ψ` (`Psi`, `L04-D13`),
continuity (`WeakPreference.IsContinuous`, `L04-D4`), and strong monotonicity
(`WeakPreference.IsStronglyMonotone`, `L04-D2`). The dependency runs one way
(CLAUDE.md §3.3 — this file sits atop those, all earlier, acyclic, book-honest).

Import narrowly (CLAUDE.md §3.4): `Rubinstein.Lecture04.Convexity` supplies standard
convexity (`IsConvex1` and `isConvex_tfae`); `Rubinstein.Lecture04.LambdaConvexity`
supplies `IsLambdaConvex`; `Rubinstein.Lecture04.AlgebraicLinearOrdering` supplies the
family `Psi` (and `linearValue`, `algLinearStrictOrder`);
`Rubinstein.Lecture04.Continuity` supplies `IsContinuous` and, transitively through
`Monotonicity`, `IsStronglyMonotone` (and the commodity space `nonnegOrthant` and the
preference world `WeakPreference`). No bare `import Mathlib`.
-/

import Rubinstein.Lecture04.Convexity
import Rubinstein.Lecture04.LambdaConvexity
import Rubinstein.Lecture04.AlgebraicLinearOrdering
import Rubinstein.Lecture04.Continuity

namespace Rubinstein.Lecture04

open Rubinstein.Lecture01

/-!
## Standard convexity vs. Ψ-convexity (Lecture 4, printed p. 56, PDF p. 66)

The book (printed p. 56, PDF p. 66, the boxed `Claim:` closing the subsection
*Euclidean Space with Algebraic Linear Orderings*):

> **Claim:** Let `≿` be a continuous preference relation on `X = ℝ^K₊`. The
> preferences are convex by the standard definition if and only if they are Ψ-convex.

The book states a **biconditional** and sketches a two-part proof: (forward) use
standard convexity + continuity to make the strict upper-contour set
`U(y) = {z | z ≻ y}` open and convex, then separate `y` from it to obtain a critical
ordering `≥_v ∈ Ψ`; and (reverse) a purely algebraic argument from Ψ-convexity to
Convexity 2. **One direction is true and the other is false.**

### Only the reverse direction holds (Ψ-convex ⇒ convex)

The reverse implication `IsLambdaConvex (Psi K) ⇒ IsConvex1` is true and needs **no**
side hypotheses at all — not continuity, not `0 < K`, not monotonicity. It is purely
algebraic: given a critical ordering `>_v` at a bundle `z` that is a strict convex
combination `z = αx + (1−α)y`, linearity of the value `v·z = α (v·x) + (1−α)(v·y)`
(lemma `linearValue_convexCombination`) rules out `x ≻ z ∧ y ≻ z`, forcing `z ≿ x`
or `z ≿ y` (Convexity 2, hence Convexity 1 by `L04-C2`). This is the registered
`psiConvex_imp_isConvex1`. (At `K = 0` the family `Ψ 0 = ∅`, so the hypothesis
`IsLambdaConvex (Psi 0)` is unsatisfiable and the implication is vacuously true — still
correct, so `0 < K` is genuinely unnecessary here.)

### The forward direction fails under the recorded reading (`isConvex1_psiConvex_forward_is_false`)

The forward implication `IsConvex1 ⇒ IsLambdaConvex (Psi K)` **does not hold**, in two
successively stronger senses.

**(i) False as literally printed (continuous + convex, `K = 2`).** Take the continuous,
`Convexity 1` preference on `ℝ²₊` represented by
`u(x₁,x₂) = ½·[(x₁+x₂−1) + √((x₁+x₂−1)² + 4·x₁)]`, and the **boundary** bundle
`y = (0,1) ∈ ∂ℝ²₊`. Then `IsConvex1` and `IsContinuous` hold and the strict upper-
contour set `U(y) = {x | x ≻ y} = ℝ²₊ ∖ ({0}×[0,1])` is nonempty — yet **no** nonzero
`v` separates `y` from `U(y)`: the points `(1/n, 0) ∈ U(y)` force `v₂ ≤ 0`, while the
points `(0, t) ∈ U(y)` for `t > 1` force `v₂ > 0`, a contradiction. The book's informal
step "by continuity `U(y)` is open, so separate `y` from it by a hyperplane" uses
openness in the **ambient** `ℝ^K`, whereas `U(y)` is open only in the **subspace**
`ℝ^K₊` and can hug `∂ℝ^K₊` at a boundary `y`, defeating separation.

**(ii) Still false after the strong-monotonicity strengthening (`K = 2`).** Adding
strong monotonicity was tried as a repair (it kills counterexample (i), whose
preference is not strongly monotone: `(0,1) ≥ (0,½)` coordinatewise and distinct, yet
the two are indifferent). **That repair is insufficient — the forward direction fails
even for a continuous, strongly monotone, `Convexity 1` preference.** Take the utility
`u(x₁,x₂) = x₂ + √x₁` on `ℝ²₊` and again `y = (0,1)`. Then the represented preference is
continuous, **strongly monotone** (strict increase in every coordinate — the √ is
strictly increasing in `x₁`, the second coordinate enters linearly), and `IsConvex1`
(its superlevel sets are convex, `u` being concave as a sum of a linear map and the
concave √), yet it is **not** Ψ-convex at `y = (0,1)`: for any candidate nonzero `v`,
`(1,1) ≻ y` forces `v₁ > 0` and `(0,2) ≻ y` forces `v₂ > 0`, but then the curve
`x_t = (t², 1−t+t²)` with `t = v₂/(2(v₁+v₂)) ∈ (0,1)` has `u(x_t) = 1 + t² > 1 = u(y)`,
so `x_t ≻ y`, while `v·x_t = v₂ + (v₁+v₂)t² − v₂t < v₂ = v·y` — so `v` fails to place
`x_t` on the strict-preference side. (Numerically, `v = (1,1)`, `t = ¼`: `x_t =
(1/16, 13/16)`, `u(x_t) = 17/16 > 1`, yet `v·x_t = 7/8 < 1`.)

**Where the printed proof step does not carry over.** At the boundary bundle `y`, the utility
`u = x₂ + √x₁` has a **vertical tangent / infinite marginal rate of substitution** at
the `x₁ = 0` axis. Even with strict separation available in the ambient space, the
separating hyperplane at `y` is only **weakly** supporting: standard separating-
hyperplane theory yields `v·x ≥ v·y` for `x ∈ U(y)`, **not** the strict `v·x > v·y`
that Ψ-convexity (`x >_v y`, i.e. `v·x > v·y`) demands. The book's proof silently
upgrades "supported by a hyperplane" to "strictly `x >_v y` for every `x ∈ U(y)`",
which is the false step. The **minimal correct hypothesis** under which the forward
direction (and hence the biconditional) holds is not settled here.

### Encoding

* `≿` is the book's preference relation on `X`, modeled by
  `WeakPreference ↥(nonnegOrthant K)` (Lecture 1 Definition 2, `L01-D2`: reflexive,
  complete on distinct pairs, transitive — the standing "preference relation"
  assumption, borne by the *type* of the input, not extra premises).
* **"convex by the standard definition"** is rendered by `w.IsConvex1` (`L04-D5`), the
  book's headline (first) convexity definition. By the three-way equivalence `L04-C2`
  (`isConvex_tfae`), `IsConvex1`/`IsConvex2`/`IsConvex3` are **unconditionally**
  interchangeable for any `WeakPreference`, so naming any one is faithful to the book's
  unqualified "convex by the standard definition"; `IsConvex1` is chosen as the headline
  (matching `L04-C3` `isConvex1_iff_quasiconcave_of_represents`).
* **"Ψ-convex"** is `w.IsLambdaConvex (Psi K)` — the Λ-convexity predicate (`L04-D10`)
  at the concrete criteria family `Λ = Ψ` (`L04-D13`). "Ψ-convex" is **not** a separate
  book Definition: it is exactly the instantiation `Λ = Ψ` of Λ-convexity, written
  inline as `IsLambdaConvex (Psi K)` (no new predicate). Unfolded, it says: for every
  `y` there is `>_v ∈ Ψ` (a nonzero `v` with `>_v = algLinearStrictOrder v`) such that
  `{x | x ≻ y} ⊆ {x | v·x > v·y}` — the book's "critical ordering `≥_v` at `y`", with
  the **strict** `>_v` the family stores and the inclusion consults (matching the book's
  "`x >_v y` for every `x ∈ U(y)`").
* **Continuity** is `w.IsContinuous` (`L04-D4`), the Lecture-4 single-`ε` ε-ball form;
  **strong monotonicity** is `w.IsStronglyMonotone` (`L04-D2`). Both appear only in the
  disproof, as premises that are *granted to the caller* and still fail to yield the
  conclusion — the sharpest form of "the forward direction is false" (see the disproof's
  docstring).
-/

/-- (Internal helper, not a book item.) Strict/weak bridge for a preference on the
commodity space: `x ≻ y ↔ ¬ (y ≿ x)`. Re-derived here because the Lecture-2 copies
(`strict_iff_not_rel`, `aux_strict_iff_not_rel`) live in files this concept file does
not import. The `→` direction is the second `Strict` component; the `←` direction uses
completeness (`¬ y ≿ x` forces `x ≠ y`, then `w.complete` gives `x ≿ y`). -/
theorem aux_strict_iff_not_rel_orthant {K : ℕ} (w : WeakPreference ↥(nonnegOrthant K))
    (x y : ↥(nonnegOrthant K)) : w.Strict x y ↔ ¬ w.rel y x := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hne : x ≠ y := by rintro rfl; exact h (w.refl x)
  rcases w.complete x y hne with h1 | h2
  · exact h1
  · exact absurd h2 h

/-- (Internal helper, not a book item — **LIN**.) Linearity of the value `v·x` along a
convex combination: `v·(αx + (1−α)y) = α (v·x) + (1−α)(v·y)`. Immediate from the
coordinatewise formula for `convexCombination` and distributivity of the finite sum
`∑ k, v k * ·`. This is the algebraic core of the reverse direction
`psiConvex_imp_isConvex1`. -/
lemma linearValue_convexCombination {K : ℕ} (v : Fin K → ℝ) (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x y : ↥(nonnegOrthant K)) :
    linearValue v (convexCombination α hα0 hα1 x y)
      = α * linearValue v x + (1 - α) * linearValue v y := by
  have hval : ∀ k, (convexCombination α hα0 hα1 x y).val k
      = α * x.val k + (1 - α) * y.val k := fun _ => rfl
  simp only [linearValue, hval]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- **Reverse direction of the Claim** (Lecture 4, printed p. 56, PDF p. 66): Ψ-convex
⇒ convex by the standard definition. For any preference relation `w` (`≿`) on the
commodity space `X = ℝ^K₊`,

* `w.IsLambdaConvex (Psi K) → w.IsConvex1`.

This half of the book's biconditional holds **unconditionally**: no continuity, no
`0 < K`, no monotonicity. The argument is purely algebraic — at a bundle
`z = αx + (1−α)y`, a critical ordering `>_v ∈ Ψ` at `z` gives `v·z < v·x` and
`v·z < v·y` for anything strictly above `z`, but linearity `v·z = α(v·x)+(1−α)(v·y)`
(`linearValue_convexCombination`) makes both impossible at once, so `z ≿ x ∨ z ≿ y`
(Convexity 2, hence Convexity 1 via `L04-C2`). At `K = 0`, `Psi 0 = ∅` makes the
hypothesis unsatisfiable and the implication vacuously true — the reverse direction is
correct for every `K`, which is why `0 < K` is genuinely absent.

Completeness and transitivity of `≿` are carried by the `WeakPreference` type
(`L01-D2`). "convex by the standard definition" = `IsConvex1` (`L04-D5`, ⟺
`IsConvex2`/`IsConvex3` by `L04-C2`); "Ψ-convex" = `IsLambdaConvex (Psi K)` (`L04-D10`
at `Λ = Ψ`, `L04-D13`). See the section docstring and ledger `L04-C7`. -/
theorem psiConvex_imp_isConvex1 {K : ℕ} (w : WeakPreference ↥(nonnegOrthant K)) :
    w.IsLambdaConvex (Psi K) → w.IsConvex1 := by
  intro hpsi
  -- Prove Convexity 2, then transport to Convexity 1 by the L04-C2 equivalence.
  have hconv2 : w.IsConvex2 := by
    intro x y z hz
    obtain ⟨α, hα0, hα1, hzeq⟩ := hz
    -- A critical ordering `>_v ∈ Ψ` at the combination `z`.
    obtain ⟨r, hrmem, hrsub⟩ := hpsi z
    obtain ⟨v, _hv0, rfl⟩ := hrmem
    -- Suppose neither `z ≿ x` nor `z ≿ y`; then `x ≻ z` and `y ≻ z`.
    by_contra hcon
    obtain ⟨hnx, hny⟩ := not_or.mp hcon
    have hsx : w.Strict x z := (aux_strict_iff_not_rel_orthant w x z).mpr hnx
    have hsy : w.Strict y z := (aux_strict_iff_not_rel_orthant w y z).mpr hny
    -- The critical ordering makes both strictly beat `z` in `v`-value.
    have hlx : linearValue v z < linearValue v x := hrsub hsx
    have hly : linearValue v z < linearValue v y := hrsub hsy
    -- But linearity `v·z = α (v·x) + (1−α)(v·y)` forbids both at once (0 < α < 1).
    have hlin : linearValue v z = α * linearValue v x + (1 - α) * linearValue v y := by
      rw [hzeq]; exact linearValue_convexCombination v α hα0.le hα1.le x y
    nlinarith [hlx, hly, mul_pos hα0 (sub_pos.mpr hlx),
      mul_pos (show (0 : ℝ) < 1 - α by linarith) (sub_pos.mpr hly), hlin]
  exact (w.isConvex_tfae.out 1 0).mp hconv2

/-!
### The forward-direction counterexample (`u = x₂ + √x₁` on `ℝ²₊`, `y = (0,1)`)

The witness preference used by `isConvex1_psiConvex_forward_is_false`, together with the
proof-internal helpers establishing that it is continuous, strongly monotone, `IsConvex1`,
yet not Ψ-convex. All declarations here are **internal scaffolding** (not book items, not
registered in the ledger, CLAUDE.md §2.8): the utility `cexU` and the preference `cexW`
it represents, three probe bundles `cexY = (0,1)`, `cexA = (1,1)`, `cexB = (0,2)`, and the
lemmas assembling the disproof. `noncomputable` because `Real.sqrt` is noncomputable.
-/

noncomputable section ForwardCounterexample

/-- (Internal helper, not a book item.) The counterexample utility `u(x) = x₂ + √x₁`
on `ℝ²₊`: coordinate `0` (`x₁`) enters under the square root, coordinate `1` (`x₂`)
linearly. Concave (linear + concave √), so its preference is `IsConvex1`; strictly
increasing in each coordinate, so strongly monotone; continuous. -/
def cexU (x : ↥(nonnegOrthant 2)) : ℝ := x.val 1 + Real.sqrt (x.val 0)

/-- (Internal helper, not a book item.) The preference on `ℝ²₊` represented by `cexU`:
`x ≿ y ↔ u x ≥ u y`. Reflexive, complete, transitive straight from the order on ℝ. -/
def cexW : WeakPreference ↥(nonnegOrthant 2) where
  rel := fun x y => cexU x ≥ cexU y
  refl := fun _ => le_refl _
  complete := fun x y _ => le_total (cexU y) (cexU x)
  trans := fun _ _ _ hxy hyz => le_trans hyz hxy

/-- (Internal helper, not a book item.) `cexU` represents `cexW` (definitional). -/
theorem cexU_represents : Rubinstein.Lecture02.Represents cexW cexU := fun _ _ => Iff.rfl

/-- (Internal helper, not a book item.) Strict preference under `cexW` is exactly
`u y < u x`. -/
theorem cexW_strict (x y : ↥(nonnegOrthant 2)) : cexW.Strict x y ↔ cexU y < cexU x := by
  constructor
  · rintro ⟨_, h2⟩; exact lt_of_not_ge h2
  · intro h; exact ⟨le_of_lt h, not_le_of_gt h⟩

/-- (Internal helper, not a book item.) The value `v·x = v₀·x₀ + v₁·x₁` for `K = 2`,
the two-term expansion of the `linearValue` sum. -/
theorem linearValue_two (v : Fin 2 → ℝ) (x : ↥(nonnegOrthant 2)) :
    linearValue v x = v 0 * x.val 0 + v 1 * x.val 1 := by
  rw [linearValue, show (Finset.univ : Finset (Fin 2)) = {0, 1} from rfl,
    Finset.sum_pair (by decide)]

/-- (Internal helper, not a book item.) `cexW` is strongly monotone: weak coordinatewise
dominance plus distinctness forces strict preference (the √ is strictly increasing in
`x₀`, the linear term strictly increasing in `x₁`). -/
theorem cexW_isStronglyMonotone : cexW.IsStronglyMonotone := by
  intro x y hge hne
  rw [cexW_strict]
  have hval : x.val ≠ y.val := fun h => hne (Subtype.ext h)
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hval
  match k, hk with
  | 0, hk =>
    have h0 : y.val 0 < x.val 0 := lt_of_le_of_ne (hge 0) (Ne.symm hk)
    have hsqrt : Real.sqrt (y.val 0) < Real.sqrt (x.val 0) :=
      Real.sqrt_lt_sqrt (y.property 0) h0
    have h1 : y.val 1 ≤ x.val 1 := hge 1
    unfold cexU; linarith
  | 1, hk =>
    have h1 : y.val 1 < x.val 1 := lt_of_le_of_ne (hge 1) (Ne.symm hk)
    have hs0 : Real.sqrt (y.val 0) ≤ Real.sqrt (x.val 0) := Real.sqrt_le_sqrt (hge 0)
    unfold cexU; linarith

/-- (Internal helper, not a book item.) Two-point concavity of `√` (from AM-GM
`2√p√q ≤ p + q`): `α√p + (1−α)√q ≤ √(αp + (1−α)q)`. The concavity of the √-utility. -/
theorem sqrt_concave_two (p q α : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ 1 - α) :
    α * Real.sqrt p + (1 - α) * Real.sqrt q ≤ Real.sqrt (α * p + (1 - α) * q) := by
  have hA : 0 ≤ α * Real.sqrt p + (1 - α) * Real.sqrt q :=
    add_nonneg (mul_nonneg hα0 (Real.sqrt_nonneg p)) (mul_nonneg hβ0 (Real.sqrt_nonneg q))
  have hamgm : 2 * (Real.sqrt p * Real.sqrt q) ≤ p + q := by
    nlinarith [sq_nonneg (Real.sqrt p - Real.sqrt q), Real.sq_sqrt hp, Real.sq_sqrt hq]
  have hsq : (α * Real.sqrt p + (1 - α) * Real.sqrt q) ^ 2 ≤ α * p + (1 - α) * q := by
    nlinarith [hamgm, mul_nonneg hα0 hβ0, Real.sq_sqrt hp, Real.sq_sqrt hq]
  calc α * Real.sqrt p + (1 - α) * Real.sqrt q
      = Real.sqrt ((α * Real.sqrt p + (1 - α) * Real.sqrt q) ^ 2) := (Real.sqrt_sq hA).symm
    _ ≤ Real.sqrt (α * p + (1 - α) * q) := Real.sqrt_le_sqrt hsq

/-- (Internal helper, not a book item.) `cexU` is quasi-concave on the orthant, via the
two-point concavity of `√` and linearity of the `x₁`-term. -/
theorem cexU_quasiconcave : IsQuasiconcaveOnOrthant cexU := by
  intro y a b α hα0 hα1 hay hby
  have ha0 : 0 ≤ a.val 0 := a.property 0
  have hb0 : 0 ≤ b.val 0 := b.property 0
  have hβ : 0 ≤ 1 - α := by linarith
  have hcomb0 : (convexCombination α hα0.le hα1.le a b).val 0
      = α * a.val 0 + (1 - α) * b.val 0 := rfl
  have hcomb1 : (convexCombination α hα0.le hα1.le a b).val 1
      = α * a.val 1 + (1 - α) * b.val 1 := rfl
  have hsqrt := sqrt_concave_two (a.val 0) (b.val 0) α ha0 hb0 hα0.le hβ
  have hconc : α * cexU a + (1 - α) * cexU b
      ≤ cexU (convexCombination α hα0.le hα1.le a b) := by
    unfold cexU
    rw [hcomb0, hcomb1]
    have hexp : α * (a.val 1 + Real.sqrt (a.val 0))
          + (1 - α) * (b.val 1 + Real.sqrt (b.val 0))
        = (α * a.val 1 + (1 - α) * b.val 1)
          + (α * Real.sqrt (a.val 0) + (1 - α) * Real.sqrt (b.val 0)) := by ring
    rw [hexp]; linarith
  have hlb : cexU y ≤ α * cexU a + (1 - α) * cexU b := by nlinarith [hay, hby, hα0.le, hβ]
  linarith

/-- (Internal helper, not a book item.) `cexW` is `IsConvex1`, since `cexU` is
quasi-concave and represents it (`L04-C3`). -/
theorem cexW_isConvex1 : cexW.IsConvex1 :=
  (isConvex1_iff_quasiconcave_of_represents cexW cexU cexU_represents).mpr cexU_quasiconcave

/-- (Internal helper, not a book item.) The reference bundle `y = (0,1)` where Ψ-convexity
fails (a boundary point of `ℝ²₊`, on the `x₁ = 0` axis with the vertical tangent). -/
def cexY : ↥(nonnegOrthant 2) :=
  ⟨![0, 1], by intro k; match k with | 0 => norm_num | 1 => norm_num⟩
/-- (Internal helper, not a book item.) Probe bundle `a = (1,1) ≻ y`, forcing `v₀ > 0`. -/
def cexA : ↥(nonnegOrthant 2) :=
  ⟨![1, 1], by intro k; match k with | 0 => norm_num | 1 => norm_num⟩
/-- (Internal helper, not a book item.) Probe bundle `b = (0,2) ≻ y`, forcing `v₁ > 0`. -/
def cexB : ↥(nonnegOrthant 2) :=
  ⟨![0, 2], by intro k; match k with | 0 => norm_num | 1 => norm_num⟩

@[simp] theorem cexY0 : cexY.val 0 = 0 := rfl
@[simp] theorem cexY1 : cexY.val 1 = 1 := rfl
@[simp] theorem cexA0 : cexA.val 0 = 1 := rfl
@[simp] theorem cexA1 : cexA.val 1 = 1 := rfl
@[simp] theorem cexB0 : cexB.val 0 = 0 := rfl
@[simp] theorem cexB1 : cexB.val 1 = 2 := rfl

theorem cexU_y : cexU cexY = 1 := by simp [cexU, Real.sqrt_zero]
theorem cexU_a : cexU cexA = 2 := by simp only [cexU, cexA0, cexA1, Real.sqrt_one]; norm_num
theorem cexU_b : cexU cexB = 2 := by simp [cexU, Real.sqrt_zero]

/-- (Internal helper, not a book item.) The crux: `cexW` is **not** Ψ-convex at
`y = (0,1)`. For any candidate nonzero `v`, `a ≻ y` and `b ≻ y` force `v₀, v₁ > 0`, but
then the curve point `x_t = (t², 1 − t + t²)` with `t = v₁/(2(v₀+v₁)) ∈ (0,1)` satisfies
`x_t ≻ y` (`u x_t = 1 + t² > 1 = u y`) while `v·x_t = v₁ + (v₀+v₁)t² − v₁t < v₁ = v·y`, so
no `>_v ∈ Ψ` is a critical ordering at `y`. -/
theorem cexW_not_psiConvex : ¬ cexW.IsLambdaConvex (Psi 2) := by
  intro hpsi
  obtain ⟨r, hr⟩ := hpsi cexY
  obtain ⟨hrmem, hrsub⟩ := hr
  obtain ⟨v, _hv0, rfl⟩ := hrmem
  -- Any bundle strictly preferred to `y` has strictly larger `v`-value.
  have key : ∀ x, cexW.Strict x cexY → linearValue v cexY < linearValue v x := by
    intro x hx
    simpa [algLinearStrictOrder, Set.mem_setOf_eq] using hrsub hx
  have lv_y : linearValue v cexY = v 1 := by rw [linearValue_two]; simp
  -- `a = (1,1) ≻ y` forces `v₀ > 0`.
  have ha_str : cexW.Strict cexA cexY := (cexW_strict _ _).mpr (by rw [cexU_y, cexU_a]; norm_num)
  have h_a := key cexA ha_str
  rw [lv_y, linearValue_two] at h_a; simp only [cexA0, cexA1] at h_a
  have hv0pos : 0 < v 0 := by linarith
  -- `b = (0,2) ≻ y` forces `v₁ > 0`.
  have hb_str : cexW.Strict cexB cexY := (cexW_strict _ _).mpr (by rw [cexU_y, cexU_b]; norm_num)
  have h_b := key cexB hb_str
  rw [lv_y, linearValue_two] at h_b; simp only [cexB0, cexB1] at h_b
  have hv1pos : 0 < v 1 := by linarith
  have hs : 0 < v 0 + v 1 := by linarith
  -- The curve point `x_t = (t², 1 − t + t²)` with `t = v₁ / (2(v₀+v₁))`.
  set t : ℝ := v 1 / (2 * (v 0 + v 1)) with ht_def
  have ht_pos : 0 < t := by rw [ht_def]; exact div_pos hv1pos (by linarith)
  have hcmem : (![t ^ 2, 1 - t + t ^ 2] : Fin 2 → ℝ) ∈ nonnegOrthant 2 := by
    intro k
    match k with
    | 0 => change (0 : ℝ) ≤ t ^ 2; exact sq_nonneg t
    | 1 => change (0 : ℝ) ≤ 1 - t + t ^ 2; nlinarith [sq_nonneg (2 * t - 1)]
  have hu_c : cexU ⟨![t ^ 2, 1 - t + t ^ 2], hcmem⟩ = 1 + t ^ 2 := by
    change (1 - t + t ^ 2) + Real.sqrt (t ^ 2) = 1 + t ^ 2
    rw [Real.sqrt_sq ht_pos.le]; ring
  have hc_str : cexW.Strict ⟨![t ^ 2, 1 - t + t ^ 2], hcmem⟩ cexY :=
    (cexW_strict _ _).mpr (by rw [cexU_y, hu_c]; nlinarith [pow_pos ht_pos 2])
  have h_c := key _ hc_str
  rw [lv_y, linearValue_two] at h_c
  -- reduce the bundle coordinates by defeq (`.val 0 = t²`, `.val 1 = 1 − t + t²`)
  have h_c' : v 1 < v 0 * t ^ 2 + v 1 * (1 - t + t ^ 2) := h_c
  -- `v·x_t = v₁ + (v₀+v₁)t² − v₁t` and `(v₀+v₁)t = v₁/2` give `v·x_t < v₁`, contra `h_c'`.
  have hts : (v 0 + v 1) * t = v 1 / 2 := by
    rw [ht_def]; field_simp
  have hts2 : (v 0 + v 1) * t ^ 2 = v 1 / 2 * t := by
    have hcalc : (v 0 + v 1) * t ^ 2 = ((v 0 + v 1) * t) * t := by ring
    rw [hcalc, hts]
  nlinarith [h_c', hts2, mul_pos ht_pos hv1pos]

/-- (Internal helper, not a book item.) `cexU` is continuous (projections + `√`). -/
theorem cexU_continuous : Continuous cexU := by
  unfold cexU
  exact ((continuous_apply 1).comp continuous_subtype_val).add
    (Real.continuous_sqrt.comp ((continuous_apply 0).comp continuous_subtype_val))

/-- (Internal helper, not a book item.) The represented preference `cexW` satisfies the
book's `IsContinuous` (the explicit Euclidean-ball form); bridges the ambient sup metric
to the Euclidean radius via `dist ≤ √(∑ (·)²)` (gotcha 36). -/
theorem cexW_isContinuous : cexW.IsContinuous := by
  intro a b hab
  rw [cexW_strict] at hab
  set δ : ℝ := (cexU a - cexU b) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hca := (Metric.continuous_iff.mp cexU_continuous) a δ hδpos
  have hcb := (Metric.continuous_iff.mp cexU_continuous) b δ hδpos
  obtain ⟨ρa, hρa, hballa⟩ := hca
  obtain ⟨ρb, hρb, hballb⟩ := hcb
  refine ⟨min ρa ρb, lt_min hρa hρb, ?_⟩
  rintro x y ⟨hxa, hyb⟩
  rw [cexW_strict]
  have hsup : ∀ (p q : ↥(nonnegOrthant 2)),
      Real.sqrt (∑ k, (p.val k - q.val k) ^ 2) < min ρa ρb → dist p q < min ρa ρb := by
    intro p q hpq
    have hle : dist p q ≤ Real.sqrt (∑ k, (p.val k - q.val k) ^ 2) := by
      rw [Subtype.dist_eq, dist_pi_le_iff (Real.sqrt_nonneg _)]
      intro k
      rw [Real.dist_eq]
      have hsq : |p.val k - q.val k| = Real.sqrt ((p.val k - q.val k) ^ 2) := by
        rw [Real.sqrt_sq_eq_abs]
      rw [hsq]
      apply Real.sqrt_le_sqrt
      exact Finset.single_le_sum (f := fun k => (p.val k - q.val k) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ k)
    linarith
  have hdxa : dist x a < ρa := lt_of_lt_of_le (hsup x a hxa) (min_le_left _ _)
  have hdyb : dist y b < ρb := lt_of_lt_of_le (hsup y b hyb) (min_le_right _ _)
  have hua : dist (cexU x) (cexU a) < δ := hballa x hdxa
  have hub : dist (cexU y) (cexU b) < δ := hballb y hdyb
  rw [Real.dist_eq] at hua hub
  have h1 : cexU a - δ < cexU x := by have := (abs_lt.mp hua).1; linarith
  have h2 : cexU y < cexU b + δ := by have := (abs_lt.mp hub).2; linarith
  have hmid : cexU a - δ = cexU b + δ := by rw [hδ]; ring
  linarith

end ForwardCounterexample

/-- **The forward direction of the Claim fails under the recorded reading**
(Lecture 4, printed p. 56, PDF
p. 66). The forward direction of the boxed Claim — "convex by the standard definition
⇒ Ψ-convex" — does **not** hold, and remains false even when strengthened with the
strong-monotonicity hypothesis that was tried as a repair:

* `¬ (∀ K, 0 < K → ∀ w, w.IsContinuous → w.IsStronglyMonotone → w.IsConvex1
      → w.IsLambdaConvex (Psi K))`.

The disproof is witnessed at `K = 2` by the preference represented by
`u(x₁,x₂) = x₂ + √x₁` at the boundary bundle `y = (0,1)`: it is continuous, **strongly
monotone**, and `IsConvex1`, yet **not** Ψ-convex (for any nonzero `v`, the curve point
`x_t = (t², 1−t+t²)` with `t = v₂/(2(v₁+v₂))` satisfies `x_t ≻ y` while `v·x_t < v·y`).
The book's proof silently upgrades "`y` supported by a separating hyperplane" to the
strict "`x >_v y` for every `x ∈ U(y)`"; standard separation gives only the **weak**
`v·x ≥ v·y`, and the vertical tangent / infinite marginal rate of substitution of `u`
at the `x₁ = 0` axis defeats the strict inequality. Stating the negated implication with
`IsContinuous`, `IsStronglyMonotone`, `IsConvex1` all **granted** makes this the
sharpest disproof: even under all of them the conclusion `IsLambdaConvex (Psi K)` can
fail. The minimal hypothesis that would rescue the forward direction is open. See the
section docstring and ledger `L04-C7`. -/
theorem isConvex1_psiConvex_forward_is_false :
    ¬ (∀ (K : ℕ), 0 < K → ∀ (w : WeakPreference ↥(nonnegOrthant K)),
        w.IsContinuous → w.IsStronglyMonotone → w.IsConvex1 →
          w.IsLambdaConvex (Psi K)) := by
  intro H
  -- Instantiate at `K = 2` and the witness `cexW` (represented by `u = x₂ + √x₁`):
  -- it is continuous, strongly monotone, and `IsConvex1`, so the universal statement
  -- would force it Ψ-convex — contradicting `cexW_not_psiConvex`.
  exact cexW_not_psiConvex
    (H 2 (by norm_num) cexW cexW_isContinuous cexW_isStronglyMonotone cexW_isConvex1)

end Rubinstein.Lecture04
