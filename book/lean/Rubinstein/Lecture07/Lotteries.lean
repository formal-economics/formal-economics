/-
Lecture 7 — Expected Utility: lotteries over a finite prize set, the Independence
axiom, and the monotonicity lemma.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 7, printed pp. 98–102 (PDF pp. 108–112).

This file formalizes the lecture's basic lottery vocabulary and its first result:

* the **space of lotteries** `L(Z)` over the finite prize set `Z` (printed
  pp. 98–99) — `Lottery Z`;
* the **degenerate lottery** `[z]` (printed p. 98) — `Lottery.degenerate`;
* the **two-lottery mixture** `αp ⊕ (1 − α)q` (printed pp. 98, 101) —
  `Lottery.mix`;
* the **Independence axiom (I)** (printed p. 101) —
  `WeakPreference.SatisfiesIndependence`;
* the **Lemma (monotonicity)** (printed p. 102) —
  `WeakPreference.mix_degenerate_strict_mono` (ledger `L07-L1`).

Further Lecture-7 concepts (continuity of preferences over lotteries, the vNM
theorem, …) are added to this lecture's folder as they are formalized, reusing the
vocabulary defined here (CLAUDE.md §2.3, §3.1 — grow on demand).

It imports Lecture 1's `WeakPreference` (Definition 2, the book's preference
relation `≽`) together with its induced strict preference `WeakPreference.Strict`
(`≻`); the dependency runs one way (CLAUDE.md §3.3).

Import narrowly (CLAUDE.md §3.4): add the specific `Mathlib.*` modules each item
needs — never a bare `import Mathlib`.
-/

import Rubinstein.Lecture01.Indifference
import Mathlib.Analysis.Convex.StdSimplex

namespace Rubinstein.Lecture07

open Rubinstein.Lecture01

/-!
## The space of lotteries `L(Z)` (Lecture 7, printed pp. 98–99)

The standing setup of Lecture 7 (printed p. 98) fixes a set `Z` of consequences
(prizes) and assumes — for the whole lecture — that **`Z` is a finite set**. A
**lottery** is a probability measure on `Z`:

> *"a lottery `p` is a function that assigns a nonnegative number `p(z)` to each
> prize `z`, where `Σ_{z∈Z} p(z) = 1`"* (printed p. 98),

and `L(Z)` denotes the space of all lotteries with prizes in `Z` (printed p. 99).

### Encoding decision (the domain of the whole lecture — see ledger `L07-L1`)

The book itself supplies the encoding (printed p. 99): *"the space of lotteries
`L(Z)` can be identified with a simplex in Euclidean space:
`{x ∈ ℝ^Z₊ | Σ x_z = 1}`"*. Mathlib's `stdSimplex ℝ Z` is **exactly** this set —
`{f : Z → ℝ | (∀ z, 0 ≤ f z) ∧ ∑ z, f z = 1}` — so we reuse it rather than
reinvent it (CLAUDE.md §2.1): `Lottery Z` is the subtype `↥(stdSimplex ℝ Z)`.
A lottery `p : Lottery Z` has probabilities `p.val z` (the book's `p(z)`),
nonnegativity `p.2.1` and total probability one `p.2.2`.

Bundle check (statement-smith danger zone): `stdSimplex ℝ Z` carries exactly the
book's two conditions (nonnegativity, sum `= 1`) and nothing else; its instance
requirements on the *codomain* `ℝ` (`Semiring`, `PartialOrder`) are `ℝ`'s standard
structure, and its `[Fintype Z]` requirement is the lecture's standing explicit
assumption "`Z` is a finite set" — consumed by the very formula `∑ z, p z = 1`
(without finiteness the book's sum `Σ_{z∈Z} p(z)` is not even well formed). No
order, decidability, or nonemptiness lands on the carrier `Z` beyond finiteness.

`Lottery` is a reducible `abbrev` by design, so Mathlib's `stdSimplex` lemmas
(`convex_stdSimplex`, `mem_Icc_of_mem_stdSimplex`, …) apply to lotteries directly.
-/

/-- The **space of lotteries** `L(Z)` over the (finite) prize set `Z`
(Lecture 7, printed pp. 98–99): all probability measures on `Z`, i.e. functions
`p : Z → ℝ` with `∀ z, 0 ≤ p z` and `∑ z, p z = 1` — rendered, exactly as the book
does on printed p. 99, as the standard simplex `stdSimplex ℝ Z` (as a subtype).
The instance `[Fintype Z]` is the lecture's standing assumption that `Z` is a
finite set (printed p. 98), consumed by the sum `∑ z, p z = 1`. -/
abbrev Lottery (Z : Type*) [Fintype Z] := ↥(stdSimplex ℝ Z)

variable {Z : Type*} [Fintype Z]

/-- The **degenerate lottery** `[z]` (Lecture 7, printed p. 98): the lottery with
`[z](z) = 1` — probability `1` on the prize `z`, probability `0` elsewhere
(`Pi.single z 1`). The extreme points of the simplex `L(Z)` are exactly these
(printed p. 99). The `DecidableEq Z` needed by `Pi.single` is supplied classically
*inside* the body — it is not a hypothesis on `Z` (the book imposes none). -/
noncomputable def Lottery.degenerate (z : Z) : Lottery Z :=
  letI := Classical.decEq Z
  ⟨Pi.single z 1, single_mem_stdSimplex ℝ z⟩

/-- (Auxiliary, not a book item — well-formedness of `Lottery.mix`.) For
`0 ≤ α ≤ 1`, the pointwise convex combination `α • p + (1 − α) • q` of two
lotteries is again a lottery. This is the book's own verification obligation:
*"Verify that `⊕_{k=1}^K α_k p^k` is indeed a lottery"* (printed p. 101), in the
two-lottery case. -/
theorem Lottery.mix_mem (p q : Lottery Z) (α : ℝ) (h₀ : 0 ≤ α) (h₁ : α ≤ 1) :
    α • p.val + (1 - α) • q.val ∈ stdSimplex ℝ Z :=
  convex_stdSimplex ℝ Z p.2 q.2 h₀ (by linarith) (by ring)

/-- The **mixture** `αp ⊕ (1 − α)q` of two lotteries (Lecture 7, printed p. 101,
the two-lottery case of the compound lottery `⊕_{k=1}^K α_k p^k`): the lottery
with `(αp ⊕ (1 − α)q)(z) = α·p(z) + (1 − α)·q(z)`. The bounds `0 ≤ α ≤ 1` are the
book's standing requirement that the mixing weights be nonnegative and sum to `1`
(here `α` and `1 − α`); they are the definition's well-formedness data, taken as
explicit proof arguments (no clamping, no junk values).

The book's **two-prize** mixture `αx ⊕ (1 − α)y` for prizes `x, y ∈ Z` — *"the
lottery in which the prize `x` is realized with probability `α` and the prize `y`
with probability `1 − α`"* (printed p. 98) — is `(Lottery.degenerate x).mix
(Lottery.degenerate y) α _ _`, i.e. `α[x] ⊕ (1 − α)[y]`; the two readings agree
pointwise (probability `α` on `x` and `1 − α` on `y`, also when `x = y`). -/
def Lottery.mix (p q : Lottery Z) (α : ℝ) (h₀ : 0 ≤ α) (h₁ : α ≤ 1) : Lottery Z :=
  ⟨α • p.val + (1 - α) • q.val, Lottery.mix_mem p q α h₀ h₁⟩

/-!
### Mixture algebra (auxiliary, not book items)

The monotonicity proof (printed p. 102) manipulates mixtures through elementary
identities — `αp ⊕ (1 − α)p = p`, the endpoint mixtures `α = 1` and `α = 0`, and
the compounding step `(β/α)(αx ⊕ (1 − α)y) ⊕ (1 − β/α)[y] = βx ⊕ (1 − β)y`. Each
is a pointwise computation in `ℝ` (`Subtype.ext`, then `ring`); none is a book
item, so none is registered in the ledger.
-/

/-- (Auxiliary, not a book item.) Mixing a lottery with itself changes nothing:
`αp ⊕ (1 − α)p = p` (pointwise `α·p(z) + (1 − α)·p(z) = p(z)`). -/
theorem Lottery.mix_self (p : Lottery Z) (α : ℝ) (h₀ : 0 ≤ α) (h₁ : α ≤ 1) :
    p.mix p α h₀ h₁ = p := by
  apply Subtype.ext
  funext z
  simp only [Lottery.mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- (Auxiliary, not a book item.) The weight-`1` mixture is its first lottery:
`1p ⊕ 0q = p`. -/
theorem Lottery.mix_one (p q : Lottery Z) (h₀ : (0 : ℝ) ≤ 1) (h₁ : (1 : ℝ) ≤ 1) :
    p.mix q 1 h₀ h₁ = p := by
  apply Subtype.ext
  funext z
  simp only [Lottery.mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- (Auxiliary, not a book item.) The weight-`0` mixture is its second lottery:
`0p ⊕ 1q = q`. -/
theorem Lottery.mix_zero (p q : Lottery Z) (h₀ : (0 : ℝ) ≤ 0) (h₁ : (0 : ℝ) ≤ 1) :
    p.mix q 0 h₀ h₁ = q := by
  apply Subtype.ext
  funext z
  simp only [Lottery.mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- (Auxiliary, not a book item.) Mixtures with equal weights are equal — the
bound proofs are irrelevant. Used to normalize a computed weight (e.g.
`(β/α)·α` to `β`) without disturbing the mixture's bound-proof arguments. -/
theorem Lottery.mix_congr_weight (p q : Lottery Z) {α β : ℝ} (h : α = β)
    (h₀ : 0 ≤ α) (h₁ : α ≤ 1) (h₀' : 0 ≤ β) (h₁' : β ≤ 1) :
    p.mix q α h₀ h₁ = p.mix q β h₀' h₁' := by
  subst h
  rfl

/-- (Auxiliary, not a book item.) The compounding identity behind the book's
`(β/α)(αx ⊕ (1 − α)y) ⊕ (1 − β/α)[y] = βx ⊕ (1 − β)y` step (printed p. 102), in
division-free form: mixing `q` with the compound `αp ⊕ (1 − α)q` — weight `1 − γ`
on `q`, weight `γ` on the compound — collapses to the single mixture
`(γα)p ⊕ (1 − γα)q`; pointwise
`(1 − γ)·q(z) + γ·(α·p(z) + (1 − α)·q(z)) = γα·p(z) + (1 − γα)·q(z)`. -/
theorem Lottery.mix_mix_right (p q : Lottery Z) {α γ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (h₀ : 0 ≤ γ * α) (h₁ : γ * α ≤ 1) :
    q.mix (p.mix q α hα₀ hα₁) (1 - γ) (by linarith) (by linarith)
      = p.mix q (γ * α) h₀ h₁ := by
  apply Subtype.ext
  funext z
  simp only [Lottery.mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-!
## The Independence axiom (I) (Lecture 7, printed p. 101)

The first von Neumann–Morgenstern axiom, stated in the book as:

> **Independence (I):** For any `p, q, r ∈ L(Z)` and any `α ∈ (0, 1)`,
> `p ≽ q` **iff** `αp ⊕ (1 − α)r ≽ αq ⊕ (1 − α)r`.

Faithfulness notes: the axiom is a **biconditional**; both sides use the **weak**
relation `≽`; and `α` ranges over the **open** interval `(0, 1)` — all three
verified against the page. The preference `≽` is a Lecture-1 `WeakPreference` on
the carrier `L(Z)` (the book's standing meaning of "preference": Definition 2,
`L01-D2`).
-/

/-- **Independence axiom (I)** (Lecture 7, printed p. 101): a preference `≽` over
`L(Z)` satisfies Independence iff for all lotteries `p, q, r` and every
`α ∈ (0, 1)` (open interval), `p ≽ q ↔ αp ⊕ (1 − α)r ≽ αq ⊕ (1 − α)r`. Both sides
weak, biconditional, exactly as boxed in the book. -/
def _root_.Rubinstein.Lecture01.WeakPreference.SatisfiesIndependence
    (w : WeakPreference (Lottery Z)) : Prop :=
  ∀ (p q r : Lottery Z) (α : ℝ) (h₀ : 0 < α) (h₁ : α < 1),
    (w.rel p q ↔ w.rel (p.mix r α h₀.le h₁.le) (q.mix r α h₀.le h₁.le))

/-- (Auxiliary, not a book item.) Independence transfers to the derived **strict**
relation `≻`: for `α ∈ (0, 1)`, `p ≻ q ↔ αp ⊕ (1 − α)r ≻ αq ⊕ (1 − α)r`. The
book's monotonicity proof (printed p. 102) applies I directly to strict
comparisons; this is the (easy but genuine) derivation — each component of
`p ≻ q` (namely `p ≽ q` and `¬ q ≽ p`) transfers by one instance of I. -/
theorem _root_.Rubinstein.Lecture01.WeakPreference.SatisfiesIndependence.strict_mix_iff
    {w : WeakPreference (Lottery Z)} (hI : w.SatisfiesIndependence)
    (p q r : Lottery Z) {α : ℝ} (h₀ : 0 < α) (h₁ : α < 1) :
    w.Strict p q ↔ w.Strict (p.mix r α h₀.le h₁.le) (q.mix r α h₀.le h₁.le) :=
  ⟨fun h => ⟨(hI p q r α h₀ h₁).mp h.1, fun hc => h.2 ((hI q p r α h₀ h₁).mpr hc)⟩,
   fun h => ⟨(hI p q r α h₀ h₁).mpr h.1, fun hc => h.2 ((hI q p r α h₀ h₁).mp hc)⟩⟩

/-!
## Lemma (monotonicity) (Lecture 7, printed p. 102) — ledger `L07-L1`

> **Lemma (monotonicity):** Let `≽` be a preference over `L(Z)` satisfying `I`.
> Let `x, y ∈ Z` such that `[x] ≻ [y]` and `1 ≥ α > β ≥ 0`. Then
> `αx ⊕ (1 − α)y ≻ βx ⊕ (1 − β)y`.

The implication is one-way; hypothesis `[x] ≻ [y]` and the conclusion both use the
**strict** relation `≻` (= `WeakPreference.Strict`, the book's derived `p ≻ q` iff
`p ≽ q` and not `q ≽ p`); the chain `1 ≥ α > β ≥ 0` admits the endpoints `α = 1`
and `β = 0` (only `α > β` is strict) — the book's proof handles the endpoint cases
separately, confirming they are in scope. The book's chain is rendered as the
three inequalities `0 ≤ β`, `β < α`, `α ≤ 1`; the remaining bounds the mixtures
need (`0 ≤ α` and `β ≤ 1`) are *derived* from these inside the statement
(`hβ₀.trans hβα.le`, `hβα.le.trans hα₁`) — they are not additional hypotheses.
No continuity, no `x ≠ y`, no further assumption (`x ≠ y` is a consequence of
`[x] ≻ [y]` via irreflexivity of `≻`, not a premise).
-/

/-- (Auxiliary, not a book item — Step A of the book's monotonicity proof, printed
p. 102.) Under Independence, if `[x] ≻ [y]` then `αx ⊕ (1 − α)y ≻ [y]` for every
`α ∈ (0, 1]`: for `α < 1` this is I applied to `[x] ≻ [y]` with `r = [y]` (the
book's `αx ⊕ (1 − α)y ≻ αy ⊕ (1 − α)y = [y]`); for `α = 1` the mixture is `[x]`
and the claim is `[x] ≻ [y]` itself. -/
theorem _root_.Rubinstein.Lecture01.WeakPreference.mix_degenerate_strict_right
    (w : WeakPreference (Lottery Z)) (hI : w.SatisfiesIndependence)
    {x y : Z} (hxy : w.Strict (Lottery.degenerate x) (Lottery.degenerate y))
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    w.Strict ((Lottery.degenerate x).mix (Lottery.degenerate y) α hα₀.le hα₁)
      (Lottery.degenerate y) := by
  rcases hα₁.lt_or_eq with h1 | h1
  · -- `α < 1`: one application of I, then `αy ⊕ (1 − α)y = [y]`.
    have h := (hI.strict_mix_iff (Lottery.degenerate x) (Lottery.degenerate y)
      (Lottery.degenerate y) hα₀ h1).mp hxy
    rw [Lottery.mix_self] at h
    exact h
  · -- `α = 1`: the mixture is `[x]` itself.
    subst h1
    rw [Lottery.mix_one]
    exact hxy

/-- **Lemma (monotonicity)** (Lecture 7, printed p. 102). If `≽` is a preference
over `L(Z)` satisfying the Independence axiom `I`, and `x, y ∈ Z` are prizes with
`[x] ≻ [y]`, then for all reals `1 ≥ α > β ≥ 0`,
`αx ⊕ (1 − α)y ≻ βx ⊕ (1 − β)y` — mixing more weight onto the strictly better
prize is strictly better. Both `≻` are the strict relation derived from `≽`. -/
theorem _root_.Rubinstein.Lecture01.WeakPreference.mix_degenerate_strict_mono
    (w : WeakPreference (Lottery Z)) (hI : w.SatisfiesIndependence)
    (x y : Z) (hxy : w.Strict (Lottery.degenerate x) (Lottery.degenerate y))
    (α β : ℝ) (hβ₀ : 0 ≤ β) (hβα : β < α) (hα₁ : α ≤ 1) :
    w.Strict
      ((Lottery.degenerate x).mix (Lottery.degenerate y) α (hβ₀.trans hβα.le) hα₁)
      ((Lottery.degenerate x).mix (Lottery.degenerate y) β hβ₀ (hβα.le.trans hα₁)) := by
  rcases hβ₀.lt_or_eq with hβ | hβ
  · -- Book's main case `0 < β`: from `αx ⊕ (1 − α)y ≻ [y]` (Step A), apply I with
    -- `r` the compound `αx ⊕ (1 − α)y` itself and weight `1 − β/α`, then collapse
    -- the two compound mixtures (`mix_self` on the left, `mix_mix_right` and
    -- `(β/α)·α = β` on the right).
    have hα : 0 < α := hβ.trans hβα
    have hγ₀ : 0 < β / α := div_pos hβ hα
    have hγ₁ : β / α < 1 := (div_lt_one hα).mpr hβα
    have h1γ₀ : 0 < 1 - β / α := sub_pos.mpr hγ₁
    have h1γ₁ : 1 - β / α < 1 := sub_lt_self 1 hγ₀
    have hcancel : β / α * α = β := div_mul_cancel₀ β hα.ne'
    have hprod₀ : 0 ≤ β / α * α := by rw [hcancel]; exact hβ₀
    have hprod₁ : β / α * α ≤ 1 := by rw [hcancel]; exact hβα.le.trans hα₁
    have h8 : w.Strict
        ((Lottery.degenerate x).mix (Lottery.degenerate y) α hα.le hα₁)
        (Lottery.degenerate y) :=
      w.mix_degenerate_strict_right hI hxy hα hα₁
    have h7 := (hI.strict_mix_iff
        ((Lottery.degenerate x).mix (Lottery.degenerate y) α hα.le hα₁)
        (Lottery.degenerate y)
        ((Lottery.degenerate x).mix (Lottery.degenerate y) α hα.le hα₁)
        h1γ₀ h1γ₁).mp h8
    rw [Lottery.mix_self] at h7
    have eR : (Lottery.degenerate y).mix
          ((Lottery.degenerate x).mix (Lottery.degenerate y) α hα.le hα₁)
          (1 - β / α) h1γ₀.le h1γ₁.le
        = (Lottery.degenerate x).mix (Lottery.degenerate y) β hβ₀
            (hβα.le.trans hα₁) :=
      (Lottery.mix_mix_right (Lottery.degenerate x) (Lottery.degenerate y)
          hα.le hα₁ hγ₀.le hγ₁.le hprod₀ hprod₁).trans
        (Lottery.mix_congr_weight (Lottery.degenerate x) (Lottery.degenerate y)
          hcancel hprod₀ hprod₁ hβ₀ (hβα.le.trans hα₁))
    rw [eR] at h7
    exact h7
  · -- Endpoint case `β = 0`: the right mixture is `[y]`, and the claim is Step A.
    subst hβ
    rw [Lottery.mix_zero]
    exact w.mix_degenerate_strict_right hI hxy hβα hα₁

end Rubinstein.Lecture07
