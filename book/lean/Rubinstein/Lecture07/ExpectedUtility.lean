/-
Lecture 7 — Expected Utility: the Continuity axiom (C) and the vNM theorem.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 7, printed pp. 100–104 (PDF pp. 110–114).

This file formalizes the expected-utility representation cluster of Lecture 7:

* the **expected-utility functional** `U(p) = Σ_{z∈Z} p(z)v(z)` of a family of
  prize values `v` (printed pp. 100, 103–104) — `Lottery.expectedUtility`;
* the **Continuity axiom (C)** (printed p. 102) —
  `WeakPreference.SatisfiesContinuity`;
* the **Theorem (vNM)** (printed p. 104) —
  `WeakPreference.exists_expectedUtility_representation` (ledger `L07-T1`).

It is a separate concept file from `Lotteries.lean` (the lottery-space vocabulary,
the Independence axiom, and the monotonicity lemma): the representation theorem
together with the topological Continuity axiom is its own concept, and it alone
needs the topology import (CLAUDE.md §2.3, §3.1 — grow on demand).

Imports (narrow, CLAUDE.md §3.4): `Rubinstein.Lecture07.Lotteries` supplies the
lottery space `L(Z)`, mixtures, the Independence axiom, and — transitively —
Lecture 1's `WeakPreference` and its strict part `WeakPreference.Strict`;
`Rubinstein.Lecture02.Utility` supplies `Represents` (the Lecture-2 sense in which
a real-valued function represents a preference — the shape of the vNM
conclusion); `Mathlib.Topology.MetricSpace.Pseudo.Defs` supplies ℝ's standard
topology, hence — via Mathlib's product and subtype topology instances — the
topology on `L(Z)` that the Continuity axiom quantifies over. Dependencies run
one way: Lecture 7 imports Lectures 1–2, never conversely (CLAUDE.md §3.3).
-/

import Rubinstein.Lecture07.Lotteries
import Rubinstein.Lecture02.Utility
import Mathlib.Topology.MetricSpace.Pseudo.Defs

namespace Rubinstein.Lecture07

open Rubinstein.Lecture01 Rubinstein.Lecture02
open Topology

variable {Z : Type*} [Fintype Z]

/-!
## The expected-utility functional `U(p)` (Lecture 7, printed pp. 100, 103–104)

For a family of prize values `v : Z → ℝ`, the book forms the lottery-level
utility `U(p) = Σ_{z∈Z} p(z)v(z)` — first in the *Expected utility* example of
preferences over `L(Z)` (printed p. 100), then as the representing function in
the vNM theorem's conclusion (printed p. 104). The book calls the values `v(z)`
*Bernoulli numbers* or *vNM utilities*, and `v` a *vNM utility function*, and
notes the distinction between `U(p)` (the utility of the lottery `p`) and `v(z)`
(the value of the prize `z`) — commentary after the theorem, printed p. 104.
`U` is made a first-class definition (CLAUDE.md §2.2) because the theorem's
conclusion and the lecture's later material are all phrased through it.
-/

/-- The **expected-utility functional** `U(p) = Σ_{z∈Z} p(z)·v(z)` (Lecture 7,
printed pp. 100, 103–104): the expectation of the prize values `v : Z → ℝ` under
the lottery `p` — the book's `U(p)` built from the *Bernoulli numbers / vNM
utilities* `v(z)` (printed p. 104). The standing finiteness of `Z` (`[Fintype Z]`,
printed p. 98) is what makes the sum well formed; no constraint whatsoever is
placed on `v`. -/
def Lottery.expectedUtility (v : Z → ℝ) (p : Lottery Z) : ℝ :=
  ∑ z, p.val z * v z

/-!
## The Continuity axiom (C) (Lecture 7, printed p. 102)

The second von Neumann–Morgenstern axiom, stated in the book as:

> **C:** The preferences `≽` on `L(Z)` are continuous if whenever `p ≻ q`, there
> are neighborhoods `B(p)` of `p` and `B(q)` of `q` (when the lotteries are
> presented as vectors in `ℝ₊^{|Z|}`), such that: for all `p′ ∈ B(p)` and
> `q′ ∈ B(q)`, `p′ ≻ q′`.

Faithfulness notes: the antecedent `p ≻ q` and the conclusion `p′ ≻ q′` are both
**strict** (`WeakPreference.Strict`, the book's derived `p ≻ q` iff `p ≽ q` and
not `q ≽ p`), verified against the page; the axiom is a one-way implication
quantified over all pairs `p, q`; the two neighborhoods are existentially
quantified and independent.

### Modeling decisions

**"Neighborhood" = membership in the neighborhood filter `𝓝` of the lottery
space.** `Lottery Z` is the subtype `↥(stdSimplex ℝ Z)` of `Z → ℝ`; Mathlib
equips `Z → ℝ` with the product topology of ℝ's standard topology and the
subtype with the subspace topology. For the standing **finite** `Z` the product
topology on `Z → ℝ` *is* the Euclidean topology of the book's presentation of
lotteries as vectors in `ℝ₊^{|Z|}` (on a finite-dimensional real vector space
the product, sup-metric, and Euclidean topologies all coincide), and the
subspace topology relativizes it to `L(Z)` — the same result whether one
relativizes through `ℝ₊^{|Z|}` first, since subspace topologies compose. So
`B ∈ 𝓝 p` with `B : Set (Lottery Z)` says exactly "`B` is a neighborhood of `p`
among the lotteries". The book's `p′ ∈ B(p)`, `q′ ∈ B(q)` range over *lotteries*
(the conclusion `p′ ≻ q′` compares lotteries), i.e. its neighborhoods are read
relative to `L(Z)`; an ambient neighborhood intersected with `L(Z)` yields the
same notion. No topological structure lands on the prize set `Z` itself — the
topology lives on the codomain ℝ of a lottery, per the book's own vector
presentation.

**Relation to Lecture 2's Definition C1 (`WeakPreference.Continuous`).** The
book introduces C as "basically the same as the one employed in the case of the
consumer", but then *re-states* the axiom in full, in neighborhood form, on the
specific space `L(Z) ⊆ ℝ₊^{|Z|}` — and that restatement is what is transcribed
here (CLAUDE.md §6.1, book-faithful when unsure). Instantiating Lecture 2's
metric-ball form instead would route through Mathlib's subtype-of-Pi metric on
`L(Z)` (the sup metric) — topologically equivalent, but not the book's literal
text for this axiom, which says "neighborhoods", not "balls".
-/

/-- **Continuity axiom (C)** (Lecture 7, printed p. 102): a preference `≽` over
`L(Z)` is continuous iff whenever `p ≻ q` (strict), there are neighborhoods
`B(p)` of `p` and `B(q)` of `q` — neighborhoods among the lotteries, in the
book's presentation of `L(Z)` as vectors in `ℝ₊^{|Z|}` (for finite `Z` the
subtype topology used here is exactly that Euclidean one) — such that every
`p′ ∈ B(p)` and every `q′ ∈ B(q)` satisfy `p′ ≻ q′` (strict). Both `≻` are
`WeakPreference.Strict`, the book's derived strict preference. -/
def _root_.Rubinstein.Lecture01.WeakPreference.SatisfiesContinuity
    (w : WeakPreference (Lottery Z)) : Prop :=
  ∀ p q : Lottery Z, w.Strict p q →
    ∃ Bp ∈ 𝓝 p, ∃ Bq ∈ 𝓝 q, ∀ p' ∈ Bp, ∀ q' ∈ Bq, w.Strict p' q'

/-!
## Internal helpers for the vNM proof (auxiliary, not book items)

Everything from here to the theorem is proof infrastructure for `L07-T1` (none of
it registered in the ledger, per CLAUDE.md §2.8): generic preference calculus,
mixture/expected-utility algebra, the residual (peel-one-prize) decomposition, the
independence transfer to indifference, the book's `C*` (existence of a calibrating
mixture weight, the "(verify)" of printed p. 102), and the book's `I*` reduction
(`p ∼ U(p)M ⊕ (1 − U(p))m`, derived from binary `I` by peeling one prize at a time,
printed pp. 102, 104).
-/

/-- (Internal helper, not a book item.) Equal elements are indifferent. -/
theorem aux_indiff_of_eq {X : Type*} (w : WeakPreference X) {x y : X} (h : x = y) :
    w.Indiff x y := by
  subst h
  exact ⟨w.refl x, w.refl x⟩

/-- (Internal helper, not a book item.) Transitivity of indifference. -/
theorem aux_indiff_trans {X : Type*} (w : WeakPreference X) {x y z : X}
    (h1 : w.Indiff x y) (h2 : w.Indiff y z) : w.Indiff x z :=
  ⟨w.trans x y z h1.1 h2.1, w.trans z y x h2.2 h1.2⟩

/-- (Internal helper, not a book item — a local re-derivation of the generic
`Rubinstein.Lecture04.aux_not_rel_iff_strict`, kept local rather than importing a
Lecture-4 file for a four-line order fact; the duplication-vs-import tradeoff is
flagged for the reviewer.) `¬ a ≽ b` iff `b ≻ a`, from reflexivity + completeness. -/
theorem aux_not_rel_iff_strict {X : Type*} (w : WeakPreference X) (a b : X) :
    ¬ w.rel a b ↔ w.Strict b a := by
  constructor
  · intro hnab
    have hab : a ≠ b := by
      intro h
      subst h
      exact hnab (w.refl a)
    rcases w.complete a b hab with h | h
    · exact absurd h hnab
    · exact ⟨h, hnab⟩
  · intro h
    exact h.2

/-- (Internal helper, not a book item — a local re-derivation of the generic
`Rubinstein.Lecture04.aux_indiff_subst`; same tradeoff note as above.) Indifferent
substitution on both sides of `≽`: if `x ∼ p'` and `y ∼ q'` then `x ≽ y ↔ p' ≽ q'`. -/
theorem aux_indiff_subst {X : Type*} (w : WeakPreference X) {x p y q : X}
    (hxp : w.Indiff x p) (hyq : w.Indiff y q) : w.rel x y ↔ w.rel p q :=
  ⟨fun h => w.trans p x q hxp.2 (w.trans x y q h hyq.1),
   fun h => w.trans x p y hxp.1 (w.trans p q y h hyq.2)⟩

/-- (Internal helper, not a book item.) The degenerate lottery's probability at its
own prize: `[z](z) = 1`. -/
theorem Lottery.degenerate_val_same (z : Z) : (Lottery.degenerate z).val z = 1 := by
  classical
  simp [Lottery.degenerate]

/-- (Internal helper, not a book item.) The degenerate lottery's probability off its
prize: `[z₀](z) = 0` for `z ≠ z₀`. -/
theorem Lottery.degenerate_val_of_ne {z z₀ : Z} (h : z ≠ z₀) :
    (Lottery.degenerate z₀).val z = 0 := by
  classical
  simp [Lottery.degenerate, Pi.single_eq_of_ne h]

/-- (Internal helper, not a book item.) Mixture commutativity:
`αp ⊕ (1 − α)q = (1 − α)q ⊕ αp`. -/
theorem Lottery.mix_comm (p q : Lottery Z) (α : ℝ) (h₀ : 0 ≤ α) (h₁ : α ≤ 1) :
    p.mix q α h₀ h₁ = q.mix p (1 - α) (by linarith) (by linarith) := by
  apply Subtype.ext
  funext z
  simp only [Lottery.mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- (Internal helper, not a book item.) Collapsing a compound of two mixtures of the
same pair: `γ(a·pM ⊕ (1−a)·pm) ⊕ (1−γ)(b·pM ⊕ (1−b)·pm) = (γa + (1−γ)b)·pM ⊕ …` —
the two-stage lottery collapse the book's I\*-reduction uses (printed p. 102). -/
theorem Lottery.mix_mix_collapse (p q : Lottery Z) {a b γ : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (h₀ : 0 ≤ γ * a + (1 - γ) * b) (h₁ : γ * a + (1 - γ) * b ≤ 1) :
    (p.mix q a ha₀ ha₁).mix (p.mix q b hb₀ hb₁) γ hγ₀ hγ₁
      = p.mix q (γ * a + (1 - γ) * b) h₀ h₁ := by
  apply Subtype.ext
  funext z
  simp only [Lottery.mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- (Internal helper, not a book item.) Expected utility of a degenerate lottery:
`U([z]) = v(z)`. -/
theorem Lottery.expectedUtility_degenerate (v : Z → ℝ) (z : Z) :
    Lottery.expectedUtility v (Lottery.degenerate z) = v z := by
  simp only [Lottery.expectedUtility]
  rw [Fintype.sum_eq_single z
    (fun x hx => by rw [Lottery.degenerate_val_of_ne hx, zero_mul])]
  rw [Lottery.degenerate_val_same, one_mul]

/-- (Internal helper, not a book item.) Expected utility is affine in mixtures:
`U(αp ⊕ (1 − α)q) = α·U(p) + (1 − α)·U(q)`. -/
theorem Lottery.expectedUtility_mix (v : Z → ℝ) (p q : Lottery Z) {α : ℝ}
    (h₀ : 0 ≤ α) (h₁ : α ≤ 1) :
    Lottery.expectedUtility v (p.mix q α h₀ h₁)
      = α * Lottery.expectedUtility v p + (1 - α) * Lottery.expectedUtility v q := by
  simp only [Lottery.expectedUtility, Lottery.mix, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_congr rfl fun z _ =>
    (by ring :
      (α * p.val z + (1 - α) * q.val z) * v z
        = α * (p.val z * v z) + (1 - α) * (q.val z * v z)),
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- (Internal helper, not a book item.) If every prize value lies in `[0, 1]`, so
does every expected utility. -/
theorem Lottery.expectedUtility_bounds (v : Z → ℝ) (hv : ∀ z, 0 ≤ v z ∧ v z ≤ 1)
    (p : Lottery Z) :
    0 ≤ Lottery.expectedUtility v p ∧ Lottery.expectedUtility v p ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun z _ => mul_nonneg (p.2.1 z) (hv z).1
  · exact (Finset.sum_le_sum fun z _ =>
      mul_le_of_le_one_right (p.2.1 z) (hv z).2).trans_eq p.2.2

/-- (Internal helper, not a book item.) The zero value family has zero expected
utility on every lottery. -/
theorem Lottery.expectedUtility_zero_fun (p : Lottery Z) :
    Lottery.expectedUtility (fun _ => 0) p = 0 := by
  simp [Lottery.expectedUtility]

/-- *Auxiliary / internal (not a book item).* Expected utility is additive over a
difference of value families: `E[v − v'] = E[v] − E[v']`. -/
theorem Lottery.expectedUtility_sub (v v' : Z → ℝ) (p : Lottery Z) :
    p.expectedUtility (fun z => v z - v' z)
      = p.expectedUtility v - p.expectedUtility v' := by
  simp only [Lottery.expectedUtility, mul_sub]
  exact Finset.sum_sub_distrib _ _

/-- *Auxiliary / internal (not a book item).* `L ↦ Σ_z L(z)·v(z)` is continuous on
`L(Z)`: a finite sum of the maps `L ↦ L(z)·v(z)`, each of them coordinate
evaluation composed with the inclusion of the simplex into `Z → ℝ`, times a
constant. -/
theorem aux_continuous_expectedUtility (v : Z → ℝ) :
    Continuous (fun p : Lottery Z => p.expectedUtility v) := by
  simp only [Lottery.expectedUtility]
  exact continuous_finsetSum Finset.univ fun z _ =>
    ((continuous_apply z).comp continuous_subtype_val).mul continuous_const

/-- (Internal helper, not a book item.) Over an empty prize set there are no
lotteries (the total probability `1` has no mass to live on). -/
theorem Lottery.isEmpty_of_isEmpty (hZ : IsEmpty Z) : IsEmpty (Lottery Z) := by
  haveI := hZ
  refine ⟨fun p => ?_⟩
  have h := p.2.2
  simp at h

/-- (Internal helper, not a book item.) A lottery with probability `1` on some prize
is the degenerate lottery there. -/
theorem Lottery.eq_degenerate_of_coord_eq_one (p : Lottery Z) {z₀ : Z}
    (h : p.val z₀ = 1) : p = Lottery.degenerate z₀ := by
  classical
  have hzero : ∀ z ∈ Finset.univ.erase z₀, p.val z = 0 := by
    have hsum : ∑ z ∈ Finset.univ.erase z₀, p.val z = 0 := by
      have h1 := Finset.add_sum_erase Finset.univ p.val (Finset.mem_univ z₀)
      rw [p.2.2, h] at h1
      linarith
    intro z hz
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => p.2.1 i).mp hsum z hz
  apply Subtype.ext
  funext z
  by_cases hz : z = z₀
  · subst hz
    rw [h, Lottery.degenerate_val_same]
  · rw [hzero z (Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩),
      Lottery.degenerate_val_of_ne hz]

/-- (Internal helper, not a book item — proof-internal data scaffolding for the vNM
proof, prover's lane per CLAUDE.md §2.10.) The residual value family obtained by
removing the prize `z₀` from `p` and renormalizing: `0` at `z₀`, `p(z)/(1 − p(z₀))`
elsewhere. A lottery whenever `p(z₀) < 1` (`Lottery.residual_mem`). -/
noncomputable def Lottery.residual (p : Lottery Z) (z₀ : Z) : Z → ℝ :=
  letI := Classical.decEq Z
  fun z => if z = z₀ then 0 else p.val z / (1 - p.val z₀)

/-- (Internal helper, not a book item.) The residual family is a lottery when
`p(z₀) < 1`: nonnegative pointwise, total mass `(1 − p(z₀))/(1 − p(z₀)) = 1`. -/
theorem Lottery.residual_mem (p : Lottery Z) {z₀ : Z} (h : p.val z₀ < 1) :
    Lottery.residual p z₀ ∈ stdSimplex ℝ Z := by
  classical
  have hpos : (0 : ℝ) < 1 - p.val z₀ := by linarith
  refine ⟨fun z => ?_, ?_⟩
  · simp only [Lottery.residual]
    by_cases hz : z = z₀
    · rw [if_pos hz]
    · rw [if_neg hz]
      exact div_nonneg (p.2.1 z) hpos.le
  · have herase : ∑ z ∈ Finset.univ.erase z₀, p.val z = 1 - p.val z₀ := by
      have h1 := Finset.add_sum_erase Finset.univ p.val (Finset.mem_univ z₀)
      rw [p.2.2] at h1
      linarith
    calc ∑ z, Lottery.residual p z₀ z
        = ∑ z ∈ Finset.univ.erase z₀, Lottery.residual p z₀ z := by
          refine (Finset.sum_erase _ ?_).symm
          simp [Lottery.residual]
      _ = ∑ z ∈ Finset.univ.erase z₀, p.val z / (1 - p.val z₀) := by
          refine Finset.sum_congr rfl fun z hz => ?_
          simp only [Lottery.residual]
          rw [if_neg (Finset.mem_erase.mp hz).1]
      _ = (∑ z ∈ Finset.univ.erase z₀, p.val z) / (1 - p.val z₀) := by
          simp only [div_eq_mul_inv, Finset.sum_mul]
      _ = 1 := by
          rw [herase]
          exact div_self hpos.ne'

/-- (Internal helper, not a book item.) The residual lottery, packaged. -/
noncomputable def Lottery.residualLottery (p : Lottery Z) {z₀ : Z}
    (h : p.val z₀ < 1) : Lottery Z :=
  ⟨Lottery.residual p z₀, Lottery.residual_mem p h⟩

/-- (Internal helper, not a book item.) Support of the residual: its probability at
`z` is nonzero iff `z ≠ z₀` and `p(z) ≠ 0` — removing `z₀` drops exactly `z₀` from
the support. -/
theorem Lottery.residualLottery_val_ne_zero_iff (p : Lottery Z) {z₀ : Z}
    (h : p.val z₀ < 1) (z : Z) :
    (Lottery.residualLottery p h).val z ≠ 0 ↔ z ≠ z₀ ∧ p.val z ≠ 0 := by
  classical
  have hpos : (0 : ℝ) < 1 - p.val z₀ := by linarith
  simp only [Lottery.residualLottery, Lottery.residual]
  by_cases hz : z = z₀
  · rw [if_pos hz]
    simp [hz]
  · rw [if_neg hz]
    constructor
    · intro hne
      refine ⟨hz, fun hp0 => hne ?_⟩
      rw [hp0, zero_div]
    · rintro ⟨-, hp0⟩
      exact div_ne_zero hp0 hpos.ne'

/-- (Internal helper, not a book item.) The peel identity: `p` equals the mixture
placing weight `p(z₀)` on the degenerate lottery `[z₀]` and weight `1 − p(z₀)` on
the residual lottery. -/
theorem Lottery.eq_mix_degenerate_residual (p : Lottery Z) {z₀ : Z}
    (h : p.val z₀ < 1) (h₀ : 0 ≤ p.val z₀) (h₁ : p.val z₀ ≤ 1) :
    p = (Lottery.degenerate z₀).mix (Lottery.residualLottery p h)
      (p.val z₀) h₀ h₁ := by
  classical
  have hne : (1 : ℝ) - p.val z₀ ≠ 0 := by linarith
  apply Subtype.ext
  funext z
  by_cases hz : z = z₀
  · subst hz
    simp only [Lottery.mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Lottery.residualLottery, Lottery.residual, if_true,
      Lottery.degenerate_val_same]
    ring
  · simp only [Lottery.mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Lottery.residualLottery, Lottery.residual, if_neg hz,
      Lottery.degenerate_val_of_ne hz]
    rw [mul_comm (1 - p.val z₀), div_mul_cancel₀ _ hne, mul_zero, zero_add]

/-!
### Independence transfer to indifference, and the best/worst prizes
-/

/-- (Internal helper, not a book item.) Independence transfers to the derived
indifference `∼`: for `α ∈ (0, 1)`, `p ∼ q ↔ αp ⊕ (1 − α)r ∼ αq ⊕ (1 − α)r` —
one application of I to each component of `∼`. -/
theorem aux_indiff_mix_iff {w : WeakPreference (Lottery Z)}
    (hI : w.SatisfiesIndependence) (p q r : Lottery Z) {α : ℝ}
    (h₀ : 0 < α) (h₁ : α < 1) :
    w.Indiff p q ↔ w.Indiff (p.mix r α h₀.le h₁.le) (q.mix r α h₀.le h₁.le) :=
  and_congr (hI p q r α h₀ h₁) (hI q p r α h₀ h₁)

/-- (Internal helper, not a book item.) Substituting an indifferent lottery in the
second slot of a mixture preserves indifference, for any weight `α ∈ [0, 1]` (the
endpoint weights are the identity cases `mix_one`/`mix_zero`; the interior case
flips the mixture by `mix_comm` and applies `aux_indiff_mix_iff`). -/
theorem aux_indiff_mix_right {w : WeakPreference (Lottery Z)}
    (hI : w.SatisfiesIndependence) (p q q' : Lottery Z) {α : ℝ}
    (h₀ : 0 ≤ α) (h₁ : α ≤ 1) (h : w.Indiff q q') :
    w.Indiff (p.mix q α h₀ h₁) (p.mix q' α h₀ h₁) := by
  rcases h₀.lt_or_eq with h0 | h0
  · rcases h₁.lt_or_eq with h1 | h1
    · rw [Lottery.mix_comm p q α h₀ h₁, Lottery.mix_comm p q' α h₀ h₁]
      exact (aux_indiff_mix_iff hI q q' p (by linarith) (by linarith)).mp h
    · subst h1
      rw [Lottery.mix_one, Lottery.mix_one]
      exact ⟨w.refl p, w.refl p⟩
  · subst h0
    rw [Lottery.mix_zero, Lottery.mix_zero]
    exact h

/-- (Internal helper, not a book item.) A nonempty finite prize set has a best prize
`M` and a worst prize `m` under degenerate-lottery comparison — the book's first
step (printed p. 104), by pulling `≽` back to `Z` and running the Lecture-2 finite
bottom-element induction (`aux_exists_bottom`) on `Finset.univ`, once for each
direction. Completeness on distinct prizes with equal degenerate lotteries reduces
to reflexivity, so no injectivity of `z ↦ [z]` is needed. -/
theorem aux_exists_best_worst_degenerate (w : WeakPreference (Lottery Z))
    (hZ : Nonempty Z) :
    ∃ M m : Z, (∀ z : Z, w.rel (Lottery.degenerate M) (Lottery.degenerate z)) ∧
      (∀ z : Z, w.rel (Lottery.degenerate z) (Lottery.degenerate m)) := by
  haveI := hZ
  have hcomp : ∀ a b : Z, a ≠ b →
      w.rel (Lottery.degenerate a) (Lottery.degenerate b) ∨
        w.rel (Lottery.degenerate b) (Lottery.degenerate a) := by
    intro a b _
    by_cases hd : Lottery.degenerate a = Lottery.degenerate b
    · exact Or.inl (by rw [hd]; exact w.refl _)
    · exact w.complete _ _ hd
  obtain ⟨m, -, hm⟩ := aux_exists_bottom
    (fun a b : Z => w.rel (Lottery.degenerate a) (Lottery.degenerate b))
    (fun a => w.refl _) hcomp
    (fun a b c hab hbc => w.trans _ _ _ hab hbc)
    Finset.univ Finset.univ_nonempty
  obtain ⟨M, -, hM⟩ := aux_exists_bottom
    (fun a b : Z => w.rel (Lottery.degenerate b) (Lottery.degenerate a))
    (fun a => w.refl _) (fun a b hab => (hcomp a b hab).symm)
    (fun a b c hab hbc => w.trans _ _ _ hbc hab)
    Finset.univ Finset.univ_nonempty
  exact ⟨M, m, fun z => hM z (Finset.mem_univ z), fun z => hm z (Finset.mem_univ z)⟩

/-- (Internal helper, not a book item.) With `[M] ≻ [m]`, the order between two
mixtures `a·M ⊕ (1 − a)·m` and `b·M ⊕ (1 − b)·m` reads off the weights: the first
is weakly preferred iff `b ≤ a`. Both directions are the monotonicity Lemma
(`L07-L1`, printed p. 102): `⇐` splits into equality (reflexivity) and `b < a`
(strict monotonicity); `⇒` is the contrapositive of strict monotonicity. -/
theorem aux_mix_degenerate_rel_iff (w : WeakPreference (Lottery Z))
    (hI : w.SatisfiesIndependence) {M m : Z}
    (hMm : w.Strict (Lottery.degenerate M) (Lottery.degenerate m))
    {a b : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
    w.rel ((Lottery.degenerate M).mix (Lottery.degenerate m) a ha₀ ha₁)
      ((Lottery.degenerate M).mix (Lottery.degenerate m) b hb₀ hb₁) ↔ b ≤ a := by
  constructor
  · intro hrel
    by_contra hab
    rw [not_le] at hab
    exact (w.mix_degenerate_strict_mono hI M m hMm b a ha₀ hab hb₁).2 hrel
  · intro hba
    rcases hba.lt_or_eq with hlt | heq
    · exact (w.mix_degenerate_strict_mono hI M m hMm a b hb₀ hlt ha₁).1
    · rw [Lottery.mix_congr_weight (Lottery.degenerate M) (Lottery.degenerate m)
        heq.symm ha₀ ha₁ hb₀ hb₁]
      exact w.refl _

/-!
### The book's `C*`: a calibrating weight exists (printed p. 102, "(verify)")

Between a strictly better `p` and a strictly worse `r`, continuity produces a
mixture weight `α` with `q ∼ αp ⊕ (1 − α)r`. The argument is the closed-cover /
preconnectedness route of the proven Lecture-4 sibling `aux_exists_diag_indiff`:
the weight path `t ↦ tp ⊕ (1 − t)r` (clamped to make it total on `ℝ`) is
continuous, the two weak-contour sets of `q` along it are closed with open
complements (axiom C), they cover `[0, 1]` (completeness), each contains an
endpoint, so preconnectedness of `[0, 1]` makes them meet.
-/

/-- (Internal helper, not a book item.) Under C, the strict upper contour
`{p' | p' ≻ q}` is open: every member has a whole neighborhood of members —
specialize the second neighborhood of C at `q` itself. -/
theorem aux_isOpen_strict_upper (w : WeakPreference (Lottery Z))
    (hC : w.SatisfiesContinuity) (q : Lottery Z) :
    IsOpen {p' : Lottery Z | w.Strict p' q} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨Bp, hBp, Bq, hBq, h⟩ := hC p q hp
  exact Filter.mem_of_superset hBp fun p' hp' => h p' hp' q (mem_of_mem_nhds hBq)

/-- (Internal helper, not a book item.) Under C, the strict lower contour
`{q' | p ≻ q'}` is open — the mirror of `aux_isOpen_strict_upper`. -/
theorem aux_isOpen_strict_lower (w : WeakPreference (Lottery Z))
    (hC : w.SatisfiesContinuity) (p : Lottery Z) :
    IsOpen {q' : Lottery Z | w.Strict p q'} := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  obtain ⟨Bp, hBp, Bq, hBq, h⟩ := hC p q hq
  exact Filter.mem_of_superset hBq fun q' hq' => h p (mem_of_mem_nhds hBp) q' hq'

/-- (Internal helper, not a book item — proof-internal data scaffolding, prover's
lane per CLAUDE.md §2.10.) The clamped mixture path `t ↦ tp ⊕ (1 − t)r`: the weight
is clamped to `[0, 1]` so the path is total on `ℝ` (on `[0, 1]` it is the genuine
weight-`t` mixture). -/
noncomputable def clampedMixPath (p r : Lottery Z) (t : ℝ) : Lottery Z :=
  p.mix r (min (max t 0) 1) (le_min (le_max_right t 0) zero_le_one) (min_le_right _ 1)

/-- (Internal helper, not a book item.) The clamped mixture path is continuous:
clamping is continuous, and the mixture depends continuously (affinely) on its
weight; corestrict to the simplex subtype. -/
theorem aux_continuous_clampedMixPath (p r : Lottery Z) :
    Continuous (clampedMixPath p r) := by
  have hc : Continuous fun t : ℝ => min (max t 0) 1 :=
    (continuous_id.max continuous_const).min continuous_const
  have hval : Continuous fun t : ℝ =>
      min (max t 0) 1 • p.val + (1 - min (max t 0) 1) • r.val :=
    (hc.smul continuous_const).add ((continuous_const.sub hc).smul continuous_const)
  exact hval.subtype_mk fun t =>
    Lottery.mix_mem p r (min (max t 0) 1) (le_min (le_max_right t 0) zero_le_one)
      (min_le_right _ 1)

/-- (Internal helper, not a book item.) The path at `t = 1` is `p`. -/
theorem aux_clampedMixPath_one (p r : Lottery Z) : clampedMixPath p r 1 = p := by
  apply Subtype.ext
  funext z
  simp only [clampedMixPath, Lottery.mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [max_eq_left zero_le_one, min_self]
  ring

/-- (Internal helper, not a book item.) The path at `t = 0` is `r`. -/
theorem aux_clampedMixPath_zero (p r : Lottery Z) : clampedMixPath p r 0 = r := by
  apply Subtype.ext
  funext z
  simp only [clampedMixPath, Lottery.mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [max_self, min_eq_left zero_le_one]
  ring

/-- (Internal helper, not a book item.) **The book's `C*`** (printed p. 102, the
"(verify)" consequence of axiom C): if `p ≻ q ≻ r`, there is a weight `α ∈ [0, 1]`
with `q ∼ αp ⊕ (1 − α)r`. Closed-cover argument on the clamped weight path over the
preconnected `[0, 1]`. -/
theorem aux_exists_indiff_mix (w : WeakPreference (Lottery Z))
    (hC : w.SatisfiesContinuity) {p q r : Lottery Z}
    (hpq : w.Strict p q) (hqr : w.Strict q r) :
    ∃ (α : ℝ) (h₀ : 0 ≤ α) (h₁ : α ≤ 1), w.Indiff q (p.mix r α h₀ h₁) := by
  have hpathc := aux_continuous_clampedMixPath p r
  -- the two weak-contour sets of `q` along the path are closed
  have hAclosed : IsClosed {t : ℝ | w.rel (clampedMixPath p r t) q} := by
    rw [← isOpen_compl_iff]
    have hset : {t : ℝ | w.rel (clampedMixPath p r t) q}ᶜ
        = clampedMixPath p r ⁻¹' {q' | w.Strict q q'} := by
      ext t
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_preimage]
      exact aux_not_rel_iff_strict w _ _
    rw [hset]
    exact (aux_isOpen_strict_lower w hC q).preimage hpathc
  have hBclosed : IsClosed {t : ℝ | w.rel q (clampedMixPath p r t)} := by
    rw [← isOpen_compl_iff]
    have hset : {t : ℝ | w.rel q (clampedMixPath p r t)}ᶜ
        = clampedMixPath p r ⁻¹' {p' | w.Strict p' q} := by
      ext t
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_preimage]
      exact aux_not_rel_iff_strict w _ _
    rw [hset]
    exact (aux_isOpen_strict_upper w hC q).preimage hpathc
  -- they cover `[0, 1]` (completeness, with a reflexivity case)
  have hcover : Set.Icc (0 : ℝ) 1 ⊆
      {t : ℝ | w.rel (clampedMixPath p r t) q} ∪
        {t : ℝ | w.rel q (clampedMixPath p r t)} := by
    intro t _
    by_cases heq : clampedMixPath p r t = q
    · exact Or.inl (by simp only [Set.mem_setOf_eq]; rw [heq]; exact w.refl q)
    · exact w.complete _ _ heq
  -- each contains an endpoint
  have h1A : (Set.Icc (0 : ℝ) 1 ∩ {t : ℝ | w.rel (clampedMixPath p r t) q}).Nonempty := by
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    simp only [Set.mem_setOf_eq]
    rw [aux_clampedMixPath_one]
    exact hpq.1
  have h0B : (Set.Icc (0 : ℝ) 1 ∩ {t : ℝ | w.rel q (clampedMixPath p r t)}).Nonempty := by
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp only [Set.mem_setOf_eq]
    rw [aux_clampedMixPath_zero]
    exact hqr.1
  -- preconnectedness of `[0, 1]` makes the two closed covers meet
  obtain ⟨t, htIcc, htA, htB⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc _ _
    hAclosed hBclosed hcover h1A h0B
  exact ⟨min (max t 0) 1, le_min (le_max_right t 0) zero_le_one, min_le_right _ 1,
    htB, htA⟩

/-!
### Calibration of the prizes, and the book's `I*` reduction
-/

/-- (Internal helper, not a book item.) **Calibration of the prizes** (printed
p. 104, first display of the proof): with `[M]` best and `[m]` worst, every prize
`z` has a weight `v(z) ∈ [0, 1]` with
`[z] ∼ v(z)M ⊕ (1 − v(z))m`. Three-way split per prize: `[z] ∼ [M]` gives `1`,
`[z] ∼ [m]` gives `0`, and otherwise `[M] ≻ [z] ≻ [m]` feeds the book's `C*`
(`aux_exists_indiff_mix`); assemble `v` by choice. (Only existence of `v(z)` is
needed downstream — the book's uniqueness remark is not part of this item. The
proof consumes only C and the best/worst facts, so `I` and `[M] ≻ [m]` are not
hypotheses here; the helper is also true in the total-indifference case.) -/
theorem aux_exists_calibration (w : WeakPreference (Lottery Z))
    (hC : w.SatisfiesContinuity) {M m : Z}
    (hbest : ∀ z : Z, w.rel (Lottery.degenerate M) (Lottery.degenerate z))
    (hworst : ∀ z : Z, w.rel (Lottery.degenerate z) (Lottery.degenerate m)) :
    ∃ (v : Z → ℝ) (hv : ∀ z, 0 ≤ v z ∧ v z ≤ 1),
      ∀ z, w.Indiff (Lottery.degenerate z)
        ((Lottery.degenerate M).mix (Lottery.degenerate m) (v z)
          (hv z).1 (hv z).2) := by
  have key : ∀ z : Z, ∃ (a : ℝ) (h₀ : 0 ≤ a) (h₁ : a ≤ 1),
      w.Indiff (Lottery.degenerate z)
        ((Lottery.degenerate M).mix (Lottery.degenerate m) a h₀ h₁) := by
    intro z
    by_cases hzM : w.rel (Lottery.degenerate z) (Lottery.degenerate M)
    · exact ⟨1, zero_le_one, le_rfl,
        by rw [Lottery.mix_one]; exact ⟨hzM, hbest z⟩⟩
    by_cases hmz : w.rel (Lottery.degenerate m) (Lottery.degenerate z)
    · exact ⟨0, le_rfl, zero_le_one,
        by rw [Lottery.mix_zero]; exact ⟨hworst z, hmz⟩⟩
    exact aux_exists_indiff_mix w hC ⟨hbest z, hzM⟩ ⟨hworst z, hmz⟩
  choose v h₀ h₁ hv using key
  exact ⟨v, fun z => ⟨h₀ z, h₁ z⟩, hv⟩

/-- (Internal helper, not a book item.) **The book's `I*` reduction engine**
(printed pp. 102, 104: "`p ∼ (Σ_z p(z)v(z))M ⊕ (1 − Σ_z p(z)v(z))m`", derived from
the binary Independence axiom): if every prize `z` is calibrated —
`[z] ∼ v(z)·pM ⊕ (1 − v(z))·pm` with `v(z) ∈ [0, 1]` — then every lottery `p` is
indifferent to the two-outcome mixture at its expected weight `U(p) = Σ p(z)v(z)`.

Proof: strong induction on the size of `p`'s support. A support singleton makes
`p` degenerate (total probability), which is the calibration hypothesis itself; a
coordinate equal to `1` likewise. Otherwise peel one supported prize `z₀`
(`Lottery.eq_mix_degenerate_residual`), substitute the induction hypothesis in the
residual slot and the calibration of `z₀` in the peeled slot (Independence, weight
`p(z₀) ∈ (0,1)` strictly interior), collapse the compound mixture, and identify
the collapsed weight with `U(p)` by the affine split of `U`.

Stated for generic target lotteries `pM, pm` deliberately: the vNM proof
instantiates it at `[M], [m]` in the `[M] ≻ [m]` case and at `pM = pm = [m]`,
`v = 0` in the total-indifference case. -/
theorem aux_calibration_reduction (w : WeakPreference (Lottery Z))
    (hI : w.SatisfiesIndependence) (pM pm : Lottery Z) (v : Z → ℝ)
    (hv : ∀ z, 0 ≤ v z ∧ v z ≤ 1)
    (hcal : ∀ z, w.Indiff (Lottery.degenerate z)
      (pM.mix pm (v z) (hv z).1 (hv z).2))
    (p : Lottery Z) (h₀ : 0 ≤ Lottery.expectedUtility v p)
    (h₁ : Lottery.expectedUtility v p ≤ 1) :
    w.Indiff p (pM.mix pm (Lottery.expectedUtility v p) h₀ h₁) := by
  classical
  suffices key : ∀ (n : ℕ) (p : Lottery Z) (h₀ : 0 ≤ Lottery.expectedUtility v p)
      (h₁ : Lottery.expectedUtility v p ≤ 1),
      (Finset.univ.filter fun z => p.val z ≠ 0).card ≤ n →
      w.Indiff p (pM.mix pm (Lottery.expectedUtility v p) h₀ h₁) by
    exact key _ p h₀ h₁ le_rfl
  intro n
  induction n with
  | zero =>
    -- support of size `0` is impossible: total probability `1` needs mass
    intro p h₀ h₁ hcard
    exfalso
    have hempty : (Finset.univ.filter fun z => p.val z ≠ 0) = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hall : ∀ z, p.val z = 0 := by
      intro z
      by_contra hz
      have hmem : z ∈ Finset.univ.filter fun z => p.val z ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩
      rw [hempty] at hmem
      exact absurd hmem (Finset.notMem_empty z)
    have hsum := p.2.2
    rw [Finset.sum_eq_zero fun z _ => hall z] at hsum
    exact zero_ne_one hsum
  | succ n ih =>
    intro p h₀ h₁ hcard
    by_cases hsmall : (Finset.univ.filter fun z => p.val z ≠ 0).card ≤ n
    · exact ih p h₀ h₁ hsmall
    have hcard' : (Finset.univ.filter fun z => p.val z ≠ 0).card = n + 1 :=
      le_antisymm hcard (not_le.mp hsmall)
    -- pick a supported prize `z₀`
    have hpos : 0 < (Finset.univ.filter fun z => p.val z ≠ 0).card := by
      rw [hcard']
      exact Nat.succ_pos n
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hpos
    have hz₀ne : p.val z₀ ≠ 0 := (Finset.mem_filter.mp hz₀).2
    have hz₀pos : 0 < p.val z₀ := lt_of_le_of_ne (p.2.1 z₀) (Ne.symm hz₀ne)
    by_cases hone : p.val z₀ = 1
    · -- `p` is degenerate at `z₀`: the claim is the calibration of `z₀`
      have hp : p = Lottery.degenerate z₀ :=
        Lottery.eq_degenerate_of_coord_eq_one p hone
      subst hp
      refine aux_indiff_trans w (hcal z₀) (aux_indiff_of_eq w ?_)
      exact Lottery.mix_congr_weight pM pm
        (Lottery.expectedUtility_degenerate v z₀).symm (hv z₀).1 (hv z₀).2 h₀ h₁
    · -- peel `z₀` off `p` and recurse on the residual
      have hle : p.val z₀ ≤ 1 := by
        have hs := Finset.single_le_sum (f := p.val)
          (fun i _ => p.2.1 i) (Finset.mem_univ z₀)
        rwa [p.2.2] at hs
      have hlt : p.val z₀ < 1 := lt_of_le_of_ne hle hone
      have hpeq : p = (Lottery.degenerate z₀).mix (Lottery.residualLottery p hlt)
          (p.val z₀) hz₀pos.le hle :=
        Lottery.eq_mix_degenerate_residual p hlt hz₀pos.le hle
      -- the residual's support drops exactly `z₀`
      have hfilter : (Finset.univ.filter
            fun z => (Lottery.residualLottery p hlt).val z ≠ 0)
          = (Finset.univ.filter fun z => p.val z ≠ 0).erase z₀ := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
        rw [Lottery.residualLottery_val_ne_zero_iff]
      have hcardpr : (Finset.univ.filter
          fun z => (Lottery.residualLottery p hlt).val z ≠ 0).card ≤ n := by
        rw [hfilter, Finset.card_erase_of_mem hz₀, hcard']
        omega
      obtain ⟨hpr₀, hpr₁⟩ :=
        Lottery.expectedUtility_bounds v hv (Lottery.residualLottery p hlt)
      have hih := ih (Lottery.residualLottery p hlt) hpr₀ hpr₁ hcardpr
      -- `U` splits along the peel
      have hEUsplit : Lottery.expectedUtility v p
          = p.val z₀ * v z₀ + (1 - p.val z₀)
              * Lottery.expectedUtility v (Lottery.residualLottery p hlt) := by
        conv_lhs => rw [hpeq]
        rw [Lottery.expectedUtility_mix, Lottery.expectedUtility_degenerate]
      have hb₀ : 0 ≤ p.val z₀ * v z₀ + (1 - p.val z₀)
          * Lottery.expectedUtility v (Lottery.residualLottery p hlt) := by
        rw [← hEUsplit]
        exact h₀
      have hb₁ : p.val z₀ * v z₀ + (1 - p.val z₀)
          * Lottery.expectedUtility v (Lottery.residualLottery p hlt) ≤ 1 := by
        rw [← hEUsplit]
        exact h₁
      -- chain: peel, substitute the residual (IH), substitute the peeled prize
      -- (calibration), collapse, identify the weight
      refine aux_indiff_trans w (aux_indiff_of_eq w hpeq) ?_
      refine aux_indiff_trans w
        (aux_indiff_mix_right hI (Lottery.degenerate z₀) _ _ hz₀pos.le hle hih) ?_
      refine aux_indiff_trans w
        ((aux_indiff_mix_iff hI (Lottery.degenerate z₀)
          (pM.mix pm (v z₀) (hv z₀).1 (hv z₀).2)
          (pM.mix pm (Lottery.expectedUtility v (Lottery.residualLottery p hlt))
            hpr₀ hpr₁)
          hz₀pos hlt).mp (hcal z₀)) ?_
      refine aux_indiff_of_eq w ?_
      refine (Lottery.mix_mix_collapse pM pm (hv z₀).1 (hv z₀).2 hpr₀ hpr₁
        hz₀pos.le hle hb₀ hb₁).trans ?_
      exact Lottery.mix_congr_weight pM pm hEUsplit.symm hb₀ hb₁ h₀ h₁

/-!
## Theorem (vNM) (Lecture 7, printed p. 104) — ledger `L07-T1`

> **Theorem (vNM):** Let `≽` be a preference relation over `L(Z)` satisfying `I`
> and `C`. There are numbers `(v(z))_{z∈Z}` such that:
> `p ≽ q` iff `U(p) = Σ_{z∈Z} p(z)v(z) ≥ U(q) = Σ_{z∈Z} q(z)v(z)`.

Faithfulness notes:

* **Direction.** The theorem is **one-way**: hypotheses ⟹ existence of the
  representation. The "iff" lives only *inside* the conclusion (the
  representation biconditional). The converse (an expected-utility preference
  satisfies I and C) belongs to the examples discussion at printed p. 103, and
  the uniqueness of the `v`'s (printed pp. 104–105) is a separate unlabeled
  proposition — neither is part of this item.
* **Quantifier order.** One existential choice of the family `v` first, then
  the biconditional universally over all pairs `p, q`: `∃ v, ∀ p q, …` — the
  Lecture-2 sense of "represents", matching the book's commentary that `U` is
  "a utility function representing the preferences on `L(Z)`". The conclusion
  is accordingly rendered as `Represents w (Lottery.expectedUtility v)`
  (Lecture 2, `L02-D1` vocabulary), which unfolds definitionally to
  `∀ p q, p ≽ q ↔ Σ_z p(z)v(z) ≥ Σ_z q(z)v(z)` — the book's display, verbatim.
* **Bare reals.** The `v(z)` are real numbers with **no further constraint** —
  no range, normalization, or nondegeneracy (that the book's proof constructs
  them in `[0,1]` is proof content, not statement content).
* **No further hypothesis.** No nondegeneracy of `≽` (total indifference is in
  scope — the book's proof handles `[M] ∼ [m]` explicitly), and no
  nonemptiness of `Z` (the book nowhere states one, and the statement needs
  none — for empty `Z` the lottery space is empty and any `v` represents
  vacuously).
-/

/-- **Theorem (vNM)** (Lecture 7, printed p. 104). If `≽` is a preference over
`L(Z)` satisfying the Independence axiom `I` and the Continuity axiom `C`, then
there are numbers `(v(z))_{z∈Z}` — bare reals, no further constraint — whose
expected-utility functional `U(p) = Σ_{z∈Z} p(z)v(z)` represents `≽`: for all
`p, q ∈ L(Z)`, `p ≽ q` iff `U(p) ≥ U(q)` (`Represents`, the Lecture-2 sense of
"represents"). -/
theorem _root_.Rubinstein.Lecture01.WeakPreference.exists_expectedUtility_representation
    (w : WeakPreference (Lottery Z)) (hI : w.SatisfiesIndependence)
    (hC : w.SatisfiesContinuity) :
    ∃ v : Z → ℝ, Represents w (Lottery.expectedUtility v) := by
  rcases isEmpty_or_nonempty Z with hZ | hZ
  · -- empty prize set: no lotteries at all, any `v` represents vacuously
    refine ⟨fun _ => 0, fun p q => ?_⟩
    exact (Lottery.isEmpty_of_isEmpty hZ).elim p
  -- nonempty: take a best prize `M` and a worst prize `m` (printed p. 104)
  obtain ⟨M, m, hbest, hworst⟩ := aux_exists_best_worst_degenerate w hZ
  by_cases hmM : w.rel (Lottery.degenerate m) (Lottery.degenerate M)
  · -- the book's `[M] ∼ [m]` case: total indifference, `v = 0` represents
    have hv0 : ∀ z : Z, (0 : ℝ) ≤ (fun _ : Z => (0 : ℝ)) z
        ∧ (fun _ : Z => (0 : ℝ)) z ≤ 1 :=
      fun _ => ⟨le_rfl, zero_le_one⟩
    -- every prize is indifferent to `[m]` (sandwiched through `[M] ≽ [z]`)
    have hcal0 : ∀ z, w.Indiff (Lottery.degenerate z)
        ((Lottery.degenerate m).mix (Lottery.degenerate m)
          ((fun _ : Z => (0 : ℝ)) z) (hv0 z).1 (hv0 z).2) := by
      intro z
      rw [Lottery.mix_self]
      exact ⟨hworst z, w.trans _ _ _ hmM (hbest z)⟩
    -- hence (`I*` engine at `pM = pm = [m]`) every lottery is indifferent to `[m]`
    have hall : ∀ p : Lottery Z, w.Indiff p (Lottery.degenerate m) := by
      intro p
      obtain ⟨h₀, h₁⟩ := Lottery.expectedUtility_bounds (fun _ => 0) hv0 p
      have hred := aux_calibration_reduction w hI (Lottery.degenerate m)
        (Lottery.degenerate m) (fun _ => 0) hv0 hcal0 p h₀ h₁
      rwa [Lottery.mix_self] at hred
    refine ⟨fun _ => 0, fun p q => ?_⟩
    rw [Lottery.expectedUtility_zero_fun p, Lottery.expectedUtility_zero_fun q]
    exact ⟨fun _ => le_rfl,
      fun _ => w.trans p (Lottery.degenerate m) q (hall p).1 (hall q).2⟩
  · -- the book's `[M] ≻ [m]` case
    have hMm : w.Strict (Lottery.degenerate M) (Lottery.degenerate m) :=
      ⟨hbest m, hmM⟩
    -- calibrate every prize against the `M`/`m` scale
    obtain ⟨v, hv, hcal⟩ := aux_exists_calibration w hC hbest hworst
    refine ⟨v, fun p q => ?_⟩
    obtain ⟨hp₀, hp₁⟩ := Lottery.expectedUtility_bounds v hv p
    obtain ⟨hq₀, hq₁⟩ := Lottery.expectedUtility_bounds v hv q
    -- reduce both lotteries to the two-outcome scale (`I*` engine) …
    have hp := aux_calibration_reduction w hI (Lottery.degenerate M)
      (Lottery.degenerate m) v hv hcal p hp₀ hp₁
    have hq := aux_calibration_reduction w hI (Lottery.degenerate M)
      (Lottery.degenerate m) v hv hcal q hq₀ hq₁
    -- … and read the preference off the weights (monotonicity Lemma, `L07-L1`)
    rw [aux_indiff_subst w hp hq]
    exact aux_mix_degenerate_rel_iff w hI hMm hp₀ hp₁ hq₀ hq₁

end Rubinstein.Lecture07
