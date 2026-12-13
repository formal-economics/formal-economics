/-
Lecture 8 — Risk Aversion: the certainty equivalent and the "more risk averse"
relation — the three definitions and their equivalence.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 8, sections *Certainty Equivalence and the Risk
Premium* (printed p. 116, PDF p. 126) and *The "More Risk Averse" Relation*
(printed pp. 117–118, PDF pp. 127–128).

This file formalizes:

* the **certainty equivalent** `CE(p)` of a lottery — a prize with `[CE(p)] ∼ p`
  (printed p. 116) — as the specification predicate
  `WeakPreference.IsCertaintyEquivalent`;
* the three definitions of **"`≽₁` is more risk averse than `≽₂`"** (printed
  p. 117):
  - **(1)** for any lottery `p` and degenerate lottery `c`, `p ≽₁ c` implies
    `p ≽₂ c` — `WeakPreference.MoreRiskAverse`;
  - **(2)** `CE₂(p) ≥ CE₁(p)` for all `p` — `WeakPreference.MoreRiskAverseCE`;
  - **(3)** the function `φ = u₁ ∘ u₂⁻¹`, defined by `u₁(t) = φ(u₂(t))`, is
    concave — `IsConcaveTransformOn`;
* the **Claim** (printed p. 118) — `WeakPreference.moreRiskAverse_tfae` (ledger
  `L08-C3`): if both preferences are represented by increasing and continuous vNM
  utility functions, and every lottery has a certainty equivalent under each — the
  condition the Claim's printed proof uses — the three definitions are equivalent.

It is a separate concept file from `RiskAversion.lean` (risk attitude of a
*single* preference): the *comparative* relation between two agents is the
book's own next section and a distinct concept, and it alone needs the
certainty-equivalent vocabulary, the topology import for "continuous", and
`List.TFAE` (CLAUDE.md §2.3, §3.1 — grow on demand).

Imports (narrow, CLAUDE.md §3.4): `Rubinstein.Lecture08.RiskAversion` supplies
the lottery space `L(Z)`, the degenerate lottery `[x]`, the expected-utility
functional `Eu`, Lecture 2's `Represents`, and — transitively — Mathlib's
`ConcaveOn` / `Convex`; `Rubinstein.Lecture01.Indifference` supplies the
indifference relation `∼` (`WeakPreference.Indiff`, the Lecture-1 Summary
notion that the certainty equivalent is defined with);
`Mathlib.Topology.ContinuousOn` supplies `ContinuousOn` (the book's
"continuous" for a function read on the prize set `Z`);
`Mathlib.Topology.MetricSpace.Pseudo.Defs` supplies `ℝ`'s own topology
(structure on the concrete type `ℝ`, not an instance on any free carrier);
`Mathlib.Analysis.Convex.Topology` brings into the file's closure the
convex-analysis / preconnectedness bricks relating `Convex ℝ Z` to the
convexity of a continuous image `uᵢ '' Z` (`Convex.isPreconnected`,
`IsPreconnected.image`, `Real.convex_iff_isPreconnected`) — used by the in-file
helper `aux_image_convex`, not statement vocabulary;
`Mathlib.Data.List.TFAE` supplies `List.TFAE`, the standard rendering of
"the following are equivalent".
-/

import Rubinstein.Lecture08.RiskAversion
import Rubinstein.Lecture01.Indifference
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.List.TFAE

namespace Rubinstein.Lecture08

open Rubinstein.Lecture01 Rubinstein.Lecture02

variable {Z : Set ℝ}

/-!
## The certainty equivalent (Lecture 8, printed p. 116)

> *"Given a preference relation `≽` over the space `L(Z)`, the certainty
> equivalence of a lottery `p`, denoted by `CE(p)`, is a prize satisfying
> `[CE(p)] ∼ p`."* (printed p. 116)

### Modeling decision — a specification predicate, not a function

The book's `CE(p)` is a definite description ("**a** prize satisfying …"): for
an arbitrary preference it may fail to exist, and for a general preference it need not be
unique. Following the project's pattern for partial definite descriptions, `CE`
is rendered as the specification predicate `IsCertaintyEquivalent`: `c` **is
a** certainty equivalent of `p` when `c` is a prize (`c ∈ Z`) with `[c] ∼ p`.
Statements about `CE(p)` then quantify over the values satisfying the
predicate. Under a representation by a strictly increasing utility — the
setting of the Claim below — a certainty equivalent is unique when it exists:
two prizes `c, c'` with `[c] ∼ p ∼ [c']` satisfy `u c = Eu(p) = u c'`, and a
strictly increasing `u` is injective on `Z`. So the predicate pins exactly the
book's `CE(p)`.

The prize `c` carries its availability `c ∈ Z` **inside** the predicate
(`∃ hc : c ∈ Z, …`), on this sentence's own printed warrant: p. 116 says
*"the certainty equivalence of a lottery `p`, denoted by `CE(p)`, is a prize
satisfying `[CE(p)] ∼ p`"* — the membership is the book's own word *"prize"*
here, not a presupposition to be placed. (`RiskAverse` in `RiskAversion.lean`
renders a *different* printed sentence, p. 115's, whose membership the book does
not state; there it is **guarded** rather than asserted, and that election is
recorded in that file's section comment.)

(The book's *risk premium* `R(p) = E(p) − CE(p)`, defined in the same p. 116
section, is not needed by this section's Claim and is not defined here.)
-/

/-- **Certainty equivalent** (Lecture 8, printed p. 116): `c` is *a certainty
equivalent* of the lottery `p` under `≽` when `c` is a prize (`c ∈ Z`) whose
degenerate lottery is indifferent to `p` — the book's *"a prize satisfying
`[CE(p)] ∼ p`"*, with `∼` the Lecture-1 indifference relation
(`WeakPreference.Indiff`). Rendered as a specification predicate because the
book's `CE(p)` may fail to exist, and for a general preference need not be
unique; see the section comment above. -/
def _root_.Rubinstein.Lecture01.WeakPreference.IsCertaintyEquivalent
    (w : WeakPreference (Lottery Z)) (p : Lottery Z) (c : ℝ) : Prop :=
  ∃ hc : c ∈ Z, w.Indiff (Lottery.degenerate c hc) p

/-!
## The three definitions of "more risk averse" (Lecture 8, printed p. 117)

The section *The "More Risk Averse" Relation* gives three definitions of
"the preference relation `≽₁` is more risk averse than `≽₂`":

> *"(1) The preference relation `≽₁` is more risk averse than `≽₂` if, for any
> lottery `p` and degenerate lottery `c`, `p ≽₁ c` implies that `p ≽₂ c`."*

> *"(3) Assume `Eu₁` and `Eu₂` represent `≽₁` and `≽₂`, respectively. The
> preference relation `≽₁` is more risk averse than `≽₂` if the function
> `φ = u₁ ∙ u₂⁻¹` defined by `u₁(t) = φ(u₂(t))`, is concave."*

The book notes their scopes: (1) is meaningful in any space of prizes and for
preferences without the vNM structure; (2) applies to monetary prizes with
monotonic preferences (where certainty equivalents are meaningful); (3) applies
to preferences satisfying the vNM assumptions.

### Modeling decisions

**(1)** is transcribed directly; a "degenerate lottery `c`" is `[c]` for a
prize `c ∈ Z` (in the book's proof `c` is a number and the lottery is `[c]` —
the same object under the `[·]` identification).

**(2)** is read through the specification predicate `IsCertaintyEquivalent`:
every certainty equivalent of `p` under `≽₁` is `≤` every certainty equivalent
of `p` under `≽₂`. Where certainty equivalents exist and are unique — as under
the Claim's hypotheses below, by its hypothesis `hCE` and by the uniqueness
recorded in the previous section — this is exactly the book's inequality between
the two values `CE₁(p)` and `CE₂(p)`. Where a certainty equivalent is
**missing**, this rendering makes the comparison hold vacuously at that lottery.

**(3)** is stated as a definition on the utility functions themselves ("`u₁` is
a concave transform of `u₂` on `Z`"), since its defining condition mentions
only `u₁` and `u₂`; the book states it relative to the given representing
utilities, and the Claim below instantiates it at the hypothesized `u₁`, `u₂`.
`φ`'s domain is the set `u₂ '' Z` of utility values that `u₂⁻¹` inverts, and
the rendering asserts the existence of a function `φ` satisfying the book's
defining equation on `Z` and concave on that domain. The equation **pins `φ` on
`u₂ '' Z`** — a point of `u₂ '' Z` is `u₂ t` for some prize `t ∈ Z`, and every
solution sends it to `u₁ t`, so any two solutions agree there — so this is a
property of *the* book's `φ`, not of some chosen one. Mathlib's
`ConcaveOn ℝ (u₂ '' Z) φ` bundles the domain convexity that "concave"
presupposes (cf. the same bundle check at `RiskAversion.lean`); `φ` is
totalized to `ℝ → ℝ`, constrained and read only on `u₂ '' Z`.

**The bundled conjunct is a rendering choice, and it is disclosed as one.** The
book's own proof of (1) ⇒ (3) works with the bare inequality: *"To prove the
concavity of `φ`, we need to show that `φ(u₂(y)) ≥ λφ(u₂(x)) + (1 − λ)φ(u₂(z))`,
that is, `u₁(y) ≥ λu₁(x) + (1 − λ)u₁(z)`"* (printed p. 118) — an inequality at
triples in the range of `u₂`, with no domain-convexity requirement.
-/

/-- **Definition (1) of "more risk averse"** (Lecture 8, printed p. 117): `≽₁`
is *more risk averse* than `≽₂` if *"for any lottery `p` and degenerate lottery
`c`, `p ≽₁ c` implies that `p ≽₂ c`"* — whenever agent 1 weakly prefers a
lottery to a sure prize, so does agent 2. The book notes this definition needs
neither monetary prizes nor the vNM assumptions. -/
def _root_.Rubinstein.Lecture01.WeakPreference.MoreRiskAverse
    (w₁ w₂ : WeakPreference (Lottery Z)) : Prop :=
  ∀ (p : Lottery Z) (c : ℝ) (hc : c ∈ Z),
    w₁.rel p (Lottery.degenerate c hc) → w₂.rel p (Lottery.degenerate c hc)

/-- **Definition (2) of "more risk averse"** (Lecture 8, printed p. 117): `≽₁`
is *more risk averse* than `≽₂` if *"`CE₂(p) ≥ CE₁(p)` for all `p`"* — read
through the specification predicate: every certainty equivalent of `p` under
`≽₁` is `≤` every certainty equivalent of `p` under `≽₂`. Where certainty
equivalents exist and are unique — as under the Claim's hypotheses
below; see the section comment above for both facts and their witnesses — this
is exactly the book's inequality between the two values. (The book scopes this
definition to monetary prizes with monotonic preferences on the prizes, where
certainty equivalents are meaningful.) -/
def _root_.Rubinstein.Lecture01.WeakPreference.MoreRiskAverseCE
    (w₁ w₂ : WeakPreference (Lottery Z)) : Prop :=
  ∀ (p : Lottery Z) (c₁ c₂ : ℝ),
    w₁.IsCertaintyEquivalent p c₁ → w₂.IsCertaintyEquivalent p c₂ → c₁ ≤ c₂

/-- **Definition (3) of "more risk averse"** (Lecture 8, printed p. 117), for
preferences represented by `Eu₁` and `Eu₂`: *"the function `φ = u₁ ∙ u₂⁻¹`
defined by `u₁(t) = φ(u₂(t))`, is concave"* — `u₁` is a *concave transform* of
`u₂` on the prize set `Z`. There is a function `φ` satisfying the book's
defining equation `u₁(t) = φ(u₂(t))` for every prize `t ∈ Z` that is concave on
`φ`'s domain `u₂ '' Z` (the range of `u₂` on the prizes, the set `u₂⁻¹`
inverts). The defining equation pins `φ` on `u₂ '' Z` — any two solutions agree
there — so this is a property of *the* book's `φ`; see the section comment above
for the full modeling rationale. -/
def IsConcaveTransformOn (u₁ u₂ : ℝ → ℝ) (Z : Set ℝ) : Prop :=
  ∃ φ : ℝ → ℝ, (∀ t ∈ Z, u₁ t = φ (u₂ t)) ∧ ConcaveOn ℝ (u₂ '' Z) φ

/-!
## The Claim (Lecture 8, printed p. 118) — ledger `L08-C3`

> **Claim:** *"If both `≽₁` and `≽₂` are preference relations on `L(Z)`
> represented by increasing and continuous vNM utility functions, then the
> three definitions are equivalent."*

### Modeling decisions

**The conclusion is `List.TFAE`** — Mathlib's standard "the following are
equivalent" (pairwise biconditionals among the listed propositions), the exact
content of "the three definitions are equivalent". The list entries are the
three registered definitions above, in the book's order; definition (3) is
instantiated at the hypothesized `u₁`, `u₂` (the book states (3) relative to
the given representing utilities; whether (3) depends on the choice of
representation is not part of the book's Claim).

**"Increasing" is read as *strictly* increasing** (`StrictMonoOn uᵢ Z`) — the
same reading fixed at `MonetaryLotteries.lean` for `L08-C1`: the book's proof
needs strictness (it concludes `CE₂(p) ≥ CE₁(p)` from
`u₁(CE₂(p)) ≥ u₁(CE₁(p))`, and definition (3)'s `u₂⁻¹` needs injectivity), and
the standing p. 113 monotonicity in money (`a > b` implies `[a] ≻ [b]`) is the
strict reading under the `Eu` representation. That standing monotonicity of
`≽ᵢ` is therefore not hypothesized separately: it is **entailed** by the
representation hypothesis together with strict increase — for prizes `b < a` of
`Z`, `Euᵢ([a]) = uᵢ(a) > uᵢ(b) = Euᵢ([b])`, which through `hrepᵢ` is
`[a] ≻ᵢ [b]`.

**"Continuous" is `ContinuousOn uᵢ Z`** — continuity of the function read on
the prize set `Z` (the subspace sense); `uᵢ` is totalized to `ℝ → ℝ` but
constrained and read only on `Z`, as everywhere in this lecture, and `ℝ`'s
topology is Mathlib's fixed structure on the concrete type `ℝ`, no instance on
any free carrier.

**`hCE` — every lottery has a certainty equivalent under each preference.** The
Claim's own sentence carries no such condition; its printed proof states and uses it
(printed p. 118, the two steps transcribed at ledger `L08-C3`'s `hCE` row), and without
it the statement is false (ledger `L08-C3-refute`). It is rendered through the
equation the proof writes: for every lottery `p` and each `i`, some prize `c ∈ Z` has
`Lottery.expectedUtility uᵢ p = uᵢ c` — under the representation `hrepᵢ`, exactly the
statement that `c` is a certainty equivalent of `p` (`aux_isCE_iff` below).
-/

-- (Internal helper for `L08-C3`, not a book item.) Under a representation `Eu u`,
-- indifference `a ∼ b` is exactly equality of the two expected utilities.
lemma aux_indiff_iff_eq {W : Type*} (w : WeakPreference W) (U : W → ℝ)
    (hrep : Represents w U) (a b : W) : w.Indiff a b ↔ U a = U b := by
  unfold WeakPreference.Indiff
  rw [hrep a b, hrep b a]
  constructor
  · rintro ⟨h1, h2⟩; exact le_antisymm h2 h1
  · intro h; exact ⟨h.ge, h.le⟩

-- (Internal helper for `L08-C3`, not a book item.) Under a representation `Eu u`,
-- `c` is a certainty equivalent of `p` iff `c ∈ Z` and `u c = Eu(p)`.
lemma aux_isCE_iff (w : WeakPreference (Lottery Z)) (u : ℝ → ℝ)
    (hrep : Represents w (Lottery.expectedUtility u)) (p : Lottery Z) (c : ℝ) :
    w.IsCertaintyEquivalent p c ↔ (c ∈ Z ∧ u c = p.expectedUtility u) := by
  unfold WeakPreference.IsCertaintyEquivalent
  constructor
  · rintro ⟨hc, hindiff⟩
    rw [aux_indiff_iff_eq w (Lottery.expectedUtility u) hrep,
      Lottery.expectedUtility_degenerate c hc u] at hindiff
    exact ⟨hc, hindiff⟩
  · rintro ⟨hc, heq⟩
    refine ⟨hc, ?_⟩
    rw [aux_indiff_iff_eq w (Lottery.expectedUtility u) hrep,
      Lottery.expectedUtility_degenerate c hc u]
    exact heq

-- (Internal helper for `L08-C3`, not a book item.) The continuous image of the
-- convex prize set `Z` under `u` is convex (`Z` preconnected ⟹ `u '' Z`
-- preconnected in ℝ ⟹ convex).
lemma aux_image_convex (u : ℝ → ℝ) (hZ : Convex ℝ Z) (hcont : ContinuousOn u Z) :
    Convex ℝ (u '' Z) := (hZ.isPreconnected.image u hcont).convex

-- (Internal helper for `L08-C3`, not a book item.) The expected utility `Eu(p)`
-- lies in `u '' Z`: it is a convex combination of the values `u(z)` (`z` in the
-- support ⊆ `Z`), and `u '' Z` is convex. The IVT content of CE existence.
lemma aux_eu_mem_image (u : ℝ → ℝ) (hZ : Convex ℝ Z) (hcont : ContinuousOn u Z)
    (p : Lottery Z) : p.expectedUtility u ∈ u '' Z := by
  have hconv : Convex ℝ (u '' Z) := aux_image_convex u hZ hcont
  set T := p.finite_support.toFinset with hTdef
  have hT : Function.support p.prob ⊆ ↑T := (p.finite_support.coe_toFinset).ge
  have h0 : ∀ i ∈ T, 0 ≤ p.prob i := fun i _ => p.nonneg i
  have h1 : ∑ i ∈ T, p.prob i = 1 := Lottery.sum_prob_eq_one p T hT
  have hmem : ∀ i ∈ T, u i ∈ u '' Z := by
    intro i hi
    exact Set.mem_image_of_mem u (p.support_subset (p.finite_support.mem_toFinset.mp hi))
  have hsum := hconv.sum_mem h0 h1 hmem
  rw [Lottery.expectedUtility_eq_finsetSum p u T hT]
  simpa only [smul_eq_mul] using hsum

-- (Internal helper for `L08-C3`, not a book item.) **Certainty-equivalent
-- existence**: every lottery `p` has a certainty equivalent under a preference
-- represented by a continuous `Eu u` on a convex `Z`.
lemma aux_exists_isCE (w : WeakPreference (Lottery Z)) (u : ℝ → ℝ) (hZ : Convex ℝ Z)
    (hcont : ContinuousOn u Z) (hrep : Represents w (Lottery.expectedUtility u))
    (p : Lottery Z) : ∃ c, w.IsCertaintyEquivalent p c := by
  obtain ⟨c, hcZ, hceq⟩ := aux_eu_mem_image u hZ hcont p
  exact ⟨c, (aux_isCE_iff w u hrep p c).mpr ⟨hcZ, hceq⟩⟩

-- (Internal helper for `L08-C3`, not a book item.) If every lottery's expected
-- utility is `u c` at some prize `c ∈ Z`, then `u '' Z` is convex.
lemma aux_image_convex_of_attained (u : ℝ → ℝ)
    (hatt : ∀ p : Lottery Z, ∃ c ∈ Z, Lottery.expectedUtility u p = u c) :
    Convex ℝ (u '' Z) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩ a b ha hb hab
  obtain ⟨c, hc, hEu⟩ := hatt (twoPointLottery x z a b hx hz ha hb hab)
  rw [twoPointLottery_expectedUtility] at hEu
  refine ⟨c, hc, ?_⟩
  simp only [smul_eq_mul]
  exact hEu.symm

-- (Internal helper for `L08-C3`, not a book item.) Under a representation `Eu u`,
-- if every lottery's expected utility is `u c` at some prize `c ∈ Z`, every lottery
-- has a certainty equivalent.
lemma aux_exists_isCE_of_attained (w : WeakPreference (Lottery Z)) (u : ℝ → ℝ)
    (hrep : Represents w (Lottery.expectedUtility u))
    (hatt : ∀ p : Lottery Z, ∃ c ∈ Z, Lottery.expectedUtility u p = u c)
    (p : Lottery Z) : ∃ c, w.IsCertaintyEquivalent p c := by
  obtain ⟨c, hc, hEu⟩ := hatt p
  exact ⟨c, (aux_isCE_iff w u hrep p c).mpr ⟨hc, hEu.symm⟩⟩

-- (Internal helper for `L08-C3`, not a book item.) The book's perturbation
-- ("for some `μ > λ`…"), as a pure real-analysis lemma: given `p < q`, weights
-- `a ≥ 0`, `b > 0` summing to 1, `Y₂ = a p + b q` and `Y₁ < a P + b Q`, there is a
-- weight `μ ∈ [0,1]` with `Y₁ < μ P + (1−μ) Q` and `μ p + (1−μ) q < Y₂`.
lemma aux_perturb (P Q p q Y₁ Y₂ a b : ℝ)
    (hpq : p < q) (ha : 0 ≤ a) (hb : 0 < b) (hab : a + b = 1)
    (hY₂ : Y₂ = a * p + b * q) (hY₁ : Y₁ < a * P + b * Q) :
    ∃ μ : ℝ, 0 ≤ μ ∧ μ ≤ 1 ∧ Y₁ < μ * P + (1 - μ) * Q ∧ μ * p + (1 - μ) * q < Y₂ := by
  have hSpos : 0 < a * P + b * Q - Y₁ := by linarith
  obtain ⟨δ, hδ0, hδb, hδkey⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ b ∧ δ * (Q - P) < a * P + b * Q - Y₁ := by
    rcases le_or_gt (Q - P) 0 with hQP | hQP
    · exact ⟨b, hb, le_refl b, by nlinarith⟩
    · refine ⟨min b ((a * P + b * Q - Y₁) / (Q - P) / 2), lt_min hb (by positivity),
        min_le_left _ _, ?_⟩
      have h1 : min b ((a * P + b * Q - Y₁) / (Q - P) / 2) ≤ (a * P + b * Q - Y₁) / (Q - P) / 2 :=
        min_le_right _ _
      have h2 : min b ((a * P + b * Q - Y₁) / (Q - P) / 2) * (Q - P)
          ≤ (a * P + b * Q - Y₁) / (Q - P) / 2 * (Q - P) :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt hQP)
      have h3 : (a * P + b * Q - Y₁) / (Q - P) / 2 * (Q - P) = (a * P + b * Q - Y₁) / 2 := by
        rw [div_right_comm, div_mul_cancel₀ _ (ne_of_gt hQP)]
      rw [h3] at h2
      linarith
  refine ⟨a + δ, by linarith, by linarith, ?_, ?_⟩
  · have he : 1 - (a + δ) = b - δ := by linarith
    rw [he]; nlinarith [hδkey]
  · have he : 1 - (a + δ) = b - δ := by linarith
    rw [he, hY₂]; nlinarith [mul_pos hδ0 (sub_pos.mpr hpq)]

-- (Internal helper for `L08-C3`, not a book item.) The book's "(1) ⇒ (3)"
-- contradiction step: under definition (1), with `u₂ x < u₂ z` strict and the
-- weight `b > 0`, the two-point lottery `μ·[x] ⊕ (1−μ)·[z]` built from `aux_perturb`
-- forces the concavity inequality `a·u₁ x + b·u₁ z ≤ u₁ y` at any `y` with
-- `u₂ y = a·u₂ x + b·u₂ z`.
lemma aux_concave_step (w₁ w₂ : WeakPreference (Lottery Z)) (u₁ u₂ : ℝ → ℝ)
    (hrep₁ : Represents w₁ (Lottery.expectedUtility u₁))
    (hrep₂ : Represents w₂ (Lottery.expectedUtility u₂))
    (hdef1 : w₁.MoreRiskAverse w₂)
    (x z y : ℝ) (hx : x ∈ Z) (hz : z ∈ Z) (hy : y ∈ Z)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hab : a + b = 1)
    (hlt : u₂ x < u₂ z)
    (hy2 : u₂ y = a * u₂ x + b * u₂ z) :
    a * u₁ x + b * u₁ z ≤ u₁ y := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨μ, hμ0, hμ1, hμ1ineq, hμ2ineq⟩ :=
    aux_perturb (u₁ x) (u₁ z) (u₂ x) (u₂ z) (u₁ y) (u₂ y) a b hlt ha hb hab hy2 hcon
  have hμ1' : 0 ≤ 1 - μ := by linarith
  have hsum : μ + (1 - μ) = 1 := by ring
  have hEu1q : (twoPointLottery x z μ (1 - μ) hx hz hμ0 hμ1' hsum).expectedUtility u₁
      = μ * u₁ x + (1 - μ) * u₁ z :=
    twoPointLottery_expectedUtility x z μ (1 - μ) hx hz hμ0 hμ1' hsum u₁
  have hEu2q : (twoPointLottery x z μ (1 - μ) hx hz hμ0 hμ1' hsum).expectedUtility u₂
      = μ * u₂ x + (1 - μ) * u₂ z :=
    twoPointLottery_expectedUtility x z μ (1 - μ) hx hz hμ0 hμ1' hsum u₂
  have hrel1 : w₁.rel (twoPointLottery x z μ (1 - μ) hx hz hμ0 hμ1' hsum)
      (Lottery.degenerate y hy) := by
    rw [hrep₁ _ _, Lottery.expectedUtility_degenerate y hy u₁, hEu1q]
    linarith [hμ1ineq]
  have hrel2 := hdef1 _ y hy hrel1
  rw [hrep₂ _ _, Lottery.expectedUtility_degenerate y hy u₂, hEu2q] at hrel2
  linarith [hμ2ineq, hrel2]

-- (Internal helper for `L08-C3`, not a book item.) The full concavity inequality
-- for the transform (all cases): for `x, z, y ∈ Z` with `u₂ y = a·u₂ x + b·u₂ z`
-- and weights `a, b ≥ 0` summing to 1, definition (1) forces
-- `a·u₁ x + b·u₁ z ≤ u₁ y`. Trivial when a weight is 0 or `u₂ x = u₂ z`
-- (both force `y ∈ {x, z}` by strict monotonicity); otherwise `aux_concave_step`,
-- oriented by the sign of `u₂ x − u₂ z`.
lemma aux_concave_ineq (w₁ w₂ : WeakPreference (Lottery Z)) (u₁ u₂ : ℝ → ℝ)
    (hmono₂ : StrictMonoOn u₂ Z)
    (hrep₁ : Represents w₁ (Lottery.expectedUtility u₁))
    (hrep₂ : Represents w₂ (Lottery.expectedUtility u₂))
    (hdef1 : w₁.MoreRiskAverse w₂)
    (x z y : ℝ) (hx : x ∈ Z) (hz : z ∈ Z) (hy : y ∈ Z)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hy2 : u₂ y = a * u₂ x + b * u₂ z) :
    a * u₁ x + b * u₁ z ≤ u₁ y := by
  rcases lt_trichotomy (u₂ x) (u₂ z) with hlt | heq | hgt
  · rcases eq_or_lt_of_le hb with hb0 | hbpos
    · have hbz : b = 0 := hb0.symm
      have haz : a = 1 := by linarith
      have huy : u₂ y = u₂ x := by rw [hy2, haz, hbz]; ring
      have hyx : y = x := hmono₂.injOn hy hx huy
      exact le_of_eq (by rw [haz, hbz, hyx]; ring)
    · exact aux_concave_step w₁ w₂ u₁ u₂ hrep₁ hrep₂ hdef1 x z y hx hz hy a b ha hbpos hab hlt hy2
  · have hxz : x = z := hmono₂.injOn hx hz heq
    have huy : u₂ y = u₂ x := by rw [hy2, ← heq, ← add_mul, hab, one_mul]
    have hyx : y = x := hmono₂.injOn hy hx huy
    exact le_of_eq (by rw [hyx, ← hxz, ← add_mul, hab, one_mul])
  · rcases eq_or_lt_of_le ha with ha0 | hapos
    · have haz : a = 0 := ha0.symm
      have hbz : b = 1 := by linarith
      have huy : u₂ y = u₂ z := by rw [hy2, haz, hbz]; ring
      have hyz : y = z := hmono₂.injOn hy hz huy
      exact le_of_eq (by rw [haz, hbz, hyz]; ring)
    · have hy2' : u₂ y = b * u₂ z + a * u₂ x := by rw [hy2]; ring
      have hstep := aux_concave_step w₁ w₂ u₁ u₂ hrep₁ hrep₂ hdef1 z x y hz hx hy b a hb hapos
        (by linarith) hgt hy2'
      linarith [hstep]

-- (Internal helper for `L08-C3`, not a book item.) **(1) ⇒ (3).** Constructs the
-- book's `φ = u₁ ∘ u₂⁻¹` (via `Function.invFunOn`, a left inverse of the injective
-- `u₂` on `Z`) and proves it is a concave transform: `u₁(t) = φ(u₂ t)` on `Z`, and
-- `φ` is concave on `u₂ '' Z` (the two-point inequality from `aux_concave_ineq`).
lemma aux_one_imp_three (w₁ w₂ : WeakPreference (Lottery Z)) (u₁ u₂ : ℝ → ℝ)
    (hmono₂ : StrictMonoOn u₂ Z) (hconv : Convex ℝ (u₂ '' Z))
    (hrep₁ : Represents w₁ (Lottery.expectedUtility u₁))
    (hrep₂ : Represents w₂ (Lottery.expectedUtility u₂))
    (hdef1 : w₁.MoreRiskAverse w₂) :
    IsConcaveTransformOn u₁ u₂ Z := by
  set g := Function.invFunOn u₂ Z with hg
  set φ := fun v => u₁ (g v) with hφ
  have hleft : ∀ t ∈ Z, g (u₂ t) = t := fun t ht => hmono₂.injOn.leftInvOn_invFunOn ht
  have hφeq : ∀ t ∈ Z, φ (u₂ t) = u₁ t := by
    intro t ht; simp only [hφ]; rw [hleft t ht]
  refine ⟨φ, fun t ht => (hφeq t ht).symm, hconv, ?_⟩
  intro s hs t ht α β hα hβ hαβ
  have hmemY : α • s + β • t ∈ u₂ '' Z := convex_iff_add_mem.1 hconv hs ht hα hβ hαβ
  obtain ⟨x, hxZ, hxs⟩ := hs
  obtain ⟨z, hzZ, hzt⟩ := ht
  obtain ⟨y, hyZ, hyeq⟩ := hmemY
  rw [← hxs, ← hzt]
  rw [hφeq x hxZ, hφeq z hzZ]
  rw [← hxs, ← hzt] at hyeq
  rw [← hyeq, hφeq y hyZ]
  simp only [smul_eq_mul]
  exact aux_concave_ineq w₁ w₂ u₁ u₂ hmono₂ hrep₁ hrep₂ hdef1 x z y hxZ hzZ hyZ α β hα hβ hαβ
    (by rw [hyeq]; simp only [smul_eq_mul])

-- (Internal helper for `L08-C3`, not a book item.) **(3) ⇒ (2).** From the concave
-- transform `φ`, Jensen's inequality gives `u₁(CE₂ p) = φ(Eu₂ p) ≥ Σ p(z)·u₁ z =
-- Eu₁ p = u₁(CE₁ p)`, whence `CE₁ p ≤ CE₂ p` by strict monotonicity of `u₁`.
lemma aux_three_imp_two (w₁ w₂ : WeakPreference (Lottery Z)) (u₁ u₂ : ℝ → ℝ)
    (hmono₁ : StrictMonoOn u₁ Z)
    (hrep₁ : Represents w₁ (Lottery.expectedUtility u₁))
    (hrep₂ : Represents w₂ (Lottery.expectedUtility u₂))
    (hdef3 : IsConcaveTransformOn u₁ u₂ Z) :
    w₁.MoreRiskAverseCE w₂ := by
  obtain ⟨φ, hφeq, hφconc⟩ := hdef3
  intro p c₁ c₂ hCE1 hCE2
  rw [aux_isCE_iff w₁ u₁ hrep₁] at hCE1
  rw [aux_isCE_iff w₂ u₂ hrep₂] at hCE2
  obtain ⟨hc₁Z, hc₁eq⟩ := hCE1
  obtain ⟨hc₂Z, hc₂eq⟩ := hCE2
  set T := p.finite_support.toFinset with hTdef
  have hT : Function.support p.prob ⊆ ↑T := (p.finite_support.coe_toFinset).ge
  have h0 : ∀ i ∈ T, 0 ≤ p.prob i := fun i _ => p.nonneg i
  have h1 : ∑ i ∈ T, p.prob i = 1 := Lottery.sum_prob_eq_one p T hT
  have hmemZ : ∀ i ∈ T, i ∈ Z :=
    fun i hi => p.support_subset (p.finite_support.mem_toFinset.mp hi)
  have hmemImg : ∀ i ∈ T, u₂ i ∈ u₂ '' Z := fun i hi => Set.mem_image_of_mem u₂ (hmemZ i hi)
  have hjensen := hφconc.le_map_sum (p := u₂) h0 h1 hmemImg
  simp only [smul_eq_mul] at hjensen
  have hLHS : ∑ i ∈ T, p.prob i * φ (u₂ i) = p.expectedUtility u₁ := by
    rw [Lottery.expectedUtility_eq_finsetSum p u₁ T hT]
    exact Finset.sum_congr rfl fun i hi => by rw [← hφeq i (hmemZ i hi)]
  have hRHSsum : ∑ i ∈ T, p.prob i * u₂ i = p.expectedUtility u₂ :=
    (Lottery.expectedUtility_eq_finsetSum p u₂ T hT).symm
  rw [hLHS, hRHSsum] at hjensen
  rw [← hmono₁.le_iff_le hc₁Z hc₂Z, hc₁eq, hφeq c₂ hc₂Z, hc₂eq]
  exact hjensen

-- (Internal helper for `L08-C3`, not a book item.) **(2) ⇒ (1).** From `p ≽₁ [c]`:
-- `u₁(CE₁ p) = Eu₁ p ≥ u₁ c` gives `c ≤ CE₁ p`; definition (2) gives `CE₁ p ≤ CE₂ p`;
-- so `c ≤ CE₂ p`, whence `u₂ c ≤ u₂(CE₂ p) = Eu₂ p`, i.e. `p ≽₂ [c]`.
lemma aux_two_imp_one (w₁ w₂ : WeakPreference (Lottery Z)) (u₁ u₂ : ℝ → ℝ)
    (hmono₁ : StrictMonoOn u₁ Z) (hmono₂ : StrictMonoOn u₂ Z)
    (hex₁ : ∀ p : Lottery Z, ∃ c, w₁.IsCertaintyEquivalent p c)
    (hex₂ : ∀ p : Lottery Z, ∃ c, w₂.IsCertaintyEquivalent p c)
    (hrep₁ : Represents w₁ (Lottery.expectedUtility u₁))
    (hrep₂ : Represents w₂ (Lottery.expectedUtility u₂))
    (hdef2 : w₁.MoreRiskAverseCE w₂) :
    w₁.MoreRiskAverse w₂ := by
  intro p c hc hrel1
  rw [hrep₁ _ _, Lottery.expectedUtility_degenerate c hc u₁] at hrel1
  obtain ⟨c₁, hCE1⟩ := hex₁ p
  obtain ⟨c₂, hCE2⟩ := hex₂ p
  have hc12 : c₁ ≤ c₂ := hdef2 p c₁ c₂ hCE1 hCE2
  rw [aux_isCE_iff w₁ u₁ hrep₁] at hCE1
  rw [aux_isCE_iff w₂ u₂ hrep₂] at hCE2
  obtain ⟨hc₁Z, hc₁eq⟩ := hCE1
  obtain ⟨hc₂Z, hc₂eq⟩ := hCE2
  have hcc1 : c ≤ c₁ := by
    rw [← hmono₁.le_iff_le hc hc₁Z, hc₁eq]; exact hrel1
  have hcc2 : c ≤ c₂ := le_trans hcc1 hc12
  rw [hrep₂ _ _, Lottery.expectedUtility_degenerate c hc u₂, ge_iff_le, ← hc₂eq]
  exact (hmono₂.le_iff_le hc hc₂Z).mpr hcc2

/-- **Claim** (Lecture 8, printed p. 118): *"If both `≽₁` and `≽₂` are preference
relations on `L(Z)` represented by increasing and continuous vNM utility functions, then
the three definitions are equivalent."* — the pairwise equivalence of the three
definitions of "`≽₁` is more risk averse than `≽₂`" (printed p. 117): (1)
`MoreRiskAverse`, (2) `MoreRiskAverseCE`, and (3) `IsConcaveTransformOn u₁ u₂ Z` for the
hypothesized utilities.

`hCE` — every lottery has a certainty equivalent under each preference — is the
condition the Claim's printed proof states and uses (ledger `L08-C3`, its `hCE` row);
without it the statement is false (ledger `L08-C3-refute`). "Increasing" is read as
strict. -/
theorem _root_.Rubinstein.Lecture01.WeakPreference.moreRiskAverse_tfae
    (w₁ w₂ : WeakPreference (Lottery Z)) (u₁ u₂ : ℝ → ℝ)
    (hmono₁ : StrictMonoOn u₁ Z) (hmono₂ : StrictMonoOn u₂ Z)
    (hcont₁ : ContinuousOn u₁ Z) (hcont₂ : ContinuousOn u₂ Z)
    (hrep₁ : Represents w₁ (Lottery.expectedUtility u₁))
    (hrep₂ : Represents w₂ (Lottery.expectedUtility u₂))
    (hCE : ∀ p : Lottery Z, (∃ c ∈ Z, Lottery.expectedUtility u₁ p = u₁ c) ∧
      (∃ c ∈ Z, Lottery.expectedUtility u₂ p = u₂ c)) :
    [w₁.MoreRiskAverse w₂, w₁.MoreRiskAverseCE w₂,
     IsConcaveTransformOn u₁ u₂ Z].TFAE := by
  have hatt₁ : ∀ p : Lottery Z, ∃ c ∈ Z, Lottery.expectedUtility u₁ p = u₁ c :=
    fun p => (hCE p).1
  have hatt₂ : ∀ p : Lottery Z, ∃ c ∈ Z, Lottery.expectedUtility u₂ p = u₂ c :=
    fun p => (hCE p).2
  -- The book's cycle (1) ⇒ (3) ⇒ (2) ⇒ (1).
  tfae_have 1 → 3 := fun hdef1 =>
    aux_one_imp_three w₁ w₂ u₁ u₂ hmono₂ (aux_image_convex_of_attained u₂ hatt₂)
      hrep₁ hrep₂ hdef1
  tfae_have 3 → 2 := fun hdef3 =>
    aux_three_imp_two w₁ w₂ u₁ u₂ hmono₁ hrep₁ hrep₂ hdef3
  tfae_have 2 → 1 := fun hdef2 =>
    aux_two_imp_one w₁ w₂ u₁ u₂ hmono₁ hmono₂
      (aux_exists_isCE_of_attained w₁ u₁ hrep₁ hatt₁)
      (aux_exists_isCE_of_attained w₂ u₂ hrep₂ hatt₂) hrep₁ hrep₂ hdef2
  tfae_finish

end Rubinstein.Lecture08
