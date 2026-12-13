/-
Lecture 6 — A Producer: producer behavior (Part III, § "Producer Behavior").

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 6, printed p. 90 (PDF p. 100).

The *Producer Behavior* section models the producer as an economic agent in the
Lecture-1/Lecture-3 sense: he holds a preference relation over the space `X` of
all combinations `(z, π)` — a feasible production plan `z ∈ Z` together with a
number `π` representing his profit — and, "for any given price vector `p`",
faces the choice set `B(p) = {(z, π) | z ∈ Z and π = p·z}`, choosing `z ∈ Z` so
that `(z, p·z)` is maximal in `B(p)` according to his preferences. This file
formalizes:

* the **space `X`** (`ProducerSpace`);
* the **choice set `B(p)`** (`producerChoiceSet`);
* the **rational producer's choice at a price vector** — `(z, p·z)` maximal in
  `B(p)` per a preference relation on `X` (`IsRationalProducerChoiceAt`); his
  *behavior* is the dependence of this choice on `p`, i.e. the predicate read
  with `p` varying;
* of the section's seven example behaviors, the one the book itself defines by
  an explicit objective on the producer's own primitives — the **"returns
  maximizer"** of example 6, who at prices `p` chooses `z ∈ Z` to maximize the
  ratio of profits to costs `π/(p_a·a)`, stated in the book's own `K = 2` focus
  (`returnsRatio`, `IsReturnsMaximizerChoiceAt`).

The section's surrounding *assertions* — that behaviors 1–5 and 7 "can be
rationalized using preference relations on this space", and the sentence
attached to example 6 about representability — are claims *about* these
definitions, not part of them, and are not encoded in this file's definitions.

## Modeling

**The space `X` = `↥Z × ℝ` (`ProducerSpace Z`).** The book's `X` "contains all
combinations `(z, π)` where `z ∈ Z` and `π` is a number representing his
profit" — literally the product of the technology `Z` and a profit coordinate.
The plan coordinate is the *subtype* `↥Z` (the L05 `WeakPreference
↥(nonnegOrthant K)` / L06-D1 `↥ctx.domain` carrier precedent), so that a
"preference relation over `X`" quantifies over exactly the book's pairs — an
ambient `(Fin K → ℝ) × ℝ` carrier would make the preference compare plans the
technology excludes. The profit coordinate is all of `ℝ`: the book states no
range for the "number" `π` (extractor flag I-1, read as `ℝ`), and profits
`p·z` genuinely take either sign. No typeclass, order, or topology is put on
the carrier (playbook A2).

**Technology `Z` = a bare `Set (Fin K → ℝ)`** — the registered `L06-D6`
rendering (`Technology.lean`): an arbitrary subset of the commodity space,
positive components outputs and negative components inputs. None of printed
p. 89's five menu restrictions (`0 ∈ Z`, `NoFreeLunch`, `FreeDisposal`,
closed, convex) is imposed: the Producer-Behavior block does not assume them
(extractor flag I-2; the `L06-D6` menu discipline).

**`B(p)` = the comprehension `{x | x.2 = ∑ k, p k * x.1.val k}`.** The book's
defining condition `π = p·z` is transcribed verbatim (same equation
orientation), with the inner product written out as an explicit sum on `ℝ` —
the L05 `budgetSet` convention (playbook A2): no `Matrix`/`EuclideanSpace`
import, no instance on any carrier. The book's other membership condition
`z ∈ Z` is carried by the subtype carrier itself. The price vector `p` is
totalized over all of `Fin K → ℝ`: the book writes "for any given price vector
`p`" with no domain restriction (extractor flag I-3 — the book's
positive-price convention elsewhere is *not* imposed on the definition; a
claim needing price positivity carries it as its own antecedent, the
L05/`L06-D3` totalization precedent, playbook A5).

**Rational producer choice = `IsBestIn` at `(z, p·z)`, indexed by the price
vector.** "A rational producer maximizes a preference relation defined over
`X`. Given a price vector `p`, he chooses `z ∈ Z` to maximize (according to
his preferences) the vector `(z, p·z)`" — rendered by reusing `WeakPreference`
(`L01-D2`, the book's "preference relation": reflexive, complete on distinct
pairs, transitive; no carrier typeclass) and `WeakPreference.IsBestIn` (L03,
the book's maximality: membership plus `≽`-dominance over the whole choice
set; the membership conjunct holds definitionally at `(z, p·z)`). The
rendering is *price-indexed* — a predicate in `p` — and deliberately not the
L03 `Context`/`ChoiceFunction` apparatus: (i) `Context` bundles
member-nonemptiness (every `B(p)` nonempty ⟺ `Z` nonempty), a condition this
passage does not assume; (ii) `ChoiceFunction` bundles single-valuedness,
while the book's maximal element(s) may be tied or absent; (iii) the book's
family of choice problems is indexed by `p`, not by the sets themselves —
distinct price vectors can induce the *same* set `B(p)`, which a set-indexed
encoding would identify.

**The returns maximizer (example 6), in the book's `K = 2` focus.** "For
clarity, I focus on the case of `K = 2` where commodity 1 is the input and
commodity 2 is the output": commodity 1 is index `0`, commodity 2 is index
`1`; the input quantity is `a = −z 0` and its price `p_a = p 0`. The book's
objective, "the ratio of profits to costs (that is, `π/(p_a·a)`)", is
`returnsRatio p z = (∑ k, p k * z k) / (p 0 * (-z 0))` — numerator the profit
`π = p·z`, denominator the cost `p_a·a`. Lean's total division extends the
book's ratio — undefined when the cost `p_a·a` is zero (e.g. an idle plan with
`a = 0`), a gap the book passes over silently (extractor flag I-4) — by the
junk value `0` there; no `a ≠ 0` or price-positivity guard is added to the
definition (a guard would narrow the definition beyond the book's text;
playbook A5 totalization, junk value disclosed). `IsReturnsMaximizerChoiceAt`:
at `p`, the plan `z ∈ Z` maximizes the ratio over the technology. The book's
production-function frame for the examples (`y = f(a)`, extractor H5) is not
consumed by example 6's objective, which reads only `z` and `p`, so no `f`
enters these definitions.

Import direction: this file sits on `Lecture03.Choice` (which supplies
`WeakPreference` from Lecture 1 and `IsBestIn`) — one-way, no cycle
(CLAUDE.md §3.3); imports are narrow (§3.4).
-/

import Rubinstein.Lecture03.Choice
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic

namespace Rubinstein.Lecture06

open Rubinstein.Lecture01

/-- **The space `X` of the producer-behavior model** (Rubinstein, printed
p. 90): "the space `X`, which contains all combinations `(z, π)` where
`z ∈ Z` and `π` is a number representing his profit". Rendered as the product
`↥Z × ℝ` of the technology subtype (the membership `z ∈ Z` carried by the
carrier) and a real profit coordinate (the book's unstated range for the
"number" `π`, read as all of `ℝ` — profits `p·z` take either sign). No
structure whatsoever is put on this carrier. See the file docstring for the
subtype-vs-ambient design rationale. -/
abbrev ProducerSpace {K : ℕ} (Z : Set (Fin K → ℝ)) : Type := ↥Z × ℝ

/-- **The producer's choice set `B(p)`** (Rubinstein, printed p. 90): "For any
given price vector `p`, the producer faces a choice set of the type
`B(p) = {(z, π) | z ∈ Z and π = p·z}`." The condition `π = p·z` is the
defining comprehension (inner product written out on `ℝ`, the L05 `budgetSet`
convention); the condition `z ∈ Z` is carried by the carrier `ProducerSpace Z`.
`p` ranges over all of `Fin K → ℝ` — the book states no domain restriction on
the price vector (see the file docstring). -/
def producerChoiceSet {K : ℕ} (Z : Set (Fin K → ℝ)) (p : Fin K → ℝ) :
    Set (ProducerSpace Z) :=
  { x | x.2 = ∑ k, p k * x.1.val k }

/-- **The rational producer's choice at a price vector** (Rubinstein, printed
p. 90): "A rational producer maximizes a preference relation defined over `X`.
Given a price vector `p`, he chooses `z ∈ Z` to maximize (according to his
preferences) the vector `(z, p·z)`." — the plan `z ∈ Z` is a rational
producer's choice at `p` under the preference `pref` when the pair `(z, p·z)`
is a `≽`-best element of `B(p)` (`WeakPreference.IsBestIn`, L03: membership —
here definitional — plus `≽`-dominance over the whole choice set). The
producer's *behavior* is the dependence of this choice on `p`: the predicate
read with `p` varying. Ties (several maximal pairs) and non-existence (no
maximal pair) are not excluded — the book asserts neither. -/
def IsRationalProducerChoiceAt {K : ℕ} {Z : Set (Fin K → ℝ)}
    (pref : WeakPreference (ProducerSpace Z)) (p : Fin K → ℝ) (z : Z) : Prop :=
  pref.IsBestIn (producerChoiceSet Z p) (z, ∑ k, p k * z.val k)

/-- **The returns maximizer's objective — the ratio of profits to costs**
(Rubinstein, printed p. 90, example 6, in the book's `K = 2` focus: commodity
1 = index `0` the input, commodity 2 = index `1` the output): the ratio
`π/(p_a·a)` — numerator the profit `π = p·z = ∑ k, p k * z k`, denominator the
cost `p_a·a` with `a = -z 0` the input quantity and `p_a = p 0` its price.
Lean's total division extends the book's ratio by the junk value `0` where the
cost is zero (the book leaves the ratio undefined there and passes over the
gap silently); no guard is added — see the file docstring. -/
noncomputable def returnsRatio (p z : Fin 2 → ℝ) : ℝ :=
  (∑ k, p k * z k) / (p 0 * (-z 0))

/-- **The returns maximizer's choice at a price vector** (Rubinstein, printed
p. 90, example 6): "A 'returns maximizer' maximizes the ratio of profits to
costs (that is, `π/(p_a·a)`)" — the plan `z ∈ Z` is a returns maximizer's
choice at `p` when it maximizes `returnsRatio p ·` over the technology `Z`.
This is the *definition of the behavior* only; the sentence the book attaches
to it about representability is a claim about this definition, not part of
it. -/
def IsReturnsMaximizerChoiceAt {Z : Set (Fin 2 → ℝ)}
    (p : Fin 2 → ℝ) (z : Z) : Prop :=
  ∀ z' : Z, returnsRatio p z'.val ≤ returnsRatio p z.val

/-!
## Example 6's non-representability Claim under the recorded reading (printed p. 90, PDF p. 100)

Rubinstein lists the "returns maximizer" as a *none-example*:

> A "returns maximizer" maximizes the ratio of profits to costs (that is,
> `π/(p_a·a)`). However, such behavior cannot be represented as the maximization of
> a preference relation on `X` since it depends on the breakdown of profit into
> revenues and costs and not just on profit.

Under the recorded reading (`K = 2`, one input) the Claim fails: the returns
maximizer *can* be represented as the maximization of a preference relation on `X`,
for **every** technology `Z`. `returnsMaximizer_representable` proves exactly this
representability (the `L04-C7` precedent; ledger
`L06-C10`).

**Where the printed reason does not carry over (`K = 2`).** Its reason — the ratio "depends on the
breakdown of profit into revenues and costs and not just on profit" — presumes a
preference on `X` can read only the profit `π`. But `X = (z, π)` carries the whole
plan `z`, so a preference on `X` *can* read the breakdown. Concretely, within `B(p)`
the returns ratio obeys the identity `π/(p₀·a) = (π/a)/p₀` with `a = −z₀` (an
unconditional field identity, `div_div`), so for any `p` with input price `p₀ > 0`,
ranking plans by the ratio is order-isomorphic (division by the positive constant
`p₀`) to ranking them by the **fixed** function of `X`, `g(z, π) = π/(−z₀)`. A
witnessing `≽` is `g`'s induced total preorder (`x ≽ x' :⇔ g(x) ≥ g(x')`).
-/

/-- *(Internal helper, not a book item.)* The fixed function `g(z, π) = π/(−z₀)` of
the plan–profit pair `X = (z, π)` through which the returns maximizer's ranking
factors. It reads only the profit coordinate `.2 = π` and the input quantity
`−z₀ = −(z.val 0)`; used to build the witnessing preference `returnsPref` and to state
the load-bearing identity `returnsRatio p w = returnsScore ⟨w, π⟩ / p 0`. On `ℝ`, so no
typeclass is placed on the carrier. -/
noncomputable def returnsScore {Z : Set (Fin 2 → ℝ)} (x : ProducerSpace Z) : ℝ :=
  x.2 / (-(x.1.val 0))

/-- *(Internal helper, not a book item.)* The witnessing preference `≽` on
`X = ProducerSpace Z`: `x ≽ y :⇔ returnsScore x ≥ returnsScore y`, the total preorder
induced by the fixed score `returnsScore = g`. Its three `WeakPreference` obligations
come from `le_refl` / `le_total` / `le_trans` on `ℝ` (the score's codomain); no
typeclass is placed on the carrier — mirrors the `maxPref` score→preference template
(`Lecture02/Problems/PreferenceConvergence.lean`). -/
noncomputable def returnsPref {Z : Set (Fin 2 → ℝ)} :
    WeakPreference (ProducerSpace Z) where
  rel := fun x y => returnsScore y ≤ returnsScore x
  refl := fun _ => le_refl _
  complete := fun x y _ => le_total (returnsScore y) (returnsScore x)
  trans := fun _ _ _ hxy hyz => le_trans hyz hxy

/-- *(Internal helper, not a book item.)* The load-bearing identity: on the whole line
the returns ratio factors as the fixed score divided by the input price,
`returnsRatio p w = ((∑ k, p k · w k)/(−w₀)) / p₀`. An unconditional field identity
(`div_div` + `mul_comm`) — it holds even at the junk case `w₀ = 0` (both sides collapse
to `0`), so no `w₀ ≠ 0` guard is needed. -/
theorem returnsRatio_eq_score_div (p w : Fin 2 → ℝ) :
    returnsRatio p w = (∑ k, p k * w k) / (-(w 0)) / p 0 := by
  unfold returnsRatio
  rw [div_div, mul_comm (p 0) (-(w 0))]

/-- **The returns maximizer is representable under the recorded reading of example 6's non-example
Claim** (Rubinstein, printed p. 90, PDF p. 100, § "Producer Behavior", example 6).
For **every** technology `Z`, there is a preference relation `≽` on
`X = ProducerSpace Z` whose maximization reproduces the returns-maximizer behavior at
every price with positive input price `p₀ > 0`: for all such `p` and all plans
`z ∈ Z`, `z` is a returns-maximizer choice at `p` (`IsReturnsMaximizerChoiceAt`) iff
`z` is a rational-producer, i.e. `≽`-maximizing, choice at `p`
(`IsRationalProducerChoiceAt`).

Under the recorded reading this negates the Claim that the returns maximizer "cannot be represented
as the maximization of a preference relation on `X`" — see the section docstring
above and ledger `L06-C10`.

`p₀ > 0` (a positive input price `p_a = p₀`) is exactly the condition under which the
book's ratio `π/(p_a·a)` is well-defined; it is weaker than the standing
all-positive-price convention, so the representation covers that whole price domain
(a stronger result). The representation is stated as a `↔` — the two choice correspondences
coincide, genuine "represented as maximization" — and holds for every `Z` with a single
uniform witness, so, under the recorded reading, the Claim fails in the strongest form. -/
theorem returnsMaximizer_representable (Z : Set (Fin 2 → ℝ)) :
    ∃ pref : WeakPreference (ProducerSpace Z),
      ∀ (p : Fin 2 → ℝ), 0 < p 0 → ∀ z : Z,
        IsReturnsMaximizerChoiceAt p z ↔ IsRationalProducerChoiceAt pref p z := by
  refine ⟨returnsPref, ?_⟩
  intro p hp z
  constructor
  · -- returns-maximizer choice ⇒ `≽`-best element of `B(p)`.
    intro hmax
    refine ⟨rfl, ?_⟩
    intro x hx
    have hxeq : x.2 = ∑ k, p k * x.1.val k := hx
    have h := hmax x.1
    rw [returnsRatio_eq_score_div, returnsRatio_eq_score_div,
        div_le_div_iff_of_pos_right hp] at h
    rw [← hxeq] at h
    exact h
  · -- `≽`-best element of `B(p)` ⇒ returns-maximizer choice.
    rintro ⟨-, hdom⟩
    intro z'
    have hmem : (z', ∑ k, p k * z'.val k) ∈ producerChoiceSet Z p := rfl
    have h := hdom _ hmem
    rw [returnsRatio_eq_score_div, returnsRatio_eq_score_div,
        div_le_div_iff_of_pos_right hp]
    exact h

end Rubinstein.Lecture06
