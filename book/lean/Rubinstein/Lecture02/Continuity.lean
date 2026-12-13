/-
Lecture 2 — Continuity of preferences.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition).

This file formalizes the *Continuity of Preferences* section of Lecture 2
(printed pp. 16–17, PDF pp. 26–27):

* **printed p. 16, "Definition C1"** — the ε-ball form of a *continuous
  preference relation* (`WeakPreference.Continuous`, this file), illustrated in the left panel of
  Figure 2.1: if `a` is strictly preferred to `b`, then some ball around `a` and
  some ball around `b` keep every point of the first strictly preferred to every
  point of the second — "small deviations from `a` or `b` do not change the
  ordering".
* **printed p. 17, "Definition C2"** — the closed-graph form of a *continuous
  preference relation* (`WeakPreference.ContinuousGraph`, this file): the graph
  `{(x, y) | x ≿ y}` is a closed subset of `X × X`. Rubinstein restates this "in
  other words" as the sequential form (limits of pairs with `aₙ ≿ bₙ` satisfy
  `a ≿ b`); on a metric space the two coincide.

The preference `≿` reuses Lecture 1's `WeakPreference X` (its field `rel`), so this
file imports `Rubinstein.Lecture01.Preferences` directly (CLAUDE.md §2.1 reuse; §3.3
one-way dependency, Lecture 2 on Lecture 1). It is a *separate concept file* from
`Utility.lean` and `Lexicographic.lean` — continuity of a preference is a distinct
concept from utility representation and from the lexicographic counterexample, and
those files are already past the ≈300-line guideline (CLAUDE.md §§2.3, 3.1).

Import narrowly (CLAUDE.md §3.4): `Mathlib.Topology.MetricSpace.Defs` supplies the
`MetricSpace` typeclass and (transitively, via `PseudoMetricSpace`) `Metric.ball`
— the book's `Ball(a, r)`; the Lecture-1 import supplies `WeakPreference`.
`Mathlib.Topology.Sequences` supplies `isSeqClosed_iff_isClosed` / `IsSeqClosed`
(the closed ⇔ sequentially-closed bridge on the `SequentialSpace` `X × X`, used to
prove the C1 ⇔ C2 Claim); `Mathlib.Analysis.SpecificLimits.Basic` supplies
`tendsto_one_div_add_atTop_nhds_zero_nat` (the `1/(n+1) → 0` radius sequence for that
Claim's C2 ⇒ C1 direction).
-/

import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Rubinstein.Lecture01.Preferences

namespace Rubinstein.Lecture02

open Rubinstein.Lecture01
open Filter Topology Metric

/-!
## Definition C1 — continuous preference relation, ε-ball form (Lecture 2, p. 16)

In the section *"Continuity of Preferences"* (Lecture 2, printed p. 16) Rubinstein
introduces `Ball(a, r)` — "a ball around `a` in `X` with radius `r > 0`" — and then
states:

> **Definition C1:** A preference relation `≿` on `X` is *continuous* if whenever
> `a ≻ b` (namely, it is not true that `b ≿ a`), there are balls `Bₐ` and `B_b`
> around `a` and `b`, respectively, such that for all `x ∈ Bₐ` and `y ∈ B_b`,
> `x ≻ y`.

Unwound: `∀ a b, ( a ≻ b → ∃ Bₐ ∋ a, ∃ B_b ∋ b, ∀ x ∈ Bₐ, ∀ y ∈ B_b, x ≻ y )`,
where `a ≻ b` is the book's in-line strict preference `¬ (b ≿ a)`. This is a
*defining biconditional*: the property "continuous" is defined to hold exactly when
this condition does. Figure 2.1 (left panel, C1) illustrates it. The basic idea:
if `a` is preferred to `b`, "small" deviations from `a` or `b` do not change the
ordering.

### Modeling decisions

**The "ball" structure = `[MetricSpace X]`, giving Mathlib's `Metric.ball`
(extractor flag B).** The definition needs, and only needs, that each point of `X`
has *balls of positive radius* around it: it uses `Ball` solely through "there are
balls `Bₐ`, `B_b` around `a`, `b`" and "for all `x ∈ Bₐ`". It never uses a distance
value, convergence, convexity, completeness of the metric, or `ℝⁿ` — those belong to
*later* results (the Debreu proposition and Definition C2's convergence form), and
adding any of them here would be an unfaithful strengthening (CLAUDE.md §2.5, red
lines 4/6). The book's phrase "a ball around `a` in `X` with radius `r > 0`,
`Ball(a, r)`" is exactly a metric ball, so `[MetricSpace X]` — the book's Euclidean
setting ("`X` an infinite subset of a Euclidean space") — is the faithful and minimal
carrier: it supplies `Metric.ball a r = { x | dist x a < r }` (the book's `Ball(a, r)`)
and its `Metric.mem_ball_self` (`0 < r → a ∈ Ball(a, r)`), and nothing more is used.
(The strictly-weakest structure that still supports `Ball(a, r)` is
`PseudoMetricSpace`, which drops only point-separation `dist x y = 0 → x = y`, a
condition the definiens never invokes; `MetricSpace` is chosen as the literal book
setting. The instance is a genuine book-required datum — the `Ball(a, r)` notion —
not a smuggled instance; see ledger `L02-D3`.)

**Strict `≻` rendered as the book's in-line `¬ (b ≿ a)` (extractor flag A).**
Definition C1 defines `a ≻ b` *right here*, parenthetically, as `¬ (b ≿ a)` ("namely,
it is not true that `b ≿ a`"). We render it literally as `¬ w.rel b a`, in both the
hypothesis `a ≻ b` and the conclusion `x ≻ y`. This is the form the book writes in
this definition. (The project's `WeakPreference.Strict a b := a ≿ b ∧ ¬ b ≿ a` — the
asymmetric part — *coincides* with `¬ (b ≿ a)` on every pair for a genuine preference
relation, via reflexivity + completeness, but that equivalence rests on those
preference laws, not on the surface form; the book's C1 writes the bare `¬ (b ≿ a)`,
so that is what we transcribe here, CLAUDE.md §6.1.)

**Balls existentially quantified, radii unspecified and independent (extractor flag
C).** The definition asserts only that *some* ball around each of `a`, `b` works — no
common or fixed radius. Rendered `∃ rₐ > 0, ∃ r_b > 0, …` with two independent
positive radii; the balls `Bₐ = Metric.ball a rₐ`, `B_b = Metric.ball b r_b`. The
membership `a ∈ Bₐ`, `b ∈ B_b` the book takes for granted (a ball "around `a`") is
automatic from `rₐ, r_b > 0` (`Metric.mem_ball_self`), so it is not separately
imposed.

**No distinctness of `a, b` (extractor flag D).** The definition quantifies over all
`a, b`; the antecedent `a ≻ b` (i.e. `¬ (b ≿ a)`) already forces `a ≠ b` (else
`b ≿ a` would be `a ≿ a`, true by reflexivity), so no separate distinctness
hypothesis is present or added.

**Standing preference structure.** `≿` is Lecture 1's `WeakPreference X`, bundling
reflexivity + completeness-on-distinct + transitivity as the standing meaning of
"preference relation" (`L01-D2`). Continuity is the property being *defined* of such
a `≿`, imposing no further condition on it (CLAUDE.md §2.5) — the definiens is a
predicate on `≿`, not an assumption about it.
-/

variable {X : Type*} [MetricSpace X]

/-- **Definition C1 — continuous preference relation** (Lecture 2, p. 16, ε-ball
form). The preference `w` (`w.rel` is the book's `≿`) on a metric space `X` is
*continuous* when: whenever `a ≻ b` — the book's in-line strict preference, spelled
`¬ (b ≿ a)` — there exist a ball `Ball(a, rₐ)` around `a` and a ball `Ball(b, r_b)`
around `b` (radii `rₐ, r_b > 0`) such that every `x ∈ Ball(a, rₐ)` is strictly
preferred to every `y ∈ Ball(b, r_b)`, i.e. `¬ (y ≿ x)`. Balls are Mathlib's
`Metric.ball` (`Ball(a, r) = { z | dist z a < r }`); the two radii are independent.

The intended reading (Figure 2.1, left panel): if `a` is strictly preferred to `b`,
then "small" deviations from `a` or from `b` do not change the strict ordering. This
is a *defining* biconditional — a predicate on `w`, imposing no condition on `w`
beyond its standing preference laws.

Named `WeakPreference.Continuous` — dot-namespaced on the relation (matching
`WeakPreference.IsMinimalIn` / `WeakPreference.IsMaximalIn` in `Utility.lean`), so it
reads `w.Continuous` and does not collide with Mathlib's `_root_.Continuous`
(continuity of a function). -/
def _root_.Rubinstein.Lecture01.WeakPreference.Continuous (w : WeakPreference X) : Prop :=
  ∀ a b : X, ¬ w.rel b a →
    ∃ rₐ > 0, ∃ r_b > 0,
      ∀ x ∈ Metric.ball a rₐ, ∀ y ∈ Metric.ball b r_b, ¬ w.rel y x

/-!
## Definition C2 — continuous preference relation, closed-graph form (Lecture 2, p. 17)

Under the same *"Continuity of Preferences"* section (Lecture 2, printed p. 17),
immediately after C1, Rubinstein gives a second continuity notion:

> **Definition C2:** A preference relation `≿` on `X` is *continuous* if its graph
> `{ (x, y) | x ≿ y }` is a closed subset of `X × X` (in the product topology). In
> other words, if `{(aₙ, bₙ)}` is a sequence of pairs with `aₙ ≿ bₙ` for all `n`,
> `aₙ → a`, and `bₙ → b`, then `a ≿ b`.

This is a *predicate on the preference relation* `≿` (a Definition, not a
biconditional theorem). The relation used throughout is the **weak** preference `≿`
(the graph is `{(x,y) | x ≿ y}` and the preserved conclusion is `a ≿ b`) — **not**
the strict `≻`; C2's neighbour C1 is the one phrased with `≻`.

### Modeling decisions

**Rendered as the closed-graph form `IsClosed { p : X × X | x ≿ y }`, not the
explicit sequential implication (both faithful; the book states both).** The book's
*primary* phrasing is "its graph is a closed subset of `X × X`," then restates it "in
other words" via convergent sequences. We transcribe the primary, closed-graph form:
`IsClosed { p : X × X | w.rel p.1 p.2 }` in the product topology (Mathlib's
`instTopologicalSpaceProd` on `X × X`). Reasons: (a) it is the book's leading
statement, and being book-faithful when a rendering choice exists is the standing
rule (CLAUDE.md §6.1); (b) it reuses Mathlib's `IsClosed` and product topology
directly rather than re-inventing a bespoke sequential predicate (CLAUDE.md §2.1);
(c) **no content is lost**: on `[MetricSpace X]` the space is first-countable, hence a
`SequentialSpace`, so Mathlib's `isSeqClosed_iff_isClosed` makes this closed-graph
form *provably equivalent* to the book's sequential form `∀ (a b : X) (aₙ bₙ : ℕ → X),
(∀ n, aₙ n ≿ bₙ n) → Tendsto aₙ atTop (𝓝 a) → Tendsto bₙ atTop (𝓝 b) → a ≿ b`. So the
sequential rendering the book "works with" is recoverable inside any proof (e.g. the
coming C1⇔C2 Claim) with no separate definition and no faithfulness cost.

**The domain structure `[MetricSpace X]` — same carrier as C1, the book's Euclidean
setting.** The book states C2 over `X` "an infinite subset of a Euclidean space" and
invokes a closed graph in the product topology and sequences `aₙ → a`. The minimal
structure supplying both a product topology on `X × X` and sequential convergence,
matching Rubinstein's ambient Euclidean space, is a metric space — and it must be the
**same** `[MetricSpace X]` C1 already carries, or the coming equivalence Claim (C1 iff
C2, `L02-C5`) could not even be stated. This is structure on the *domain* `X`, exactly
as C1 carries it — it imposes no extra condition on the preference `≿` itself, so it is
a modeling/carrier choice, not a strengthening of the definition's hypotheses
(CLAUDE.md §2.5). (The book leaves "which convergence structure" implicit; adopting
`MetricSpace` is the explicit, C1-consistent resolution.)

**Standing preference structure.** `≿` is Lecture 1's `WeakPreference X`; continuity
(C2) is the property being *defined* of such a `≿`, imposing no further condition on it
— the definiens is a predicate on `≿`, not an assumption about it (CLAUDE.md §2.5).

**Naming.** Named `WeakPreference.ContinuousGraph` — dot-namespaced on the relation
(matching C1's `WeakPreference.Continuous`), so it reads `w.ContinuousGraph` and does
not collide with Mathlib's `_root_.Continuous` (continuity of a function). The
`Graph` suffix distinguishes it from C1 (`Continuous`, the ε-ball form) at the point
of use — the two are stated as the same-named property in the book and their
equivalence is `L02-C5`, so distinct Lean names are needed for both to coexist in
this file.
-/

/-- **Definition C2 — continuous preference relation** (Lecture 2, p. 17,
closed-graph form). The preference `w` (`w.rel` is the book's `≿`) on a metric space
`X` is *continuous* when its graph `{ (x, y) | x ≿ y }` is a closed subset of `X × X`
in the product topology, i.e. `IsClosed { p : X × X | w.rel p.1 p.2 }`.

Equivalently (the sequential form the book restates "in other words"): for every pair
of sequences `aₙ, bₙ` in `X` with `aₙ ≿ bₙ` for all `n`, `aₙ → a`, and `bₙ → b`, one
has `a ≿ b`. On `[MetricSpace X]` — first-countable, hence a `SequentialSpace` — this
sequential form is provably equivalent to the closed-graph form above (Mathlib's
`isSeqClosed_iff_isClosed`), so it is recoverable inside any proof without a separate
definition.

This is a *defining* predicate on `w` — it imposes no condition on `w` beyond its
standing preference laws — stated on the weak relation `≿` (not the strict `≻`).

Named `WeakPreference.ContinuousGraph` — dot-namespaced on the relation (as C1's
`WeakPreference.Continuous`), avoiding a clash with Mathlib's `_root_.Continuous`; the
`Graph` suffix keeps it distinct from the ε-ball C1 so both continuity notions coexist
in this file (their equivalence is `L02-C5`). -/
def _root_.Rubinstein.Lecture01.WeakPreference.ContinuousGraph (w : WeakPreference X) : Prop :=
  IsClosed { p : X × X | w.rel p.1 p.2 }

/-!
## Claim — the two continuity definitions coincide, C1 ⇔ C2 (Lecture 2, p. 17)

Immediately after stating C1 (p. 16) and C2 (p. 17), Rubinstein records:

> **Claim.** A preference relation `≿` on `X` satisfies C1 if and only if it
> satisfies C2.

i.e. the ε-ball form (`WeakPreference.Continuous`, C1) and the closed-graph form
(`WeakPreference.ContinuousGraph`, C2) define the *same* class of continuous
preferences. This is the biconditional `L02-C5`.

### Modeling decisions

**Stated about a preference relation `≿`, reusing the already-formalized C1 / C2
verbatim.** The book's Claim quantifies (implicitly) over an arbitrary preference
relation `≿`, and its two sides are exactly the two properties already defined in
this file: C1 = `w.Continuous`, C2 = `w.ContinuousGraph`, both predicates on
`w : WeakPreference X` (`L02-D3`, `L02-D4`). So the faithful rendering is the
biconditional `∀ w : WeakPreference X, w.Continuous ↔ w.ContinuousGraph`. It reuses
the two continuity `def`s unchanged (CLAUDE.md §2.1) rather than forking a second,
bare-relation copy of each — the concepts C1 / C2 live on `WeakPreference X` in this
project, and the book states this very Claim *about a preference relation*.

**The preference laws (reflexivity / completeness / transitivity) are carried but
NOT used, and this is faithful — not a strengthening.** `WeakPreference X` bundles the
Definition-2 laws (`L01-D2`); they enter here only because the Claim is *stated about a
preference relation*, exactly as the book states it ("A preference relation `≿` …").
On a careful reading of the book's own two-direction proof, **neither direction
invokes reflexivity, completeness, or transitivity** — both are pure
topological / logical arguments about `≿` and its strict part, and the only relational
fact used is the *definitional* equivalence `a ≻ b ⟺ ¬ (b ≿ a)` (the parenthetical the
book gives inside C1, matching this file's `¬ w.rel b a` rendering of C1's strict
part). So the biconditional would already hold for an arbitrary binary relation; the
preference laws are a carried-but-unused part of the standing object, present because
the book's Claim is *about a preference relation*, not because the equivalence needs
them. This is therefore faithful to the book's surface (which speaks of a preference
relation), **not** a silent strengthening — and, crucially, **no completeness /
transitivity / `[CompleteSpace X]` or any other hypothesis is added beyond what C1 / C2
already carry** (CLAUDE.md §2.5, red lines 4/6): the signature's only inputs are the
universally-quantified `w` and the `[MetricSpace X]` instance both continuity notions
already require.

**Carrier `[MetricSpace X]` — inherited unchanged from C1 / C2.** The instance is
already required to *state* either side (C1's balls `Ball(a, r)`, C2's closed graph in
the product topology; `L02-D3` / `L02-D4`), and it must be the *same* `[MetricSpace X]`
both sides carry or the biconditional could not even be typed. It is a genuine
book-required datum (the Euclidean / metric setting, supplying balls and sequential
convergence), not a smuggled instance (CLAUDE.md §2.5, red line 6).
-/

/-- Auxiliary lemma (internal to the C1 ⇔ C2 proof, **not** a book item): a sequence
`s : ℕ → X` whose `n`-th term lies within `1/(n+1)` of `c` converges to `c`. Used in the
C2 ⇒ C1 direction to certify that the witness sequences built at shrinking radii
`1/(n+1)` converge to their centres, so the closed-graph hypothesis (C2) applies to them.
The `1/(n+1) → 0` limit is Mathlib's `tendsto_one_div_add_atTop_nhds_zero_nat`. -/
theorem tendsto_of_dist_lt_one_div (c : X) (s : ℕ → X)
    (hs : ∀ n, dist (s n) c < 1 / (n + 1)) : Tendsto s atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds hε) |>.exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  calc dist (s n) c < 1 / (n + 1) := hs n
    _ < ε := hN n hn

/-- **Claim — the two continuity definitions coincide** (Lecture 2, p. 17). For a
preference relation `w` (`w.rel` is the book's `≿`) on a metric space `X`, the ε-ball
form of continuity C1 (`w.Continuous`, `L02-D3`) holds iff the closed-graph form C2
(`w.ContinuousGraph`, `L02-D4`) holds: the two definitions define the same class of
continuous preferences.

The equivalence rests only on the topology of `X` and on the *definitional* reading of
the strict part `a ≻ b ⟺ ¬ (b ≿ a)` used in C1; the standing preference laws bundled by
`WeakPreference X` (reflexivity / completeness / transitivity) are carried because the
book states the Claim *about a preference relation*, but are not used by either
direction (see the § docstring above). -/
theorem WeakPreference.continuous_iff_continuousGraph (w : WeakPreference X) :
    w.Continuous ↔ w.ContinuousGraph := by
  constructor
  · -- C1 ⇒ C2: the graph is sequentially closed (⇔ closed on the sequential space
    -- `X × X`). If a limit point `p` had `¬ (p.1 ≿ p.2)`, C1's separating balls
    -- around `p.2`, `p.1` would eventually contain the sequence terms, contradicting
    -- `(f n).1 ≿ (f n).2`.
    intro hC1
    rw [WeakPreference.ContinuousGraph, ← isSeqClosed_iff_isClosed]
    intro f p hf hfp
    simp only [Set.mem_setOf_eq] at hf ⊢
    by_contra hp
    obtain ⟨r2, hr2, r1, hr1, hballs⟩ := hC1 p.2 p.1 hp
    have hf1 : Tendsto (fun n => (f n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hfp
    have hf2 : Tendsto (fun n => (f n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hfp
    have he1 : ∀ᶠ n in atTop, (f n).1 ∈ Metric.ball p.1 r1 :=
      hf1.eventually (Metric.ball_mem_nhds p.1 hr1)
    have he2 : ∀ᶠ n in atTop, (f n).2 ∈ Metric.ball p.2 r2 :=
      hf2.eventually (Metric.ball_mem_nhds p.2 hr2)
    obtain ⟨n, hn1, hn2⟩ := (he1.and he2).exists
    exact hballs (f n).2 hn2 (f n).1 hn1 (hf n)
  · -- C2 ⇒ C1: given `¬ (b ≿ a)`, if C1 failed, at each radius `1/(n+1)` pick
    -- `xₙ ∈ ball a`, `yₙ ∈ ball b` with `yₙ ≿ xₙ`; then `(yₙ, xₙ) → (b, a)` in the
    -- closed graph gives `b ≿ a`, contradiction.
    intro hC2 a b hab
    by_contra hcon
    push Not at hcon
    have hrad : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
    choose! xw hx yw hy hrel using fun n : ℕ =>
      hcon (1 / (n + 1)) (hrad n) (1 / (n + 1)) (hrad n)
    have hxa : Tendsto xw atTop (𝓝 a) :=
      tendsto_of_dist_lt_one_div a xw (fun n => by have := hx n; rwa [Metric.mem_ball] at this)
    have hyb : Tendsto yw atTop (𝓝 b) :=
      tendsto_of_dist_lt_one_div b yw (fun n => by have := hy n; rwa [Metric.mem_ball] at this)
    have hpair : Tendsto (fun n => (yw n, xw n)) atTop (𝓝 (b, a)) := hyb.prodMk_nhds hxa
    have hmem : ∀ n, (yw n, xw n) ∈ { p : X × X | w.rel p.1 p.2 } := fun n => hrel n
    have hba : (b, a) ∈ { p : X × X | w.rel p.1 p.2 } :=
      hC2.mem_of_tendsto hpair (Eventually.of_forall hmem)
    exact hab hba

end Rubinstein.Lecture02
