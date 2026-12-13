/-
Lecture 6 — Properties of the Hicksian demand function `h(p, z)` and the
expenditure function `e(p, z)`.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 6 "More Economic Agents", Part II "A Dual
Consumer", § "The Dual Consumer", printed pp. 87–88 (PDF pp. 97–98) — the
unlabelled numbered list "Following are some properties of the Hicksian demand
function and the expenditure function", properties 1–6.

The Hicksian demand `h(p, z)` and the expenditure function `e(p, z)` are the
registered objects of `L06-D5` (`hicksianDemand` / `expenditure`,
`PrimeDualConsumer.lean`), defined the sentence before this list; the six
properties are stated about exactly those objects. This is their concept file —
split from `PrimeDualConsumer.lean` (which houses the prime/dual definitions and
is the seat of the prime–dual equivalence Claim) per CLAUDE.md §3.1.

Import narrowly (CLAUDE.md §3.4): `Rubinstein.Lecture06.PrimeDualConsumer`
supplies `IsDualSolution` / `hicksianDemand` / `expenditure` and, transitively,
`WeakPreference` with `Indiff` (Lecture 1), `upperContour` (Lecture 2),
`nonnegOrthant`, `IsMonotone`, `IsContinuous` (Lecture 4), and `Real.sqrt` with
the finite-sum operators. Dependencies run one way (CLAUDE.md §3.3).
-/
import Rubinstein.Lecture06.PrimeDualConsumer

namespace Rubinstein.Lecture06

open Rubinstein.Lecture01 Rubinstein.Lecture04 Rubinstein.Lecture05
open Filter Topology

/-!
## Properties of the Hicksian demand function and the expenditure function
### (Lecture 6, printed pp. 87–88 — Part II, § "The Dual Consumer")

> "Following are some properties of the Hicksian demand function and the
> expenditure function:
> 1. `h(p, z) = h(λp, z)` and `e(λp, z) = λe(p, z)`. […]
> 2. The Hicksian demand for the k'th commodity is decreasing in `pₖ` while
>    `e(p, z)` is increasing in `pₖ`. […]
> 3. `h(p, z) ∼ z`. […]
> 4. `h(p, z)` and `e(p, z)` are continuous (verify!).
> 5. The expenditure function is concave in `p`. […]
> 6. (The Dual of Roy's Identity) Let `H = {(p, e) | e = p·h(p*, z)}`. `H` is a
>    tangent to the graph of the expenditure function at `p*` since:
>    (i) `(p*, e(p*, z))` is in `H` and (ii) `p·h(p*, z) ≥ p·h(p, z)` for all `p`."

### Modeling decisions

**The properties are about the registered `hicksianDemand` / `expenditure`
(`L06-D5`), with the book's standing well-definedness assumption carried as an
`∃!` datum per dual problem mentioned.** The book's `h`/`e` are the objects
defined in the immediately preceding sentence (p. 87) under the standing
assumption "Assuming that a solution exists and is unique" — read, for the
function talk of this list, as: the dual problem `D(p, z)` has a unique solution
at every `(p, z)` under consideration. Each property therefore carries
`hwd : ∃! x, IsDualSolution pref p z x` for exactly the dual problems its
statement mentions — per-point `hwd`s for the finitely many prices of
properties 1, 2, 3, 5, and a `hwd` universally quantified over the (positive)
price domain — and, for property 4's joint continuity, the bundle domain — where
the property itself ranges over all prices (properties 4 and 6). These are the
book's own standing hypothesis instantiated, never a result disguised as a
premise: every conclusion below is an equation/inequality/indifference about
`h`/`e`, not a well-definedness assertion. (In property 1 the `hwd` at the
scaled price `λp` is in fact equivalent to the `hwd` at `p` — the book's own
inline argument; it is carried, not derived, because the statement cannot
*mention* `h(λp, z)` without it.)

**Standing price domain.** Every quantified price vector carries the standing
strict positivity `∀ k, 0 < p k` (`ℝ^K₊₊`, the Lecture-5 convention Lecture 6
continues; the `L06-C4` treatment of the Part-I mirror list). Positivity that is
*entailed* — of `λp` (property 1), of the bumped price (property 2c), of the
convex combination (property 5) — is never premised.

**Load-bearing classical assumptions only (the `L06-C4` / Lecture-5 per-item
practice).** The subsection's standing description gives `≽` monotonicity,
continuity, and strict convexity, and separately assumes the dual solution
exists uniquely (`hwd`); each property below carries only what its content
consumes:

* properties 1, 2a–2d, 5, 6 carry **none** of the classical assumptions — their
  book arguments use only the definition of `h` (feasibility + minimality +
  uniqueness), all of which `hwd` and the `L06-D5` accessors supply;
* property 3 carries **continuity** (the book's cited tool) **and monotonicity**
  — the book's one-line proof asserts a cheaper, still-at-least-as-good bundle
  near `h(p, z)` exists; that construction needs the cost `p·h(p, z)` positive,
  and monotonicity (a standing classical assumption) is what rules out the
  `h(p, z) = 0` corner. Without it the property is *false*: on `K = 1` the
  continuous, decreasing preference `u(x) = −x` with `z = 1`, `p = 1` has upper
  contour `[0, 1]`, unique cheapest point `h = 0`, and `0 ≻ z` — so `h(p,z) ∼ z`
  fails. Both assumptions are the book's standing setup; nothing beyond the
  book is added;
* property 4 carries **monotonicity and continuity** (monotonicity is
  genuinely load-bearing — a continuous weakly-monotone
  preference with an indifference plateau makes `h` jump);
* **strict convexity is carried nowhere**: its role in the book — making the
  dual solution unique — is exactly the uniqueness half of `hwd` (the book's own
  parenthetical "which occurs, for example, when preferences are strictly convex
  and continuous" marks it as a sufficient condition for the standing
  assumption, not a separate operative hypothesis). Bolting the full classical
  bundle onto every property would be silent strengthening (CLAUDE.md §2.5, §7
  red line 4) — the `L06-C4` resolution of the same question for the Part-I
  property list.

**Property 2 is rendered as the four assertions its book proof establishes,
all in the weak sense.** The headline "decreasing in `pₖ` / increasing in `pₖ`"
is delivered by the inline proof as: (2a) `p·h(p′, z) ≥ p·h(p, z)` for every
`p, p′`; (2b) `(p′ − p)·(h(p′, z) − h(p, z)) ≤ 0` — the (weak) law of demand for
the compensated demand function, the fact the book's p. 92 later cites; (2c) a
single-coordinate rise `p′ = p + (0,…,ε,…,0)`, `ε > 0`, weakly lowers
`hₖ`; (2d) a componentwise rise `p′ ≥ p` weakly raises `e`. The weak (`≤`/`≥`)
reading is the one the proof proves; each assertion is its own top-level
theorem, so each hypothesis footprint stays visible. In (2a) and (2d) the
quantity `p·h(p, z)` is written as `expenditure pref p z hwd` — literally its
`L06-D5` definition `∑ₖ pₖ·hₖ(p, z)`, the book's own defining equation
`e(p, z) = p·h(p, z)`.

**Property 4: joint continuity in `(p, z)`, explicit Euclidean ε–δ.** The book
does not specify the variables of continuity; `h(p, z)` and `e(p, z)` are read
as continuous *functions of their arguments*, i.e. jointly in `(p, z)` on the
domain `ℝ^K₊₊ × ℝ^K₊` — the `L05-C7` reading of "the demand function is
continuous in prices and in wealth" carried over to the dual. Distances are the
explicit Euclidean formulas (no topology instance on any carrier — the
`L04`/`L05` convention). The book itself leaves property 4 unproven ("verify!").

**Property 6: "tangent" = through-point + global weak domination (the
`roy_hyperplane_supporting` shape).** The book's justification of "H is a
tangent to the graph of the expenditure function at `p*`" is exactly
(i) `(p*, e(p*, z)) ∈ H` and (ii) `p·h(p*, z) ≥ p·h(p, z)` for all `p` — no
differentiability is claimed anywhere. The conclusion is that conjunction with
`H`'s membership condition unfolded (`e = ∑ₖ pₖ·hₖ(p*, z)`), the exact `L06-CL1`
Part-1 rendering of the Part-I "tangent" claim. Conjunct (i) holds by `e`'s
defining equation (the book's own "immediate" fact); conjunct (ii) reads the
right side `p·h(p, z)` as `expenditure pref p z …`, so `H` lies weakly above the
graph of `e(·, z)`.

**Inferred scalar ranges (extractor flags A2/A5).** The book quantifies neither
`λ` of property 1 nor `λ` of property 5; they are carried as `0 < λ`
(property 1 — required for "minimizes `λp·x` iff minimizes `p·x`", and for `λp`
to remain a price vector; the Part-I property 1 writes `λ > 0` explicitly) and
`0 ≤ λ ≤ 1` (property 5 — the standard reading of "concave", and what keeps the
combination a price vector).
-/

/-- **Property 1 (Hicksian demand, invariance to price scaling)** (Lecture 6,
printed p. 87): *"h(p, z) = h(λp, z)"* — for every price vector `p` (positive,
the standing domain), every bundle `z`, and every scalar `λ > 0` (the inferred
range; see the section docstring), the Hicksian demand at prices `λp` is the
Hicksian demand at prices `p`.

`h` is the registered `hicksianDemand` (`L06-D5`); the two `hwd` data are the
book's standing "a solution exists and is unique" at the two dual problems the
equation mentions — the one at `λp` is equivalent to the one at `p` (the book's
inline argument: a bundle minimizes `λp·x` over a set iff it minimizes `p·x`
over that set), carried so the statement can name `h(λp, z)`. No classical
assumption on `≽` is consumed. -/
theorem hicksianDemand_scale_invariant {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K)) (z : ↥(nonnegOrthant K))
    (p : Fin K → ℝ) (hp : ∀ k, 0 < p k) (lam : ℝ) (hlam : 0 < lam)
    (hwd : ∃! x, IsDualSolution pref p z x)
    (hwdlam : ∃! x, IsDualSolution pref (fun k => lam * p k) z x) :
    hicksianDemand pref p z hwd = hicksianDemand pref (fun k => lam * p k) z hwdlam := by
  -- Show the `p`-Hicksian bundle is *also* the dual solution at the scaled price `λp`
  -- (feasibility unchanged; cost-minimality scaled by `λ > 0`), then uniqueness at `λp`.
  have hmin : ∀ y ∈ pref.upperContour z,
      (∑ k, lam * p k * (hicksianDemand pref p z hwd).val k) ≤ (∑ k, lam * p k * y.val k) := by
    intro y hy
    have hle := (hicksianDemand_isDualSolution pref p z hwd).2 y hy
    have e1 : ∑ k, lam * p k * (hicksianDemand pref p z hwd).val k
        = lam * ∑ k, p k * (hicksianDemand pref p z hwd).val k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
    have e2 : ∑ k, lam * p k * y.val k = lam * ∑ k, p k * y.val k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hle hlam.le
  have hsol : IsDualSolution pref (fun k => lam * p k) z (hicksianDemand pref p z hwd) :=
    ⟨(hicksianDemand_isDualSolution pref p z hwd).1, hmin⟩
  exact hicksianDemand_unique pref (fun k => lam * p k) z hwdlam hsol

/-- **Property 1 (expenditure, homogeneity of degree one in prices)** (Lecture 6,
printed p. 87): *"e(λp, z) = λe(p, z)"* — for every price vector `p` (positive,
the standing domain), every bundle `z`, and every scalar `λ > 0` (the inferred
range), the expenditure at prices `λp` is `λ` times the expenditure at prices
`p`. Companion of `hicksianDemand_scale_invariant`; `e` is the registered
`expenditure` (`L06-D5`). No classical assumption on `≽` is consumed. -/
theorem expenditure_scale_linear {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K)) (z : ↥(nonnegOrthant K))
    (p : Fin K → ℝ) (hp : ∀ k, 0 < p k) (lam : ℝ) (hlam : 0 < lam)
    (hwd : ∃! x, IsDualSolution pref p z x)
    (hwdlam : ∃! x, IsDualSolution pref (fun k => lam * p k) z x) :
    expenditure pref (fun k => lam * p k) z hwdlam = lam * expenditure pref p z hwd := by
  -- `e(λp, z) = ∑ λpₖ hₖ(λp, z) = ∑ λpₖ hₖ(p, z) = λ ∑ pₖ hₖ(p, z) = λ e(p, z)`
  -- (the middle step is `hicksianDemand_scale_invariant`). Both endpoints hold by the
  -- definitional unfolding of `expenditure`, so `exact hstep` closes it up to defeq.
  have hinv := hicksianDemand_scale_invariant pref z p hp lam hlam hwd hwdlam
  have hstep : (∑ k, lam * p k * (hicksianDemand pref (fun k => lam * p k) z hwdlam).val k)
      = lam * ∑ k, p k * (hicksianDemand pref p z hwd).val k := by
    rw [← hinv, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  exact hstep

/-- **Property 2a** (Lecture 6, printed p. 87): *"p·h(p′, z) ≥ p·h(p, z) for
every p′"* — at prices `p`, no Hicksian bundle for another price vector `p′`
(same reference bundle `z`) is cheaper than the Hicksian bundle for `p` itself:
`e(p, z) ≤ ∑ₖ pₖ·hₖ(p′, z)`. Here `e(p, z) = p·h(p, z)` is the book's own
defining equation of the expenditure function (`expenditure`, `L06-D5` —
definitionally the sum `∑ₖ pₖ·hₖ(p, z)`). The workhorse of properties 2b, 2d, 5,
and 6(ii). The book's reason: `h(p′, z) ≽ z`, so `h(p′, z)` is feasible in
`D(p, z)` and cannot undercut its minimizer. No classical assumption on `≽` is
consumed. -/
theorem expenditure_le_cost_hicksianDemand {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K)) (z : ↥(nonnegOrthant K))
    (p : Fin K → ℝ) (hp : ∀ k, 0 < p k) (p' : Fin K → ℝ) (hp' : ∀ k, 0 < p' k)
    (hwd : ∃! x, IsDualSolution pref p z x)
    (hwd' : ∃! x, IsDualSolution pref p' z x) :
    expenditure pref p z hwd ≤ ∑ k, p k * (hicksianDemand pref p' z hwd').val k := by
  -- `h(p′, z) ≽ z`, so it is feasible in `D(p, z)`; cost-minimality of `h(p, z)` then
  -- says its cost `e(p, z)` cannot exceed the cost of `h(p′, z)` at prices `p`.
  have hfeas : hicksianDemand pref p' z hwd' ∈ pref.upperContour z :=
    (hicksianDemand_isDualSolution pref p' z hwd').1
  exact (hicksianDemand_isDualSolution pref p z hwd).2 _ hfeas

/-- **Property 2b — the (weak) law of demand for the compensated demand
function** (Lecture 6, printed p. 87): *"(p′ − p)·(h(p′, z) − h(p, z)) ≤ 0"* —
for every pair of price vectors `p, p′` and every bundle `z`, the price change
and the Hicksian-demand change have weakly negative dot product. The book's
p. 92 later refers back to this fact as "the law of demand, which was applied to
the compensated demand function". Weak (`≤ 0`), with no distinctness hypothesis
— contrast the strict `compensated_law_of_demand` (`L05-C10`), a different
statement about a Walras+WA demand function. Follows from property 2a applied
twice (the book's expansion). No classical assumption on `≽` is consumed. -/
theorem hicksianDemand_law_of_demand {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K)) (z : ↥(nonnegOrthant K))
    (p : Fin K → ℝ) (hp : ∀ k, 0 < p k) (p' : Fin K → ℝ) (hp' : ∀ k, 0 < p' k)
    (hwd : ∃! x, IsDualSolution pref p z x)
    (hwd' : ∃! x, IsDualSolution pref p' z x) :
    ∑ k, (p' k - p k) *
      ((hicksianDemand pref p' z hwd').val k - (hicksianDemand pref p z hwd).val k) ≤ 0 := by
  -- Book expansion: the dot product equals `[e(p′) − p′·h(p)] + [e(p) − p·h(p′)]`,
  -- and each bracket is `≤ 0` by property 2a (`expenditure_le_cost_hicksianDemand`) with
  -- the two price roles swapped.
  have hA1 := expenditure_le_cost_hicksianDemand pref z p' hp' p hp hwd' hwd
  have hA2 := expenditure_le_cost_hicksianDemand pref z p hp p' hp' hwd hwd'
  unfold expenditure at hA1 hA2
  set A := (hicksianDemand pref p' z hwd').val with hAdef
  set B := (hicksianDemand pref p z hwd).val with hBdef
  -- hA1 : ∑ p′ₖ Aₖ ≤ ∑ p′ₖ Bₖ ;  hA2 : ∑ pₖ Bₖ ≤ ∑ pₖ Aₖ
  have hexp : ∑ k, (p' k - p k) * (A k - B k)
      = ((∑ k, p' k * A k) + (∑ k, p k * B k)) - ((∑ k, p' k * B k) + (∑ k, p k * A k)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [hexp]
  linarith

/-- **Property 2c — Hicksian demand is weakly decreasing in its own price**
(Lecture 6, printed p. 87): *"Letting (p′ − p) = (0, …, ε, …, 0) (with ε > 0),
we obtain hₖ(p′, z) − hₖ(p, z) ≤ 0"* — raising the single price `pₖ` by `ε > 0`
(all other prices unchanged: `p′ₖ = pₖ + ε`, `p′ⱼ = pⱼ` for `j ≠ k`) weakly
lowers the `k`'th coordinate of the Hicksian demand. This is the proof-borne
weak reading of the headline "the Hicksian demand for the k'th commodity is
decreasing in `pₖ`". The positivity of `p′` is entailed (from `hp`, `hε`), not
premised. No classical assumption on `≽` is consumed. -/
theorem hicksianDemand_coord_le_of_price_increase {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K)) (z : ↥(nonnegOrthant K))
    (p : Fin K → ℝ) (hp : ∀ k, 0 < p k) (p' : Fin K → ℝ)
    (k : Fin K) (ε : ℝ) (hε : 0 < ε)
    (hpk : p' k = p k + ε) (hpj : ∀ j, j ≠ k → p' j = p j)
    (hwd : ∃! x, IsDualSolution pref p z x)
    (hwd' : ∃! x, IsDualSolution pref p' z x) :
    (hicksianDemand pref p' z hwd').val k ≤ (hicksianDemand pref p z hwd).val k := by
  -- `p′` is a positive price vector (`p′ⱼ = pⱼ > 0` off `k`, `p′ₖ = pₖ + ε > 0`).
  have hp' : ∀ j, 0 < p' j := by
    intro j
    by_cases hj : j = k
    · rw [hj, hpk]; linarith [hp k]
    · rw [hpj j hj]; exact hp j
  -- The law of demand (2b) collapses to the single index `k` since `p′ⱼ − pⱼ = 0` for `j ≠ k`.
  have hlaw := hicksianDemand_law_of_demand pref z p hp p' hp' hwd hwd'
  rw [Finset.sum_eq_single k] at hlaw
  · rw [hpk] at hlaw
    have h1 : p k + ε - p k = ε := by ring
    rw [h1] at hlaw
    -- hlaw : ε * (hₖ(p′) − hₖ(p)) ≤ 0, and ε > 0, so hₖ(p′) ≤ hₖ(p).
    by_contra hcon
    rw [not_le] at hcon
    exact absurd hlaw (not_le.mpr (mul_pos hε (sub_pos.mpr hcon)))
  · intro j _ hj
    rw [hpj j hj]; ring
  · intro h; exact absurd (Finset.mem_univ k) h

/-- **Property 2d — the expenditure function is weakly increasing in prices**
(Lecture 6, printed p. 87): *"if p′ₖ ≥ pₖ for all k, then
e(p′, z) = p′·h(p′, z) ≥ p·h(p′, z) ≥ p·h(p, z) = e(p, z)"* — a componentwise
price rise weakly raises the expenditure. This is the proof-borne weak,
componentwise reading of the headline "e(p, z) is increasing in `pₖ`" (of which
the single-coordinate rise is the special case). No classical assumption on `≽`
is consumed. -/
theorem expenditure_le_of_price_le {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K)) (z : ↥(nonnegOrthant K))
    (p : Fin K → ℝ) (hp : ∀ k, 0 < p k) (p' : Fin K → ℝ) (hp' : ∀ k, 0 < p' k)
    (hle : ∀ k, p k ≤ p' k)
    (hwd : ∃! x, IsDualSolution pref p z x)
    (hwd' : ∃! x, IsDualSolution pref p' z x) :
    expenditure pref p z hwd ≤ expenditure pref p' z hwd' := by
  -- `e(p) ≤ p·h(p′) ≤ p′·h(p′) = e(p′)`: property 2a, then termwise `pₖ ≤ p′ₖ` with
  -- `hₖ(p′) ≥ 0` (orthant nonnegativity).
  have hA1 := expenditure_le_cost_hicksianDemand pref z p hp p' hp' hwd hwd'
  have hmid : ∑ k, p k * (hicksianDemand pref p' z hwd').val k
      ≤ ∑ k, p' k * (hicksianDemand pref p' z hwd').val k := by
    apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_right (hle k) ((hicksianDemand pref p' z hwd').2 k)
  have he' : expenditure pref p' z hwd' = ∑ k, p' k * (hicksianDemand pref p' z hwd').val k := rfl
  rw [he']
  exact le_trans hA1 hmid

/-- **Property 3 — the Hicksian bundle is indifferent to the reference bundle**
(Lecture 6, printed pp. 87–88): *"h(p, z) ∼ z. If h(p, z) ≻ z, then by
continuity there would be a cheaper bundle at least as good as z near
h(p, z)."* — for every (positive) price vector `p` and bundle `z`, the Hicksian
demand is indifferent to `z` (`WeakPreference.Indiff`, Lecture 1: `h ≽ z` —
feasibility, from `hwd` — and `z ≽ h`, the content).

Carries the two standing classical assumptions the argument consumes:
**continuity** (`hcont`, the book's cited tool — it supplies the neighborhood of
`h(p, z)` inside the upper contour of `z`) and **monotonicity** (`hmono` — the
book's "cheaper bundle … near h(p, z)" needs the cost `p·h(p, z)` positive, and
monotonicity rules out the `h(p, z) = 0` corner; without it the property is
false — see the section docstring for the `u(x) = −x` counterexample). Strict
convexity is not consumed (uniqueness lives in `hwd`). -/
theorem hicksianDemand_indiff {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K))
    (hmono : pref.IsMonotone) (hcont : pref.IsContinuous)
    (z : ↥(nonnegOrthant K)) (p : Fin K → ℝ) (hp : ∀ k, 0 < p k)
    (hwd : ∃! x, IsDualSolution pref p z x) :
    pref.Indiff (hicksianDemand pref p z hwd) z := by
  set h := hicksianDemand pref p z hwd with hhdef
  -- Feasibility `h ≽ z` is the `.1` of the dual-solution property.
  have hfeas : pref.rel h z := (hicksianDemand_isDualSolution pref p z hwd).1
  refine ⟨hfeas, ?_⟩
  -- The content `z ≽ h`, by contradiction: if not, `h ≻ z`.
  by_contra hnz
  have hstrict : pref.Strict h z := ⟨hfeas, hnz⟩
  -- Monotonicity rules out the all-zero corner: some coordinate of `h` is strictly positive.
  have hex : ∃ j, 0 < h.val j := by
    by_contra hall
    simp only [not_exists, not_lt] at hall
    have hzh : pref.rel z h := by
      apply hmono.1
      intro k
      exact le_trans (hall k) (z.2 k)
    exact hnz hzh
  obtain ⟨j, hj⟩ := hex
  -- Continuity kernel: a strictly-preferred, strictly-cheaper bundle `y′` near `h`.
  obtain ⟨y', hy'strict, hy'cheap⟩ :=
    aux_strict_cheaper_of_strict pref hcont p hp h z hstrict j hj
  have hy'mem : y' ∈ pref.upperContour z := hy'strict.1
  have hmin := (hicksianDemand_isDualSolution pref p z hwd).2 y' hy'mem
  -- `y′` feasible and cheaper contradicts cost-minimality of `h`.
  linarith

/-!
### Internal helpers for property 4 (continuity) — not book items (CLAUDE.md §2.8)

The three limit lemmas `aux_h_tendsto_of_le` / `aux_h_bdist_tendsto_zero` /
`aux_h_rel_closed` are general (not dual-specific) and are re-proved locally here so
the file keeps its narrow imports (they are the `Lecture05.DemandFunction` helpers of
the same name, whose module is outside this file's import closure; cf. the mirrored
`aux_pd_perturb` precedent, playbook C2/C4). `aux_h_lim_dual` is the dual analogue of
`Lecture05`'s `aux_lim_best`: the coordinatewise limit of dual solutions is a dual
solution — feasibility passes through `aux_h_rel_closed` (continuity), and the limit's
cost-minimality is obtained by a strictly-monotone upward perturbation `y + δ·𝟙 ≻ z`
(consuming `hmono` + `hcont`) whose cost bound is driven to `∑ pₖ yₖ` as `δ → 0`.
-/

/-- *Internal helper, not a book item.* A real sequence converges to `L` once it is
squeezed by a `→ 0` bound on `|uₙ − L|`. -/
lemma aux_h_tendsto_of_le (u : ℕ → ℝ) (L : ℝ) (D : ℕ → ℝ)
    (hD : Tendsto D atTop (𝓝 0)) (hle : ∀ n, |u n - L| ≤ D n) :
    Tendsto u atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  rw [Metric.tendsto_atTop] at hD
  obtain ⟨N, hN⟩ := hD η hη
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  calc |u n - L| ≤ D n := hle n
    _ ≤ |D n| := le_abs_self _
    _ = dist (D n) 0 := by rw [Real.dist_eq, sub_zero]
    _ < η := hN n hn

/-- *Internal helper, not a book item.* Coordinatewise convergence of a bundle
sequence forces the explicit Euclidean distance to the limit to `0`. -/
lemma aux_h_bdist_tendsto_zero {K : ℕ} (a : ℕ → ↥(nonnegOrthant K))
    (aStar : ↥(nonnegOrthant K))
    (ha : ∀ k, Tendsto (fun n => (a n).val k) atTop (𝓝 (aStar.val k))) :
    Tendsto (fun n => Real.sqrt (∑ k, ((a n).val k - aStar.val k) ^ 2)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n => ∑ k, ((a n).val k - aStar.val k) ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => ∑ k : Fin K, ((a n).val k - aStar.val k) ^ 2) atTop
        (𝓝 (∑ _k : Fin K, (0:ℝ))) := by
      apply tendsto_finsetSum
      intro k _
      have hk : Tendsto (fun n => (a n).val k - aStar.val k) atTop (𝓝 0) := by
        have := (ha k).sub (tendsto_const_nhds (x := aStar.val k))
        simpa using this
      simpa using hk.pow 2
    simpa using h0
  have hcomp := (Real.continuous_sqrt.tendsto 0).comp hsum
  simpa only [Function.comp_def, Real.sqrt_zero] using hcomp

/-- *Internal helper, not a book item.* The weak relation `≽` is closed under
coordinatewise limits — the single point where continuity of `≽` is used: if
`aⁿ → aStar`, `bⁿ → bStar` coordinatewise and `aⁿ ≽ bⁿ` for all `n`, then
`aStar ≽ bStar`. -/
lemma aux_h_rel_closed {K : ℕ} (pref : WeakPreference ↥(nonnegOrthant K))
    (hcont : pref.IsContinuous)
    (a b : ℕ → ↥(nonnegOrthant K)) (aStar bStar : ↥(nonnegOrthant K))
    (ha : ∀ k, Tendsto (fun n => (a n).val k) atTop (𝓝 (aStar.val k)))
    (hb : ∀ k, Tendsto (fun n => (b n).val k) atTop (𝓝 (bStar.val k)))
    (hrel : ∀ n, pref.rel (a n) (b n)) :
    pref.rel aStar bStar := by
  by_contra hab
  have hne : aStar ≠ bStar := by rintro rfl; exact hab (pref.refl aStar)
  have hstrict : pref.Strict bStar aStar := by
    rcases pref.complete aStar bStar hne with h | h
    · exact absurd h hab
    · exact ⟨h, hab⟩
  obtain ⟨ε, hε, hball⟩ := hcont bStar aStar hstrict
  have hda := aux_h_bdist_tendsto_zero b bStar hb
  have hdb := aux_h_bdist_tendsto_zero a aStar ha
  have h1 : ∀ᶠ n in atTop, Real.sqrt (∑ k, ((b n).val k - bStar.val k) ^ 2) < ε :=
    hda.eventually (isOpen_Iio.mem_nhds hε)
  have h2 : ∀ᶠ n in atTop, Real.sqrt (∑ k, ((a n).val k - aStar.val k) ^ 2) < ε :=
    hdb.eventually (isOpen_Iio.mem_nhds hε)
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  exact (hball (b n) (a n) ⟨hn1, hn2⟩).2 (hrel n)

/-- *Internal helper, not a book item.* Limit of dual solutions is a dual solution
(the dual analogue of `Lecture05`'s `aux_lim_best`): if each `hⁿ` solves the dual
problem `D(qⁿ, zⁿ)`, the prices/bundles converge coordinatewise to `(p, z)`, and the
`hⁿ` converge coordinatewise to `hStar`, then `hStar` solves `D(p, z)`. Feasibility
passes to the limit via `aux_h_rel_closed`; cost-minimality is delivered by the
strictly-monotone perturbation `y + δ·𝟙 ≻ z` (consuming `hmono` + `hcont`) with
`δ → 0`. -/
lemma aux_h_lim_dual {K : ℕ} (pref : WeakPreference ↥(nonnegOrthant K))
    (hmono : pref.IsMonotone) (hcont : pref.IsContinuous)
    (p : Fin K → ℝ) (hp : ∀ k, 0 < p k) (z : ↥(nonnegOrthant K))
    (qS : ℕ → Fin K → ℝ) (zS : ℕ → ↥(nonnegOrthant K))
    (hqconv : ∀ k, Tendsto (fun n => qS n k) atTop (𝓝 (p k)))
    (hzconv : ∀ k, Tendsto (fun n => (zS n).val k) atTop (𝓝 (z.val k)))
    (hS : ℕ → ↥(nonnegOrthant K)) (hStar : ↥(nonnegOrthant K))
    (hSol : ∀ n, IsDualSolution pref (qS n) (zS n) (hS n))
    (hSconv : ∀ k, Tendsto (fun n => (hS n).val k) atTop (𝓝 (hStar.val k))) :
    IsDualSolution pref p z hStar := by
  refine ⟨?_, ?_⟩
  · -- Feasibility `hStar ≽ z`.
    exact aux_h_rel_closed pref hcont hS zS hStar z hSconv hzconv (fun n => (hSol n).1)
  · -- Cost-minimality: fix a competitor `y ≽ z`.
    intro y hy
    have hyz : pref.rel y z := hy
    -- For every `δ > 0`: `∑ pₖ hStarₖ ≤ ∑ pₖ yₖ + δ·∑ pₖ`.
    have key : ∀ δ : ℝ, 0 < δ →
        (∑ k, p k * hStar.val k) ≤ (∑ k, p k * y.val k) + δ * (∑ k, p k) := by
      intro δ hδ
      set yδ : ↥(nonnegOrthant K) :=
        ⟨fun k => y.val k + δ, fun k => add_nonneg (y.2 k) hδ.le⟩ with hyδdef
      have hval : ∀ k, yδ.val k = y.val k + δ := fun k => rfl
      -- `yδ ≻ y` (strict monotonicity), and `y ≽ z`, so `yδ ≻ z`.
      have hyδy : pref.Strict yδ y :=
        hmono.2 yδ y (fun k => by rw [hval k]; linarith)
      have hyδz : pref.Strict yδ z :=
        ⟨pref.trans _ _ _ hyδy.1 hyz, fun hcza => hyδy.2 (pref.trans _ _ _ hyz hcza)⟩
      obtain ⟨εc, hεc, hball⟩ := hcont yδ z hyδz
      have hzdist := aux_h_bdist_tendsto_zero zS z hzconv
      have hev : ∀ᶠ n in atTop, Real.sqrt (∑ k, ((zS n).val k - z.val k) ^ 2) < εc :=
        hzdist.eventually (isOpen_Iio.mem_nhds hεc)
      -- Eventually `yδ ≽ zⁿ`, so cost-minimality of `hⁿ` applies to `yδ`.
      have hcost : ∀ᶠ n in atTop,
          (∑ k, qS n k * (hS n).val k) ≤ (∑ k, qS n k * yδ.val k) := by
        filter_upwards [hev] with n hn
        have hd1 : Real.sqrt (∑ k, (yδ.val k - yδ.val k) ^ 2) < εc := by
          have hz0 : ∑ k, (yδ.val k - yδ.val k) ^ 2 = 0 :=
            Finset.sum_eq_zero (fun k _ => by ring)
          rw [hz0, Real.sqrt_zero]; exact hεc
        exact (hSol n).2 yδ (hball yδ (zS n) ⟨hd1, hn⟩).1
      -- Take `n → ∞`.
      have hLHS : Tendsto (fun n => ∑ k, qS n k * (hS n).val k) atTop
          (𝓝 (∑ k, p k * hStar.val k)) := by
        apply tendsto_finsetSum
        intro k _
        exact (hqconv k).mul (hSconv k)
      have hRHS : Tendsto (fun n => ∑ k, qS n k * yδ.val k) atTop
          (𝓝 (∑ k, p k * yδ.val k)) := by
        apply tendsto_finsetSum
        intro k _
        exact (hqconv k).mul_const (yδ.val k)
      have hlim : (∑ k, p k * hStar.val k) ≤ (∑ k, p k * yδ.val k) :=
        le_of_tendsto_of_tendsto hLHS hRHS hcost
      have hyδcost : (∑ k, p k * yδ.val k) = (∑ k, p k * y.val k) + δ * (∑ k, p k) := by
        have hstep : ∑ k, p k * yδ.val k = ∑ k, (p k * y.val k + δ * p k) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [hval k]; ring
        rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hyδcost] at hlim
      exact hlim
    -- Drive `δ → 0`.
    by_contra hlt
    rw [not_le] at hlt
    have hsp : 0 ≤ ∑ k, p k := Finset.sum_nonneg (fun k _ => (hp k).le)
    set gap := (∑ k, p k * hStar.val k) - (∑ k, p k * y.val k) with hgap
    have hgappos : 0 < gap := by rw [hgap]; linarith
    have hden : 0 < (∑ k, p k) + 1 := by linarith
    have hk := key (gap / ((∑ k, p k) + 1)) (div_pos hgappos hden)
    have hprod : gap / ((∑ k, p k) + 1) * (∑ k, p k) < gap := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      have hexp : gap * ((∑ k, p k) + 1) = gap * (∑ k, p k) + gap := by ring
      rw [hexp]; linarith
    rw [hgap] at hprod
    linarith

/-- **Property 4 (Hicksian demand is continuous)** (Lecture 6, printed p. 88):
*"h(p, z) and e(p, z) are continuous (verify!)"* — the `h`-part. Under
monotonicity and continuity of `≽`, with the dual problem uniquely solvable at
every `(p, z)` of the domain (`hwd`, the standing well-definedness quantified
over `ℝ^K₊₊ × ℝ^K₊`), the Hicksian demand is jointly continuous in `(p, z)`:
ε–δ with the explicit Euclidean distances (the `L05-C7`
`demand_continuous_of_isContinuous` idiom; joint continuity is the resolution of
the book's unspecified variables — see the section docstring). The book gives no
proof ("verify!"). -/
theorem hicksianDemand_continuous_of_isContinuous {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K))
    (hmono : pref.IsMonotone) (hcont : pref.IsContinuous)
    (hwd : ∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∀ z : ↥(nonnegOrthant K),
      ∃! x, IsDualSolution pref p z x) :
    ∀ p : Fin K → ℝ, ∀ (hp : ∀ k, 0 < p k), ∀ z : ↥(nonnegOrthant K),
      ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ p' : Fin K → ℝ, ∀ (hp' : ∀ k, 0 < p' k), ∀ z' : ↥(nonnegOrthant K),
            Real.sqrt ((∑ k, (p' k - p k) ^ 2) + (∑ k, (z'.val k - z.val k) ^ 2)) < δ →
            Real.sqrt (∑ k, ((hicksianDemand pref p' z' (hwd p' hp' z')).val k -
              (hicksianDemand pref p z (hwd p hp z)).val k) ^ 2) < ε := by
  intro p hp z ε hε
  rcases isEmpty_or_nonempty (Fin K) with hemp | hne
  · -- `K = 0`: the demand-difference sum is empty, so its root is `0 < ε`.
    refine ⟨1, one_pos, fun p' hp' z' _ => ?_⟩
    have h0 : ∑ k, ((hicksianDemand pref p' z' (hwd p' hp' z')).val k
        - (hicksianDemand pref p z (hwd p hp z)).val k) ^ 2 = 0 :=
      Finset.sum_eq_zero (fun k _ => hemp.elim k)
    rw [h0, Real.sqrt_zero]; exact hε
  · haveI := hne
    by_contra hcon
    push Not at hcon
    -- Sequences realizing the failure at radii `1/(n+1)`.
    choose pS hpS zS hDS hεS using
      (fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity))
    set hstar := hicksianDemand pref p z (hwd p hp z) with hstar_def
    -- Price/bundle convergence to `(p, z)`.
    have hDto0 : Tendsto (fun n => Real.sqrt
        ((∑ k, (pS n k - p k) ^ 2) + (∑ k, ((zS n).val k - z.val k) ^ 2))) atTop (𝓝 0) :=
      squeeze_zero (fun n => Real.sqrt_nonneg _) (fun n => (hDS n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hpconv : ∀ k, Tendsto (fun n => pS n k) atTop (𝓝 (p k)) := by
      intro k
      refine aux_h_tendsto_of_le _ _ _ hDto0 (fun n => ?_)
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      calc (pS n k - p k) ^ 2
          ≤ ∑ j, (pS n j - p j) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (pS n j - p j)) (Finset.mem_univ k)
        _ ≤ (∑ j, (pS n j - p j) ^ 2) + (∑ j, ((zS n).val j - z.val j) ^ 2) :=
            le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => sq_nonneg _))
    have hzconv : ∀ k, Tendsto (fun n => (zS n).val k) atTop (𝓝 (z.val k)) := by
      intro k
      refine aux_h_tendsto_of_le _ _ _ hDto0 (fun n => ?_)
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      calc ((zS n).val k - z.val k) ^ 2
          ≤ ∑ j, ((zS n).val j - z.val j) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg ((zS n).val j - z.val j)) (Finset.mem_univ k)
        _ ≤ (∑ j, (pS n j - p j) ^ 2) + (∑ j, ((zS n).val j - z.val j) ^ 2) :=
            le_add_of_nonneg_left (Finset.sum_nonneg (fun j _ => sq_nonneg _))
    -- A fixed compact box eventually holding the Hicksian sequence.
    have hMnonneg : 0 ≤ ∑ i, p i * z.val i :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hp i).le (z.2 i))
    set M : ℝ := ∑ i, p i * z.val i with hM_def
    set C : ℝ := ∑ j, (M + 1) / (p j / 2) with hC_def
    set Sbox : Set ↥(nonnegOrthant K) := {x | ∀ k, x.val k ≤ C} with hSbox_def
    have hScompact : IsCompact Sbox := by
      rw [Subtype.isCompact_iff]
      have himg : Subtype.val '' Sbox = Set.univ.pi (fun _ : Fin K => Set.Icc (0 : ℝ) C) := by
        ext v
        simp only [hSbox_def, Set.mem_image, Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_Icc]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact fun k => ⟨x.2 k, hx k⟩
        · intro hv; exact ⟨⟨v, fun k => (hv k).1⟩, fun k => (hv k).2, rfl⟩
      rw [himg]
      exact isCompact_univ_pi (fun _ => isCompact_Icc)
    have hcostconv : Tendsto (fun n => ∑ j, pS n j * (zS n).val j) atTop (𝓝 M) := by
      rw [hM_def]
      apply tendsto_finsetSum
      intro j _
      exact (hpconv j).mul (hzconv j)
    have hxtail : ∀ᶠ n in atTop,
        hicksianDemand pref (pS n) (zS n) (hwd (pS n) (hpS n) (zS n)) ∈ Sbox := by
      have hcoord : ∀ k, ∀ᶠ n in atTop,
          (hicksianDemand pref (pS n) (zS n) (hwd (pS n) (hpS n) (zS n))).val k ≤ C := by
        intro k
        have hcost1 : ∀ᶠ n in atTop, ∑ j, pS n j * (zS n).val j < M + 1 :=
          hcostconv.eventually (isOpen_Iio.mem_nhds (by linarith : M < M + 1))
        have hp2 : ∀ᶠ n in atTop, p k / 2 < pS n k :=
          (hpconv k).eventually (isOpen_Ioi.mem_nhds (by linarith [hp k] : p k / 2 < p k))
        filter_upwards [hcost1, hp2] with n hn1 hn2
        -- `zⁿ ≽ zⁿ` is feasible in `D(pⁿ, zⁿ)`, so cost-minimality bounds `∑ pⁿ hⁿ`.
        have hmincost : ∑ j, pS n j
            * (hicksianDemand pref (pS n) (zS n) (hwd (pS n) (hpS n) (zS n))).val j
            ≤ ∑ j, pS n j * (zS n).val j :=
          (hicksianDemand_isDualSolution pref (pS n) (zS n)
            (hwd (pS n) (hpS n) (zS n))).2 (zS n) (pref.refl (zS n))
        have hnn : 0 ≤ (hicksianDemand pref (pS n) (zS n)
            (hwd (pS n) (hpS n) (zS n))).val k :=
          (hicksianDemand pref (pS n) (zS n) (hwd (pS n) (hpS n) (zS n))).2 k
        have hterm : pS n k
            * (hicksianDemand pref (pS n) (zS n) (hwd (pS n) (hpS n) (zS n))).val k
            ≤ ∑ j, pS n j
              * (hicksianDemand pref (pS n) (zS n) (hwd (pS n) (hpS n) (zS n))).val j :=
          Finset.single_le_sum (fun j _ => mul_nonneg (hpS n j).le
            ((hicksianDemand pref (pS n) (zS n) (hwd (pS n) (hpS n) (zS n))).2 j))
            (Finset.mem_univ k)
        have hp2pos : 0 < p k / 2 := by linarith [hp k]
        have hchain : (p k / 2)
            * (hicksianDemand pref (pS n) (zS n) (hwd (pS n) (hpS n) (zS n))).val k < M + 1 := by
          calc (p k / 2)
              * (hicksianDemand pref (pS n) (zS n) (hwd (pS n) (hpS n) (zS n))).val k
              ≤ pS n k
                * (hicksianDemand pref (pS n) (zS n) (hwd (pS n) (hpS n) (zS n))).val k :=
                mul_le_mul_of_nonneg_right hn2.le hnn
            _ ≤ ∑ j, pS n j
                * (hicksianDemand pref (pS n) (zS n) (hwd (pS n) (hpS n) (zS n))).val j := hterm
            _ ≤ ∑ j, pS n j * (zS n).val j := hmincost
            _ < M + 1 := hn1
        have hval_lt : (hicksianDemand pref (pS n) (zS n)
            (hwd (pS n) (hpS n) (zS n))).val k < (M + 1) / (p k / 2) := by
          rw [lt_div_iff₀ hp2pos]; linarith [hchain]
        have hle_C : (M + 1) / (p k / 2) ≤ C := by
          rw [hC_def]
          exact Finset.single_le_sum
            (fun j _ => div_nonneg (by linarith : (0:ℝ) ≤ M + 1)
              (by linarith [hp j] : (0:ℝ) ≤ p j / 2))
            (Finset.mem_univ k)
        exact le_of_lt (lt_of_lt_of_le hval_lt hle_C)
      have hall : ∀ᶠ n in atTop, ∀ k ∈ (Finset.univ : Finset (Fin K)),
          (hicksianDemand pref (pS n) (zS n) (hwd (pS n) (hpS n) (zS n))).val k ≤ C :=
        (Finset.eventually_all Finset.univ).mpr (fun k _ => hcoord k)
      filter_upwards [hall] with n hn
      change ∀ k,
        (hicksianDemand pref (pS n) (zS n) (hwd (pS n) (hpS n) (zS n))).val k ≤ C
      exact fun k => hn k (Finset.mem_univ k)
    -- Convergent subsequence `h^{φ j} → xhat`.
    obtain ⟨xhat, -, φ, hφmono, hsub⟩ := hScompact.tendsto_subseq' hxtail.frequently
    have hxsub : ∀ k, Tendsto (fun j =>
        (hicksianDemand pref (pS (φ j)) (zS (φ j))
          (hwd (pS (φ j)) (hpS (φ j)) (zS (φ j)))).val k)
        atTop (𝓝 (xhat.val k)) := by
      have hval : Tendsto (fun j =>
          (hicksianDemand pref (pS (φ j)) (zS (φ j))
            (hwd (pS (φ j)) (hpS (φ j)) (zS (φ j)))).val)
          atTop (𝓝 xhat.val) :=
        (continuous_subtype_val.tendsto xhat).comp hsub
      exact fun k => tendsto_pi_nhds.mp hval k
    -- The limit solves `D(p, z)`, hence equals `h(p, z)` by uniqueness.
    have hsol : IsDualSolution pref p z xhat :=
      aux_h_lim_dual pref hmono hcont p hp z
        (fun j => pS (φ j)) (fun j => zS (φ j))
        (fun k => (hpconv k).comp hφmono.tendsto_atTop)
        (fun k => (hzconv k).comp hφmono.tendsto_atTop)
        (fun j => hicksianDemand pref (pS (φ j)) (zS (φ j))
          (hwd (pS (φ j)) (hpS (φ j)) (zS (φ j))))
        xhat
        (fun j => hicksianDemand_isDualSolution pref (pS (φ j)) (zS (φ j))
          (hwd (pS (φ j)) (hpS (φ j)) (zS (φ j))))
        hxsub
    have hxhat_eq : xhat = hstar := hicksianDemand_unique pref p z (hwd p hp z) hsol
    -- The subsequence stays `≥ ε` from `h(p, z)` — contradiction with `xhat = h(p, z)`.
    have hbd : Tendsto (fun j => Real.sqrt (∑ k,
        ((hicksianDemand pref (pS (φ j)) (zS (φ j))
          (hwd (pS (φ j)) (hpS (φ j)) (zS (φ j)))).val k - hstar.val k) ^ 2)) atTop (𝓝 0) := by
      apply aux_h_bdist_tendsto_zero (fun j =>
        hicksianDemand pref (pS (φ j)) (zS (φ j)) (hwd (pS (φ j)) (hpS (φ j)) (zS (φ j)))) hstar
      intro k
      rw [← hxhat_eq]
      exact hxsub k
    obtain ⟨j, hj⟩ := (hbd.eventually (isOpen_Iio.mem_nhds hε)).exists
    exact absurd (hεS (φ j)) (not_le.mpr hj)

/-- **Property 4 (the expenditure function is continuous)** (Lecture 6, printed
p. 88): *"h(p, z) and e(p, z) are continuous (verify!)"* — the `e`-part. Same
hypotheses and same joint-`(p, z)` ε–δ reading as
`hicksianDemand_continuous_of_isContinuous`, with the real-valued conclusion
`|e(p′, z′) − e(p, z)| < ε`. -/
theorem expenditure_continuous_of_isContinuous {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K))
    (hmono : pref.IsMonotone) (hcont : pref.IsContinuous)
    (hwd : ∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∀ z : ↥(nonnegOrthant K),
      ∃! x, IsDualSolution pref p z x) :
    ∀ p : Fin K → ℝ, ∀ (hp : ∀ k, 0 < p k), ∀ z : ↥(nonnegOrthant K),
      ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ p' : Fin K → ℝ, ∀ (hp' : ∀ k, 0 < p' k), ∀ z' : ↥(nonnegOrthant K),
            Real.sqrt ((∑ k, (p' k - p k) ^ 2) + (∑ k, (z'.val k - z.val k) ^ 2)) < δ →
            |expenditure pref p' z' (hwd p' hp' z') -
              expenditure pref p z (hwd p hp z)| < ε := by
  intro p hp z ε hε
  by_contra hcon
  push Not at hcon
  -- Sequences realizing the failure at radii `1/(n+1)`.
  choose pS hpS zS hDS hεS using
    (fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity))
  have hDto0 : Tendsto (fun n => Real.sqrt
      ((∑ k, (pS n k - p k) ^ 2) + (∑ k, ((zS n).val k - z.val k) ^ 2))) atTop (𝓝 0) :=
    squeeze_zero (fun n => Real.sqrt_nonneg _) (fun n => (hDS n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hpconv : ∀ k, Tendsto (fun n => pS n k) atTop (𝓝 (p k)) := by
    intro k
    refine aux_h_tendsto_of_le _ _ _ hDto0 (fun n => ?_)
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    calc (pS n k - p k) ^ 2
        ≤ ∑ j, (pS n j - p j) ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (pS n j - p j)) (Finset.mem_univ k)
      _ ≤ (∑ j, (pS n j - p j) ^ 2) + (∑ j, ((zS n).val j - z.val j) ^ 2) :=
          le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => sq_nonneg _))
  -- The Hicksian bundles converge to `h(p, z)`, from property 4 for `h`
  -- (`hicksianDemand_continuous_of_isContinuous`).
  have hrconv : Tendsto (fun n => Real.sqrt (∑ k,
      ((hicksianDemand pref (pS n) (zS n) (hwd (pS n) (hpS n) (zS n))).val k
        - (hicksianDemand pref p z (hwd p hp z)).val k) ^ 2)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨δ', hδ'pos, hδ'⟩ :=
      hicksianDemand_continuous_of_isContinuous pref hmono hcont hwd p hp z η hη
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hDto0) δ' hδ'pos
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hDn : Real.sqrt ((∑ k, (pS n k - p k) ^ 2)
        + (∑ k, ((zS n).val k - z.val k) ^ 2)) < δ' := by
      have hh := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hh
      exact hh
    exact hδ' (pS n) (hpS n) (zS n) hDn
  have hAconv : ∀ k, Tendsto (fun n =>
      (hicksianDemand pref (pS n) (zS n) (hwd (pS n) (hpS n) (zS n))).val k) atTop
      (𝓝 ((hicksianDemand pref p z (hwd p hp z)).val k)) := by
    intro k
    refine aux_h_tendsto_of_le _ _ _ hrconv (fun n => ?_)
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    exact Finset.single_le_sum
      (fun j _ => sq_nonneg ((hicksianDemand pref (pS n) (zS n) (hwd (pS n) (hpS n) (zS n))).val j
        - (hicksianDemand pref p z (hwd p hp z)).val j))
      (Finset.mem_univ k)
  -- Hence `e(pⁿ, zⁿ) = ∑ pⁿₖ hⁿₖ → ∑ pₖ h(p,z)ₖ = e(p, z)`.
  have heconv : Tendsto (fun n => ∑ k, pS n k
      * (hicksianDemand pref (pS n) (zS n) (hwd (pS n) (hpS n) (zS n))).val k) atTop
      (𝓝 (∑ k, p k * (hicksianDemand pref p z (hwd p hp z)).val k)) := by
    apply tendsto_finsetSum
    intro k _
    exact (hpconv k).mul (hAconv k)
  have hediff0 : Tendsto (fun n =>
      (∑ k, pS n k * (hicksianDemand pref (pS n) (zS n) (hwd (pS n) (hpS n) (zS n))).val k)
        - (∑ k, p k * (hicksianDemand pref p z (hwd p hp z)).val k)) atTop (𝓝 0) := by
    have h := heconv.sub (tendsto_const_nhds
      (x := ∑ k, p k * (hicksianDemand pref p z (hwd p hp z)).val k))
    simpa using h
  have habs : Tendsto (fun n =>
      |(∑ k, pS n k * (hicksianDemand pref (pS n) (zS n) (hwd (pS n) (hpS n) (zS n))).val k)
        - (∑ k, p k * (hicksianDemand pref p z (hwd p hp z)).val k)|) atTop (𝓝 0) := by
    simpa using hediff0.abs
  obtain ⟨n, hn⟩ := (habs.eventually (isOpen_Iio.mem_nhds hε)).exists
  refine absurd (hεS n) (not_le.mpr ?_)
  exact hn

/-- **Property 5 — the expenditure function is concave in prices** (Lecture 6,
printed p. 88): *"The expenditure function is concave in p: …
e(λp¹ + (1 − λ)p², z) = (λp¹ + (1 − λ)p²)·x ≥ λe(p¹, z) + (1 − λ)e(p², z)"* —
for every bundle `z`, price vectors `p¹, p²` (positive, the standing domain),
and `λ ∈ [0, 1]` (the inferred range of the unquantified `λ`; see the section
docstring), the concavity inequality holds at the combination
`λp¹ + (1 − λ)p²`. Written as the explicit inequality at the combined point
(the `L06-C4` property-4 / `budgetIndirectPreference_quasiconvex` idiom) rather
than Mathlib's `ConcaveOn`, whose first conjunct (convexity of the domain set)
the book's property does not assert. The combination's positivity is entailed,
not premised; the three `hwd` data are the standing well-definedness at the
three dual problems the inequality mentions. No classical assumption on `≽` is
consumed (the book's proof uses property 2a at `p¹` and `p²`). -/
theorem expenditure_concave {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K)) (z : ↥(nonnegOrthant K))
    (p1 : Fin K → ℝ) (hp1 : ∀ k, 0 < p1 k) (p2 : Fin K → ℝ) (hp2 : ∀ k, 0 < p2 k)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hwd1 : ∃! x, IsDualSolution pref p1 z x)
    (hwd2 : ∃! x, IsDualSolution pref p2 z x)
    (hwdc : ∃! x, IsDualSolution pref (fun k => lam * p1 k + (1 - lam) * p2 k) z x) :
    expenditure pref (fun k => lam * p1 k + (1 - lam) * p2 k) z hwdc ≥
      lam * expenditure pref p1 z hwd1 + (1 - lam) * expenditure pref p2 z hwd2 := by
  -- The combined price `λp¹ + (1−λ)p²` is a positive price vector.
  have hcomb : ∀ k, 0 < lam * p1 k + (1 - lam) * p2 k := by
    intro k
    have h2 : 0 ≤ (1 - lam) * p2 k := mul_nonneg (by linarith) (hp2 k).le
    rcases le_or_gt lam 0 with hl | hl
    · have hlz : lam = 0 := le_antisymm hl hlam0
      rw [hlz]; linarith [hp2 k]
    · have : 0 < lam * p1 k := mul_pos hl (hp1 k)
      linarith
  -- Property 2a: the combined Hicksian bundle `x := h(comb, z)` is feasible in `D(p¹,z)`
  -- and `D(p²,z)`, so `∑ p¹ₖ xₖ ≥ e(p¹, z)` and `∑ p²ₖ xₖ ≥ e(p², z)`.
  have hA1 := expenditure_le_cost_hicksianDemand pref z p1 hp1
    (fun k => lam * p1 k + (1 - lam) * p2 k) hcomb hwd1 hwdc
  have hA2 := expenditure_le_cost_hicksianDemand pref z p2 hp2
    (fun k => lam * p1 k + (1 - lam) * p2 k) hcomb hwd2 hwdc
  -- Split `e(comb, z) = ∑ (λp¹ₖ+(1−λ)p²ₖ) xₖ = λ ∑ p¹ₖ xₖ + (1−λ) ∑ p²ₖ xₖ`.
  have hdecomp : expenditure pref (fun k => lam * p1 k + (1 - lam) * p2 k) z hwdc
      = lam * (∑ k, p1 k * (hicksianDemand pref
            (fun k => lam * p1 k + (1 - lam) * p2 k) z hwdc).val k)
        + (1 - lam) * (∑ k, p2 k * (hicksianDemand pref
            (fun k => lam * p1 k + (1 - lam) * p2 k) z hwdc).val k) := by
    have hbase : (∑ k, (lam * p1 k + (1 - lam) * p2 k) *
          (hicksianDemand pref (fun k => lam * p1 k + (1 - lam) * p2 k) z hwdc).val k)
        = lam * (∑ k, p1 k * (hicksianDemand pref
              (fun k => lam * p1 k + (1 - lam) * p2 k) z hwdc).val k)
          + (1 - lam) * (∑ k, p2 k * (hicksianDemand pref
              (fun k => lam * p1 k + (1 - lam) * p2 k) z hwdc).val k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    exact hbase
  rw [ge_iff_le, hdecomp]
  have h1 : lam * expenditure pref p1 z hwd1
      ≤ lam * (∑ k, p1 k * (hicksianDemand pref
          (fun k => lam * p1 k + (1 - lam) * p2 k) z hwdc).val k) :=
    mul_le_mul_of_nonneg_left hA1 hlam0
  have h2 : (1 - lam) * expenditure pref p2 z hwd2
      ≤ (1 - lam) * (∑ k, p2 k * (hicksianDemand pref
          (fun k => lam * p1 k + (1 - lam) * p2 k) z hwdc).val k) :=
    mul_le_mul_of_nonneg_left hA2 (by linarith)
  linarith

/-- **Property 6 — the Dual of Roy's Identity** (Lecture 6, printed p. 88):
*"Let H = {(p, e) | e = p·h(p*, z)}. H is a tangent to the graph of the
expenditure function at p* since: (i) (p*, e(p*, z)) is in H and
(ii) p·h(p*, z) ≥ p·h(p, z) for all p."*

"Tangent" is rendered as exactly the two facts the book asserts and proves (the
`roy_hyperplane_supporting` / `L06-CL1` reading of the Part-I "tangent" claim;
no differentiability is claimed), with `H`'s membership condition unfolded:

* **(i)** `e(p*, z) = ∑ₖ p*ₖ·hₖ(p*, z)` — the hyperplane passes through the
  graph of `e(·, z)` at `p*` (the book's "immediate" fact, `e`'s own defining
  equation); and
* **(ii)** for every positive price vector `p`,
  `∑ₖ pₖ·hₖ(p*, z) ≥ e(p, z)` — the hyperplane's height at `p` (the linear
  function `p ↦ p·h(p*, z)`) weakly dominates the graph of the expenditure
  function everywhere (property 2a read with the two price roles fixed, via
  `e(p, z) = p·h(p, z)`).

`hwd` is the standing well-definedness quantified over the positive price
domain, which conjunct (ii)'s universal ranges over. No classical assumption on
`≽` is consumed. -/
theorem expenditure_hyperplane_supporting {K : ℕ}
    (pref : WeakPreference ↥(nonnegOrthant K)) (z : ↥(nonnegOrthant K))
    (pstar : Fin K → ℝ) (hpstar : ∀ k, 0 < pstar k)
    (hwd : ∀ p : Fin K → ℝ, (∀ k, 0 < p k) → ∃! x, IsDualSolution pref p z x) :
    (expenditure pref pstar z (hwd pstar hpstar) =
      ∑ k, pstar k * (hicksianDemand pref pstar z (hwd pstar hpstar)).val k) ∧
    (∀ p : Fin K → ℝ, ∀ (hp : ∀ k, 0 < p k),
      ∑ k, p k * (hicksianDemand pref pstar z (hwd pstar hpstar)).val k ≥
        expenditure pref p z (hwd p hp)) := by
  refine ⟨rfl, ?_⟩
  -- (i) is `e`'s defining equation (`rfl`); (ii) is property 2a with roles `p, p*`.
  intro p hp
  exact expenditure_le_cost_hicksianDemand pref z p hp pstar hpstar (hwd p hp) (hwd pstar hpstar)

end Rubinstein.Lecture06
