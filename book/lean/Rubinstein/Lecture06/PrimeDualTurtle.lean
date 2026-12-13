/-
Lecture 6 — The "Prime and Dual" Turtle ("More Economic Agents", Part II,
§ "A Dual Consumer", subsection *A "Prime and Dual" Turtle*).

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition).

This file formalizes the motivating duality that opens Part II — the "prime and
dual turtle":

* **page 86 (PDF p. 96), § "A Dual Consumer", subsection *A "Prime and Dual"
  Turtle*** — for a strictly increasing, continuous distance-versus-time function
  `M`, the statement "the maximal distance travellable in time `t` is `x`" is
  equivalent to "the minimal time to travel distance `x` is `t`"
  (`maxDistance_eq_iff_isLeast_time`).

This is the conceptual template ("prime" ↔ "dual") for the two consumer problems
`P(p, w)` and `D(p, z)` that follow it in Part II; it is a self-contained real-
analysis fact and depends on no earlier Lecture-6 item.

Import narrowly (CLAUDE.md §3.4): the result is a pure statement about a real
function of a real argument — it reuses only Mathlib's `StrictMono`, `Continuous`,
and `IsLeast`, and the order/topology of `ℝ`. It reuses **no** Rubinstein
definition, so it imports no earlier project module. `Mathlib.Order.Bounds.Basic`
supplies `IsLeast`; `Mathlib.Topology.Instances.Real.Lemmas` supplies the order and
topology of `ℝ` (so `Continuous (M : ℝ → ℝ)` is meaningful); and
`Mathlib.Topology.Order.IntermediateValue` supplies the order-continuity / IVT
infrastructure the continuity direction relies on.
-/
import Mathlib.Order.Bounds.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

namespace Rubinstein.Lecture06

/-!
## The "Prime and Dual" Turtle
### (Lecture 6, p. 86 — Part II, § "A Dual Consumer", subsection *A "Prime and Dual" Turtle*)

*"Let `M(t)` be the maximal distance the turtle can travel in time `t` and assume
that `M` is strictly increasing and continuous. Then, the statement 'the maximal
distance a turtle can travel in `t*` units of time is `x*`' is equivalent to the
statement 'the minimal time it takes a turtle to travel the distance `x*` is `t*`'."*

The book's own gloss, stated inside the proof, pins down the auxiliary predicate:
*"the turtle can cover the distance `x*` in `t` … (that is `M(t) ≥ x*`)"*. So "the
set of times sufficient to cover distance `x`" is `{s | x ≤ M s}`, and "the minimal
time to travel `x`" is the least element of that set. The two book statements
become:

* **(1)** "the maximal distance travellable in time `t` is `x`" — `M t = x`;
* **(2)** "the minimal time to travel distance `x` is `t`" —
  `IsLeast {s | x ≤ M s} t`, i.e. `x ≤ M t` and `t ≤ s` for every `s` with
  `x ≤ M s`.

### Modeling decisions

**Domain of `M` is `ℝ` (the resolution of the boundary subtlety).** The book never
names where `M` is defined. The naive equivalence, universally quantified over
`(t, x)`, is in fact **false** on the physical time domain `[0, ∞)`: with
`M t = t + 5` and `x = 3`, the least *nonnegative* time with `M t ≥ 3` is the
boundary `t = 0` (there is no earlier time), so statement (2) holds there, yet
`M 0 = 5 ≠ 3`, so statement (1) fails. The break is exactly the book's continuity
step ("by continuity the turtle is already beyond `x*` at some `t < t*`"), which
silently assumes a time to the left of `t*` exists. Modeling `M : ℝ → ℝ` removes
this artifact: every real time has room to its left, so the book's argument goes
through verbatim and the equivalence holds for **all** `(t, x)` under **exactly**
the book's two hypotheses — strict monotonicity and continuity — with no extra
range/interiority side condition on `x` or `t`. (For the `M t = t + 5`, `x = 3`
example on `ℝ` the least sufficient time is `t = -2`, where `M(-2) = 3`, and both
statements agree.) This domain choice is the ambient type, not a hypothesis on the
caller, and adds nothing to the book's premises.

**Each direction uses exactly one hypothesis, matching the book's split into the
two "hidden assumptions".** (1) ⟹ (2) is the strict-monotonicity direction (if some
`s < t` already reached `x`, strict monotonicity would push `M t` strictly above
`x`); (2) ⟹ (1) is the continuity direction (if `M t` strictly exceeded `x`,
continuity would put an earlier time already at/above `x`). Both hypotheses are
genuinely needed: dropping continuity breaks (2) ⟹ (1) (a strictly increasing step
function has `IsLeast {s | x ≤ M s} t` with `M t ≠ x` at a jump), and dropping
strict monotonicity to mere monotonicity breaks (1) ⟹ (2) (a constant `M` makes the
sufficient-time set have no least element).

**"Minimal time" rendered by `IsLeast`, not a presupposed `min`.** `IsLeast S t`
asserts `t` *is* the least element of `S`; it presupposes no prior existence claim
(if `S` has no least element, `IsLeast S t` is simply false for every `t`), which is
why it captures "the minimal time … is `t`" without smuggling in an existence
side-fact. Unfolded, `IsLeast {s | x ≤ M s} t` is exactly the book's reading
`x ≤ M t ∧ (∀ s, x ≤ M s → t ≤ s)`.
-/

/-- **The "Prime and Dual" Turtle** (Lecture 6, p. 86). For a strictly increasing,
continuous distance-versus-time function `M : ℝ → ℝ`, the two turtle statements are
equivalent: "the maximal distance travellable in time `t` is `x`" (`M t = x`) holds
iff "`t` is the minimal time sufficient to travel distance `x`"
(`IsLeast {s | x ≤ M s} t`).

The forward direction rests on strict monotonicity, the backward direction on
continuity (with the real domain furnishing the "time to the left of `t`" that the
book's continuity argument tacitly uses). See the section docstring above for the
modeling of the domain and of "minimal time". -/
theorem maxDistance_eq_iff_isLeast_time
    (M : ℝ → ℝ) (hmono : StrictMono M) (hcont : Continuous M)
    (t x : ℝ) :
    M t = x ↔ IsLeast {s : ℝ | x ≤ M s} t := by
  constructor
  · -- (1) ⟹ (2): the strict-monotonicity direction.
    intro hMt
    refine ⟨hMt.ge, ?_⟩
    -- `t` is a lower bound of `{s | x ≤ M s}`: if some `s < t` already reached `x`,
    -- strict monotonicity would push `M t = x` strictly above `x`.
    intro s hs
    by_contra hlt
    have hst : s < t := not_le.mp hlt
    have hlt' : M s < M t := hmono hst
    rw [hMt] at hlt'
    exact absurd hs (not_le.mpr hlt')
  · -- (2) ⟹ (1): the continuity direction.
    rintro ⟨hmem, hlb⟩
    -- `hmem : x ≤ M t`, `hlb : ∀ s, x ≤ M s → t ≤ s`; close via `le_antisymm`.
    refine le_antisymm ?_ hmem
    -- `M t ≤ x` via the left-neighbourhood limit: `M` restricted to `𝓝[<] t`
    -- tends to `M t`, and stays `≤ x` on that filter, so its limit `M t ≤ x`.
    have htend : Filter.Tendsto M (nhdsWithin t (Set.Iio t)) (nhds (M t)) :=
      (hcont.tendsto t).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    -- `hs : s ∈ Set.Iio t`, i.e. `s < t`; if `x ≤ M s` then `hlb` forces `t ≤ s`.
    have hst : s < t := hs
    by_contra hnle
    exact absurd (hlb (not_le.mp hnle).le) (not_le.mpr hst)

end Rubinstein.Lecture06
