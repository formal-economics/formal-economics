/-
Lecture 8 — Risk Aversion: the doctrine of consequentialism, invariance to
wealth (constant absolute risk aversion), and the characterization of the
representing utility as exponential or linear.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition). Lecture 8, sections *The Doctrine of Consequentialism*
and *Invariance to Wealth* (printed pp. 121–122, PDF pp. 131–132); the Claim
stated printed p. 122 (PDF p. 132), proof printed pp. 122–123 (PDF pp. 132–133).

This file formalizes:

* the **wealth-shifted lottery** `w + p` — the lottery awarding `w + x` with
  probability `p(x)` (printed p. 121) — `Lottery.shift`;
* **invariance to wealth** / **constant absolute risk aversion** — the induced
  preference `≽_w` is independent of `w` (printed p. 121) —
  `WeakPreference.InvariantToWealth`;
* **monotonicity in money** of a preference — `a > b` implies `[a] ≻ [b]`
  (printed p. 113) — `WeakPreference.MonotonicInMoney`;
* the **Claim** (printed p. 122): a preference on `L(ℝ)` represented by `Eu`
  that is monotonic, risk averse, and invariant to wealth has an exponential or
  linear representing utility — `WeakPreference.utility_exponential_or_linear`
  (ledger `L08-C4`), for the prize space `Z = ℝ` (see the next section);
* the **wealth-shifted lottery over a general prize space** —
  `Lottery.ShiftAdmissible` and `Lottery.shiftAt` — the vocabulary in which ledger
  `L08-C4-refute` states the Claim without that condition.

It is a separate concept file from `RiskAversion.lean` (risk attitude of a
single preference) and `MoreRiskAverse.lean` (the comparative relation): the
wealth-shift construction, invariance to wealth, and the CARA characterization
are the book's own next sections and a distinct concept, and this item alone
needs `Real.exp` for the conclusion's exponential form (CLAUDE.md §2.3, §3.1 —
grow on demand).

### The prize space is all of `ℝ` — the condition of the Claim's own printed proof

`utility_exponential_or_linear` takes the prize space to be all of `ℝ`, rendered as
the carrier `Lottery (Set.univ : Set ℝ)`. The Claim's own sentence names no prize space;
its printed proof, for an arbitrary `Δ > 0`, confines the prize space to the `Δ`-grid
`{nΔ | n an integer}` (printed p. 122, the sentence transcribed at ledger `L08-C4`'s
carrier row), and a set of reals contains that grid for every `Δ > 0` exactly when it
is `ℝ` — a real `x ≠ 0` lies in the grid of step `|x|`, and `0` in every grid. Without
the condition the statement is false:
`Rubinstein.Lecture08.utility_exponential_or_linear_on_prize_space_is_false` (ledger
`L08-C4-refute`).

Imports (narrow, CLAUDE.md §3.4): `Rubinstein.Lecture08.RiskAversion` supplies
the lottery space `L(Z)`, the degenerate lottery `[x]`, the expectation `E`, the
expected-utility functional `Eu`, `WeakPreference.RiskAverse`, and — transitively
— Lecture 1's `WeakPreference` and Lecture 2's `Represents`;
`Rubinstein.Lecture01.Indifference` supplies the strict relation `≻`
(`WeakPreference.Strict`, the Summary-p. 9 asymmetric part of `≽`) used by
monotonicity in money; `Mathlib.Analysis.SpecialFunctions.Exp` supplies
`Real.exp`, the conclusion's exponential form, and — transitively — `ℝ`'s own
topology (structure on the concrete type `ℝ`, no instance on any free carrier);
and `Mathlib.Analysis.SpecialFunctions.Log.Basic` supplies `Real.log`, the
inverse of `Real.exp` (`Real.exp_log`) with its algebraic API —
used to linearize the multiplicative relation the grid equation yields in the
bounded case (`(S − u(x+Δ))·(S − u 0) = (S − u x)·(S − u Δ)`, so that
`x ↦ log(S − u x) − log(S − u 0)` is additive), which is how the exponential
form is reached. Like `Real.exp` these bricks land on the concrete type `ℝ`,
adding no instance to any free carrier.
-/

import Rubinstein.Lecture08.RiskAversion
import Rubinstein.Lecture01.Indifference
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Rubinstein.Lecture08

open Rubinstein.Lecture01 Rubinstein.Lecture02

/-!
## The wealth-shifted lottery `w + p` (Lecture 8, printed p. 121)

> *"… `w + p` is the lottery that awards a prize `w + x` with probability
> `p(x)`."* (printed p. 121)

The shift `p.shift w` is the lottery `w + p`. Its probability at a prize `y` is
`p(y − w)` (the prize `y = w + x` inherits the probability `p(x) = p(y − w)`).
Because the prize space is all of `ℝ` (see the file header), the shifted lottery
is again a lottery over the same space: its support is the `w`-translate of
`p`'s support (finite, and trivially inside `ℝ`), and its total probability is
`p`'s total, `1` (translation-invariance of the finite-support sum). No new
condition on `p` is needed — `shift` is a total operation on `L(ℝ)`.
-/

/-- The **wealth-shifted lottery** `w + p` (Lecture 8, printed p. 121): the
lottery over `ℝ` awarding the prize `w + x` with probability `p(x)` —
equivalently, `(p.shift w)(y) = p(y − w)`. Total by construction: the support
is the `w`-translate of `p`'s (finite), and the total probability is preserved
by translation-invariance of `∑ᶠ`. -/
noncomputable def Lottery.shift (p : Lottery (Set.univ : Set ℝ)) (w : ℝ) :
    Lottery (Set.univ : Set ℝ) where
  prob := fun y => p.prob (y - w)
  nonneg := fun y => p.nonneg (y - w)
  support_subset := fun y _ => Set.mem_univ y
  finite_support := by
    change (Function.support (p.prob ∘ (fun y => y - w))).Finite
    rw [Function.support_comp_eq_preimage]
    exact p.finite_support.preimage sub_left_injective.injOn
  total_one := (finsum_comp_equiv (Equiv.subRight w)).trans p.total_one

/-!
## Invariance to wealth / constant absolute risk aversion (Lecture 8, p. 121)

By the *doctrine of consequentialism* (printed p. 121), an agent's preference
`≽_w` over lotteries interpreted as *changes* in wealth, starting from wealth
`w`, is derived from a single preference `≽` over final wealth levels by

> *"`p ≿_w q` iff `w + p ≿ w + q`"* (printed p. 121).

> *"We say that the preference relation `≿` exhibits invariance to wealth (often
> called constant absolute risk aversion) if the induced preference relation
> `≿_w` is independent of `w`, that is, `(w + p) ≿ (w + q)` is true or false
> independent of `w`."* (printed p. 121)

`InvariantToWealth` states this directly: for all lotteries `p, q` and all wealth
levels `v, v'`, the truth of `(v + p) ≽ (v + q)` does not depend on which wealth
level is used. (The induced preference `≽_w`, `p ≽_w q ↔ (w + p) ≽ (w + q)`, is
folded into this statement rather than introduced as a separate object — it is
needed only to phrase invariance to wealth, which is what the Claim uses.)
-/

/-- **Invariance to wealth** — constant absolute risk aversion (Lecture 8,
printed p. 121): `≽` exhibits invariance to wealth when the induced preference
`≽_w` over wealth-change lotteries — `p ≽_w q ⟺ (w + p) ≽ (w + q)` (the doctrine
of consequentialism) — is independent of the wealth level `w`; equivalently,
`(w + p) ≽ (w + q)` holds or fails independently of `w`. Here `w + p` is
`p.shift w`. -/
def _root_.Rubinstein.Lecture01.WeakPreference.InvariantToWealth
    (w : WeakPreference (Lottery (Set.univ : Set ℝ))) : Prop :=
  ∀ (p q : Lottery (Set.univ : Set ℝ)) (v v' : ℝ),
    w.rel (p.shift v) (q.shift v) ↔ w.rel (p.shift v') (q.shift v')

/-!
## Monotonicity in money (Lecture 8, printed p. 113)

The book's *monotonicity in money* is that a strictly larger sure prize is
strictly preferred: `a > b` implies `[a] ≻ [b]`, with `≻` the asymmetric part of
`≽` (`WeakPreference.Strict`) and `[·]` the degenerate lottery. Under the
representation `hrep` this is **the same condition** as `u` strictly increasing:
`Eu([a]) = u a`, so `[a] ≻ [b]` reads `u a > u b`, for exactly the pairs `b < a`.
So the single hypothesis carries the strict-increasing content **once**,
on `≽` — as the Claim's own sentence phrases it (*"the preferences `≿`, which are
monotonic …"*, printed p. 122) — and it is not doubled with a separate
`StrictMono u` (extractor flag 2).
-/

/-- **Monotonicity in money** of a preference `≽` on `L(ℝ)` (Lecture 8, printed
p. 113): a strictly larger sure prize is strictly preferred — `b < a` implies
`[a] ≻ [b]`, where `≻` is `WeakPreference.Strict` (the asymmetric part of `≽`)
and `[·]` is the degenerate lottery. Under a representation by `Eu` this is
`u` strictly increasing. -/
def _root_.Rubinstein.Lecture01.WeakPreference.MonotonicInMoney
    (w : WeakPreference (Lottery (Set.univ : Set ℝ))) : Prop :=
  ∀ a b : ℝ, b < a →
    w.Strict (Lottery.degenerate a (Set.mem_univ a))
             (Lottery.degenerate b (Set.mem_univ b))

/-!
## The Claim (Lecture 8, printed p. 122) — ledger `L08-C4`

> **Claim:** *"Assume that `Eu` represents the preferences `≿`, which are
> monotonic and exhibit risk aversion and invariance to wealth. Then `u` must be
> exponential or linear."*

A one-way implication (hypotheses ⟹ conclusion; not an iff). Its behavioural
hypotheses are exactly what that sentence prints: three properties of `≽` —
monotonic, risk averse, invariant to wealth — plus the representation of `≽` by
`Eu`. The prize space is all of `ℝ`, as the file header records.

### Modeling decisions

**The three behavioural hypotheses stay on `≽`.** The book's sentence lists
*monotonic*, *risk averse*, and *invariant to wealth* as properties of the
preference `≽`; each is rendered as such — `MonotonicInMoney`, `RiskAverse`
(reused from `RiskAversion.lean`), `InvariantToWealth` — with the representation
`hrep` the bridge to `u`.

**Monotonicity is strict; risk aversion is weak.** Monotonicity in money uses the
strict `≻` (`a > b ⟹ [a] ≻ [b]`). Risk aversion is the **weak** notion
`[E(p)] ≽ p` (reused `RiskAverse`); this is why the *linear* (risk-neutral) case
is a permitted conclusion, not a contradiction (extractor flag 6). `RiskAverse`
**guards** the availability of the mean prize
(`∀ p (hE : E(p) ∈ Z), [E(p)] ≽ p`); here `Z = ℝ`, where the guarded and the
asserted readings are the **same proposition** — the membership `E(p) ∈ ℝ` holds
of every `p`, so guarding the comparison by it and asserting it alongside the
comparison come to the same thing — so the hypothesis carries the book's
unrestricted *"for any lottery `p`, `[E(p)] ≿ p`"* and nothing beyond it, and
this statement is untouched by which of the two `RiskAverse` renders.

**Neither "continuous" nor "increasing" is imported onto `u`** (precedent key
`P-8` — *a framing sentence is not a hypothesis*). The lecture's framing sentence
(printed p. 113) reads *"From hereon, the discussion focuses on preference
relations over the space of lotteries for which there is an **increasing and
continuous** function `u`, such that the preference relation over lotteries is
represented by the function `Eu(p) = Σ_{z∈Z} p(z)u(z)`."* — but this Claim's own
printed sentence (p. 122) carries neither word, and its printed proof
(pp. 122–123) has no continuity step: the `q ≥ 1/2` with
`(1−q)(x−Δ) ⊕ q(x+Δ) ∼ x` is obtained from the two-point comparison itself,
which is *linear* in `q` (the in-file `aux_funeq` fixes `q` algebraically,
taking no continuity). Under `P-8` a framing condition may be imported only on an
artifact — a printed proof step of this very statement that uses it, or a
counterexample showing the statement false without it — and there is neither; no
artifact is owed for *not* importing, the burden falling on an import.

Continuity is in fact a **consequence** of the hypotheses the Claim does print,
and the book says so itself. A risk-averse `Eu`-represented preference has a
concave `u` (the p. 116 Claim, `L08-C2`), and the book's own recalled property,
printed p. 115, reads *"An increasing (concave) function must be continuous (but
not necessarily differentiable)."* So carrying continuity as a binder would
restrict nothing — a fact with its own compiling witnesses
(`continuity_derivable`, `hcont_binder_is_inert`), recorded with their provenance
in this lecture's tracked audit log (`ledger/audit-log/Lecture08.md`).

**Differentiability is NOT assumed** (extractor flag 4). The book gives a primary
proof on a `Δ`-grid using no differentiability, and a *second* proof that opens
"*Assuming that the function `u` is differentiable* …". Differentiability is an
assumption of that alternative proof, not a hypothesis of the Claim, and does not
appear here.

**The conclusion is the disjunction of the two functional forms.** "Exponential
or linear" is `(∃ a b, u = a + b·x)` (linear; the `α = 0` risk-neutral case) or
`(∃ a b α, α > 0 ∧ u = a − b·e^{−αx})` (the CARA/exponential case). The sign of `b`,
implicitly forced by monotonicity (extractor flag 5), is left unstated so the
conclusion matches the book's loose "exponential or linear" rather than a
strengthened form. The book's grid form `a − b·((1−q)/q)^{x/Δ}` (printed p. 122)
is the same family: for every `Δ > 0` and every positive ratio `r` there is an
`α` — namely `α = −(log r)/Δ` — with `r = e^{−αΔ}`, and then
`r^{x/Δ} = e^{−αx}`.

### Proof infrastructure (internal helpers, not book items)

-/

-- (Internal helper for `L08-C4`, not a book item.) Cauchy kernel: a **monotone**
-- additive function on `ℝ` is linear, `f x = f 1 · x`. Regularity enters only
-- through the order: `map_rat_smul` on `AddMonoidHom.mk' f hadd` pins `f` at every
-- rational (`f q = f 1 · q`), and monotonicity squeezes an arbitrary real between
-- rationals (`le_of_forall_rat_lt_imp_le` / `le_of_forall_lt_rat_imp_le`). The same
-- rational-squeeze pattern as `Rubinstein.Lecture04.monotone_additive_halfline_linear`
-- (`Lecture04/QuasiLinear.lean`), which is the half-line variant of this kernel;
-- it is re-proven here rather than imported, since pulling in `Lecture04.QuasiLinear`
-- would drag four further Lecture-04 modules into this file for one lemma.
lemma aux_additive_linear (f : ℝ → ℝ) (hf : Monotone f)
    (hadd : ∀ x y, f (x + y) = f x + f y) :
    ∀ x, f x = f 1 * x := by
  have hf0 : f 0 = 0 := by have h := hadd 0 0; simp at h; linarith
  -- `f` agrees with `x ↦ f 1 · x` at every rational.
  have hrat : ∀ q : ℚ, f (q : ℝ) = f 1 * (q : ℝ) := by
    intro q
    have h := map_rat_smul (AddMonoidHom.mk' f hadd) q (1 : ℝ)
    simp only [AddMonoidHom.mk'_apply] at h
    rw [Rat.smul_one_eq_cast ℝ q] at h
    rw [← Rat.cast_smul_eq_qsmul ℝ q (f 1), smul_eq_mul] at h
    rw [h, mul_comm]
  have hf1 : 0 ≤ f 1 := by have := hf (show (0:ℝ) ≤ 1 by norm_num); linarith [hf0]
  intro x
  rcases eq_or_lt_of_le hf1 with h1 | h1
  · -- `f 1 = 0`: `f` vanishes at every rational, so monotonicity squeezes `f x` to `0`.
    obtain ⟨q1, hq1⟩ := exists_rat_lt x
    obtain ⟨q2, hq2⟩ := exists_rat_gt x
    have e1 : f (q1 : ℝ) = 0 := by rw [hrat q1, ← h1]; ring
    have e2 : f (q2 : ℝ) = 0 := by rw [hrat q2, ← h1]; ring
    have l1 : f (q1 : ℝ) ≤ f x := hf hq1.le
    have l2 : f x ≤ f (q2 : ℝ) := hf hq2.le
    rw [← h1]; linarith
  · -- `0 < f 1`: the rationals above and below `x` squeeze `f x / f 1` onto `x`.
    have hup : f x / f 1 ≤ x := by
      refine le_of_forall_lt_rat_imp_le ?_
      intro q hq
      have hle : f x ≤ f (q : ℝ) := hf hq.le
      rw [hrat q] at hle
      rw [div_le_iff₀ h1]; linarith [hle]
    have hlo : x ≤ f x / f 1 := by
      refine le_of_forall_rat_lt_imp_le ?_
      intro q hq
      have hle : f (q : ℝ) ≤ f x := hf hq.le
      rw [hrat q] at hle
      rw [le_div_iff₀ h1]; linarith [hle]
    have hdiv : f x / f 1 = x := le_antisymm hup hlo
    field_simp at hdiv
    linarith [hdiv]

-- (Internal helper for `L08-C4`, not a book item.) The expected utility of the
-- wealth-shifted lottery `p.shift x` under `u` equals that of `p` under the
-- shifted utility `y ↦ u(y + x)` (the book's `v_w(x) = u(w + x)`, printed p. 121).
lemma aux_Eu_shift (p : Lottery (Set.univ : Set ℝ)) (u : ℝ → ℝ) (x : ℝ) :
    (p.shift x).expectedUtility u = p.expectedUtility (fun y => u (y + x)) := by
  simp only [Lottery.expectedUtility, Lottery.shift]
  rw [← finsum_comp_equiv (Equiv.addRight x) (f := fun z => p.prob (z - x) * u z)]
  apply finsum_congr; intro y; simp

-- (Internal helper for `L08-C4`, not a book item.) Monotonicity in money +
-- representation ⟹ `u` strictly increasing.
lemma aux_strictMono (u : ℝ → ℝ) (w : WeakPreference (Lottery (Set.univ : Set ℝ)))
    (hrep : Represents w (Lottery.expectedUtility u)) (hmono : w.MonotonicInMoney) :
    StrictMono u := by
  intro a b hab
  have hstrict := hmono b a hab
  obtain ⟨h1, h2⟩ := hstrict
  rw [hrep] at h1
  rw [Lottery.expectedUtility_degenerate b (Set.mem_univ b) u,
      Lottery.expectedUtility_degenerate a (Set.mem_univ a) u] at h1
  rw [hrep] at h2
  rw [Lottery.expectedUtility_degenerate a (Set.mem_univ a) u,
      Lottery.expectedUtility_degenerate b (Set.mem_univ b) u] at h2
  exact lt_of_not_ge h2

-- (Internal helper for `L08-C4`, not a book item.) Phase I: the grid functional
-- equation. For each `Δ > 0` there is `ρ ∈ (0,1]` with
-- `u(x+Δ) − u x = ρ·(u x − u(x−Δ))` for all `x`. Existence of a constant `q`
-- (hence `ρ`, independent of `x`) is the doctrine-of-consequentialism /
-- invariance-to-wealth step (`hciw`); `ρ ≤ 1` is risk aversion (`hra`); `ρ > 0` is
-- strict monotonicity.
lemma aux_funeq (u : ℝ → ℝ) (w : WeakPreference (Lottery (Set.univ : Set ℝ)))
    (hrep : Represents w (Lottery.expectedUtility u))
    (hra : w.RiskAverse) (hciw : w.InvariantToWealth) (hsm : StrictMono u)
    (Δ : ℝ) (hΔ : 0 < Δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ x, u (x + Δ) - u x = ρ * (u x - u (x - Δ)) := by
  have dpos : 0 < u Δ - u (-Δ) := by have := hsm (show (-Δ) < Δ by linarith); linarith
  set q := (u 0 - u (-Δ)) / (u Δ - u (-Δ)) with hqdef
  have hnum_pos : 0 < u 0 - u (-Δ) := by have := hsm (show (-Δ) < 0 by linarith); linarith
  have hq0 : 0 < q := div_pos hnum_pos dpos
  have hq1 : q < 1 := by
    rw [hqdef, div_lt_one dpos]; have := hsm (show (0:ℝ) < Δ from hΔ); linarith
  have hqcancel : q * (u Δ - u (-Δ)) = u 0 - u (-Δ) :=
    div_mul_cancel₀ (u 0 - u (-Δ)) (ne_of_gt dpos)
  have hRA : (1:ℝ)/2 * u (-Δ) + 1/2 * u Δ ≤ u 0 := by
    -- Risk aversion is guarded by the availability of the mean prize `E(p)`, which
    -- on `Z = univ` is `Set.mem_univ`; supplying that guard yields `[E(p)] ≽ p`.
    have hFmem : (twoPointLottery (-Δ) Δ (1/2) (1/2) (Set.mem_univ _)
        (Set.mem_univ _) (by norm_num) (by norm_num)
        (by norm_num)).expectation ∈ (Set.univ : Set ℝ) := Set.mem_univ _
    have hle := (hrep _ _).mp (hra _ hFmem)
    rw [Lottery.expectedUtility_degenerate _ hFmem u, twoPointLottery_expectedUtility,
        twoPointLottery_expectation] at hle
    rw [show (1:ℝ)/2 * (-Δ) + 1/2 * Δ = 0 by ring] at hle
    linarith [hle]
  have hqhalf : (1:ℝ)/2 ≤ q := by
    have hmul : (1/2) * (u Δ - u (-Δ)) ≤ q * (u Δ - u (-Δ)) := by
      rw [hqcancel]; linarith [hRA]
    exact le_of_mul_le_mul_right hmul dpos
  have hbase : (1 - q) * u (-Δ) + q * u Δ = u 0 := by linear_combination hqcancel
  set M := twoPointLottery (-Δ) Δ (1-q) q (Set.mem_univ _) (Set.mem_univ _)
      (by linarith) (le_of_lt hq0) (by ring) with hMdef
  have emM : ∀ x, (M.shift x).expectedUtility u = (1-q) * u (x-Δ) + q * u (x+Δ) := by
    intro x
    rw [aux_Eu_shift, hMdef, twoPointLottery_expectedUtility]
    have e1 : -Δ + x = x - Δ := by ring
    have e2 : Δ + x = x + Δ := by ring
    simp only [e1, e2]
  have emr : ∀ x,
      ((Lottery.degenerate (0:ℝ) (Set.mem_univ 0)).shift x).expectedUtility u = u x := by
    intro x
    rw [aux_Eu_shift, Lottery.expectedUtility_degenerate (0:ℝ) (Set.mem_univ 0) (fun y => u (y+x))]
    simp
  have base_ge : w.rel (M.shift 0) ((Lottery.degenerate (0:ℝ) (Set.mem_univ 0)).shift 0) := by
    rw [hrep, emM 0, emr 0, show (0:ℝ) - Δ = -Δ by ring, show (0:ℝ) + Δ = Δ by ring]
    linarith [hbase]
  have base_le : w.rel ((Lottery.degenerate (0:ℝ) (Set.mem_univ 0)).shift 0) (M.shift 0) := by
    rw [hrep, emr 0, emM 0, show (0:ℝ) - Δ = -Δ by ring, show (0:ℝ) + Δ = Δ by ring]
    linarith [hbase]
  have funeq : ∀ x, (1-q) * u (x-Δ) + q * u (x+Δ) = u x := by
    intro x
    have t1 := (hciw M (Lottery.degenerate (0:ℝ) (Set.mem_univ 0)) 0 x).mp base_ge
    have t2 := (hciw (Lottery.degenerate (0:ℝ) (Set.mem_univ 0)) M 0 x).mp base_le
    rw [hrep, emM x, emr x] at t1
    rw [hrep, emr x, emM x] at t2
    exact le_antisymm t2 t1
  refine ⟨(1-q)/q, div_pos (by linarith) hq0, ?_, fun x => ?_⟩
  · rw [div_le_one hq0]; linarith [hqhalf]
  · have h := funeq x
    rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hq0)]
    linear_combination h

-- (Internal helper for `L08-C4`, not a book item.) Telescope + geometric partial
-- sum: `u(x + nΔ) − u x = (∑_{k<n} ρ^k)·(u(x+Δ) − u x)`.
lemma aux_partial (u : ℝ → ℝ) (Δ ρ : ℝ)
    (hstep : ∀ y, u (y + Δ + Δ) - u (y + Δ) = ρ * (u (y + Δ) - u y)) (x : ℝ) :
    ∀ n : ℕ, u (x + n * Δ) - u x = (∑ k ∈ Finset.range n, ρ ^ k) * (u (x + Δ) - u x) := by
  have ha_succ : ∀ k : ℕ, x + (k + 1) * Δ = (x + k * Δ) + Δ := by intro k; ring
  have hpow : ∀ k : ℕ, u (x + (k + 1) * Δ) - u (x + k * Δ) = ρ ^ k * (u (x + Δ) - u x) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have e1 : x + m * Δ + Δ = x + (m + 1) * Δ := by ring
      have e2 : x + m * Δ + Δ + Δ = x + (m + 1 + 1) * Δ := by ring
      have hs := hstep (x + m * Δ)
      rw [e2, e1] at hs
      push_cast
      rw [hs, ih]; ring
  intro n
  have htel : ∑ k ∈ Finset.range n, (u (x + (k + 1) * Δ) - u (x + k * Δ))
      = u (x + n * Δ) - u x := by
    have := Finset.sum_range_sub (fun k => u (x + (k : ℝ) * Δ)) n
    simpa using this
  calc u (x + n * Δ) - u x
      = ∑ k ∈ Finset.range n, (u (x + (k + 1) * Δ) - u (x + k * Δ)) := htel.symm
    _ = ∑ k ∈ Finset.range n, ρ ^ k * (u (x + Δ) - u x) := Finset.sum_congr rfl (fun k _ => hpow k)
    _ = (∑ k ∈ Finset.range n, ρ ^ k) * (u (x + Δ) - u x) := by rw [Finset.sum_mul]

-- (Internal helper for `L08-C4`, not a book item.) In the bounded case the
-- geometric factor is strictly `< 1` (else `u` is unbounded above).
lemma aux_rho_lt_one (u : ℝ → ℝ) (Δ ρ : ℝ) (hΔ : 0 < Δ) (hsm : StrictMono u)
    (hbdd : BddAbove (Set.range u))
    (hstep : ∀ y, u (y + Δ + Δ) - u (y + Δ) = ρ * (u (y + Δ) - u y))
    (hρle : ρ ≤ 1) : ρ < 1 := by
  by_contra h
  have hρ1 : ρ = 1 := le_antisymm hρle (not_lt.mp h)
  have hphi : 0 < u (0 + Δ) - u 0 := by
    have := hsm (show (0:ℝ) < 0 + Δ by linarith); linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (((⨆ x, u x) - u 0) / (u (0 + Δ) - u 0))
  have hUB : u (0 + N * Δ) ≤ ⨆ x, u x := le_ciSup hbdd (0 + N * Δ)
  have hpn := aux_partial u Δ ρ hstep 0 N
  rw [hρ1] at hpn
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hpn
  rw [div_lt_iff₀ hphi] at hN
  linarith [hUB, hpn, hN]

-- (Internal helper for `L08-C4`, not a book item.) The analytic crux (bounded
-- case): the geometric partial sums converge, giving `(S − u y) = (u(y+Δ) − u
-- y)/(1−ρ)` where `S = ⨆ u` — the book's "sum of a geometric sequence" step.
lemma aux_sup_geom (u : ℝ → ℝ) (Δ ρ : ℝ) (hΔ : 0 < Δ) (hsm : StrictMono u)
    (hbdd : BddAbove (Set.range u))
    (hstep : ∀ y, u (y + Δ + Δ) - u (y + Δ) = ρ * (u (y + Δ) - u y))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (y : ℝ) :
    (⨆ x, u x) - u y = (u (y + Δ) - u y) / (1 - ρ) := by
  set S := ⨆ x, u x with hS
  have hmono : Monotone u := hsm.monotone
  have hconv0 : Filter.Tendsto u Filter.atTop (nhds S) := tendsto_atTop_ciSup hmono hbdd
  have hseq : Filter.Tendsto (fun n : ℕ => y + (n : ℝ) * Δ) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ y
      (Filter.Tendsto.atTop_mul_const hΔ tendsto_natCast_atTop_atTop)
  have hconv : Filter.Tendsto (fun n : ℕ => u (y + n * Δ)) Filter.atTop (nhds S) :=
    hconv0.comp hseq
  have hL1 : Filter.Tendsto (fun n : ℕ => u (y + n * Δ) - u y) Filter.atTop (nhds (S - u y)) :=
    hconv.sub_const _
  have hgeom : ∀ n : ℕ, u (y + n * Δ) - u y = (1 - ρ ^ n) / (1 - ρ) * (u (y + Δ) - u y) := by
    intro n
    rw [aux_partial u Δ ρ hstep y n, geom_sum_eq (ne_of_lt hρ1) n,
        show (ρ ^ n - 1) / (ρ - 1) = (1 - ρ ^ n) / (1 - ρ) from by
          rw [← neg_sub 1 (ρ ^ n), ← neg_sub 1 ρ, neg_div_neg_eq]]
  have hpow0 : Filter.Tendsto (fun n : ℕ => ρ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1
  have hL2 : Filter.Tendsto (fun n : ℕ => (1 - ρ ^ n) / (1 - ρ) * (u (y + Δ) - u y))
      Filter.atTop (nhds ((1 - 0) / (1 - ρ) * (u (y + Δ) - u y))) :=
    ((tendsto_const_nhds.sub hpow0).div_const (1 - ρ)).mul_const (u (y + Δ) - u y)
  have huniq := tendsto_nhds_unique hL1 (hL2.congr (fun n => (hgeom n).symm))
  rw [huniq]; ring

-- (Internal helper for `L08-C4`, not a book item.) Additive for positive
-- increments (with `f 0 = 0`) ⟹ additive everywhere.
lemma aux_additive_of_pos (f : ℝ → ℝ) (hf0 : f 0 = 0)
    (hpos : ∀ x Δ, 0 < Δ → f (x + Δ) = f x + f Δ) :
    ∀ x y, f (x + y) = f x + f y := by
  intro x y
  rcases lt_trichotomy y 0 with hy | hy | hy
  · have h1 := hpos (x + y) (-y) (by linarith)
    have h2 := hpos y (-y) (by linarith)
    rw [show x + y + -y = x by ring] at h1
    rw [show y + -y = (0:ℝ) by ring, hf0] at h2
    linarith [h1, h2]
  · rw [hy, add_zero, hf0, add_zero]
  · exact hpos x y hy

-- (Internal helper for `L08-C4`, not a book item.) If the equation holds with
-- `ρ < 1` for some `Δ`, then `u` is bounded above.
lemma aux_bdd_of_rho_lt (u : ℝ → ℝ) (Δ ρ : ℝ) (hΔ : 0 < Δ) (hsm : StrictMono u)
    (hstep : ∀ y, u (y + Δ + Δ) - u (y + Δ) = ρ * (u (y + Δ) - u y)) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    BddAbove (Set.range u) := by
  have hphi0 : 0 < u (0 + Δ) - u 0 := by have := hsm (show (0:ℝ) < 0 + Δ by linarith); linarith
  refine ⟨u 0 + (u (0 + Δ) - u 0) / (1 - ρ), ?_⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (t / Δ)
  have ht_le : t ≤ 0 + n * Δ := by
    rw [zero_add, ← div_le_iff₀ hΔ]; exact hn
  have hut : u t ≤ u (0 + n * Δ) := hsm.monotone ht_le
  have hpart := aux_partial u Δ ρ hstep 0 n
  have h1mρ : (0:ℝ) < 1 - ρ := by linarith
  have hsum : (∑ k ∈ Finset.range n, ρ ^ k) ≤ 1 / (1 - ρ) := by
    rw [geom_sum_eq (ne_of_lt hρ1) n,
        show (ρ ^ n - 1) / (ρ - 1) = (1 - ρ ^ n) / (1 - ρ) from by
          rw [← neg_sub 1 (ρ ^ n), ← neg_sub 1 ρ, neg_div_neg_eq],
        div_le_div_iff₀ h1mρ h1mρ]
    nlinarith [mul_nonneg h1mρ.le (pow_nonneg hρ0.le n)]
  have hmul : (∑ k ∈ Finset.range n, ρ ^ k) * (u (0 + Δ) - u 0)
      ≤ 1 / (1 - ρ) * (u (0 + Δ) - u 0) := mul_le_mul_of_nonneg_right hsum hphi0.le
  rw [one_div, inv_mul_eq_div] at hmul
  linarith [hut, hpart, hmul]

-- (Internal helper for `L08-C4`, not a book item.) Phase II, bounded case ⟹ the
-- exponential / CARA form `u(x) = a − b·e^{−αx}` with `α > 0`.
lemma aux_bounded_exp (u : ℝ → ℝ) (hsm : StrictMono u)
    (hbdd : BddAbove (Set.range u))
    (hfun : ∀ Δ, 0 < Δ → ∃ ρ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ x, u (x + Δ) - u x = ρ * (u x - u (x - Δ))) :
    ∃ a b α : ℝ, 0 < α ∧ ∀ x, u x = a - b * Real.exp (-(α * x)) := by
  set S := ⨆ x, u x with hS
  have hgpos : ∀ y, 0 < S - u y := by
    intro y
    have h1 : u y < u (y + 1) := hsm (by linarith)
    have h2 : u (y + 1) ≤ S := le_ciSup hbdd (y + 1)
    linarith
  have hmulpos : ∀ x Δ, 0 < Δ → (S - u (x + Δ)) * (S - u 0) = (S - u x) * (S - u Δ) := by
    intro x Δ hΔ
    obtain ⟨ρ, hρ0, hρle, heq⟩ := hfun Δ hΔ
    have hstep : ∀ y, u (y + Δ + Δ) - u (y + Δ) = ρ * (u (y + Δ) - u y) := by
      intro y; have h := heq (y + Δ); rw [show y + Δ - Δ = y by ring] at h; exact h
    have hρlt1 := aux_rho_lt_one u Δ ρ hΔ hsm hbdd hstep hρle
    have hsg := aux_sup_geom u Δ ρ hΔ hsm hbdd hstep hρ0 hρlt1
    have hgstep : ∀ y, S - u (y + Δ) = ρ * (S - u y) := by
      intro y
      rw [hsg (y + Δ), hstep y, mul_div_assoc, ← hsg y]
    have hgΔ : S - u Δ = ρ * (S - u 0) := by have := hgstep 0; rwa [zero_add] at this
    rw [hgstep x, hgΔ]; ring
  have hf0 : (fun y => Real.log (S - u y) - Real.log (S - u 0)) 0 = 0 := by simp
  have hfpos : ∀ x Δ, 0 < Δ →
      (fun y => Real.log (S - u y) - Real.log (S - u 0)) (x + Δ)
      = (fun y => Real.log (S - u y) - Real.log (S - u 0)) x
      + (fun y => Real.log (S - u y) - Real.log (S - u 0)) Δ := by
    intro x Δ hΔ
    simp only
    have hm := hmulpos x Δ hΔ
    have e : Real.log (S - u (x + Δ)) + Real.log (S - u 0)
        = Real.log (S - u x) + Real.log (S - u Δ) := by
      rw [← Real.log_mul (hgpos (x + Δ)).ne' (hgpos 0).ne',
          ← Real.log_mul (hgpos x).ne' (hgpos Δ).ne', hm]
    linarith [e]
  have hfadd := aux_additive_of_pos (fun y => Real.log (S - u y) - Real.log (S - u 0)) hf0 hfpos
  -- The additive function `y ↦ log (S − u y) − log (S − u 0)` is *anti*tone (`u`
  -- increases, so `S − u y` decreases, and `log` increases on the positives), so the
  -- Cauchy kernel is fed its negation `g` — which is additive and monotone.
  have hgadd : ∀ x y, (fun t => Real.log (S - u 0) - Real.log (S - u t)) (x + y)
      = (fun t => Real.log (S - u 0) - Real.log (S - u t)) x
      + (fun t => Real.log (S - u 0) - Real.log (S - u t)) y := by
    intro x y
    have h := hfadd x y
    simp only at h ⊢
    linarith [h]
  have hgmono : Monotone (fun t => Real.log (S - u 0) - Real.log (S - u t)) := by
    intro a b hab
    have hle : S - u b ≤ S - u a := by linarith [hsm.monotone hab]
    have hlog := Real.log_le_log (hgpos b) hle
    simp only
    linarith [hlog]
  have hglin := aux_additive_linear _ hgmono hgadd
  have hflin : ∀ x, Real.log (S - u x) - Real.log (S - u 0)
      = (Real.log (S - u 1) - Real.log (S - u 0)) * x := by
    intro x
    have h := hglin x
    linarith [h]
  refine ⟨S, S - u 0, -(Real.log (S - u 1) - Real.log (S - u 0)), ?_, ?_⟩
  · have hu01 : u 0 < u 1 := hsm (by norm_num)
    have hlt : S - u 1 < S - u 0 := by linarith
    have := Real.log_lt_log (hgpos 1) hlt
    linarith [this]
  · intro x
    have hlx : Real.log (S - u x) - Real.log (S - u 0)
        = (Real.log (S - u 1) - Real.log (S - u 0)) * x := hflin x
    have hlog : Real.log (S - u x)
        = (Real.log (S - u 1) - Real.log (S - u 0)) * x + Real.log (S - u 0) := by linarith [hlx]
    have hexp : S - u x = (S - u 0) * Real.exp ((Real.log (S - u 1) - Real.log (S - u 0)) * x) := by
      rw [← Real.exp_log (hgpos x), hlog, Real.exp_add, Real.exp_log (hgpos 0)]; ring
    rw [show -(-(Real.log (S - u 1) - Real.log (S - u 0)) * x)
        = (Real.log (S - u 1) - Real.log (S - u 0)) * x by ring]
    linarith [hexp]

-- (Internal helper for `L08-C4`, not a book item.) Phase II, unbounded case ⟹ the
-- linear / risk-neutral form `u(x) = a + b·x` (via the midpoint/Jensen equation).
lemma aux_unbounded_linear (u : ℝ → ℝ) (hsm : StrictMono u)
    (hunbdd : ¬ BddAbove (Set.range u))
    (hfun : ∀ Δ, 0 < Δ → ∃ ρ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ x, u (x + Δ) - u x = ρ * (u x - u (x - Δ))) :
    ∃ a b : ℝ, ∀ x, u x = a + b * x := by
  have hmid : ∀ a c, u a + u c = 2 * u ((a + c) / 2) := by
    intro a c
    rcases lt_trichotomy a c with h | h | h
    · obtain ⟨ρ, hρ0, hρle, heq⟩ := hfun ((c - a) / 2) (by linarith)
      have hstep : ∀ y, u (y + (c - a) / 2 + (c - a) / 2) - u (y + (c - a) / 2)
          = ρ * (u (y + (c - a) / 2) - u y) := by
        intro y; have hh := heq (y + (c - a) / 2)
        rw [show y + (c - a) / 2 - (c - a) / 2 = y by ring] at hh; exact hh
      have hρ1 : ρ = 1 := by
        by_contra hne
        exact hunbdd (aux_bdd_of_rho_lt u ((c - a) / 2) ρ (by linarith) hsm hstep hρ0
          (lt_of_le_of_ne hρle hne))
      have he := heq ((a + c) / 2)
      rw [hρ1, one_mul, show (a + c) / 2 + (c - a) / 2 = c by ring,
          show (a + c) / 2 - (c - a) / 2 = a by ring] at he
      linarith [he]
    · rw [h, show (c + c) / 2 = c by ring]; ring
    · obtain ⟨ρ, hρ0, hρle, heq⟩ := hfun ((a - c) / 2) (by linarith)
      have hstep : ∀ y, u (y + (a - c) / 2 + (a - c) / 2) - u (y + (a - c) / 2)
          = ρ * (u (y + (a - c) / 2) - u y) := by
        intro y; have hh := heq (y + (a - c) / 2)
        rw [show y + (a - c) / 2 - (a - c) / 2 = y by ring] at hh; exact hh
      have hρ1 : ρ = 1 := by
        by_contra hne
        exact hunbdd (aux_bdd_of_rho_lt u ((a - c) / 2) ρ (by linarith) hsm hstep hρ0
          (lt_of_le_of_ne hρle hne))
      have he := heq ((a + c) / 2)
      rw [hρ1, one_mul, show (a + c) / 2 + (a - c) / 2 = a by ring,
          show (a + c) / 2 - (a - c) / 2 = c by ring] at he
      linarith [he]
  have hhalf : ∀ a, u (a / 2) - u 0 = (u a - u 0) / 2 := by
    intro a; have h := hmid a 0
    rw [show (a + 0) / 2 = a / 2 by ring] at h; linarith [h]
  have hgadd : ∀ x y, u (x + y) - u 0 = (u x - u 0) + (u y - u 0) := by
    intro x y
    have h1 := hmid x y
    have h2 := hhalf (x + y)
    linarith [h1, h2]
  have hgadd' : ∀ x y, (fun t => u t - u 0) (x + y)
      = (fun t => u t - u 0) x + (fun t => u t - u 0) y := by
    intro x y; simpa using hgadd x y
  have hgmono : Monotone (fun t => u t - u 0) := fun a b hab =>
    sub_le_sub_right (hsm.monotone hab) (u 0)
  have hglin := aux_additive_linear _ hgmono hgadd'
  refine ⟨u 0, u 1 - u 0, fun x => ?_⟩
  have hx : u x - u 0 = (u 1 - u 0) * x := hglin x
  linarith [hx]

/-- **Claim** (Lecture 8, printed p. 122): *"Assume that `Eu` represents the
preferences `≿`, which are monotonic and exhibit risk aversion and invariance to
wealth. Then `u` must be exponential or linear."* — the representing utility `u`
is **linear** (`u(x) = a + b·x`, the risk-neutral boundary case) or
**exponential / CARA** (`u(x) = a − b·e^{−αx}` with `α > 0`).

**The prize space is all of `ℝ`**: the Claim's printed proof confines the prize space
to the `Δ`-grid for an arbitrary `Δ > 0` (ledger `L08-C4`, its carrier row), and of the
sets of reals only `ℝ` contains every such grid (see the file header). Without that
condition the statement is false (ledger `L08-C4-refute`).

"monotonic" is `MonotonicInMoney` (strict,
= `u` strictly increasing under `hrep`), "risk averse" the weak `RiskAverse`
(admitting the linear case), and "invariance to wealth" `InvariantToWealth`. The
four binders are exactly the conditions the printed p. 122 sentence carries:
neither "continuous" nor "increasing" is imported onto `u` from the lecture's
p. 113 framing sentence (`P-8`; see the section comment above for the full
modeling rationale). -/
theorem _root_.Rubinstein.Lecture01.WeakPreference.utility_exponential_or_linear
    (w : WeakPreference (Lottery (Set.univ : Set ℝ))) (u : ℝ → ℝ)
    (hrep : Represents w (Lottery.expectedUtility u))
    (hmono : w.MonotonicInMoney)
    (hra : w.RiskAverse)
    (hciw : w.InvariantToWealth) :
    (∃ a b : ℝ, ∀ x, u x = a + b * x) ∨
    (∃ a b α : ℝ, 0 < α ∧ ∀ x, u x = a - b * Real.exp (-(α * x))) := by
  have hsm : StrictMono u := aux_strictMono u w hrep hmono
  have hfun : ∀ Δ, 0 < Δ → ∃ ρ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ x, u (x + Δ) - u x = ρ * (u x - u (x - Δ)) :=
    fun Δ hΔ => aux_funeq u w hrep hra hciw hsm Δ hΔ
  by_cases hbdd : BddAbove (Set.range u)
  · right; exact aux_bounded_exp u hsm hbdd hfun
  · left; exact aux_unbounded_linear u hsm hbdd hfun

/-!
## The wealth-shifted lottery over a general prize space — vocabulary of ledger `L08-C4-refute`

Over a prize space `Z` other than `ℝ`, the book's `w + p` is a lottery over `Z` only for
a wealth level `w` that carries the prizes of `p` into `Z` (`Lottery.ShiftAdmissible`),
and it is then `Lottery.shiftAt`. Ledger `L08-C4-refute` states the Claim without its
condition that the prize space is `ℝ` in this vocabulary.
-/

/-- **Admissibility of a wealth level for a lottery** (Lecture 8, printed p. 121):
the wealth level `v` is admissible for `p` when every prize `p` can yield is carried
into the prize space by the translation, so that the wealth-shifted lottery `v + p`
— *"the lottery that awards a prize `w + x` with probability `p(x)`"* — is again a
lottery over `Z`.

This is exactly the condition under which the book's `w + p` denotes something, and
so exactly the range over which its *"`(w + p) ≿ (w + q)` is true or false
independent of `w`"* is meaningful: the widest such range. Printed p. 121 prints no
restriction on `w`, and no condition on `Z` enters through this notion. **Whether
the book's `w` ranges this widely, or only over wealth levels that are prizes, or
only over translations carrying `Z` into itself, is not fixed by the printed text;
ledger `L08-C4-refute` states the Claim at each of those three ranges, each in its own
declaration.** -/
def Lottery.ShiftAdmissible {Z : Set ℝ} (p : Lottery Z) (v : ℝ) : Prop :=
  ∀ x ∈ Function.support p.prob, v + x ∈ Z

/-- The **wealth-shifted lottery** `v + p` over a general prize space (Lecture 8,
printed p. 121): the lottery awarding the prize `v + x` with probability `p(x)` —
equivalently, `(p.shiftAt hv)(y) = p(y − v)` — for a wealth level `v` admissible
for `p`. The support is the `v`-translate of `p`'s (finite) and the total
probability is preserved by translation-invariance of `∑ᶠ`.

`Lottery.shift` above is this same construction on the prize space `Z = ℝ`, where
every real is admissible for every lottery and no side condition is carried; there
the two are the same lottery. -/
noncomputable def Lottery.shiftAt {Z : Set ℝ} (p : Lottery Z) {v : ℝ}
    (hv : p.ShiftAdmissible v) : Lottery Z where
  prob := fun y => p.prob (y - v)
  nonneg := fun y => p.nonneg (y - v)
  support_subset := fun y hy => by
    have hy' : v + (y - v) = y := by ring
    exact hy' ▸ hv (y - v) hy
  finite_support := by
    change (Function.support (p.prob ∘ (fun y => y - v))).Finite
    rw [Function.support_comp_eq_preimage]
    exact p.finite_support.preimage sub_left_injective.injOn
  total_one := (finsum_comp_equiv (Equiv.subRight v)).trans p.total_one

end Rubinstein.Lecture08
