# book-reference — Lecture 07 (Expected Utility)

Faithfulness ledger for Lecture 07. **Format spec + example entry live in
[`_format.md`](_format.md).** Every entry keeps its per-hypothesis
FAITHFUL / LEAN-ONLY / OUR-ANSWER / BOOK-ISSUE / DRIFT table (`OUR-ANSWER` only on an
authored deliverable, per `_format.md`). When working an item, read `_format.md` + `_precedents.md` +
this file only.

---

### `L07-L1` — `Rubinstein.Lecture01.WeakPreference.mix_degenerate_strict_mono`

- **Lean names:** `Rubinstein.Lecture01.WeakPreference.mix_degenerate_strict_mono`
  (principal), plus the lecture's setup vocabulary defined with it in
  `book/lean/Rubinstein/Lecture07/Lotteries.lean`: `Rubinstein.Lecture07.Lottery` (the space
  `L(Z)`, printed pp. 98–99), `Rubinstein.Lecture07.Lottery.degenerate` (the
  degenerate lottery `[z]`, printed p. 98), `Rubinstein.Lecture07.Lottery.mix`
  (the two-lottery mixture `αp ⊕ (1 − α)q`, printed pp. 98, 101), and
  `Rubinstein.Lecture01.WeakPreference.SatisfiesIndependence` (the Independence
  axiom (I), printed p. 101).
- **Book:** Lecture 7 "Expected Utility", printed p. 102 (PDF p. 112), **"Lemma
  (monotonicity)"**; standing setup (finite `Z`, lotteries, `[z]`,
  `αx ⊕ (1 − α)y`) printed pp. 98–99; Independence axiom (I) printed p. 101. ·
  **Type:** Lemma. · **Statement:** if a preference `≽` over `L(Z)` satisfies the
  Independence axiom, and `x, y ∈ Z` are prizes with `[x] ≻ [y]`, then for all
  reals `1 ≥ α > β ≥ 0`, `αx ⊕ (1 − α)y ≻ βx ⊕ (1 − β)y` (one-way implication;
  both `≻` strict; endpoints `α = 1`, `β = 0` admitted).
- **Modeling:** `L(Z)` = the subtype of Mathlib's `stdSimplex ℝ Z` — the book's own
  identification of `L(Z)` with the simplex `{x ∈ ℝ^Z₊ | Σ x_z = 1}` (printed
  p. 99); the book's **prize** mixture `αx ⊕ (1 − α)y` is rendered as the mixture
  of degenerates `α[x] ⊕ (1 − α)[y]` (the book's p. 98 reading); `Lottery.mix`
  carries its coefficient bounds `0 ≤ α ≤ 1` as explicit proof arguments (no
  clamping, no junk). Full rationale in the file docstrings
  (`book/lean/Rubinstein/Lecture07/Lotteries.lean`).

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `Z` = the set of consequences/prizes (setup, p. 98) | `{Z : Type*}` (implicit, inferred from `w`) | FAITHFUL | the standing prize set, a free datum |
| standing (lecture-wide, p. 98): "we assume that `Z` is a finite set" | `[Fintype Z]` | FAITHFUL | the lecture's explicit standing assumption, consumed by `L(Z)`'s defining sum `∑ z, p z = 1` (without it the book's `Σ_{z∈Z} p(z)` is not well formed); `Fintype` (finiteness with an enumeration) vs `Finite` (bare proposition) is classically interchangeable (`Fintype.ofFinite`) and changes no mathematics |
| "Let `≽` be a preference over `L(Z)`" — complete + transitive, per the book's standing definition of "preference" (Lecture 1) | `(w : WeakPreference (Lottery Z))` | FAITHFUL | borne by the input's *type*, not an added premise; `WeakPreference` = `L01-D2`, the audited faithful rendering of a Rubinstein preference relation (refl + complete-on-distinct + trans) |
| "satisfying I" — Independence (p. 101): for all `p, q, r ∈ L(Z)` and `α ∈ (0, 1)`, `p ≽ q` iff `αp ⊕ (1 − α)r ≽ αq ⊕ (1 − α)r` | `(hI : w.SatisfiesIndependence)` | FAITHFUL | the predicate quantifies `p q r : Lottery Z` and `α : ℝ` with `0 < α` and `α < 1` (the book's **open** interval), and is a **biconditional** with the **weak** relation on both sides — all three verified against the page |
| `x, y ∈ Z` (prizes, not lotteries) | `(x y : Z)` | FAITHFUL | elements of `Z`; no `x ≠ y` imposed (the book imposes none — it follows from `[x] ≻ [y]` via irreflexivity of `≻`, a consequence, not a premise) |
| `[x] ≻ [y]` (strict, between the degenerate lotteries) | `(hxy : w.Strict (Lottery.degenerate x) (Lottery.degenerate y))` | FAITHFUL | `WeakPreference.Strict` = the book's derived strict relation (`p ≻ q` iff `p ≽ q` and not `q ≽ p`, Lecture 1); `Lottery.degenerate` = `[·]` (probability 1 on the prize, p. 98) |
| `1 ≥ α > β ≥ 0` (reals; endpoints admitted, only `α > β` strict) | `(α β : ℝ) (hβ₀ : 0 ≤ β) (hβα : β < α) (hα₁ : α ≤ 1)` | FAITHFUL | the book's chain split into its three constituent inequalities, weak/strict exactly as in the book: `α = 1` and `β = 0` in scope, `α > β` strict |
| — (conclusion) — `αx ⊕ (1 − α)y ≻ βx ⊕ (1 − β)y` | `w.Strict ((Lottery.degenerate x).mix (Lottery.degenerate y) α (hβ₀.trans hβα.le) hα₁) ((Lottery.degenerate x).mix (Lottery.degenerate y) β hβ₀ (hβα.le.trans hα₁))` | FAITHFUL | the conclusion (to be proven), strict, one-way; the mixtures' remaining well-formedness bounds (`0 ≤ α`, `β ≤ 1`) are *derived proof terms* from the three stated inequalities, not additional hypotheses |

- **Instances:** `[Fintype Z]` (the only one — the standing finiteness of the prize
  set). No order, decidability, or nonemptiness on `Z`; `ℝ`'s structure lives on
  the codomain of a lottery (`p.val z : ℝ`), and the `DecidableEq Z` that
  `Pi.single` needs inside `Lottery.degenerate` is supplied classically *inside*
  the definition body, never as an instance on any signature.
- **Laundering:** nothing meant to be proven sits among the hypotheses —
  Independence and `[x] ≻ [y]` are the book's genuine "if" inputs, and the bound
  chain is free data about `α, β`. The mixtures' membership in `L(Z)` (the book's
  own verification obligation, *"Verify that `⊕ α_k p^k` is indeed a lottery"*,
  p. 101) is carried by the definition `Lottery.mix` through the named auxiliary
  lemma `Lottery.mix_mem` (unregistered, inline-commented), not disguised as a
  premise of this lemma.
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls
  surfaced for gate (a): (i) `L(Z)` = `stdSimplex ℝ Z` subtype — the book itself
  supplies this identification (p. 99); bundle-checked: it carries exactly
  nonnegativity + sum-1 + the standing finiteness, nothing else; (ii) `Fintype` as
  the rendering of the standing "finite"; (iii) the prize mixture `αx ⊕ (1 − α)y`
  rendered as the mixture of degenerates `α[x] ⊕ (1 − α)[y]` (the book's p. 98
  definition of the notation); (iv) `Lottery.mix` takes its coefficient bounds as
  explicit proof arguments, and the conclusion derives the extra bounds it needs
  from the stated chain; (v) the Independence quantifier `α ∈ (0, 1)` is open and
  the axiom is a weak-relation biconditional, both verified against the page.

---

### `L07-T1` — `Rubinstein.Lecture01.WeakPreference.exists_expectedUtility_representation`

- **Lean names:** `Rubinstein.Lecture01.WeakPreference.exists_expectedUtility_representation`
  (principal), plus the setup vocabulary defined with it in
  `book/lean/Rubinstein/Lecture07/ExpectedUtility.lean`:
  `Rubinstein.Lecture07.Lottery.expectedUtility` (the book's
  `U(p) = Σ_{z∈Z} p(z)v(z)`, printed pp. 100, 103–104) and
  `Rubinstein.Lecture01.WeakPreference.SatisfiesContinuity` (the Continuity
  axiom (C), printed p. 102).
- **Book:** Lecture 7 "Expected Utility", printed p. 104 (PDF p. 114), **"Theorem
  (vNM)"**; hypothesis axioms I printed p. 101 and C printed p. 102; standing
  setup (finite `Z`, lotteries, `L(Z)`) printed pp. 98–99. · **Type:** Theorem. ·
  **Statement:** if a preference `≽` over `L(Z)` satisfies the Independence
  axiom and the Continuity axiom, then there are real numbers `(v(z))_{z∈Z}`
  such that for all `p, q ∈ L(Z)`, `p ≽ q` iff
  `Σ_z p(z)v(z) ≥ Σ_z q(z)v(z)` (one-way theorem — the "iff" lives inside the
  conclusion; one existential choice of `v` first, then the biconditional over
  all pairs).
- **Modeling:** C's "neighborhoods `B(p)`, `B(q)` (lotteries presented as vectors
  in `ℝ₊^{|Z|}`)" = membership in the neighborhood filter `𝓝` of the lottery
  space (subspace topology of the simplex in `Z → ℝ`, whose product topology is
  the book's Euclidean topology for finite `Z`; neighborhoods read relative to
  `L(Z)`); the conclusion is `Represents` (`L02-D1`) applied to the first-class
  functional `Lottery.expectedUtility v`, definitionally the book's display.
  Full rationale in the file docstrings (`book/lean/Rubinstein/Lecture07/ExpectedUtility.lean`).

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `Z` = the set of consequences/prizes (setup, p. 98) | `{Z : Type*}` (implicit, inferred from `w`) | FAITHFUL | the standing prize set, a free datum |
| standing (lecture-wide, p. 98): "we assume that `Z` is a finite set" | `[Fintype Z]` | FAITHFUL | the lecture's explicit standing assumption, consumed by `L(Z)`'s defining sum `∑ z, p z = 1` and by the conclusion's `Σ_z p(z)v(z)`; `Fintype` vs `Finite` is classically interchangeable (`Fintype.ofFinite`) and changes no mathematics |
| "Let `≽` be a preference relation over `L(Z)`" — complete + transitive, per the book's standing Lecture-1 notion; domain = *all* of `L(Z)` | `(w : WeakPreference (Lottery Z))` | FAITHFUL | borne by the input's *type*, not an added premise; `WeakPreference` = `L01-D2` (refl + complete-on-distinct + trans); the carrier is the whole lottery space |
| "satisfying I" — Independence (p. 101): for all `p, q, r ∈ L(Z)` and `α ∈ (0, 1)`, `p ≽ q` iff `αp ⊕ (1 − α)r ≽ αq ⊕ (1 − α)r` | `(hI : w.SatisfiesIndependence)` | FAITHFUL | the predicate registered with `L07-L1`: `α` in the **open** interval, **weak** relation on both sides, a **biconditional** |
| "and C" — Continuity (p. 102): whenever `p ≻ q`, there are neighborhoods `B(p)` of `p` and `B(q)` of `q` (lotteries presented as vectors in `ℝ₊^{\|Z\|}`) such that `p′ ≻ q′` for all `p′ ∈ B(p)`, `q′ ∈ B(q)` | `(hC : w.SatisfiesContinuity)` | FAITHFUL | strict `≻` (`WeakPreference.Strict`) on both antecedent and conclusion, one-way, two independent existentially-quantified neighborhoods — all verified against the page; "neighborhood" = `∈ 𝓝` in the simplex's subspace topology, which for the standing finite `Z` is exactly the book's Euclidean presentation, with `p′, q′` ranging over lotteries |
| — (conclusion) — "There are numbers `(v(z))_{z∈Z}` such that: `p ≽ q` iff `U(p) = Σ_z p(z)v(z) ≥ U(q) = Σ_z q(z)v(z)`" | `∃ v : Z → ℝ, Represents w (Lottery.expectedUtility v)` | FAITHFUL | the conclusion (to be proven), not a premise; `∃ v` first, then `∀ p q` (the Lecture-2 sense of "represents", the book's implicit quantifier); `v` bare reals with **no** constraint (the proof's `[0,1]` range is proof content); unfolds definitionally to the book's display `∀ p q, p ≽ q ↔ Σ_z p(z)v(z) ≥ Σ_z q(z)v(z)` |

- **Instances:** `[Fintype Z]` (the only one — the standing finiteness of the
  prize set). The `TopologicalSpace (Lottery Z)` that `SatisfiesContinuity`
  quantifies under is instance-derived from ℝ's standard topology on the
  *codomain* of a lottery (Mathlib's product and subtype topologies), per the
  book's own vector presentation — no order, decidability, topology, or
  nonemptiness lands on the carrier `Z`.
- **Laundering:** the representation's existence sits wholly in the conclusion;
  I and C are the book's genuine "if" inputs; no nondegeneracy of `≽` was added
  (total indifference is in scope) and no `Nonempty Z` was added (the book is
  silent and the statement needs none).
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls
  surfaced for gate (a): (i) C's "neighborhoods" rendered as `𝓝`-membership in
  the simplex's subspace topology — the product topology on `Z → ℝ` equals the
  book's Euclidean topology for finite `Z`, and the neighborhoods are read
  relative to `L(Z)` (the extractor's flag-4 reading, the two coinciding); C is
  transcribed from the book's own Lecture-7 restatement rather than
  instantiating Lecture 2's metric-ball Definition C1 (topologically
  equivalent, but not the literal text of this axiom); (ii) the conclusion
  reuses `Represents` (`L02-D1`) on the first-class `Lottery.expectedUtility`,
  definitionally the book's display; (iii) quantifier order `∃ v, ∀ p q`
  (extractor flag 3); (iv) no constraint on `v` (flag 6) and no nonemptiness of
  `Z` (flag 2 — flagged, not added; the statement is well-formed and true
  without it); (v) one-way scope — the converse (p. 103 examples discussion)
  and the uniqueness of the `v`'s (pp. 104–105) are separate items (flag 5).

---

### `L07-C1` — `Rubinstein.Lecture07.WeakPreference.continuous_weakMono_additive_iff_exists_probabilityVector_representation`

- **Lean names:**
  `Rubinstein.Lecture07.WeakPreference.continuous_weakMono_additive_iff_exists_probabilityVector_representation`
  (principal; declared in the Lecture-7 namespace, as Lecture 2's C1 ⇔ C2 Claim
  is), plus the section's setup vocabulary defined with it in
  `book/lean/Rubinstein/Lecture07/SubjectiveExpectedUtility.lean`:
  `Rubinstein.Lecture07.Bet` (the set of bets `B = ℝ^K`, printed pp. 106–107),
  `Rubinstein.Lecture01.WeakPreference.SatisfiesWeakMonotonicity` (Weak
  Monotonicity, printed p. 107), and
  `Rubinstein.Lecture01.WeakPreference.SatisfiesAdditivity` (Additivity, printed
  p. 107). The section's Continuity property and the representation condition are
  **reused**, not redefined: `WeakPreference.Continuous` (`L02-D3`) and
  `Represents` (`L02-D1`).
- **Book:** Lecture 7 "Expected Utility", printed p. 108 (PDF p. 118), the
  **"Claim"** of the section *Subjective Expected Utility (de Finetti's)*
  (printed pp. 106–109); setup (bets, `B = ℝ^K`) and the three properties
  printed pp. 106–107. · **Type:** Claim. · **Statement:** a preference relation
  `≽` on the set `B = ℝ^K` of bets satisfies Continuity, Weak Monotonicity, and
  Additivity **if and only if** there is a vector `(π₁, …, π_K)` of non-negative
  numbers summing to 1 such that for all bets `x, y`:
  `x ≽ y ⟺ Σ_k π_k x_k ≥ Σ_k π_k y_k`.
- **Modeling:** `B = ℝ^K` rendered as the full function space
  `Bet K := Fin K → ℝ` (whole space, no restriction); "Continuity: the standard
  continuity property used on the Euclidean space" rendered by **reusing**
  Lecture 2's Definition C1 `WeakPreference.Continuous` at `X = Bet K` — the
  `[MetricSpace]` it consumes resolves to Mathlib's fixed Pi (sup-metric)
  instance on the concrete carrier, which generates the same topology as the
  book's Euclidean distance on finite-dimensional `ℝ^K`, and the C1 predicate is
  invariant across metrics generating the same topology; no `K ≥ 1` hypothesis
  (the book states none, and at `K = 0` both sides of the biconditional are
  unsatisfiable, so the equivalence holds vacuously). Full rationale in the file
  docstrings (`book/lean/Rubinstein/Lecture07/SubjectiveExpectedUtility.lean`).

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| "a race with `K` horses" — `K` exclusive, exhaustive events (setup, p. 107) | `{K : ℕ}` (implicit) | FAITHFUL | the number of events, a free datum; **no `K ≥ 1` added** — the book states none and none is needed: at `K = 0` both sides of the iff are unsatisfiable (Weak Monotonicity's vacuously-true antecedent would force `x ≻ x`, impossible for the derived strict relation; and no `π` on an empty index sums to 1), so the biconditional holds vacuously there |
| "a bet is a vector `(x₁, …, x_K)` … `x_k` can be any real number. Let `B` be the set of all bets" (p. 107) | the carrier `Bet K = Fin K → ℝ` of `w`'s type | FAITHFUL | the whole space `ℝ^K` — every coordinate an arbitrary real, no sign/boundedness restriction |
| "A preference relation `≽`" on `B` — the book's standing complete + transitive notion (Lecture 1), subject of the whole biconditional | `(w : WeakPreference (Bet K))` | FAITHFUL | borne by the input's *type*, not an added premise; `WeakPreference` = `L01-D2`, the audited rendering of a Rubinstein preference (refl + complete-on-distinct + trans); it stands on **both** directions of the iff, as in the book |
| — (conclusion) — the Claim's biconditional: `≽` satisfies Continuity ∧ Weak Monotonicity ∧ Additivity **iff** ∃ `π ≥ 0` with `Σ π_k = 1` and `∀ x y, x ≽ y ⟺ Σ π_k x_k ≥ Σ π_k y_k` | `(w.Continuous ∧ w.SatisfiesWeakMonotonicity ∧ w.SatisfiesAdditivity) ↔ ∃ π : Fin K → ℝ, (∀ k, 0 ≤ π k) ∧ (∑ k, π k) = 1 ∧ Represents w (fun x => ∑ k, π k * x k)` | FAITHFUL | the whole assertion (both directions, to be proven); the three properties sit **inside the left side of the iff** — they are what the equivalence is about, not premises of the theorem — and the existence of `π` (with its two side conditions and the inner `∀ x y` biconditional = `Represents`, `L02-D1`, definitionally the book's display) sits wholly inside the right side; only existence of `π` is claimed (the book claims no uniqueness) |

- **Instances:** none — the signature carries no typeclass constraint on any
  free type (there is no free carrier: `Bet K = Fin K → ℝ` is concrete; the
  `MetricSpace (Bet K)` that `Continuous` consumes and the `Fintype (Fin K)`
  that the sums consume are Mathlib's fixed instances on that concrete type,
  not premises the caller must supply).
- **Laundering:** the theorem has **no Prop premises at all** — everything meant
  to be proven (both directions of the equivalence, and the existence of `π`)
  is in the conclusion; the three properties are the book's genuine left-hand
  side of the iff, not hypotheses of the theorem, and the nonnegativity / sum-1
  conditions on `π` are bundled inside the existential, not extracted as inputs.
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls
  surfaced for gate (a): (i) Continuity = reuse of Lecture-2 C1
  (`WeakPreference.Continuous`) at the Pi (sup) metric on the concrete
  `Fin K → ℝ` — same topology as the book's Euclidean distance, and the C1
  predicate is metric-invariant within a topology, so no mathematics changes
  (the book itself declines to restate the property, deferring to the
  standard one); (ii) Weak Monotonicity: strict `>` in **every** coordinate in
  the antecedent, **strict** `≻` (`WeakPreference.Strict`, glyph-verified) in
  the conclusion, one-way; (iii) Additivity: **weak** `≽` on both sides,
  one-way, `z` ranging over **all** bets; the book's strict parenthetical is a
  consequence, not a condition, and is not part of the definition;
  (iv) no `K ≥ 1` (see the `K` row — at `K = 0` the biconditional is vacuously
  true because both sides are unsatisfiable, machine-checked); (v) `π`'s two
  side conditions written out explicitly (`∀ k, 0 ≤ π k`, `(∑ k, π k) = 1`)
  exactly as the book lists them, rather than as `stdSimplex` membership
  (identical content, more literal); (vi) quantifier order `∃ π, ∀ x y` —
  one vector first, then the representation biconditional over all pairs.
