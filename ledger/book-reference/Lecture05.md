# book-reference — Lecture 05 (Demand: Consumer Choice)

Faithfulness ledger for Lecture 05. **Format spec + example entry live in
[`_format.md`](_format.md).** Every entry keeps its per-hypothesis
FAITHFUL / LEAN-ONLY / OUR-ANSWER / BOOK-ISSUE / DRIFT table (`OUR-ANSWER` only on an
authored deliverable, per `_format.md`). When working an item, read `_format.md` + `_precedents.md` +
this file only.

---

### `L05-C1` — `Rubinstein.Lecture05.exists_isBestIn_budgetSet_of_isContinuous`

- **Lean names:** `Rubinstein.Lecture05.exists_isBestIn_budgetSet_of_isContinuous`
  (principal), `Rubinstein.Lecture05.budgetSet` (the budget set `B(p, w)`, printed
  p. 66 inline definition — the Claim's stated domain object, shared vocabulary for
  the whole lecture).
- **Book:** Lecture 5 "Demand: Consumer Choice", § "The consumer's problem", printed
  p. 67 (PDF p. 77); budget-set setting on printed p. 66 (PDF p. 76); standing
  commodity space continued from Lecture 4 ("we continue to have X = ℝ^K₊", p. 66).
  Unnumbered, unnamed Claim (the book's bare heading "Claim:"). · **Type:** Claim. ·
  **Statement:** "If `≿` is a continuous relation, then any consumer problem has a
  solution" — for every price vector `p` with all components strictly positive and
  every wealth `w > 0`, the budget set `B(p, w) = {x ∈ X | p·x ≤ w}` contains a
  `≿`-best bundle (a bundle weakly preferred to every bundle of `B(p, w)`).
- **Modeling:** commodity space `ℝ^K₊` = `↥(nonnegOrthant K)` (`L04-D1`); `≿` =
  `WeakPreference` (`L01-D2`); continuity = `pref.IsContinuous` (`L04-D4`, the book's
  own Lecture-4 specialization of Lecture 2's continuity to `ℝ^K₊` with the standard
  Euclidean `d`); "solution" = "`≿`-best bundle in `B(p, w)`" = the reused
  `WeakPreference.IsBestIn` (`L03`, `Set`-carrier, weak `≿`, membership included);
  `budgetSet p w = {x | ∑ₖ pₖ xₖ ≤ w}` is totalized over all `(p, w)` with the
  standing positivity carried by the Claim's explicit hypotheses (playbook A5). Full
  rationale in the file docstrings (§ "The budget set", § "The Claim").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, L4 p. 48, continued L5 p. 66) | `{K : ℕ}` (implicit, inferred from `pref`) | FAITHFUL | the standing commodity count, a free datum; no `K ≥ 1` imposed (the extractor's mild inferred flag) — at `K = 0` the carrier is a single point lying in `B(p, w)` (empty sum `0 ≤ w` by `hw`) and `≿`-best by reflexivity, so the Claim is (non-vacuously) true there; leaving `K` free is a faithful generalization containing the book's claim, matching `L04-D1`–`L04-D4`/`L04-C1` |
| commodity space `X = ℝ^K₊` (p. 66: "we continue to have X = ℝ^K₊") | carrier `↥(nonnegOrthant K)` | FAITHFUL | reuses the `L04-D1` rendering of `{x : xₖ ≥ 0 ∀k}`; all order/metric structure used lives on the codomain `ℝ` (§7 red lines 4–6) |
| `≿` is a preference relation on `X` (standing consumer setting — the extractor's inferred flag: the Claim's word "relation" read as the standing *preference* relation, complete + transitive) | `(pref : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the object studied; `WeakPreference` = `L01-D2` (refl + complete-on-distinct + trans), the audited faithful rendering of a Rubinstein preference relation — borne by the input's *type*, not an added premise; carried from the standing setting exactly as the extractor resolved it |
| `≿` is **continuous** (the Claim's explicit "if …" hypothesis; Lecture 2's definition, in the `ℝ^K₊` setting) | `(hcont : pref.IsContinuous)` | FAITHFUL | `IsContinuous` = `L04-D4`, the book's own specialization of the Lecture-2 continuity definition (C1, equivalently C2) to `X = ℝ^K₊` with the standard Euclidean `d` — the standing continuity notion of the consumer setting Lecture 5 continues; `L04-D4` records the single-`ε`/two-radius equivalence |
| price vector `p` (setting of `B(p, w)`, p. 66) | `(p : Fin K → ℝ)` | FAITHFUL | universally quantified datum — "**any** consumer problem" |
| `p` is a vector of **positive** numbers (p. 66) | `(hp : ∀ k, 0 < p k)` | FAITHFUL | the book's strictly positive prices — not widened to `p ≥ 0` (the extractor's flag 5) |
| wealth `w` (setting of `B(p, w)`, p. 66) | `(w : ℝ)` | FAITHFUL | universally quantified datum — "**any** consumer problem" |
| `w` is a **positive** number (p. 66) | `(hw : 0 < w)` | FAITHFUL | the book's strictly positive wealth — not widened to `w ≥ 0` |
| — (conclusion) — the consumer problem for `(p, w)` **has a solution**: some `x* ∈ B(p, w)` with `x* ≿ y` for all `y ∈ B(p, w)` | `∃ x : ↥(nonnegOrthant K), pref.IsBestIn (budgetSet p w) x` | FAITHFUL | the conclusion (to be proven), **not** a premise; `IsBestIn` = `x ∈ B(p, w) ∧ ∀ y ∈ B(p, w), x ≿ y` — the `≿`-maximum reading pinned by the extractor (the book's "`≿`-best bundle", weak `≿`), not mere maximality. Existence only, no uniqueness (uniqueness is `L05-C2`) |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)`); the only order used lives
  on `ℝ` — the codomain of bundles (`x.val k : ℝ`), prices, and wealth. (`budgetSet`
  likewise carries no instance; its `∑` over `Fin K` uses only the ambient
  `Fintype (Fin K)` intrinsic to "K commodities".)
- **Laundering:** the existence of a solution — the thing to be *proven* — sits
  entirely in the **conclusion** (`∃ x, …`); the hypotheses are only the data
  (`pref`, `p`, `w`) and the book's genuine "if …" / setting conditions (`hcont`,
  `hp`, `hw`). `budgetSet` is a definition with no conclusion to launder.
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls
  surfaced for gate (a): (i) "continuous relation" = `IsContinuous` (`L04-D4`, the
  Lecture-4 single-`ε` form of Lecture 2's C1 on `ℝ^K₊` with Euclidean `d`);
  (ii) "solution" = reused `WeakPreference.IsBestIn` (`L03`) — the `≿`-maximum, per
  the extractor's pinned reading; (iii) `budgetSet` totalized over all `(p, w)`,
  positivity carried by the Claim's explicit hypotheses; (iv) `K : ℕ` left free
  (no `K ≥ 1`).

---

### `L05-C2` — `Rubinstein.Lecture05.isConvexSet_setOf_isBestIn_budgetSet_of_isConvex1`

- **Lean names:** `Rubinstein.Lecture05.isConvexSet_setOf_isBestIn_budgetSet_of_isConvex1`
  (principal — part 1, the book's headline about the consumer problem `B(p, w)`),
  `Rubinstein.Lecture05.isConvexSet_setOf_isBestIn_of_isConvex1` (part 1, the book's
  parenthetical "(or any other convex set)" — an arbitrary convex choice set `A` in
  place of `B(p, w)`), `Rubinstein.Lecture05.eq_of_isBestIn_budgetSet_of_isStrictlyConvex`
  (part 2 — at most one solution under strict convexity). The convex-set-of-bundles
  predicate `Rubinstein.Lecture05.IsConvexSet` is **internal statement-vocabulary**
  (the book's *recalled* ambient convex-set notion, Lecture 4 printed p. 52, not a
  book Definition) and is unregistered (CLAUDE.md §2.8), like `IsQuasiconcaveOnOrthant`
  for `L04-C3`.
- **Book:** Lecture 5 "Demand: Consumer Choice", § "The consumer's problem",
  printed p. 67 (statement) and p. 68 (proof) = PDF pp. 77–78; budget-set setting
  on printed p. 66. Unnumbered, unnamed two-part Claim (the book's bare heading
  "Claim:"). · **Type:** Claim (two one-way implications). · **Statement:**
  "1. If `≿` is convex, then the set of solutions to the consumer problem `B(p, w)`
  (or any other convex set) is convex. 2. If `≿` is strictly convex, then every
  consumer problem has at most one solution." Both parts hypothesize the **weak**
  `≿` (extractor's glyph verification); neither asserts existence of a solution.
- **Modeling:** "convex" = `IsConvex1` (`L04-D5`, the book's headline convexity
  definition — after `L04-C2` the book says "convex" unqualified; unconditionally
  interchangeable with `IsConvex2`/`IsConvex3` via `isConvex_tfae`, so the
  representative is immaterial — same treatment as `L04-C3`/`L04-C7`); "strictly
  convex" = `IsStrictlyConvex` (`L04-D8`, the book's exact definition); "solution" =
  `WeakPreference.IsBestIn` (`L03`), as `L05-C1`; "the set of solutions … is convex"
  = `IsConvexSet {x | pref.IsBestIn … x}`, the book's recalled convex-set notion
  (p. 52, `λ ∈ (0, 1)`) as a named predicate over `convexCombination` (the subtype
  carrier is not a module, so Mathlib `Convex` does not apply; endpoint coefficients
  are automatic). **Scope call (the extractor's flagged parenthetical, delegated to
  the owning worker for this run):** part 1 is rendered as **both** forms — headline
  budget-set and arbitrary-convex-set — the union of the two readings the extractor
  laid out; the headline is *not* derived by premise from the general form (that
  `B(p, w)` is convex is the book's inline p. 66 fact, derived content cited by the
  p. 68 proof, never a hypothesis). Part 2 budget sets only (the parenthetical is
  part 1's alone — extractor's instruction). Full rationale in the file docstrings
  (§ "Convex sets of bundles", § "The two-part Claim").

**Part 1, headline — `isConvexSet_setOf_isBestIn_budgetSet_of_isConvex1`:** solutions of the consumer problem form a convex set.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, L4 p. 48, continued L5 p. 66) | `{K : ℕ}` (implicit, inferred from `pref`) | FAITHFUL | the standing commodity count, a free datum; no `K ≥ 1` (at `K = 0` the carrier is a single point and the claim holds) — matching `L05-C1` |
| commodity space `X = ℝ^K₊` (p. 66: "we continue to have X = ℝ^K₊") | carrier `↥(nonnegOrthant K)` | FAITHFUL | the `L04-D1` rendering; all order structure used lives on the codomain `ℝ` (§7 red lines 4–6) |
| `≿` is a preference relation on `X` (standing consumer setting — the extractor's inferred flag 1: the Claim's bare "`≿`" read as the standing *preference* relation, complete + transitive) | `(pref : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the object studied; `WeakPreference` = `L01-D2`, borne by the input's *type*, not an added premise — carried from the standing setting exactly as the extractor resolved it |
| `≿` is **convex** (part 1's explicit "if …" hypothesis; any of Lecture 4's three equivalent definitions) | `(hconv : pref.IsConvex1)` | FAITHFUL | the book's unqualified "convex" rendered by the headline definition (`L04-D5`); `IsConvex1 ⟺ IsConvex2 ⟺ IsConvex3` unconditionally (`L04-C2`, proven), so no strengthening and no loss — extractor's hypothesis 3 lists the three as interchangeable |
| price vector `p` (setting of `B(p, w)`, p. 66) | `(p : Fin K → ℝ)` | FAITHFUL | universally quantified datum — "for every budget set" |
| `p` is a vector of **positive** numbers (p. 66) | `(hp : ∀ k, 0 < p k)` | FAITHFUL | the book's strictly positive prices, as `L05-C1` |
| wealth `w` (setting of `B(p, w)`, p. 66) | `(w : ℝ)` | FAITHFUL | universally quantified datum |
| `w` is a **positive** number (p. 66) | `(hw : 0 < w)` | FAITHFUL | the book's strictly positive wealth, as `L05-C1` |
| — (conclusion) — the set of solutions to the consumer problem `B(p, w)` is convex | `IsConvexSet { x \| pref.IsBestIn (budgetSet p w) x }` | FAITHFUL | the conclusion (to be proven), **not** a premise: closure of the literal solution set under `α ∈ (0, 1)` combinations — the book's recalled convex-set definition (p. 52); endpoints automatic; the empty solution set is allowed (no nonemptiness assumed — existence was `L05-C1`, not carried here) |

**Part 1, parenthetical — `isConvexSet_setOf_isBestIn_of_isConvex1`:** for any other convex choice set `A`, the `≿`-best elements of `A` form a convex set.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`, carrier, `≿`, convexity of `≿` — as the headline form | `{K : ℕ}`, carrier `↥(nonnegOrthant K)` (no instance), `(pref : WeakPreference …)`, `(hconv : pref.IsConvex1)` | FAITHFUL | identical to the four rows above |
| "any other convex set" — the choice set substituted for `B(p, w)` | `(A : Set ↥(nonnegOrthant K))` | FAITHFUL | universally quantified datum — the parenthetical's arbitrary set of bundles; the extractor's pinned reading (choice set in place of `B(p, w)`, "solution" = `≿`-best element of `A`) |
| … that set is **convex** | `(hA : IsConvexSet A)` | FAITHFUL | the parenthetical's only condition on `A` — the book's recalled convex-set notion; **no** nonemptiness / compactness / boundedness added (the book gives none — extractor's flag 3) |
| — (conclusion) — the set of solutions on that set is convex | `IsConvexSet { x \| pref.IsBestIn A x }` | FAITHFUL | the conclusion (to be proven), not a premise; empty allowed, as the headline form |

**Part 2 — `eq_of_isBestIn_budgetSet_of_isStrictlyConvex`:** at most one solution under strict convexity.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`, carrier, `≿` — standing, as part 1 | `{K : ℕ}`, carrier `↥(nonnegOrthant K)` (no instance), `(pref : WeakPreference …)` | FAITHFUL | identical to part 1's standing rows |
| `≿` is **strictly convex** (part 2's explicit "if …" hypothesis) | `(hstrict : pref.IsStrictlyConvex)` | FAITHFUL | `IsStrictlyConvex` = `L04-D8`, Lecture 4's exact definition (`a ≿ y`, `b ≿ y`, `a ≠ b`, `λ ∈ (0,1)` ⇒ `λa + (1−λ)b ≻ y`); **no** continuity added (extractor: "continuity is not a hypothesis here") |
| "every consumer problem" — the data `(p, w)` with positive prices and wealth (p. 66) | `(p : Fin K → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w)` | FAITHFUL | as `L05-C1` / part 1; part 2 is stated **only** for budget sets — the parenthetical is not extended (extractor's instruction) |
| "if `x` and `y` are both solutions to the same consumer problem" — the antecedent of "at most one" | `(x y : ↥(nonnegOrthant K)) (hx : pref.IsBestIn (budgetSet p w) x) (hy : pref.IsBestIn (budgetSet p w) y)` | FAITHFUL | the two putative solutions of the book's "at most one" and their solutionhood — the antecedent of the book's conclusion shape, genuine inputs (nothing here is meant to be proven; existence is **not** among them) |
| — (conclusion) — "has at most one solution": the two coincide | `x = y` | FAITHFUL | the conclusion (to be proven); bundle equality on the carrier. Existence is **not** asserted — "at most one", exactly the book |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)`), for all three theorems;
  the only order used lives on `ℝ`. `IsConvexSet` likewise carries no instance
  (`convexCombination` keeps orthant-membership internal, `L04-D5`–`D8` precedent).
- **Laundering:** the things to be *proven* sit entirely in the conclusions
  (`IsConvexSet {…}` / `x = y`); the hypotheses are only the data (`pref`, `p`, `w`,
  `A`, `x`, `y`) and the book's genuine "if …" / setting conditions (`hconv` /
  `hstrict` / `hA` / `hp` / `hw` / `hx` / `hy`). In particular the convexity of
  `B(p, w)` itself (the book's inline p. 66 fact, cited by the p. 68 proof) is
  **derived content — nowhere a premise**; and solution-existence is neither assumed
  nor smuggled (part 1 covers the empty solution set; part 2 is pure at-most-one).
  **Sniff-test** (real-valued, so concrete witnesses, not `decide`; scratch
  `L05C2Sniff.lean`, type-checks with zero `sorry`): (a) part 1's hypotheses jointly
  satisfiable — total indifference on `ℝ^1₊` is `IsConvex1`, with `p = (1)`,
  `w = 1 > 0`, and `IsConvexSet Set.univ` for the parenthetical's `hA`; (b) part 1
  non-vacuous — under that preference the bundles `(0)` and `(1)` are two **distinct**
  solutions of `B((1), 1)`, so the conclusion's "both solutions" antecedents are
  realizable, not empty; (c) part 2's hypotheses jointly satisfiable — "more is
  better" on `ℝ^1₊` (`rel x y := y₀ ≤ x₀`) is proven `IsStrictlyConvex`, and the
  bundle `(1)` is proven a solution of its `B((1), 1)`; (d) part 2's conclusion is
  no setup-tautology — total indifference is proven **not** strictly convex, and it
  has the two distinct solutions of (b), so `x = y` genuinely rides on `hstrict`.
- **Verdict:** **all rows FAITHFUL; no DRIFT, no LEAN-ONLY.** Design calls surfaced
  for gate (a): (i) "convex" = `IsConvex1` (`L04-D5`; representative immaterial by
  `L04-C2`); (ii) "strictly convex" = `IsStrictlyConvex` (`L04-D8`) verbatim;
  (iii) "…is convex" (both the hypothesis on `A` and the conclusions) = the named
  internal predicate `IsConvexSet` — the book's own recalled p. 52 convex-set
  definition with `α ∈ (0, 1)` (endpoints automatic), over `convexCombination`;
  (iv) **scope**: part 1 rendered as both the budget-set headline and the
  parenthetical's arbitrary-convex-set form (the extractor's flag 3, resolved by the
  owning worker under this run's delegation), part 2 budget sets only;
  (v) positivity of `p`, `w` as explicit hypotheses, as `L05-C1`; (vi) `K : ℕ` left
  free (no `K ≥ 1`).

---

### `L05-C3` — `Rubinstein.Lecture05.value_div_price_le_of_isBestIn_budgetSet_of_pos`

- **Book:** Lecture 5 "Demand: Consumer Choice", § "The Consumer Problem with
  Differentiable Preferences", printed p. 68 (PDF p. 78; proof same page, fig. 5.1
  printed p. 69); budget-set setting on printed p. 66; differentiability apparatus
  from Lecture 4 (printed pp. 61–62). Unnumbered, unnamed Claim (the third Claim of
  Lecture 5). · **Type:** Claim (one-way implication — a **necessary** condition
  only; the converse/sufficiency is the book's separate later Claim, printed
  pp. 69–70, not part of this item). · **Statement:** if the consumer's preferences
  are differentiable with subjective-value function `v`, `x*` is an optimal bundle
  of the consumer problem `B(p, w)`, and `k` is a consumed commodity (`x*_k > 0`),
  then `v_k(x*)/p_k ≥ v_j(x*)/p_j` for all other `j` (weak inequality).
- **Modeling:** the differentiability hypothesis is carried as the **witness pair**
  `(v, hv)` — `v : X → ℝ^K₊` a quantified datum and `hv` the `L04-D19` witnessing
  property `D_≿(x) = D_v(x)` at **every** `x` (global, per the extractor's note 6),
  the extractor's pinned faithful form for the book's "denote by `v(x*)` …"
  (ambiguity flag 2: conclusion asserted for **any** witnessing `v`); "differentiable"
  is the **formal `L04-D19` condition only** — no monotonicity/convexity conjunct
  (extractor ambiguity flag 1, reading (B), consistent with the registered `L04-D19`
  ambient-class call); "optimal bundle" = `WeakPreference.IsBestIn` on `budgetSet`,
  as `L05-C1`/`L05-C2`. Full rationale in the file docstrings
  (`DifferentiableConsumerProblem.lean`, § "The Claim").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, L4 p. 48, continued L5 p. 66) | `{K : ℕ}` (implicit, inferred from `pref`) | FAITHFUL | the standing commodity count, a free datum; no `K ≥ 1`/`K ≥ 2` imposed (extractor note 7: nothing in the book constrains `K`; at `K = 1` the conclusion's range "all other `j`" is empty and the claim trivially true) — matching `L05-C1`/`L05-C2` |
| commodity space `X = ℝ^K₊` (p. 66: "we continue to have X = ℝ^K₊") | carrier `↥(nonnegOrthant K)` | FAITHFUL | the `L04-D1` rendering; all order/arithmetic used lives on the codomain `ℝ` (§7 red lines 4–6) |
| `≿` is a preference relation on `X` (standing consumer setting — the extractor's inferred flag 4: the Claim's "the consumer's preferences" read as the standing complete + transitive preference relation) | `(pref : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the object studied; `WeakPreference` = `L01-D2`, borne by the input's *type*, not an added premise — carried from the standing setting exactly as the extractor resolved it |
| the subjective-value function `v : X → ℝ^K₊` of the differentiability hypothesis — the Claim's "denote by `v(x*) = (v₁(x*),…,v_K(x*))` the vector of subjective value numbers" (extractor hypothesis 4) | `(v : ↥(nonnegOrthant K) → ↥(nonnegOrthant K))` | FAITHFUL | the book's own type for a subjective-value function (codomain `ℝ^K₊` — nonnegative values are part of Lecture 4's definition, extractor hypothesis 3), a universally quantified datum; extractor ambiguity flag 2 rendered in its stated faithful form — the conclusion asserted for **any** function `v` that witnesses differentiability (the book's definite article is only well-formed on a fixed witness; no uniqueness is proven in the book) |
| `≿` is **differentiable** (Lecture 4's definition, at every `x ∈ X` — extractor hypothesis 3, global per note 6) | `(hv : ∀ x, improvementDirSet pref x = valueEvalSet v x)` | FAITHFUL | the literal `L04-D19` witnessing property `D_≿(x) = D_v(x)` at every bundle — **global** differentiability exactly as the book assumes it (not weakened to "at `x*`", extractor note 6); `(v, hv)` implies `pref.IsDifferentiable`, so nothing of "the preferences are differentiable" is dropped; **no** monotonicity/convexity conjunct is added (extractor flag 1, reading (B) — the confinement sentence is the ambient class per the registered `L04-D19` call; adding either would silently strengthen the premises, §7 red line 4) |
| price vector `p` (setting of `B(p, w)`, p. 66) | `(p : Fin K → ℝ)` | FAITHFUL | universally quantified datum of the consumer problem |
| `p` is a vector of **positive** numbers (p. 66 standing setting; extractor hypothesis 5 / inferred flag 3) | `(hp : ∀ k, 0 < p k)` | FAITHFUL | the book's strictly positive prices, as `L05-C1`/`L05-C2`; also exactly what makes the conclusion's divisions `/p_k`, `/p_j` well-defined (the extractor's flag 3) |
| wealth `w` (setting of `B(p, w)`, p. 66) | `(w : ℝ)` | FAITHFUL | universally quantified datum |
| `w` is a **positive** number (p. 66 standing setting) | `(hw : 0 < w)` | FAITHFUL | the book's strictly positive wealth, as `L05-C1`/`L05-C2` |
| `x*` is an **optimal bundle** in the consumer problem `B(p, w)`: `x* ∈ B(p, w)` and `x* ≽ y` for every `y ∈ B(p, w)` (extractor hypothesis 6, weak-`≽` maximality, glyph verified) | `(xstar : ↥(nonnegOrthant K)) (hopt : pref.IsBestIn (budgetSet p w) xstar)` | FAITHFUL | `IsBestIn` = `x ∈ B(p, w) ∧ ∀ y ∈ B(p, w), x ≿ y`, the `≿`-best-bundle reading pinned for `L05-C1`; a genuine premise of the book's "if …" |
| `k` is a **consumed** commodity: `x*_k > 0` (extractor hypothesis 7, the book's own gloss "i.e., `x*_k > 0`") | `(k : Fin K) (hk : 0 < xstar.val k)` | FAITHFUL | the commodity index as a datum plus the book's literal positivity condition |
| — (conclusion) — `v_k(x*)/p_k ≥ v_j(x*)/p_j` **for all other `j`** (weak inequality, verified on the page image; extractor flag 5: "other" = `j ≠ k`) | `∀ j : Fin K, j ≠ k → (v xstar).val j / p j ≤ (v xstar).val k / p k` | FAITHFUL | the conclusion (to be proven), **not** a premise; the book's weak `≥` written with `≤` (orientation flip only); the `∀ j ≠ k` quantifier lives in the conclusion, matching the book's logical shape; real division, well-defined by `hp` |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)`); the only order/arithmetic
  used lives on `ℝ` (components `(v xstar).val j`, prices `p j`, and their quotients).
- **Laundering:** the ratio inequality — the thing to be *proven* — sits entirely in
  the **conclusion**; the hypotheses are only the data (`pref`, `v`, `p`, `w`,
  `xstar`, `k`) and the book's genuine "if …" / setting conditions (`hv`, `hp`,
  `hw`, `hopt`, `hk`). In particular the witnessing property `hv` is the book's
  *assumed* differentiability (the "Assume that …" clause), not derived content.
  **Sniff-test** (real-valued, so concrete witnesses, not `decide`; scratch
  `L05C3Sniff.lean`, compiles with no errors): (a) hypotheses jointly satisfiable —
  total indifference on `ℝ^2₊` with `v ≡ 0` (proven witnessing: both `D_≿(x)` and
  `D_v(x)` are `∅`), `p = (1,1)`, `w = 2`, `x* = (1,1)`, `k = 0`, every premise
  discharged concretely; (b) contentful and true — linear preference
  `a ≿ b ↔ b₀+b₁ ≤ a₀+a₁` on `ℝ^2₊` with **proven** witness `v ≡ (1,1)` and proven
  optimality of `x* = (1,0)` in `B((1,2), 1)`, where the conclusion instance is the
  non-trivial `1/2 ≤ 1`, verified directly; (c) the consumed-commodity hypothesis
  `hk` is **load-bearing** — on model (b) the `k = 1, j = 0` instance (`1 ≤ 1/2`) is
  proven **false**, and commodity `1` is exactly the non-consumed one (`x*₁ = 0`),
  so the statement is neither vacuous nor a tautology of the remaining hypotheses.
- **Verdict:** **all rows FAITHFUL; no DRIFT, no LEAN-ONLY.** Design calls surfaced
  for gate (a): (i) the differentiability hypothesis carried as the witness pair
  `(v, hv)` with `v` universally quantified — the extractor's flag-2 faithful form
  (conclusion asserted for any witnessing `v`); (ii) "differentiable" = the formal
  `L04-D19` set-equality condition only, **no** monotonicity/convexity conjunct
  (extractor flag 1, reading (B), consistent with the registered `L04-D19`
  ambient-class call); (iii) `hv` global (`∀ x`), not weakened to `x*` (extractor
  note 6); (iv) conclusion rendered with `≤` (orientation flip of the book's weak
  `≥`) and "for all other `j`" = `j ≠ k` inside the conclusion; (v) positivity of
  `p`, `w` as explicit hypotheses, as `L05-C1`/`L05-C2`; (vi) `K : ℕ` left free (no
  `K ≥ 2`); (vii) placed in the new concept file
  `book/lean/Rubinstein/Lecture05/DifferentiableConsumerProblem.lean` (the book's next
  section, distinct apparatus; `ConsumerProblem.lean` at the split threshold).

---

### `L05-C4` — `Rubinstein.Lecture05.value_mul_price_eq_of_isBestIn_budgetSet_of_pos_pos`

- **Book:** Lecture 5 "Demand: Consumer Choice", § "The Consumer Problem with
  Differentiable Preferences", printed p. 69 (PDF p. 79, immediately after
  fig. 5.1); budget-set setting on printed p. 66; differentiability apparatus
  from Lecture 4 (printed pp. 61–62). The book's own label is **"Conclusion"**
  (unnumbered, unnamed; not one of the four standard types) — a corollary of
  the immediately preceding Claim (`L05-C3`), stated without its own proof. ·
  **Type:** Conclusion (the book's label; a corollary-grade claim, one-way
  implication only — no converse asserted). · **Statement:** if `x*` is a
  solution to the consumer problem `B(p, w)` and both `x*_k > 0` and
  `x*_j > 0`, then the ratio `v_k(x*)/v_j(x*)` equals the price ratio
  `p_k/p_j`.
- **Modeling:** standing setup **identical to `L05-C3`, hypothesis for
  hypothesis** (the Conclusion's sentence restates none of it and inherits the
  section context — extractor hypotheses 1–4): witness pair `(v, hv)` with `v`
  a quantified datum and `hv` the global `L04-D19` witnessing property;
  "differentiable" = the formal `L04-D19` condition only (extractor ambiguity
  flag 2, resolved by the registered `L04-D19`/`L05-C3` ambient-class
  precedent); "solution" = `WeakPreference.IsBestIn` on `budgetSet`. **The
  conclusion is rendered cross-multiplied** — `v_k(x*)·p_j = p_k·v_j(x*)`, the
  extractor's ambiguity flag 1 reading (b) — the item's key design call; full
  rationale in the file docstring (§ "The Conclusion",
  `DifferentiableConsumerProblem.lean`).

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, L4 p. 48, continued L5 p. 66; extractor inferred flag 3: `K` and the index range left implicit by the book) | `{K : ℕ}` (implicit, inferred from `pref`) | FAITHFUL | the standing commodity count, a free datum; no `K ≥ 1`/`K ≥ 2` imposed — matching `L05-C1`–`L05-C3` |
| commodity space `X = ℝ^K₊` (p. 66: "we continue to have X = ℝ^K₊"; extractor hypothesis 1) | carrier `↥(nonnegOrthant K)` | FAITHFUL | the `L04-D1` rendering; all order/arithmetic used lives on the codomain `ℝ` (§7 red lines 4–6) |
| `≿` is a preference relation on `X` (standing, complete + transitive — extractor hypothesis 2) | `(pref : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the object studied; `WeakPreference` = `L01-D2`, borne by the input's *type*, not an added premise — as `L05-C1`–`L05-C3` |
| the subjective-value function `v : X → ℝ^K₊` of the differentiability hypothesis (extractor hypothesis 4: "v(x\*) = (v₁(x\*),…,v_K(x\*)) denotes the vector of subjective value numbers") | `(v : ↥(nonnegOrthant K) → ↥(nonnegOrthant K))` | FAITHFUL | the book's own type for a subjective-value function, a universally quantified datum; extractor inferred flag 2 rendered exactly as `L05-C3`: the conclusion asserted for **any** function `v` witnessing differentiability (Lecture 4 asserts only existence of a witness, no uniqueness) |
| `≿` is **differentiable** (standing, carried from the preceding Claim's setup / the section — extractor hypothesis 4) | `(hv : ∀ x, improvementDirSet pref x = valueEvalSet v x)` | FAITHFUL | the literal `L04-D19` witnessing property `D_≿(x) = D_v(x)` at every bundle — global, exactly as `L05-C3`; no monotonicity/convexity conjunct added (extractor ambiguity flag 2, resolved per the registered `L04-D19` ambient-class call — adding either would silently strengthen the premises, §7 red line 4) |
| price vector `p` (setting of `B(p, w)`, p. 66 — extractor hypothesis 3) | `(p : Fin K → ℝ)` | FAITHFUL | universally quantified datum of the consumer problem |
| `p` is a vector of **positive** numbers (p. 66 standing setting — extractor hypothesis 3) | `(hp : ∀ k, 0 < p k)` | FAITHFUL | the book's strictly positive prices, as `L05-C1`–`L05-C3`; also what makes the book's price ratio `p_k/p_j` well-defined |
| wealth `w` (setting of `B(p, w)`, p. 66 — extractor hypothesis 3) | `(w : ℝ)` | FAITHFUL | universally quantified datum |
| `w` is a **positive** number (p. 66 standing setting — extractor hypothesis 3) | `(hw : 0 < w)` | FAITHFUL | the book's strictly positive wealth, as `L05-C1`–`L05-C3` |
| `x*` is a **solution** to the consumer problem `B(p, w)`: `x* ∈ B(p, w)` and `x* ≽ y` for every `y ∈ B(p, w)` (extractor hypothesis 5) | `(xstar : ↥(nonnegOrthant K)) (hopt : pref.IsBestIn (budgetSet p w) xstar)` | FAITHFUL | `IsBestIn` = the `≿`-best-bundle reading pinned at `L05-C1` and used by `L05-C3`; a genuine premise of the book's "if …" |
| `x*_k > 0` — commodity `k` consumed (extractor hypothesis 6, the book's "both `x*_k > 0` …") | `(k : Fin K) (hk : 0 < xstar.val k)` | FAITHFUL | the commodity index as a datum plus the book's literal positivity condition |
| `x*_j > 0` — commodity `j` consumed (extractor hypothesis 7, "… and `x*_j > 0`") | `(j : Fin K) (hj : 0 < xstar.val j)` | FAITHFUL | ditto for `j`; **no distinctness `k ≠ j` imposed** (extractor inferred flag 1: the book states none — unlike the Claim's "for all other `j`"; at `k = j` the rendered equation is trivially true, so nothing is added or dropped) |
| — (conclusion) — "the ratio `v_k(x*)/v_j(x*)` must be equal to the price ratio `p_k/p_j`" | `(v xstar).val k * p j = p k * (v xstar).val j` | FAITHFUL | the conclusion (to be proven), **not** a premise — rendered **cross-multiplied** (extractor ambiguity flag 1, reading (b)): equal to the book's literal ratio equality in exactly the regime where the book's expression is mathematically well-formed (`v_j(x*) ≠ 0`; prices positive by `hp`), and precisely what the book's own derivation (`L05-C3` applied in both directions) yields, degenerate cases included. The literal quotient under Lean's totalized division would assert `0/0 = p_k/p_j` when `v(x*) = 0` — a claim the book does not make and false under the item's hypotheses; adding `v_j(x*) ≠ 0` as a premise would strengthen the hypotheses beyond the book (§7 red line 4). Division-free |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)`); the only
  order/arithmetic used lives on `ℝ` (components `(v xstar).val k`, prices
  `p j`, and their products).
- **Laundering:** the ratio equality — the thing to be *proven* — sits entirely
  in the **conclusion**; the hypotheses are only the data (`pref`, `v`, `p`,
  `w`, `xstar`, `k`, `j`) and the book's genuine "if …" / setting conditions
  (`hv`, `hp`, `hw`, `hopt`, `hk`, `hj`). The witnessing property `hv` is the
  section's *assumed* differentiability, not derived content. **Sniff-test**
  (real-valued, so concrete witnesses, not `decide`; scratch `L05C4Sniff.lean`,
  compiles with no errors and no `sorry`): (a) hypotheses jointly satisfiable —
  total indifference on `ℝ^2₊` with proven witness `v ≡ 0`, `p = (1,1)`,
  `w = 2`, `x* = (1,1)`, `k = 0`, `j = 1`, every premise discharged concretely,
  conclusion instance true (`0·1 = 1·0`); the same model proves the **literal
  quotient reading false** under totalized division (`0/0 = 0 ≠ 1 = p_k/p_j`),
  grounding the cross-multiplied design call; (b) contentful and true — linear
  preference `a ≿ b ↔ b₀+b₁ ≤ a₀+a₁` on `ℝ^2₊` with **proven** witness
  `v ≡ (1,1) ≠ 0` and proven optimality of the interior `x* = (1,1)` in
  `B((1,1), 2)`, both commodities consumed, `k = 0 ≠ j = 1`, conclusion
  instance `1·1 = 1·1` verified; (c) the second consumption hypothesis `hj` is
  **load-bearing** — on the same linear model with `p = (1,2)`, `w = 1`, the
  corner `x* = (1,0)` is proven optimal, every hypothesis except `hj` holds
  (`x*_1 = 0`), and the `(k,j) = (0,1)` conclusion instance (`1·2 = 1·1`) is
  proven **false** — so the statement is neither vacuous nor a tautology of the
  remaining hypotheses.
- **Verdict:** **all rows FAITHFUL; no DRIFT, no LEAN-ONLY.** Design calls
  surfaced for gate (a): (i) **the conclusion rendered cross-multiplied**
  `v_k(x*)·p_j = p_k·v_j(x*)` (extractor ambiguity flag 1, reading (b), resolved
  by the owning worker under this run's delegation — reading (a) is false under
  totalized division and would otherwise need a non-book premise
  `v_j(x*) ≠ 0`); (ii) "differentiable" = the formal `L04-D19` set equality
  only, no monotonicity/convexity conjunct (extractor ambiguity flag 2,
  resolved per the registered `L04-D19`/`L05-C3` precedent); (iii) the witness
  pair `(v, hv)` with `v` universally quantified and `hv` global (extractor
  inferred flag 2, as `L05-C3`); (iv) **no distinctness `k ≠ j`** (extractor
  inferred flag 1 — the book states none; `k = j` trivially true); (v)
  positivity of `p`, `w` as explicit hypotheses, as `L05-C1`–`L05-C3`; (vi)
  `K : ℕ` left free (extractor inferred flag 3); (vii) placed in
  `book/lean/Rubinstein/Lecture05/DifferentiableConsumerProblem.lean` beside `L05-C3`
  (same book section, same apparatus — one concept file, §2.3).

---

### `L05-C5` — `Rubinstein.Lecture05.isBestIn_budgetSet_of_value_div_price_le`

- **Book:** Lecture 5 "Demand: Consumer Choice", § "The Consumer Problem with
  Differentiable Preferences", printed p. 69 (statement), proof running onto
  p. 70 (PDF pp. 79–80); budget-set setting on printed p. 66; preference-property
  and differentiability apparatus from Lecture 4 (printed pp. 49, 52, 61–62).
  Unnumbered, unnamed Claim (the book's "sufficient conditions for maximization"
  claim). · **Type:** Claim (one-way implication — **sufficiency** only; the
  converse/necessity is the book's separate earlier Claim, printed p. 68 =
  `L05-C3`, with strictly weaker hypotheses). · **Statement:** if `≽` is strongly
  monotonic, convex, continuous, and differentiable (with subjective-value
  function `v`), and at `x*`: `px* = w` and `vₖ(x*)/pₖ ≥ vⱼ(x*)/pⱼ` for any `k`
  such that `x*ₖ > 0` and for any `j`, then `x*` is a solution to the consumer
  problem `B(p, w)` (weak `≽`, extractor's glyph verification).
- **Modeling:** the four preference-class hypotheses are the registered
  predicates one-for-one — "strongly monotonic" = `IsStronglyMonotone`
  (`L04-D2`), "convex" = `IsConvex1` (`L04-D5`, the book's unqualified "convex"
  as in `L05-C2`; interchangeable via `L04-C2`), "continuous" = `IsContinuous`
  (`L04-D4`, as `L05-C1`), "differentiable" = the witness pair `(v, hv)` with
  `v` a quantified datum and `hv` the global `L04-D19` witnessing property
  (exactly the `L05-C3`/`L05-C4` form; no monotonicity/convexity conjunct — the
  registered `L04-D19` ambient-class call; here the confinement adds nothing
  anyway, `hmono`/`hconv` being explicit, extractor note 4). **Witness
  quantification (extractor ambiguity flag 3, resolved by the owning worker
  under this run's delegation): reading (a)** — `hval` is a hypothesis about the
  *same quantified* `v`, so by currying the theorem is "if *some* witness `v` of
  differentiability satisfies the value-per-dollar condition at `x*`, then `x*`
  solves" (the weaker hypothesis, the book's practice of treating `v` as given,
  and what the book's one-witness proof establishes); reading (b) (the condition
  for *every* witness) would weaken the theorem and is not taken. "Solution" =
  `WeakPreference.IsBestIn` on `budgetSet`, as `L05-C1`–`L05-C4`. Full rationale
  in the file docstring (§ "The Claim — sufficient conditions",
  `DifferentiableConsumerProblem.lean`).

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, L4 p. 48, continued L5 p. 66) | `{K : ℕ}` (implicit, inferred from `pref`) | FAITHFUL | the standing commodity count, a free datum; no `K ≥ 1` imposed — matching `L05-C1`–`L05-C4` (at `K = 0` the premises `hbudget` + `hw` are unsatisfiable and the claim holds vacuously there; for `K ≥ 1` it is contentful — see sniff test) |
| commodity space `X = ℝ^K₊` (p. 66: "we continue to have X = ℝ^K₊" — extractor S1) | carrier `↥(nonnegOrthant K)` | FAITHFUL | the `L04-D1` rendering; all order/arithmetic used lives on the codomain `ℝ` (§7 red lines 4–6) |
| `≽` is a preference relation on `X` (standing consumer setting, complete + transitive — extractor S2) | `(pref : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the object studied; `WeakPreference` = `L01-D2`, borne by the input's *type*, not an added premise — as `L05-C1`–`L05-C4` |
| `≽` is **strongly monotonic** (the Claim's explicit hypothesis H1) | `(hmono : pref.IsStronglyMonotone)` | FAITHFUL | `IsStronglyMonotone` = `L04-D2`, the book's exact p. 49 definition (`(∀k, xₖ ≥ yₖ) ∧ x ≠ y ⇒ x ≻ y`) |
| `≽` is **convex** (H2; any of Lecture 4's three equivalent definitions) | `(hconv : pref.IsConvex1)` | FAITHFUL | the book's unqualified "convex" rendered by the headline definition (`L04-D5`), exactly as `L05-C2`; `IsConvex1 ⟺ IsConvex2 ⟺ IsConvex3` unconditionally (`L04-C2`, proven), so the representative is immaterial |
| `≽` is **continuous** (H3) | `(hcont : pref.IsContinuous)` | FAITHFUL | `IsContinuous` = `L04-D4`, the book's own Lecture-4 specialization of Lecture 2's continuity to `ℝ^K₊` with the standard Euclidean `d`, exactly as `L05-C1` |
| the subjective-value function `v : X → ℝ^K₊` of the differentiability hypothesis — "with subjective-value function `v`" (extractor H4/S5) | `(v : ↥(nonnegOrthant K) → ↥(nonnegOrthant K))` | FAITHFUL | the book's own type for a subjective-value function (codomain `ℝ^K₊` — nonnegative values are part of Lecture 4's definition, extractor S5), a universally quantified datum; with `hval` about this same `v`, this is the extractor's reading (a) of ambiguity flag 3 (∃-witness form by currying — see Modeling), the weaker hypothesis and the book's practice |
| `≽` is **differentiable** (H4, Lecture 4's sense, at every `x ∈ X`) | `(hv : ∀ x, improvementDirSet pref x = valueEvalSet v x)` | FAITHFUL | the literal `L04-D19` witnessing property `D_≽(x) = D_v(x)` at every bundle — global, exactly as `L05-C3`/`L05-C4`; `(v, hv)` implies `pref.IsDifferentiable`, so nothing of "differentiable" is dropped; no monotonicity/convexity conjunct added (the `L04-D19` ambient-class call; here redundant anyway — `hmono`, `hconv` explicit, extractor note 4) |
| price vector `p` (setting of `B(p, w)`, p. 66 — extractor S3) | `(p : Fin K → ℝ)` | FAITHFUL | universally quantified datum of the consumer problem |
| `p` is a vector of **positive** numbers (p. 66 standing setting — extractor S3) | `(hp : ∀ k, 0 < p k)` | FAITHFUL | the book's strictly positive prices, as `L05-C1`–`L05-C4`; also what makes `hval`'s divisions well-defined |
| wealth `w` (setting of `B(p, w)`, p. 66 — extractor S3) | `(w : ℝ)` | FAITHFUL | universally quantified datum |
| `w` is a **positive** number (p. 66 standing setting — extractor S3) | `(hw : 0 < w)` | FAITHFUL | the book's strictly positive wealth, as `L05-C1`–`L05-C4` |
| `x*` is a bundle (extractor S4: `x* ∈ X`) | `(xstar : ↥(nonnegOrthant K))` | FAITHFUL | the bundle datum; `x* ≥ 0` componentwise carried by the carrier subtype |
| `px* = w` — `x*` exhausts the budget (the Claim's first bullet, H5) | `(hbudget : ∑ k, p k * xstar.val k = w)` | FAITHFUL | the book's literal equality, with the same explicit inner product `p·x = ∑ₖ pₖxₖ` as `budgetSet`; in particular `x* ∈ B(p, w)` **follows** from it and is not a separate premise (it sits inside the conclusion's `IsBestIn`, derived) |
| `vₖ(x*)/pₖ ≥ vⱼ(x*)/pⱼ` for any `k` such that `x*ₖ > 0`, and **for any `j`** (the Claim's second bullet, H6; extractor's quantifier structure `∀k, (x*ₖ > 0 → ∀j, …)`) | `(hval : ∀ k, 0 < xstar.val k → ∀ j, (v xstar).val j / p j ≤ (v xstar).val k / p k)` | FAITHFUL | the book's exact quantifier structure; `j` **unrestricted** (the book's "for any `j`", unlike `L05-C3`'s "all *other* `j`"; `j = k` included, trivially true); the weak `≥` written with `≤` (orientation flip only, as `L05-C3`); real division, well-defined by `hp`. The common value `μ = vₖ(x*)/pₖ` across consumed `k` is a *consequence* (extractor's note), not a hypothesis — no `μ` appears |
| — (conclusion) — "`x*` is a solution to the consumer problem": `x* ∈ B(p, w)` and `x* ≽ z` for every `z ∈ B(p, w)` | `pref.IsBestIn (budgetSet p w) xstar` | FAITHFUL | the conclusion (to be proven), **not** a premise; `IsBestIn` = the weak-`≽` best-bundle reading pinned at `L05-C1` and used by `L05-C2`–`L05-C4`; its membership conjunct is derived from `hbudget`, not assumed |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)`); the only
  order/arithmetic used lives on `ℝ` (coordinates, prices, wealth, quotients).
- **Laundering:** solutionhood — the thing to be *proven* — sits entirely in the
  **conclusion** (`IsBestIn`, membership included); the hypotheses are only the
  data (`pref`, `v`, `p`, `w`, `xstar`) and the book's genuine "if …" / setting
  conditions (`hmono`, `hconv`, `hcont`, `hv`, `hp`, `hw`, `hbudget`, `hval`).
  `hv` is the book's *assumed* differentiability, `hbudget`/`hval` the Claim's
  own two bullets. **Sniff-test** (real-valued, so concrete witnesses, not
  `decide`; scratch `L05C5Sniff.lean`, compiles with no errors and no `sorry` of
  its own): (a) hypotheses **jointly satisfiable and the conclusion instance
  true** — the "total quantity" preference `a ≽ b ↔ b₀+b₁ ≤ a₀+a₁` on `ℝ²₊` is
  proven strongly monotonic, convex (`IsConvex1`), continuous, and
  differentiable with **proven** witness `v ≡ (1,1)`; with `p = (1,1)`, `w = 2`,
  `x* = (1,1)` every premise is discharged concretely (the full signature
  instantiates) and the conclusion instance is proven true **directly**
  (`xStar_best`) — neither vacuous nor false; (b) `hbudget` is **load-bearing** —
  same model, `x' = (1/2,1/2)`: every hypothesis except `hbudget` holds
  (`p·x' = 1 ≠ 2`) and the conclusion is proven **false**; (c) `hval` is
  **load-bearing** — same preference and witness, `p = (1,2)`, `w = 1`,
  `x* = (0,1/2)`: every hypothesis except `hval` holds (`p·x* = 1 = w`; `hval`
  proven false at `k = 1, j = 0`, i.e. `1 ≤ 1/2`) and the conclusion is proven
  **false** — so the conclusion genuinely rides on the Claim's two bullets.
- **Verdict:** **all rows FAITHFUL; no DRIFT, no LEAN-ONLY.** Design calls
  surfaced for gate (a): (i) **witness quantification = reading (a)** of the
  extractor's ambiguity flag 3 (flagged by the extractor without choosing;
  resolved by the owning worker under this run's delegation): `v` a universally
  quantified datum with `hv` and `hval` about that same `v` — by currying, the
  "∃ witness `v` satisfying the condition" form, the weaker hypothesis, the
  book's practice, and what its one-witness proof establishes; (ii) "convex" =
  `IsConvex1` (`L05-C2`/`L04-C2` precedent), "strongly monotonic" =
  `IsStronglyMonotone` (`L04-D2`), "continuous" = `IsContinuous` (`L04-D4`);
  (iii) "differentiable" = the formal `L04-D19` set equality only, global
  (`∀ x`), no monotonicity/convexity conjunct (`L04-D19`/`L05-C3` precedent;
  redundant here anyway, extractor note 4); (iv) `px* = w` as the explicit sum
  matching `budgetSet`, with `x* ∈ B(p, w)` derived in the conclusion, not a
  premise; (v) `hval` with `j` unrestricted (the book's "for any `j`") and the
  `≥` orientation-flipped to `≤`; no common-value `μ` hypothesis (a
  consequence, per the extractor); (vi) positivity of `p`, `w` as explicit
  hypotheses, as `L05-C1`–`L05-C4`; (vii) `K : ℕ` left free; (viii) placed in
  `book/lean/Rubinstein/Lecture05/DifferentiableConsumerProblem.lean` beside
  `L05-C3`/`L05-C4` (the same book section and apparatus — one concept file,
  §2.3).

---

### `L05-C6` — `Rubinstein.Lecture05.walras_law`

- **Book:** Lecture 5 "Demand: Consumer Choice", § "The Demand Function of a
  Rational Consumer", printed p. 70 (PDF p. 80; statement and proof same page);
  budget-set setting on printed p. 66; monotonicity from Lecture 4 (printed
  p. 49). The lecture's only **named** claim — the book's heading is
  "**Claim (Walras' Law):**". · **Type:** Claim (one-way implication). ·
  **Statement:** "If the preferences are monotonic, then any solution `x` to
  the consumer problem `B(p, w)` is located on its budget curve (that is,
  `p·x = w`)."
- **Modeling:** "monotonic" = `IsMonotone` (Lecture 4's *weak* monotonicity,
  printed p. 49 — **not** `IsStronglyMonotone`; the book distinguishes the two
  by name and the claim says "monotonic", the extractor's pinned reading);
  "solution" = `WeakPreference.IsBestIn` on `budgetSet`, as `L05-C1`–`L05-C5`
  (weak `≿`, the extractor's glyph verification); conclusion = the equality
  `∑ₖ pₖxₖ = w` with the same written-out inner product as `budgetSet`.
  **Scope call (the extractor's context-ambiguity flag 2, delegated to the
  owning worker for this run): reading (a)** — the claim's own quantifier
  "**any solution** `x`", with **no** unique-solution / demand-function
  standing assumption among the hypotheses (the claim's sentence never
  mentions the demand function; reading (a) implies the demand-function form
  `p·x(p, w) = w` under (b), so nothing is lost). Full rationale in the file
  docstrings (`WalrasLaw.lean`, § "Walras' Law").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, L4 p. 48, continued L5 p. 66) | `{K : ℕ}` (implicit, inferred from `pref`) | FAITHFUL | the standing commodity count, a free datum; no `K ≥ 1` imposed — matching `L05-C1`–`L05-C5` (at `K = 0` no monotone preference exists on the one-point carrier — `IsMonotone`'s strict clause has a vacuous antecedent yet demands the irreflexive `x ≻ x` — so the claim holds vacuously there; contentful for `K ≥ 1`, see sniff test) |
| commodity space `X = ℝ^K₊` (p. 66: "we continue to have X = ℝ^K₊" — extractor standing hypothesis 1) | carrier `↥(nonnegOrthant K)` | FAITHFUL | the `L04-D1` rendering; all order/arithmetic used lives on the codomain `ℝ` (§7 red lines 4–6) |
| `≿` is a preference relation on `X` (standing consumer setting, complete + transitive — the extractor's inferred flag 1: the claim's "the preferences" presupposes it) | `(pref : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the object studied; `WeakPreference` = `L01-D2`, borne by the input's *type*, not an added premise — carried from the standing setting exactly as the extractor listed it (flag 1), as `L05-C1`–`L05-C5` |
| `≿` is **monotonic** (the claim's explicit "if …" hypothesis; Lecture 4's monotonicity, printed p. 49 — extractor hypothesis 4: the *weak* notion, not strong) | `(hmono : pref.IsMonotone)` | FAITHFUL | `IsMonotone` = Lecture 4's exact p. 49 definition ((i) `(∀k, xₖ ≥ yₖ) → x ≿ y`; (ii) `(∀k, xₖ > yₖ) → x ≻ y`) — the weak notion the extractor pinned; **not** strengthened to `IsStronglyMonotone` (§7 red line 4) |
| price vector `p` (setting of `B(p, w)`, p. 66 — extractor standing hypothesis 3) | `(p : Fin K → ℝ)` | FAITHFUL | universally quantified datum — "for every price vector `p`" |
| `p` is a vector of **positive** numbers (p. 66 standing setting — extractor standing hypothesis 3) | `(hp : ∀ k, 0 < p k)` | FAITHFUL | the book's strictly positive prices, as `L05-C1`–`L05-C5` |
| wealth `w` (setting of `B(p, w)`, p. 66 — extractor standing hypothesis 3) | `(w : ℝ)` | FAITHFUL | universally quantified datum |
| `w` is a **positive** number (p. 66 standing setting — extractor standing hypothesis 3) | `(hw : 0 < w)` | FAITHFUL | the book's strictly positive wealth, as `L05-C1`–`L05-C5` |
| "any solution `x` to the consumer problem `B(p, w)`": `x ∈ B(p, w)` and `x ≽ y` for every `y ∈ B(p, w)` (extractor hypothesis 5; consumer problem printed p. 67, weak `≿` glyph-verified) | `(x : ↥(nonnegOrthant K)) (hx : pref.IsBestIn (budgetSet p w) x)` | FAITHFUL | the solution as a universally quantified datum plus its solutionhood — `IsBestIn` = `x ∈ B(p, w) ∧ ∀ y ∈ B(p, w), x ≿ y`, the `≿`-best-bundle reading pinned at `L05-C1`; a genuine premise of the book's "if …". **No** existence/uniqueness of solutions is assumed (extractor flag 2, reading (a) — the section's standing unique-solution assumption is *not* a hypothesis; adding it would strengthen the premises, §7 red line 4), and **no** nonemptiness of `B(p, w)` is added (extractor flag 4) |
| — (conclusion) — "`x` is located on its budget curve (that is, `p·x = w`)" | `∑ k, p k * x.val k = w` | FAITHFUL | the conclusion (to be proven), **not** a premise; the book's own parenthetical pins the content as the equality `p·x = w`, rendered with the same explicit inner product `∑ₖ pₖxₖ` as `budgetSet` |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)`); the only
  order/arithmetic used lives on `ℝ` (coordinates `x.val k`, prices `p k`,
  wealth `w`).
- **Laundering:** the budget-curve equality — the thing to be *proven* — sits
  entirely in the **conclusion**; the hypotheses are only the data (`pref`,
  `p`, `w`, `x`) and the book's genuine "if …" / setting conditions (`hmono`,
  `hp`, `hw`, `hx`). Solution-existence is neither asserted nor assumed (the
  claim is silent when no solution exists, exactly as the book).
  **Sniff-test** (real-valued, so concrete witnesses, not `decide`; scratch
  `L05C6Sniff.lean`, compiles with no errors and no `sorry` of its own):
  (a) hypotheses **jointly satisfiable and the conclusion instance true** —
  "more is better" on `ℝ¹₊` (`rel x y := y₀ ≤ x₀`) is proven `IsMonotone`;
  with `p = (1)`, `w = 1` the bundle `(1)` is proven a solution of
  `B((1), 1)`, the full signature instantiates on proven witnesses, and the
  conclusion instance `∑ pₖxₖ = 1` is proven true **directly** — neither
  vacuous nor false; (b) `hmono` is **load-bearing** — total indifference on
  `ℝ¹₊` is proven **not** `IsMonotone`, the bundle `(0)` is proven a solution
  of the same `B((1), 1)`, and the conclusion instance there (`0 = 1`) is
  proven **false**: every hypothesis except `hmono` holds while the conclusion
  fails, so the equality genuinely rides on monotonicity.
- **Verdict:** **all rows FAITHFUL; no DRIFT, no LEAN-ONLY.** Design calls
  surfaced for gate (a): (i) **"any solution" = reading (a)** of the
  extractor's context-ambiguity flag 2 (flagged without deciding; resolved by
  the owning worker under this run's delegation): universally quantified over
  any solution, **no** unique-solution / demand-function standing assumption
  among the hypotheses — the claim's own wording, and it implies the
  demand-function form under reading (b); (ii) "monotonic" = `IsMonotone`
  (Lecture 4's weak monotonicity, the extractor's pinned reading — not
  `IsStronglyMonotone`); (iii) "solution" = the reused
  `WeakPreference.IsBestIn` on `budgetSet`, as `L05-C1`–`L05-C5`;
  (iv) conclusion = the explicit-sum equality `∑ₖ pₖxₖ = w` (the book's own
  parenthetical); (v) positivity of `p`, `w` as explicit hypotheses, as
  `L05-C1`–`L05-C5`; (vi) `K : ℕ` left free; (vii) placed in the new concept
  file `book/lean/Rubinstein/Lecture05/WalrasLaw.lean` — the book's next section
  ("The Demand Function of a Rational Consumer"), distinct apparatus
  (monotonicity, not differentiability), with `ConsumerProblem.lean` already
  past the ≈300-line split threshold (§2.3, §3.1).

---

### `L05-C7` — `Rubinstein.Lecture05.demand_continuous_of_isContinuous`

- **Book:** Lecture 5 "Demand: Consumer Choice", § "The Demand Function of a
  Rational Consumer", printed p. 71 (PDF p. 81; statement and both proofs same
  page), first item on the page. The demand function and the section's standing
  unique-solution assumption are introduced printed p. 70 ("Assume that the
  consumer's preferences are such that for any `B(p, w)`, the consumer's problem
  has a unique solution. Then, we identify the demand function `x(p, w)` with
  the maximizer of the consumer's preferences over `B(p, w)`. The domain of the
  demand function is `ℝ^{K+1}₊₊` and its range is `ℝ^K₊`."); budget-set setting
  printed p. 66; continuity of preferences from Lecture 4 (printed p. 49).
  Unnumbered, unnamed Claim (the book's bare heading "Claim:"). · **Type:**
  Claim (one-way implication). · **Statement:** "If `≿` is a continuous
  preference relation, then the induced demand function is continuous in prices
  and in wealth" — under the p. 70 standing assumption, the map
  `(p, w) ↦ x(p, w)` is (jointly) continuous on its whole domain `ℝ^{K+1}₊₊`.
- **Modeling:** the book's "induced demand function" is carried as the
  **witness-datum triple** `(demand, hdemand, huniq)` — `demand :
  (Fin K → ℝ) → ℝ → ↥(nonnegOrthant K)` a quantified datum, `hdemand` the
  identification clause (for every admissible `(p, w)`, `demand p w` solves the
  consumer problem) and `huniq` the uniqueness clause (any solution equals
  `demand p w`) — together exactly the book's standing assumption plus its
  demand-function definition; they pin `demand` uniquely on the admissible
  domain, so the conclusion asserted "for any witnessing `demand`" is asserted
  of *the* demand function (the `L05-C3`–`L05-C5` `(v, hv)` witness pattern).
  "Continuous" (of `≿`) = `IsContinuous` (`L04-D4`), as `L05-C1`/`L05-C5`;
  "solution" = `WeakPreference.IsBestIn` on `budgetSet`, as `L05-C1`–`L05-C6`.
  The conclusion is the standard ε–δ **joint** continuity at every point of
  `ℝ^{K+1}₊₊`, with the explicit Euclidean `d` on the domain (`ℝ^{K+1}`, the
  price–wealth pair) and the range (`ℝ^K`), and with the approximating pairs
  `(p', w')` restricted to the domain (subspace continuity — the extractor's
  flags 2–3, resolved as joint / Euclidean). Full rationale in the file
  docstrings (`DemandFunction.lean`, § "The continuity of demand Claim").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, L4 p. 48, continued L5 p. 66; extractor flag 4: `K ≥ 1` the natural implicit reading, nothing in the book constrains it) | `{K : ℕ}` (implicit, inferred from `pref`) | FAITHFUL | the standing commodity count, a free datum; no `K ≥ 1` imposed — at `K = 0` the carrier is a single point, the hypotheses are jointly satisfiable (the point is the unique solution of every consumer problem) and the conclusion non-vacuously true (the range distance is `√0 = 0 < ε`), so leaving `K` free is a faithful generalization containing the book's claim, matching `L05-C1`–`L05-C6` |
| commodity space `X = ℝ^K₊` (p. 66: "we continue to have X = ℝ^K₊"; the demand function's range `ℝ^K₊`, p. 70 — extractor hypothesis 1) | carrier `↥(nonnegOrthant K)` | FAITHFUL | the `L04-D1` rendering; the range `ℝ^K₊` is the codomain type of `demand`; all order/metric structure used lives on the codomain `ℝ` (§7 red lines 4–6) |
| `≿` is a **preference relation** on `X` (explicit in the claim's sentence: "a continuous *preference relation*" — extractor hypothesis 2, complete + transitive) | `(pref : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the object studied; `WeakPreference` = `L01-D2` (refl + complete-on-distinct + trans), borne by the input's *type*, not an added premise — as `L05-C1`–`L05-C6` |
| `≿` is **continuous** (the claim's explicit "if …" hypothesis — extractor hypothesis 3: the book's earlier neighborhood-preservation notion, invoked verbatim by the direct proof) | `(hcont : pref.IsContinuous)` | FAITHFUL | `IsContinuous` = `L04-D4`, the book's own Lecture-4 specialization of Lecture 2's continuity to `ℝ^K₊` with the standard Euclidean `d`, exactly as `L05-C1`/`L05-C5` |
| the **induced demand function** `x(·,·)` with domain `ℝ^{K+1}₊₊` and range `ℝ^K₊` (p. 70 — extractor hypothesis 4) | `(demand : (Fin K → ℝ) → ℝ → ↥(nonnegOrthant K))` | FAITHFUL | the demand function as a universally quantified datum (the `L05-C3`–`L05-C5` witness-datum pattern; here `hdemand` + `huniq` pin it *uniquely* on the admissible domain, so it is "the" induced demand function, not an arbitrary witness); totalized over all `(p, w)` with the book's domain `ℝ^{K+1}₊₊` carried by the admissibility antecedents of `hdemand`/`huniq` and of the conclusion — off-domain values are unreferenced junk (playbook A5, the `budgetSet` precedent) |
| "we **identify the demand function** `x(p, w)` **with the maximizer** of the consumer's preferences over `B(p, w)`" (p. 70; extractor hypothesis 4: `x(p, w)` is *defined* as the unique `≽`-maximal bundle in `B(p, w)`) | `(hdemand : ∀ p, (∀ k, 0 < p k) → ∀ w, 0 < w → pref.IsBestIn (budgetSet p w) (demand p w))` | FAITHFUL | the identification clause of the p. 70 definition — for every admissible `(p, w)`, `demand p w` is a solution (`IsBestIn`, the `≿`-best-bundle reading pinned at `L05-C1`); it also carries the *existence* half of "has a unique solution", which under `hcont` is derivable rather than free (`L05-C1`'s content — the extractor's flag 1): assumed exactly as the book assumes it (the standing assumption is existence-and-uniqueness), and as a constraint pinning the datum `demand` it strengthens nothing |
| "for any `B(p, w)`, the consumer's problem has a **unique** solution" (p. 70 standing assumption — extractor hypothesis 4, implicit relative to the claim's own sentence, carried by "the *induced* demand function"; extractor flag 1) | `(huniq : ∀ p, (∀ k, 0 < p k) → ∀ w, 0 < w → ∀ z, pref.IsBestIn (budgetSet p w) z → z = demand p w)` | FAITHFUL | the uniqueness half of the standing assumption, stated directly as the book does — **not** replaced by strict convexity (the extractor's warning: strict convexity is merely one sufficient condition, per `L05-C2`; substituting it would alter the hypotheses); with `hdemand`, exactly "`demand p w` is the unique solution" |
| the pairs `(p, w)` range over `ℝ^{K+1}₊₊` — every price `pₖ > 0`, wealth `w > 0` (p. 66 standing setting; p. 70: "The domain of the demand function is `ℝ^{K+1}₊₊`") | the antecedents `(∀ k, 0 < p k)`, `0 < w` (and `(∀ k, 0 < p' k)`, `0 < w'`) inside `hdemand`, `huniq`, and the conclusion | FAITHFUL | the book's strictly positive prices and wealth, rendered as explicit positivity conditions exactly as `L05-C1`–`L05-C6`; in the conclusion they restrict the approximating pairs to the domain (subspace continuity — off-domain pairs are outside the book's function) |
| — (conclusion) — "the induced demand function is **continuous in prices and in wealth**": the map `(p, w) ↦ x(p, w)` is continuous on `ℝ^{K+1}₊₊` | `∀ p, (∀ k, 0 < p k) → ∀ w, 0 < w → ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ p', (∀ k, 0 < p' k) → ∀ w', 0 < w' → √((∑ k, (p' k - p k)²) + (w' - w)²) < δ → √(∑ k, ((demand p' w').val k - (demand p w).val k)²) < ε` | FAITHFUL | the conclusion (to be proven), **not** a premise; **joint** continuity — the extractor's resolution of flag 2 (the book's own direct proof takes sequences of *pairs* `(pⁿ, wⁿ) → (p*, w*)`), matching the book's single domain `ℝ^{K+1}₊₊`; standard ε–δ form with the explicit Euclidean `d` (extractor flag 3 — the book's "standard distance function `d`", used verbatim in its proof), the same encoding as `L04-D3`/`L04-D4` |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)` and on `demand`'s
  argument types); the only order/arithmetic used lives on `ℝ` (coordinates,
  prices, wealth, the written-out distances).
- **Laundering:** continuity of the demand function — the thing to be *proven* —
  sits entirely in the **conclusion**; the hypotheses are only the data (`pref`,
  `demand`) and the book's genuine "if …" / standing conditions (`hcont`,
  `hdemand`, `huniq`). The unique-solution standing assumption is the book's own
  *assumed* premise (p. 70 "Assume that …"), not derived content — carrying it is
  not laundering; its existence half (redundant under `hcont`, extractor flag 1)
  is kept because the book assumes it in that form, and it constrains only the
  identity of the datum `demand`. **Sniff-test** (real-valued, so concrete
  witnesses, not `decide`; scratch `L05C7Sniff.lean`, compiles with no errors and
  no `sorry` of its own): (a) hypotheses **jointly satisfiable** — "more is
  better" on `ℝ¹₊` (`rel x y := y₀ ≤ x₀`) is proven `IsContinuous`, and
  `dmd p w := max (w/p₀) 0` is proven to solve every admissible consumer problem
  (`hdemand`) and to be its unique solution (`huniq`), so the full signature
  instantiates on proven witnesses; (b) `huniq` is **load-bearing** — total
  indifference on `ℝ¹₊` is proven `IsContinuous`, the discontinuous selector
  `sel` (jump of size 1 at `w = 1`) is proven to satisfy `hdemand`, and the
  conclusion instance for `indiff`/`sel` is proven **false** (at
  `(p, w) = ((1), 1)`, `ε = 1/2`, no `δ` works) — every hypothesis except
  `huniq` holds while the conclusion fails, so the statement is neither vacuous
  nor a tautology of the remaining hypotheses, and its content genuinely rides
  on the unique-solution assumption.
- **Verdict:** **all rows FAITHFUL; no DRIFT, no LEAN-ONLY.** Design calls
  surfaced for gate (a): (i) the induced demand function rendered as the
  **witness-datum triple** `(demand, hdemand, huniq)` — a quantified datum pinned
  uniquely by the two clauses of the book's p. 70 definition (the
  `L05-C3`–`L05-C5` witness pattern); (ii) the **existence half kept inside
  `hdemand`** exactly as the book's standing assumption states it, though
  derivable from `hcont` (extractor flag 1); (iii) "continuous in prices and in
  wealth" = **joint** continuity on `ℝ^{K+1}₊₊` (extractor flag 2, resolved by
  the book's own proof over pairs); (iv) ε–δ with the **explicit Euclidean `d`**
  on domain and range, approximating pairs restricted to the domain (extractor
  flag 3; `L04-D3`/`L04-D4` encoding); (v) positivity of
  `p`, `w` as explicit hypotheses, as `L05-C1`–`L05-C6`; (vi) `K : ℕ` left free
  (extractor flag 4); (vii) placed in the new concept file
  `book/lean/Rubinstein/Lecture05/DemandFunction.lean` — the demand function is a new
  concept (a function of the price–wealth pair, with its own p. 70 apparatus),
  distinct from `ConsumerProblem.lean`'s single-budget-set claims (past the
  ≈300-line threshold) and from `WalrasLaw.lean`, whose claim (`L05-C6`) is
  deliberately stated without the demand function (§2.3, §3.1).

---

### `L05-C8` — `Rubinstein.Lecture05.demandCorrespondence_closedGraph_of_isContinuous`

- **Lean names:** `Rubinstein.Lecture05.demandCorrespondence_closedGraph_of_isContinuous`
  (principal), `Rubinstein.Lecture05.demandCorrespondence` (the demand
  correspondence `x(p, w)` — the Comment's own parenthetical inline definition,
  "the set of the consumer's maximizers over `B(p, w)`"; the correspondence
  notion announced at printed p. 66 — registered here the way `budgetSet` is
  registered under `L05-C1`).
- **Book:** Lecture 5 "Demand: Consumer Choice", § "The Demand Function of a
  Rational Consumer", printed p. 71 (PDF p. 81), the page's last paragraph —
  the **Comment** attached to the demand-continuity Claim (`L05-C7`); budget-set
  setting printed p. 66; demand-domain `ℝ^{K+1}₊₊` printed pp. 66, 70;
  continuity of preferences from Lecture 4 (printed p. 49). · **Type:** Comment
  (the book's label; substantively a proposition — a corollary-remark to
  `L05-C7`, one-way implication). · **Statement:** if the preferences are
  continuous and `x(p, w)` is the demand correspondence (the set of the
  consumer's maximizers over `B(p, w)`), then the graph of the demand
  correspondence is closed — that is (the book's own operative sequential
  form), if `(pⁿ, wⁿ) → (p*, w*)` and a sequence `xⁿ ∈ x(pⁿ, wⁿ)` converges to
  `x*`, then `x* ∈ x(p*, w*)`.
- **Modeling:** the demand correspondence = the def `demandCorrespondence`
  (`{x | pref.IsBestIn (budgetSet p w) x}` — the Comment's parenthetical,
  totalized over all `(p, w)`, playbook A5, the `budgetSet` precedent; **no**
  nonemptiness built in — under continuity that is `L05-C1`'s *content*, not a
  definitional clause — and **no** unique-solution assumption: the Comment
  itself generalizes away from the demand function, so the p. 70 standing
  assumption binds `L05-C7`, not this item — the extractor's explicit
  "NOT a hypothesis" note). Headline "the graph … is closed" rendered as the
  book's own "that is" **sequential form** (the extractor's reading 3: the
  domain `ℝ^{K+1}₊₊` is not closed in `ℝ^{K+1}`, so headline closedness means
  the sequential property with the limit pair in the domain, which the book
  spells out itself). The book's `x(pⁿ, yⁿ)` / `x(p*, y*)` is read as
  `wⁿ`/`w*` (the extractor's glyph-verified reading, flag 1). Convergence =
  explicit Euclidean distance in the sequential `∀ ε ∃ N` form
  (`L04-D3`/`L04-D4`/`L05-C7` encoding). `x*` is a **raw point** of `ℝ^K` with
  its non-negativity delivered inside the conclusion, per the extractor's
  explicit exclusion. Full rationale in the file docstrings
  (`DemandFunction.lean`, § "The demand correspondence and the closed-graph
  Comment").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, L4 p. 48, continued L5 p. 66) | `{K : ℕ}` (implicit, inferred from `pref`) | FAITHFUL | the standing commodity count, a free datum; no `K ≥ 1` imposed — at `K = 0` the carrier is a single point which is `≿`-best in every budget set, so the hypotheses are jointly satisfiable and the conclusion non-vacuously true; matching `L05-C1`–`L05-C7` |
| commodity space `X = ℝ^K₊` (p. 66: "we continue to have X = ℝ^K₊"; extractor hypothesis 1) | carrier `↥(nonnegOrthant K)` | FAITHFUL | the `L04-D1` rendering; all order/metric structure used lives on the codomain `ℝ` (§7 red lines 4–6) |
| `≽` is a preference relation on `X` (standing, complete + transitive — extractor hypothesis 2: the Comment's "the preferences" carries the lecture-wide notion in) | `(pref : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the object studied; `WeakPreference` = `L01-D2`, borne by the input's *type*, not an added premise — as `L05-C1`–`L05-C7` |
| `≽` is **continuous** (the Comment's explicit "if …" hypothesis — extractor hypothesis 3, Lecture 2's notion) | `(hcont : pref.IsContinuous)` | FAITHFUL | `IsContinuous` = `L04-D4`, the book's own Lecture-4 specialization of Lecture 2's continuity to `ℝ^K₊` with the standard Euclidean `d`, exactly as `L05-C1`/`L05-C5`/`L05-C7` |
| the sequence of price–wealth pairs `(pⁿ, wⁿ)` (the Comment's "if `(pⁿ, wⁿ) → (p*, w*)`" — extractor hypothesis 6, universally quantified) | `(pSeq : ℕ → Fin K → ℝ) (wSeq : ℕ → ℝ)` | FAITHFUL | universally quantified data — "for every sequence of price–wealth pairs" |
| every `(pⁿ, wⁿ)` lies in the correspondence's domain `ℝ^{K+1}₊₊` (extractor hypothesis 5 — the standing demand domain, pp. 66, 70) | `(hpSeq : ∀ n k, 0 < pSeq n k) (hwSeq : ∀ n, 0 < wSeq n)` | FAITHFUL | the book's strictly positive prices and wealth — the domain fixed for demand at printed pp. 66, 70, exactly as `L05-C1`–`L05-C7`; the demand sets `x(pⁿ, wⁿ)` the `xⁿ` are drawn from are the book's objects only there |
| the limit price–wealth pair `(p*, w*)` | `(pstar : Fin K → ℝ) (wstar : ℝ)` | FAITHFUL | universally quantified datum — "every price–wealth pair `(p*, w*)`" |
| `(p*, w*)` lies in the correspondence's domain `ℝ^{K+1}₊₊` (extractor hypothesis 5 **and inferred flag 2**: not restated inside the Comment; implicit in `x(p*, w*)` being defined at all) | `(hpstar : ∀ k, 0 < pstar k) (hwstar : 0 < wstar)` | FAITHFUL | the same standing domain condition as the sequence pairs — a domain/well-definedness side condition the book's own object carries (`x(p*, w*)` exists only on `ℝ^{K+1}₊₊`, pp. 66, 70); **the extractor's inferred flag 2**, rendered as an explicit hypothesis rather than silently (it is load-bearing: the direct proof's `p_min > 0` and interior `z*` with `p*·z* < w*` can fail on the boundary) — surfaced as a design call below |
| the sequence of bundles `xⁿ` (extractor: "for every sequence of bundles `xⁿ`") | `(xSeq : ℕ → ↥(nonnegOrthant K))` | FAITHFUL | universally quantified data; bundlehood is exactly what the book's `xⁿ ∈ x(pⁿ, wⁿ) ⊆ X` already carries — the carrier subtype adds nothing beyond it |
| the point `x*` (extractor: "every point `x*`"; **explicitly NOT** assumed in `ℝ^K₊` — automatic as a limit of non-negative vectors) | `(xstar : Fin K → ℝ)` | FAITHFUL | a raw point of `ℝ^K`, exactly the extractor's typing; its non-negativity is **delivered inside the conclusion** (`∃ hstar : xstar ∈ nonnegOrthant K, …`), never assumed — assuming it would add a (derivable) premise the extractor excluded |
| (i) `(pⁿ, wⁿ) → (p*, w*)` (extractor hypothesis 6; ordinary Euclidean convergence in `ℝ^{K+1}`) | `(hpw : ∀ ε, 0 < ε → ∃ N, ∀ n, N ≤ n → √((∑ k, (pSeq n k - pstar k)²) + (wSeq n - wstar)²) < ε)` | FAITHFUL | the book's sequential convergence of pairs, with the explicit Euclidean `d` on `ℝ^{K+1}` (the `L04-D3`/`L04-D4`/`L05-C7` encoding) in the standard `∀ ε ∃ N` form |
| (ii) `xⁿ ∈ x(pⁿ, wⁿ)` for every `n` (extractor hypothesis 6; the book's `x(pⁿ, yⁿ)` read as `wⁿ` — extractor flag 1) | `(hmem : ∀ n, xSeq n ∈ demandCorrespondence pref (pSeq n) (wSeq n))` | FAITHFUL | the literal membership clause, on the Comment's own definition of `x(p, w)` (`demandCorrespondence` = the maximizer set over `B(pⁿ, wⁿ)`); carries the extractor's verified reading `yⁿ ↦ wⁿ` |
| (iii) `xⁿ → x*` (extractor hypothesis 6; ordinary Euclidean convergence in `ℝ^K`) | `(hlim : ∀ ε, 0 < ε → ∃ N, ∀ n, N ≤ n → √(∑ k, ((xSeq n).val k - xstar k)²) < ε)` | FAITHFUL | the book's sequential convergence of bundles, same explicit-`d` encoding |
| — (conclusion) — `x* ∈ x(p*, w*)`: `x*` is itself a `≽`-maximizer over `B(p*, w*)` | `∃ hstar : xstar ∈ nonnegOrthant K, (⟨xstar, hstar⟩ : ↥(nonnegOrthant K)) ∈ demandCorrespondence pref pstar wstar` | FAITHFUL | the conclusion (to be proven), **not** a premise; membership in the Comment's maximizer set, with `x* ∈ ℝ^K₊` *delivered* here (the extractor's "automatic as a limit of non-negative vectors" — part of what membership asserts, not an input). Nonemptiness of `x(p*, w*)` is neither assumed nor separately asserted — the membership itself delivers it, exactly the extractor's note |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)` and on all sequence
  types); the only order/arithmetic used lives on `ℝ` (coordinates, prices,
  wealth, the written-out distances).
- **Laundering:** the closed-graph property — the thing to be *proven* — sits
  entirely in the **conclusion**; the hypotheses are only the data (`pref`,
  `pSeq`, `wSeq`, `pstar`, `wstar`, `xSeq`, `xstar`) and the book's genuine
  "if …" / setting conditions (`hcont`, the domain positivity, and the
  Comment's three sequential clauses (i)–(iii)). The p. 70 unique-solution
  standing assumption is **not** carried (the Comment replaces the function by
  the correspondence — the extractor's explicit exclusion), no nonemptiness of
  any `x(p, w)` is assumed, and `x* ∈ ℝ^K₊` is delivered by the conclusion,
  not smuggled into the inputs. `demandCorrespondence` is a definition with no
  conclusion to launder. **Sniff-test** (real-valued, so concrete witnesses,
  not `decide`; scratch `L05C8Sniff.lean`, compiled with no errors and no
  `sorry` of its own): (a) hypotheses **jointly satisfiable and the conclusion
  instance true** — "more is better" on `ℝ¹₊` (`rel x y := y₀ ≤ x₀`) is proven
  `IsContinuous`; with the constant data `pⁿ = p* = (1)`, `wⁿ = w* = 1`,
  `xⁿ = (1)`, `x* = (1)` every hypothesis of the signature is discharged
  concretely ((1) is proven a maximizer of `B((1), 1)`, both convergences are
  `√0 = 0 < ε`) and the conclusion instance is proven true **directly** —
  neither vacuous nor false; (b) `hcont` is **load-bearing** — the "dip"
  preference on `ℝ¹₊` (`u t = t` except `u 1 = -1`, a proven `WeakPreference`,
  proven **not** `IsContinuous`) with `pⁿ = p* = (1)`, `wⁿ = 1 + 1/(n+1) → w* = 1`,
  `xⁿ = (1 + 1/(n+1))` proven a maximizer of each `B((1), wⁿ)`, `xⁿ → x* = (1)`:
  every hypothesis except `hcont` is proven and the conclusion instance is
  proven **false** (`(1)` loses to the affordable `(0)`), so the statement is
  neither vacuous nor a tautology of the remaining hypotheses.
- **Verdict:** **all rows FAITHFUL; no DRIFT, no LEAN-ONLY.** Design calls
  surfaced for gate (a): (i) the demand correspondence = the def
  `demandCorrespondence` (the Comment's own parenthetical maximizer-set
  definition; totalized, no nonemptiness, no unique-solution assumption —
  the p. 70 standing assumption binds `L05-C7`, not this item); (ii) headline
  "graph is closed" rendered as the book's own "that is" **sequential form**
  (extractor reading 3 — closedness relative to the non-closed domain);
  (iii) the **limit pair's domain condition** `(hpstar, hwstar)` — the
  extractor's inferred flag 2, entered as an explicit hypothesis (implicit in
  `x(p*, w*)` being defined; load-bearing on the boundary), not silently;
  (iv) the book's `yⁿ`/`y*` read as `wⁿ`/`w*` (extractor flag 1,
  glyph-verified); (v) `x*` a **raw point** of `ℝ^K` with non-negativity
  delivered in the conclusion (the extractor's explicit "not a hypothesis");
  (vi) convergence = explicit Euclidean `d`, sequential `∀ ε ∃ N` form
  (`L05-C7` encoding); (vii) `K : ℕ` left free;
  (viii) placed in `book/lean/Rubinstein/Lecture05/DemandFunction.lean` beside `L05-C7`
  (the Comment is attached to that Claim — same section, same page, same
  demand-concept apparatus; one concept file, §2.3).

---

### `L05-C9` — `Rubinstein.Lecture05.rel_of_eq_demand_of_mem_budgetSet`

- **Lean names:** `Rubinstein.Lecture05.rel_of_eq_demand_of_mem_budgetSet`
  (principal — the Comment's weak part),
  `Rubinstein.Lecture05.strict_of_eq_demand_of_cost_lt_wealth` (the strict part).
- **Book:** Lecture 5 "Demand: Consumer Choice", § "Rationalizable Demand
  Functions", printed p. 75 (PDF p. 85), heading "**Comment:**" — the section's
  closing paragraph before "Decreasing Demand"; demand-function definition
  printed p. 66; "rationalize" definition printed p. 72 (restated inside the
  Comment itself); monotonicity from Lecture 4 (printed p. 49). · **Type:**
  Comment (the book's label; a substantive assertion stated without proof — two
  one-way inferences, no converse). · **Statement:** if `≽` is a monotonic
  preference relation rationalizing the demand function `x` in the standard
  sense (for any `(p, w)`, `x(p, w) ≽ y` for all `y ∈ B(p, w)`), then the
  existence of a budget set `B(p, w)` with `a = x(p, w)` and `b ∈ B(p, w)`
  implies `a ≽ b`; if additionally `p·b < w`, it implies `a ≻ b`.
- **Modeling:** the demand function = the p. 66 primitive rendered as a
  **quantified datum with its two definitional clauses as hypotheses** (the
  `L05-C3`–`L05-C7` witness-datum pattern): `demand` a total function
  (single-valuedness — "a **unique** bundle" — borne by the function type),
  `hdemand` the valuedness clause `x(p, w) ∈ B(p, w)` and `hhomog` homogeneity
  of degree zero, both constrained to the admissible domain `ℝ^{K+1}₊₊`
  (playbook A5); "monotonic" = `IsMonotone` (Lecture 4's *weak* notion, as
  `L05-C6`); rationalizability = the Comment's own restated `∀`-clause
  (`hrat`); the existential-in-`(p, w)` premise rendered curried; "strongly
  preferred" = `WeakPreference.Strict`. Full rationale in the file docstrings
  (`RationalizableDemand.lean`, § "The revealed-preference Comment").

**Weak part — `rel_of_eq_demand_of_mem_budgetSet`:** `a = x(p, w)` and `b ∈ B(p, w)` imply `a ≽ b`.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, L4 p. 48, continued L5 p. 66; extractor flag 4: `K ≥ 1` implicit, never stated) | `{K : ℕ}` (implicit, inferred from `pref`) | FAITHFUL | the standing commodity count, a free datum; no `K ≥ 1` imposed — at `K = 0` no monotone preference exists on the one-point carrier (`IsMonotone`'s strict clause has a vacuously true antecedent yet demands the irreflexive `x ≻ x`, as recorded at `L05-C6`), so the inference holds vacuously there; contentful for `K ≥ 1` — a faithful generalization containing the book's claim, matching `L05-C1`–`L05-C8` |
| commodity space `X = ℝ^K₊` (H1, p. 66: "we continue to have X = ℝ^K₊") | carrier `↥(nonnegOrthant K)` | FAITHFUL | the `L04-D1` rendering; all order/arithmetic used lives on the codomain `ℝ` (§7 red lines 4–6) |
| `≽` is a preference relation on `X` (H4, standing — complete + transitive, Lecture 1) | `(pref : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the object studied; `WeakPreference` = `L01-D2`, borne by the input's *type*, not an added premise; `a ≻ b` is the derived `WeakPreference.Strict` (`a ≽ b ∧ ¬ b ≽ a`), exactly the extractor's H4 |
| `≽` is **monotonic** (H5 — Lecture 4's monotonicity, printed p. 49, the *weak* property; the Comment's word "monotonic", matching the p. 72 rationalizability definition) | `(hmono : pref.IsMonotone)` | FAITHFUL | `IsMonotone` = Lecture 4's exact p. 49 definition ((i) `(∀k, xₖ ≥ yₖ) → x ≽ y`; (ii) `(∀k, xₖ > yₖ) → x ≻ y`) — the weak notion the extractor pinned, **not** strengthened to `IsStronglyMonotone` (§7 red line 4); a standing premise of the whole Comment, carried by both parts exactly as the book states it |
| `x` is a **demand function** (H3, p. 66): "assigns to every vector of positive numbers (of length K+1) a **unique** bundle …" | `(demand : (Fin K → ℝ) → ℝ → ↥(nonnegOrthant K))` | FAITHFUL | the demand function as a universally quantified datum (the `L05-C3`–`L05-C7` witness-datum pattern); single-valuedness is borne by `demand` being a Lean *function* (as against the correspondence); totalized over all `(p, w)` with the book's domain `ℝ^{K+1}₊₊` carried by the clauses' positivity antecedents — off-domain values are unreferenced junk (playbook A5, the `budgetSet` precedent) |
| … "a unique bundle **in `B(p, w)`**" (H3, valuedness clause) | `(hdemand : ∀ p, (∀ k, 0 < p k) → ∀ w, 0 < w → demand p w ∈ budgetSet p w)` | FAITHFUL | the p. 66 definitional clause on the admissible domain, stated with the registered `budgetSet` (`L05-C1`) |
| … "homogeneous of degree zero": `x(λp, λw) = x(p, w)` (H3, restriction clause, p. 66) | `(hhomog : ∀ p, (∀ k, 0 < p k) → ∀ w, 0 < w → ∀ lam, 0 < lam → demand (fun k => lam * p k) (lam * w) = demand p w)` | FAITHFUL | part of the book's defined term "demand function", which the Comment quantifies over — kept although the Comment's own sentence never invokes it (the extractor's H3 note; trimming it would restate the Comment about a wider class than the book's); `λ > 0` keeps the scaled pair admissible; constrains only admissible pairs |
| `≽` **rationalizes** `x` (H6, restated inside the Comment; matches the p. 72 definition): "for any `(p, w)`, `x(p, w) ≽ y` for all `y ∈ B(p, w)`" | `(hrat : ∀ p, (∀ k, 0 < p k) → ∀ w, 0 < w → ∀ y ∈ budgetSet p w, pref.rel (demand p w) y)` | FAITHFUL | the Comment's own clause, **global** over all admissible `(p, w)` exactly as the book states it (not merely at the witnessing pair — the extractor's H6 note); the bare `∀`-clause: membership of `x(p, w)` in `B(p, w)` is `hdemand`'s clause, so nothing of p. 72's "`≽`-maximal bundle **within** `B(p, w)`" is dropped — jointly the two are that `IsBestIn` statement; no uniqueness of the maximizer (the "standard" rationalizability, weaker than "fully rationalize") |
| the bundles `a, b ∈ X` ("for all bundles `a, b`") | `(a b : ↥(nonnegOrthant K))` | FAITHFUL | universally quantified data; bundlehood borne by the carrier subtype |
| "the existence of a budget set `B(p, w)`" — the witnessing pair, `p` a vector of `K` positive reals, `w > 0` (H7; domain per H2 / the extractor's flag 3: positivity comes from the p. 66 budget-set definition, not the Comment's sentence) | `(p : Fin K → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w)` | FAITHFUL | the book's existential-in-`(p, w)` hypothesis rendered **curried** — quantified data with their conditions as hypotheses, logically equivalent (`(∃ p w, …) → C` curried; the extractor's note 6: "no content change"), the house form of `L05-C1`–`L05-C8` |
| `a = x(p, w)` (H7) | `(ha : a = demand p w)` | FAITHFUL | the Comment's literal clause, in its own bundle-naming shape |
| `b ∈ B(p, w)` (H7) | `(hb : b ∈ budgetSet p w)` | FAITHFUL | the Comment's literal clause |
| — (conclusion) — "`a` is weakly preferred to `b`" | `pref.rel a b` | FAITHFUL | the conclusion (to be proven), **not** a premise; the weak `≽`, the book's "weakly preferred" |

**Strict part — `strict_of_eq_demand_of_cost_lt_wealth`:** additionally `p·b < w`; then `a ≻ b`.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`, carrier, `≽`, `hmono`, the demand function `(demand, hdemand, hhomog)`, `hrat`, `a`, `b`, the witnessing pair `(p, hp, w, hw)`, `ha`, `hb` — as the weak part | identical binders, in the same order | FAITHFUL | identical to the twelve rows above — the Comment's single standing setting serves both parts; `hb` is **kept alongside** `hcost` (the book's own redundant-looking pair "b ∈ B(p, w) … if p·b < w as well" — the extractor's note 6 kept the book's form; with the carrier's `b ≥ 0` it is implied by `hcost`, so keeping it adds no strength) |
| "if `p·b < w` as well" (H7, strict part only) | `(hcost : ∑ k, p k * b.val k < w)` | FAITHFUL | the book's literal extra condition — the single strengthening of part 1's hypothesis — with the same explicit inner product `p·b = ∑ₖ pₖ bₖ` as `budgetSet` |
| — (conclusion) — "`a` is strongly preferred to `b`" | `pref.Strict a b` | FAITHFUL | the conclusion (to be proven), **not** a premise; "strongly preferred" read as the derived strict preference `≻` (`WeakPreference.Strict`) — the book defines no separate "strong preference" between bundles and `≻` is its only strict notion (the extractor's flag 1, resolved so) |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)` and on `demand`'s
  argument types), for both theorems; the only order/arithmetic used lives on
  `ℝ` (coordinates, prices, wealth, the written-out inner products).
- **Laundering:** the two inferences — the things to be *proven* — sit entirely
  in the **conclusions** (`pref.rel a b` / `pref.Strict a b`); the hypotheses
  are only the data (`pref`, `demand`, `a`, `b`, `p`, `w`) and the book's
  genuine setting / definitional conditions (`hmono`, `hdemand`, `hhomog`,
  `hrat`, `hp`, `hw`, `ha`, `hb`, `hcost`). `hrat` is the Comment's own
  *assumed* rationalizability ("requires finding monotonic preferences `≽`
  such that …"), not derived content; no formal "nothing stronger can be
  inferred" claim is stated (the Comment's "only" is rhetorical — the
  extractor's flag 2 scope note). **Sniff-test** (real-valued, so concrete
  witnesses, not `decide`; scratch `L05C9Sniff.lean`, compiled with no errors
  and no `sorry` of its own): (a) hypotheses **jointly satisfiable and both
  conclusion instances true** — "more is better" on `ℝ¹₊` (`rel x y := y₀ ≤ x₀`)
  is a proven `WeakPreference` and proven `IsMonotone`; the spend-everything
  demand `dmd p w = (w/p₀)` is proven valued-in-budget (`hdemand`), homogeneous
  of degree zero (`hhomog`), and rationalized by it (`hrat`); with `p = (1)`,
  `w = 1`, `a = dmd((1), 1) = (1)`, `b = (0)` every premise of **both** full
  signatures is discharged concretely (both instantiate on the proven
  witnesses), and both conclusion instances — `(1) ≽ (0)` and `(1) ≻ (0)` —
  are proven true **directly**, so neither statement is false or vacuous there;
  (b) `hcost` is **load-bearing** — with `b := a` itself every other strict-part
  hypothesis holds (`ha := rfl`, `hb` from `hdemand`), the cost is proven
  exactly `w` (`= 1`, not `< 1`), and the conclusion `a ≻ a` is proven
  **false**; (c) `hmono` is **load-bearing** — total indifference is a proven
  `WeakPreference` rationalizing the same demand function (every other
  hypothesis holds, `hcost` included), and the strict conclusion is proven
  **false** there (the book's own p. 72 remark that the monotonicity-free
  definition is "empty") — so the strict inference genuinely rides on the
  Comment's two distinguishing premises.
- **Verdict:** **all rows FAITHFUL; no DRIFT, no LEAN-ONLY.** Design calls
  surfaced for gate (a): (i) the demand function = quantified datum + the two
  p. 66 definitional clauses as hypotheses, **homogeneity kept** although the
  Comment's sentence never uses it (part of the book's defined term the
  Comment quantifies over — extractor H3); (ii) "monotonic" = `IsMonotone`
  (Lecture 4's *weak* monotonicity, the extractor's pinned reading — not
  strong), as `L05-C6`; (iii) rationalizability = the Comment's own **global**
  bare `∀`-clause, membership carried by `hdemand` (jointly p. 72's
  "`≽`-maximal within"); (iv) the existential-in-`(p, w)` premise rendered
  **curried** (extractor note 6, "no content change"); (v) the strict part
  keeps the book's redundant-looking `hb` alongside `hcost` (extractor
  note 6); (vi) "strongly preferred" = the derived `Strict` (extractor
  flag 1); (vii) the "only" read as rhetorical — no negative
  ("nothing-stronger") claim stated (extractor flag 2); (viii) both parts
  carry the Comment's full standing hypothesis set (the extractor's H1–H6)
  even where a part is not expected to consume every premise (`hmono`,
  `hhomog` in the weak part) — the book's premises, not trimmed;
  (ix) positivity of `p`, `w` as explicit hypotheses, as `L05-C1`–`L05-C8`;
  (x) `K : ℕ` left free (extractor flag 4); (xi) placed in the new concept
  file `book/lean/Rubinstein/Lecture05/RationalizableDemand.lean` — the pp. 72–75
  section's own concept (the demand function as a *primitive datum* examined
  for consistency with preference maximization), distinct from
  `DemandFunction.lean`'s *induced* demand function (p. 70, a given
  preference's maximizer; past the ≈300-line split threshold) and from
  `ConsumerProblem.lean` (likewise past the threshold) (§2.3, §3.1).

---

### `L05-C10` — `Rubinstein.Lecture05.compensated_law_of_demand`

- **Book:** Lecture 5 "Demand: Consumer Choice", § "'The Law of Demand'",
  printed p. 78 (PDF p. 88; statement and proof same page — the lecture's last
  formal item, just before the Bibliographic Notes); compensated-price-change
  setting and fig. 5.4 printed p. 77; demand-function definition printed
  p. 66; Walras' law printed p. 70; the Weak Axiom of Revealed Preference
  (consumer-model form) printed p. 74; budget-set setting printed p. 66.
  Unnumbered, unnamed Claim (the book's bare heading "Claim:"; the surrounding
  passage calls its content the compensated law of demand). · **Type:** Claim
  (one-way implication — hypotheses ⇒ inclusive disjunction; the two disjuncts
  are mutually exclusive as a matter of arithmetic, so it is equivalent to the
  conditional form in which the book's proof argues). · **Statement:** "Let
  `x` be a demand function satisfying Walras' law and WA and `B(p, w)` some
  budget set. Let `w′ = p′·x(p, w)`, then either `x(p′, w′) = x(p, w)` or
  `[p′ − p]·[x(p′, w′) − x(p, w)] < 0`" (strict inequality, the extractor's
  glyph verification).
- **Modeling:** the demand function = the p. 66 primitive as a **quantified
  datum with its definitional clauses as hypotheses** (the `L05-C3`–`L05-C9`
  witness-datum pattern: single-valuedness borne by the function type,
  valuedness `hdemand`, homogeneity `hhomog`; totalized, domain `ℝ^{K+1}₊₊`
  as positivity antecedents, playbook A5); "satisfying Walras' law" = the
  demand-function property `p·x(p, w) = w` on the whole domain (`hwalras`,
  the extractor's hypothesis 3); "satisfying WA" = the book's own
  **consumer-model inequality form** (printed p. 74), quantified over domain
  pairs (`hwa` — the extractor's flag 4 resolution); `w′` = a quantified
  datum **pinned by its defining equation** (`hw'`, the book's "Let
  `w′ = p′·x(p, w)`"); `w′ > 0` **not** assumed (the extractor's flag 2 —
  derivable, never a premise). No preference relation appears anywhere (the
  book's own emphasis). Full rationale in the file docstrings
  (`LawOfDemand.lean`, § "The compensated law of demand").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, L4 p. 48, continued L5 p. 66; extractor standing hypothesis 1) | `{K : ℕ}` (implicit, inferred from `demand`) | FAITHFUL | the standing commodity count, a free datum; no `K ≥ 1` imposed — at `K = 0` the empty-sum Walras' law `0 = w` is unsatisfiable against `w > 0`, so the Claim holds vacuously there; contentful for `K ≥ 1` (sniff test) — matching `L05-C1`–`L05-C9` |
| commodity space `X = ℝ^K₊` (extractor standing hypothesis 1: "we continue to have X = ℝ^K₊", p. 66) | carrier `↥(nonnegOrthant K)` | FAITHFUL | the `L04-D1` rendering; all order/arithmetic used lives on the codomain `ℝ` (§7 red lines 4–6) |
| `x` is a **demand function** (extractor hypothesis 2; p. 66): domain `ℝ^{K+1}₊₊` (2a), "a **unique single bundle**" (2b) | `(demand : (Fin K → ℝ) → ℝ → ↥(nonnegOrthant K))` | FAITHFUL | the demand function as a universally quantified datum (the `L05-C3`–`L05-C9` witness-datum pattern); single-valuedness (2b) borne by `demand` being a Lean *function*; totalized over all `(p, w)` with the book's domain (2a) carried by the positivity antecedents of every clause and of the Claim's own data — off-domain values are unreferenced junk (playbook A5, the `budgetSet` precedent) |
| … "with `x(p, w) ∈ B(p, w)`" (extractor hypothesis 2b, valuedness) | `(hdemand : ∀ p, (∀ k, 0 < p k) → ∀ w, 0 < w → demand p w ∈ budgetSet p w)` | FAITHFUL | the p. 66 definitional clause on the admissible domain, stated with the registered `budgetSet` (`L05-C1`), exactly as `L05-C9`; implied by `hwalras`, so keeping it adds no strength |
| … "**homogeneous of degree zero**: `x(λp, λw) = x(p, w)` for `λ > 0`" (extractor hypothesis 2c) | `(hhomog : ∀ p, (∀ k, 0 < p k) → ∀ w, 0 < w → ∀ lam, 0 < lam → demand (fun k => lam * p k) (lam * w) = demand p w)` | FAITHFUL | part of the book's defined term "demand function", which the Claim invokes as defined (the extractor's flag 3: kept for faithfulness; whether it is load-bearing is not judged) — the `L05-C9` treatment; trimming it would state the Claim about a wider class than the book's |
| `x` **satisfies Walras' law** (extractor hypothesis 3: `p·x(p, w) = w` for every `(p, w)` in the domain) | `(hwalras : ∀ p, (∀ k, 0 < p k) → ∀ w, 0 < w → ∑ k, p k * (demand p w).val k = w)` | FAITHFUL | the Claim's first explicit "satisfying" condition — the demand-function property the book names Walras' law (content pinned by the p. 70 parenthetical "that is, `p·x = w`"; invoked as a demand-function property at pp. 75, 78); *assumed* here of the arbitrary demand function, exactly as the Claim requires (for preference-induced demand it is `L05-C6`'s derived content — not substituted); the explicit inner product of `budgetSet` |
| `x` **satisfies WA** (extractor hypothesis 4, the book's consumer-model form, p. 74: "if `x(p, w) ≠ x(p′, w′)` and `p·x(p′, w′) ≤ w`, then `p′·x(p, w) > w′`") | `(hwa : ∀ p, (∀ k, 0 < p k) → ∀ w, 0 < w → ∀ p', (∀ k, 0 < p' k) → ∀ w', 0 < w' → demand p w ≠ demand p' w' → ∑ k, p k * (demand p' w').val k ≤ w → w' < ∑ k, p' k * (demand p w).val k)` | FAITHFUL | the Claim's second explicit "satisfying" condition, in the book's own p. 74 consumer-model rewriting — the operative form its p. 78 proof invokes ("By WA, the right-hand side … is less than 0") and the extractor's recorded resolution of flag 4 (the abstract form, read literally at `a = b`, is instantly violated; the consumer-model form carries the distinctness explicitly); pairs quantified over the demand function's domain `ℝ^{K+1}₊₊` (positivity antecedents — the domain side condition the book's WA-for-demand-functions carries); the book's `>` written with `<` (orientation flip only) |
| `B(p, w)` **some budget set** — `(p, w)` arbitrary in the domain (extractor hypothesis 5; positivity = the p. 66 setting) | `(p : Fin K → ℝ) (hp : ∀ k, 0 < p k) (w : ℝ) (hw : 0 < w)` | FAITHFUL | universally quantified data with the book's strictly positive prices and wealth as explicit hypotheses, as `L05-C1`–`L05-C9` |
| `p′` is an **arbitrary price vector** (extractor hypothesis 6) | `(p' : Fin K → ℝ)` | FAITHFUL | universally quantified datum — the compensated price change's new prices |
| `p′` is strictly positive (**the extractor's inferred flag 1**: the Claim's sentence never constrains `p′`; implicit in `B(p′, w′)` being a budget set and `(p′, w′)` lying in `x`'s domain) | `(hp' : ∀ k, 0 < p' k)` | FAITHFUL | a domain/well-definedness side condition the book's own objects carry (the p. 66 standing setting), rendered as an explicit hypothesis rather than silently — the `L05-C8` limit-pair precedent; surfaced as a design call below |
| `w′` is **not free** — *defined* as `w′ = p′·x(p, w)`, the compensated wealth (extractor hypothesis 6) | `(w' : ℝ) (hw' : w' = ∑ k, p' k * (demand p w).val k)` | FAITHFUL | the book's "Let `w′ = p′·x(p, w)`" as a quantified datum pinned by its defining equation — the curried house form (`L05-C9`'s `ha : a = demand p w` precedent), logically equivalent to substituting the sum; **no `w′ > 0` is assumed** (the extractor's flag 2: derivable from `hwalras`, `hw`, `hp'` — to be derived in the proof, never a premise, §7 red line 4) |
| — (conclusion) — "either `x(p′, w′) = x(p, w)` or `[p′ − p]·[x(p′, w′) − x(p, w)] < 0`" | `demand p' w' = demand p w ∨ ∑ k, (p' k - p k) * ((demand p' w').val k - (demand p w).val k) < 0` | FAITHFUL | the conclusion (to be proven), **not** a premise; the book's inclusive disjunction, equality first, dot product written out with the explicit inner-product encoding of `budgetSet`; strict `<` (extractor's glyph verification); the disjuncts are mutually exclusive, so this is equivalently the conditional form of the book's proof (the extractor's flag 5: no genuine ambiguity) |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)` and on `demand`'s
  argument types); the only order/arithmetic used lives on `ℝ` (coordinates,
  prices, wealth, the written-out inner products).
- **Laundering:** the disjunction — the thing to be *proven* — sits entirely in
  the **conclusion**; the hypotheses are only the data (`demand`, `p`, `w`,
  `p'`, `w'`) and the book's genuine "satisfying"/setting conditions
  (`hdemand`, `hhomog`, `hwalras`, `hwa`, `hp`, `hw`, `hp'`) plus the
  definitional binding `hw'` (a definition of the datum `w′`, the book's own
  "Let `w′ = …`" — not content meant to be proven). In particular `w′ > 0` —
  derivable content (the extractor's flag 2) — is **nowhere among the
  hypotheses**. **Sniff-test** (real-valued, so concrete witnesses, not
  `decide`; scratch `L05C10Sniff.lean`, compiles with no errors and no `sorry`
  of its own): (a) hypotheses **jointly satisfiable and the conclusion
  instance true** — on `K = 1` the spend-everything demand
  `dmd1 p w = max (w/p₀) 0` is proven to satisfy **all** the hypotheses
  (valuedness, homogeneity, Walras' law, and WA); at `p = (1)`, `w = 1`,
  `p′ = (2)` the compensated wealth is proven `w′ = 2` and the conclusion
  instance is proven true **directly** (left disjunct) — neither vacuous nor
  false; (b) `hwa` is **load-bearing** — on `K = 2` the book's own
  Example-1-style demand ("spend all wealth on the more expensive good") is
  proven to satisfy valuedness, homogeneity, and Walras' law (every
  hypothesis **except** WA), and at the compensated price change
  `((1,2), 1) → ((2,1), 1/2)` the conclusion is proven **false** (both
  disjuncts fail: the bundles differ and the dot product is `3/4 > 0`), while
  the WA instance at that very pair is proven violated — so the conclusion
  genuinely rides on `hwa` and the statement is no tautology of the remaining
  hypotheses.
- **Verdict:** **all rows FAITHFUL; no DRIFT, no LEAN-ONLY.** Design calls
  surfaced for gate (a): (i) "satisfying WA" = the book's **consumer-model
  inequality form** (p. 74), the extractor's flag-4 resolution (the abstract
  revealed-preference form, read literally at `a = b`, is instantly violated;
  the consumer-model form is what the book's proof invokes); (ii) `w′`
  rendered as a quantified datum **pinned by its defining equation** `hw'`
  (the book's "Let `w′ = p′·x(p, w)`", curried house form); (iii) `p′`
  positivity `hp'` — the extractor's **inferred flag 1**, entered as an
  explicit hypothesis rather than silently (the `L05-C8` limit-pair
  precedent); (iv) **`w′ > 0` not assumed** (the extractor's flag 2 —
  derivable, never a premise); (v) `hdemand` and `hhomog` kept as parts of
  the book's defined term "demand function" (the extractor's flag 3, the
  `L05-C9` treatment); (vi) conclusion = the book's inclusive disjunction
  (the extractor's flag 5: disjuncts mutually exclusive, no genuine
  ambiguity); (vii) `K : ℕ` left free; (viii) placed in the new concept file
  `book/lean/Rubinstein/Lecture05/LawOfDemand.lean` — the book's closing section
  ("'The Law of Demand'", pp. 77–78) is its own concept (a
  comparative-statics property of an *arbitrary* demand function under the
  two axioms), distinct from `RationalizableDemand.lean` (rationalizability,
  pp. 72–75), `DemandFunction.lean` (the *induced* demand function,
  pp. 70–71), and `WalrasLaw.lean` (solutions of one consumer problem under
  monotonicity, p. 70) (§2.3, §3.1).

---
