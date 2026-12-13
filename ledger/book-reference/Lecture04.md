# book-reference — Lecture 04 (Consumer Preferences)

Faithfulness ledger for Lecture 04. **Format spec + example entry live in
[`_format.md`](_format.md).** Every entry keeps its per-hypothesis
FAITHFUL / LEAN-ONLY / OUR-ANSWER / BOOK-ISSUE / DRIFT table (`OUR-ANSWER` only on an
authored deliverable, per `_format.md`). When working an item, read `_format.md` + `_precedents.md` +
this file only.

---

### `L04-D1` — `Rubinstein.Lecture01.WeakPreference.IsMonotone`

- **Lean names:** `Rubinstein.Lecture01.WeakPreference.IsMonotone` (principal),
  `Rubinstein.Lecture04.nonnegOrthant` (the standing commodity space `X = ℝ^K₊`).
- **Book:** Lecture 4 "Consumer Preferences", printed p. 49 (PDF p. 59), § "Monotonicity",
  the first boxed definition; standing setup on printed p. 48 (PDF p. 58). Introduced in
  prose, no book numbering. · **Type:** Definition. · **Statement:** a preference relation
  `≿` on the commodity space `ℝ^K₊` *satisfies monotonicity* iff, for all bundles `x, y`,
  weak coordinatewise dominance (`xₖ ≥ yₖ ∀k`) implies `x ≿ y` **and** strict
  coordinatewise dominance (`xₖ > yₖ ∀k`) implies `x ≻ y`.
- **Modeling:** commodity space `ℝ^K₊` = `↥(nonnegOrthant K)`, the `Set`-subtype
  `{x : Fin K → ℝ // ∀ k, 0 ≤ x k}` (coordinate `xₖ = x.val k`), matching the project's
  `nonnegQuadrant` idiom (L02); `≿` = `WeakPreference` (`L01-D2`); `≻` = `WeakPreference.Strict`
  (`L01`); the two clauses use the **explicit coordinatewise** `≥`/`>`, not the product order.
  Full rationale in the file docstring (§ "The commodity space" and § "Monotonicity").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, p. 48) | `{K : ℕ}` (implicit, inferred from `w`) | FAITHFUL | the standing commodity count, a free datum; no `K ≥ 1` imposed — a Definition has no conclusion to weaken, so staying `K`-general is faithful (the book's formula reads identically for every `K`; content lives at `K ≥ 1`) |
| commodity space `X = ℝ^K₊`, nonneg orthant of `ℝ^K` (setup, p. 48) | carrier `↥(nonnegOrthant K)` = `{x : Fin K → ℝ // ∀ k, 0 ≤ x k}` | FAITHFUL | literal rendering of `{x : xₖ ≥ 0 ∀k}` (nonnegativity cut out by the subtype) |
| `≿` is a preference relation on `X` — complete + transitive (Lecture 1) | `(w : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the object the property is about; `WeakPreference` = `L01-D2`, the audited faithful rendering of a Rubinstein preference relation (refl + complete-on-distinct + trans) — borne by the input's *type*, not an added premise |
| `≻` = induced strict preference `x ≻ y := x ≿ y ∧ ¬ y ≿ x` (Lecture 1) | `w.Strict` (`= w.rel x y ∧ ¬ w.rel y x`), used in clause 2 | FAITHFUL | exact book definition of the induced `≻` (`L01`, `WeakPreference.Strict`) |
| weak part: `∀ x,y, (∀k, xₖ ≥ yₖ) → x ≿ y` | — (definition body) — `∀ x y, (∀ k, x.val k ≥ y.val k) → w.rel x y` | FAITHFUL | clause 1 of the definiens, verbatim: coordinatewise weak dominance ⇒ weak preference |
| strict part: `∀ x,y, (∀k, xₖ > yₖ) → x ≻ y` | — (definition body) — `∀ x y, (∀ k, x.val k > y.val k) → w.Strict x y` | FAITHFUL | clause 2 of the definiens, verbatim: strict-in-**every**-coordinate dominance ⇒ strict preference; uses the explicit coordinatewise `>` (not the product-order `<`, which is `≤`-everywhere-and-`≠`), and omits `x ≠ y` (that clause belongs to the *sibling* strong-monotonicity definition, not this one) |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)`); the only orders used are `ℝ`'s, on the codomain of a bundle (`x.val k : ℝ`).
- **Laundering:** this is a Definition — it has no conclusion to launder. The preference-relation laws (refl/complete/trans) are carried by the input's *type* (`WeakPreference`, `L01-D2`), not disguised as premises; the two clauses are the definiens, not proof obligations discharged elsewhere.
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls surfaced for gate (a): (i) `ℝ^K₊` rendered as the `Set`-subtype of `Fin K → ℝ` (the same set; matches L02's `nonnegQuadrant` idiom); (ii) `K : ℕ` left free (no `K ≥ 1`); (iii) the strict part uses the explicit coordinatewise `>` — not the product `<` — and omits `x ≠ y` (which is *strong* monotonicity, a distinct sibling definition not extracted here).

---

### `L04-D2` — `Rubinstein.Lecture01.WeakPreference.IsStronglyMonotone`

- **Book:** Lecture 4 "Consumer Preferences", printed p. 49 (PDF p. 59), § "Monotonicity",
  the definition stated immediately after the plain-monotonicity definition; standing
  setup on printed p. 48 (PDF p. 58). Introduced in prose, no book numbering. ·
  **Type:** Definition. · **Statement:** a preference relation `≿` on the commodity
  space `ℝ^K₊` *satisfies strong monotonicity* iff, for all bundles `x, y`, weak
  coordinatewise dominance (`xₖ ≥ yₖ ∀k`) together with distinctness (`x ≠ y`) implies
  `x ≻ y`.
- **Modeling:** commodity space `ℝ^K₊` = `↥(nonnegOrthant K)`, the `Set`-subtype
  `{x : Fin K → ℝ // ∀ k, 0 ≤ x k}` (coordinate `xₖ = x.val k`, reused from `L04-D1`);
  `≿` = `WeakPreference` (`L01-D2`); `≻` = `WeakPreference.Strict` (`L01`). The
  antecedent uses the **explicit coordinatewise** `≥` (not the product order) and the
  **bundle inequality** `x ≠ y` (equivalently, subtype `x.val ≠ y.val`, i.e. the bundles
  differ in ≥1 coordinate — *not* a `≻`/`∼` negation). Full rationale in the file
  docstring (§ "Strong monotonicity").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, p. 48) | `{K : ℕ}` (implicit, inferred from `w`) | FAITHFUL | the standing commodity count, a free datum; no `K ≥ 1` imposed — a Definition has no conclusion to weaken, so staying `K`-general is faithful (the formula reads identically for every `K`; the content lives at `K ≥ 1`) |
| commodity space `X = ℝ^K₊`, nonneg orthant of `ℝ^K` (setup, p. 48) | carrier `↥(nonnegOrthant K)` = `{x : Fin K → ℝ // ∀ k, 0 ≤ x k}` | FAITHFUL | reuses the `L04-D1` rendering of `{x : xₖ ≥ 0 ∀k}` |
| `≿` is a preference relation on `X` — complete + transitive (Lecture 1) | `(w : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the object the property is about; `WeakPreference` = `L01-D2`, the audited faithful rendering of a Rubinstein preference relation (refl + complete-on-distinct + trans) — borne by the input's *type*, not an added premise |
| `≻` = induced strict preference `x ≻ y := x ≿ y ∧ ¬ y ≿ x` (Lecture 1) | `w.Strict` (`= w.rel x y ∧ ¬ w.rel y x`), the conclusion | FAITHFUL | exact book definition of the induced `≻` (`L01`, `WeakPreference.Strict`); the conclusion is the **strict** `≻`, verified against the rendered page, not the weak `≿` |
| antecedent, weak coordinatewise dominance: `∀k, xₖ ≥ yₖ` | — (definition body) — `∀ k, x.val k ≥ y.val k` | FAITHFUL | first antecedent of the definiens, verbatim: the explicit coordinatewise `≥` (not the product-order `≤`) |
| antecedent, distinctness: `x ≠ y` as bundles | — (definition body) — `x ≠ y` (on the carrier `↥(nonnegOrthant K)`) | FAITHFUL | second antecedent, verbatim: bundle inequality; subtype equality is componentwise (`x = y ↔ x.val = y.val`), so this is exactly "differ in ≥1 coordinate" (the book's vector `≠`), encoded as `≠`, not a `≻`/`∼` negation |
| — (definiens) — `((∀k, xₖ ≥ yₖ) ∧ x ≠ y) → x ≻ y` | — (definition body) — `∀ x y, (∀ k, x.val k ≥ y.val k) → x ≠ y → w.Strict x y` | FAITHFUL | the definiens: a single one-way implication (weak dominance + distinctness ⇒ strict preference), no converse; the two antecedents (the book's "and") rendered as curried `→`, logically identical to `∧ → ` |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)`); the only orders used are `ℝ`'s, on the codomain of a bundle (`x.val k : ℝ`).
- **Laundering:** this is a Definition — it has no conclusion to launder. The preference-relation laws (refl/complete/trans) are carried by the input's *type* (`WeakPreference`, `L01-D2`), not disguised as premises; the implication is the definiens, not a proof obligation discharged elsewhere.
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls surfaced for gate (a): (i) `ℝ^K₊` and `≿`/`≻` reuse the `L04-D1` renderings unchanged; (ii) `K : ℕ` left free (no `K ≥ 1`); (iii) `x ≠ y` is bundle (subtype) inequality — the book's vector `≠`, i.e. "differ in ≥1 coordinate" — not a `≻`/`∼` negation, and the antecedent uses the explicit coordinatewise `≥`, not the product order; (iv) the two antecedents are curried `→` rather than a literal `∧`, logically identical.

---

### `L04-D3` — `Rubinstein.Lecture01.WeakPreference.IsNonsatiatedAt`

- **Book:** Lecture 4 "Consumer Preferences", printed p. 49 (PDF p. 59), § "Monotonicity",
  in the "Examples" bullet list (introduced inline, italicized "*nonsatiated at the bundle
  `y`*", no book numbering); standing setup on printed p. 48 (PDF p. 58); the metric `d`
  named "the standard distance function" in the § "Continuity" immediately following (same
  page). · **Type:** Definition. · **Statement:** a preference relation `≿` on the commodity
  space `ℝ^K₊` is *nonsatiated at the bundle `y`* iff for every `ε > 0` there is a bundle
  `x` within (Euclidean) distance `ε` of `y` with `x ≻ y` — arbitrarily close to `y` sits a
  strictly-better bundle.
- **Modeling:** commodity space `ℝ^K₊` = `↥(nonnegOrthant K)`, `≿` = `WeakPreference`
  (`L01-D2`), `≻` = `WeakPreference.Strict` (`L01`) — all reused from `L04-D1`/`L04-D2`
  unchanged. The distance `d(x, y)` is rendered as the **explicit Euclidean (L2) formula**
  `Real.sqrt (∑ k, (x.val k - y.val k)^2)`, not Mathlib's `EuclideanSpace.dist`. Full
  rationale in the file docstring (§ "Nonsatiation at a bundle").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, p. 48) | `{K : ℕ}` (implicit, inferred from `w`/`y`) | FAITHFUL | the standing commodity count, a free datum; no `K ≥ 1` imposed — a Definition has no conclusion to weaken, so staying `K`-general is faithful (matches `L04-D1`/`L04-D2`) |
| commodity space `X = ℝ^K₊`, nonneg orthant of `ℝ^K` (setup, p. 48) | carrier `↥(nonnegOrthant K)` = `{x : Fin K → ℝ // ∀ k, 0 ≤ x k}` | FAITHFUL | reuses the `L04-D1` rendering of `{x : xₖ ≥ 0 ∀k}` |
| `≿` is a preference relation on `X` — complete + transitive (Lecture 1) | `(w : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the object the property is about; `WeakPreference` = `L01-D2` (refl + complete-on-distinct + trans), borne by the input's *type*, not an added premise |
| the bundle `y ∈ X` at which nonsatiation is asserted ("*at the bundle `y`*") | `(y : ↥(nonnegOrthant K))` | FAITHFUL | the definition's genuine free parameter — the point where the pointwise property is evaluated |
| `≻` = induced strict preference `x ≻ y := x ≿ y ∧ ¬ y ≿ x` (Lecture 1) | `w.Strict` (`= w.rel x y ∧ ¬ w.rel y x`), used in the `∃` body | FAITHFUL | exact book definition of the induced `≻` (`L01`); the **strict** `≻` (glyph dropped by the text extractor, verified `≻` against the rendered page), not the weak `≿` |
| `d(x, y)` = "the standard distance function" on `ℝ^K₊` (§ Continuity, p. 49; Examples' witness `u = -√(Σ (xₖ - x*ₖ)²)` is L2) | `Real.sqrt (∑ k, (x.val k - y.val k) ^ 2)` | FAITHFUL | the standard **Euclidean (L2)** distance written out literally (= Mathlib `EuclideanSpace.dist`, `EuclideanSpace.dist_eq`); the extractor's `[INFERRED — metric]` flag, resolved to Euclidean at gate (a). Explicit formula, not `EuclideanSpace.dist`, to avoid the `WithLp`/inner-product-space retyping (design call — see docstring; no mathematics changed: on finite-dim `ℝ^K` all norms are equivalent, so the predicate is norm-independent) |
| — (definiens) — `∀ ε > 0, ∃ x ∈ X, d(x, y) < ε ∧ x ≻ y` | — (definition body) — `∀ ε : ℝ, 0 < ε → ∃ x, Real.sqrt (∑ k, (x.val k - y.val k) ^ 2) < ε ∧ w.Strict x y` | FAITHFUL | the definiens verbatim: `ε` universally quantified (outer), `x` existential (may depend on `ε`), within Euclidean distance `ε` and strictly preferred; `x ≠ y` is **not** a premise — it is forced by `x ≻ y` (irreflexivity of `≻`, `WeakPreference.Strict.irrefl`), a consequence, not laundered in |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)`); the only orders used are `ℝ`'s, on a bundle's codomain (`x.val k : ℝ`) and on the distance/`ε` in `ℝ`.
- **Laundering:** this is a Definition — it has no conclusion to launder. The preference-relation laws (refl/complete/trans) are carried by the input's *type* (`WeakPreference`, `L01-D2`); no spurious `x ≠ y` premise is added (it is derived from `x ≻ y`); the `∀ε ∃x` clause is the definiens, not a proof obligation discharged elsewhere.
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls surfaced for gate (a): (i) `d` = the standard **Euclidean (L2)** distance (resolving the extractor's `[INFERRED — metric]` flag), rendered as the explicit formula `Real.sqrt (∑ (xₖ-yₖ)²)` rather than Mathlib's `EuclideanSpace.dist` — the same real number, chosen to avoid `WithLp` retyping, and immaterial anyway (norm-equivalence on finite-dim `ℝ^K`); (ii) `x ≻ y` = the strict `w.Strict` (PNG-verified glyph), and `x ≠ y` is a *derived* consequence, not an added premise; (iii) `y` is a genuine free parameter (the pointwise "*at `y`*"); (iv) `K : ℕ` left free (no `K ≥ 1`), reusing the `L04-D1`/`L04-D2` renderings unchanged.

---

### `L04-D4` — `Rubinstein.Lecture01.WeakPreference.IsContinuous`

- **Book:** Lecture 4 "Consumer Preferences", printed p. 49 (PDF p. 59), § "Continuity",
  the boxed definition ("We say that the preferences `≿` satisfy *continuity* if …");
  standing setup on printed p. 48 (PDF p. 58); the metric `d` named "the standard distance
  function" in the same subsection. Introduced in prose, no book numbering. · **Type:**
  Definition. · **Statement:** a preference relation `≿` on the commodity space `ℝ^K₊`
  *satisfies continuity* iff for all bundles `a, b`, `a ≻ b` implies there is an `ε > 0`
  such that every `x, y` with `d(x, a) < ε` and `d(y, b) < ε` satisfy `x ≻ y` — the
  single-`ε` open-ball ("C1") form specialized to `ℝ^K₊`.
- **Modeling:** commodity space `ℝ^K₊` = `↥(nonnegOrthant K)`, `≿` = `WeakPreference`
  (`L01-D2`), `≻` = `WeakPreference.Strict` (`L01`) — all reused from `L04-D1`/`L04-D2`/`L04-D3`
  unchanged. The distance `d(x, a)` is the **explicit Euclidean (L2) formula**
  `Real.sqrt (∑ k, (x.val k - a.val k)^2)`, exactly as `L04-D3`, not Mathlib's
  `EuclideanSpace.dist`; a **single** `ε` serves both balls (the book's single-`ε` form,
  vs Lecture 2's C1 `WeakPreference.Continuous` / `L02-D3` two independent radii). Full
  rationale in the file docstring (§ "Continuity of a preference relation").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, p. 48) | `{K : ℕ}` (implicit, inferred from `w`) | FAITHFUL | the standing commodity count, a free datum; no `K ≥ 1` imposed — a Definition has no conclusion to weaken, so staying `K`-general is faithful (matches `L04-D1`/`L04-D2`/`L04-D3`) |
| commodity space `X = ℝ^K₊`, nonneg orthant of `ℝ^K` (setup, p. 48) | carrier `↥(nonnegOrthant K)` = `{x : Fin K → ℝ // ∀ k, 0 ≤ x k}` | FAITHFUL | reuses the `L04-D1` rendering of `{x : xₖ ≥ 0 ∀k}` |
| `≿` is a preference relation on `X` — complete + transitive (Lecture 1) | `(w : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the object the property is about; `WeakPreference` = `L01-D2` (refl + complete-on-distinct + trans), borne by the input's *type*, not an added premise; the definiens references only `≿`, its `≻`, and `d`, so completeness/transitivity are carried-but-unused (extractor flag D) |
| `≻` = induced strict preference `x ≻ y := x ≿ y ∧ ¬ y ≿ x` (Lecture 1) | `w.Strict` (`= w.rel x y ∧ ¬ w.rel y x`), used as both antecedent `a ≻ b` and conclusion `x ≻ y` | FAITHFUL | exact book definition of the induced `≻` (`L01`), the book's plain `≻` glyph on this page; coincides with the C1 parenthetical `¬ (b ≿ a)` (the extractor's rendering) for a genuine preference via refl + completeness, so the two are the same predicate here — we use the canonical `w.Strict`, matching the sibling `L04-D1`/`L04-D2`/`L04-D3` |
| `d(x, a)` = "the standard distance function" on `ℝ^K₊` (§ Continuity, p. 49) | `Real.sqrt (∑ k, (x.val k - a.val k) ^ 2)` (and `…(y.val k - b.val k)…`) | FAITHFUL | the standard **Euclidean (L2)** distance written out literally (= Mathlib `EuclideanSpace.dist`, `EuclideanSpace.dist_eq`); the extractor's flag-C `d` resolved to Euclidean at gate (a). Explicit formula, not `EuclideanSpace.dist`, to avoid `WithLp`/inner-product retyping — the **same** encoding as `L04-D3` (no mathematics changed: continuity is topological and all norms on finite-dim `ℝ^K` are equivalent, so the predicate is norm-independent) |
| a **single** `ε > 0` for both balls (`d(x,a) < ε` **and** `d(y,b) < ε`) | `∃ ε : ℝ, 0 < ε ∧ …` (one `ε` in both distance conditions) | FAITHFUL | transcribes the Lecture-4 single-`ε` form **as written** (extractor flag A); equivalent to Lecture 2 C1's two independent radii (`ε = min rₐ r_b`, and conversely) — that equivalence is a separate result the book gestures at ("apply the definition … discussed in Lecture 2"), not this Definition |
| inner `x, y ∈ X` ("for any `x` and `y` such that …") | `∀ x y : ↥(nonnegOrthant K)` | FAITHFUL | the book omits the domain of the inner `x, y`; since `d` is on `X` this is forced (extractor flag B) |
| — (definiens) — `∀ a b, a ≻ b → ∃ ε > 0, ∀ x y, (d(x,a) < ε ∧ d(y,b) < ε) → x ≻ y` | — (definition body) — `∀ a b, w.Strict a b → ∃ ε, 0 < ε ∧ ∀ x y, (√(∑(xₖ-aₖ)²) < ε ∧ √(∑(yₖ-bₖ)²) < ε) → w.Strict x y` | FAITHFUL | the definiens verbatim: one-directional inner implication, `ε` existential (after the universally-quantified `a, b`), the two distance conditions grouped by `∧` as the book's "such that … and …"; not a proof obligation discharged elsewhere |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)`); the only orders used are `ℝ`'s, on a bundle's codomain (`x.val k : ℝ`) and on the distance/`ε` in `ℝ`. In particular **no** `[MetricSpace ↥(nonnegOrthant K)]` (the explicit Euclidean formula avoids it — unlike a reuse of Lecture 2's `WeakPreference.Continuous`, which would carry one).
- **Laundering:** this is a Definition — it has no conclusion to launder. The preference-relation laws (refl/complete/trans) are carried by the input's *type* (`WeakPreference`, `L01-D2`), not disguised as premises; the `∀ a b, a ≻ b → ∃ ε …` clause is the definiens, not a proof obligation.
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls surfaced for gate (a): (i) `d` = the standard **Euclidean (L2)** distance, rendered as the explicit formula `Real.sqrt (∑ (xₖ-aₖ)²)` (same encoding as `L04-D3`, resolving the extractor's flag-C metric); (ii) a **single** `ε` for both balls, transcribing the Lecture-4 form as written (flag A) rather than reusing Lecture 2's C1 `WeakPreference.Continuous` (two independent radii, `[MetricSpace]`, sup-metric balls) — the C1 correspondence the book notes is a separate result, not this Definition; (iii) `≻` = the strict `w.Strict`, coinciding with the extractor's C1 parenthetical `¬ (b ≿ a)` for a preference and matching the book's `≻` glyph and the sibling definitions; (iv) inner `x, y ∈ X` (flag B); (v) `K : ℕ` left free (no `K ≥ 1`).

---

### `L04-C1` — `Rubinstein.Lecture04.exists_continuous_utility_representation`

- **Lean names:** `Rubinstein.Lecture04.exists_continuous_utility_representation` (principal),
  `Rubinstein.Lecture04.IsContinuousOnOrthant` (internal conclusion-vocabulary predicate:
  ε-δ continuity of `u : ℝ^K₊ → ℝ` w.r.t. the standard Euclidean `d`; not a book Definition,
  so unregistered — a modeling device for the conclusion, per CLAUDE.md §2.8).
- **Book:** Lecture 4 "Consumer Preferences", printed p. 50 (PDF p. 60), § "Existence of a
  Utility Representation", the boxed **Claim** ("Any consumer preference relation satisfying
  monotonicity and continuity can be represented by a continuous utility function"); standing
  setup on printed p. 48 (PDF p. 58). Stated as a boxed Claim, no book numbering. ·
  **Type:** Claim. · **Statement:** every preference relation `≿` on the commodity space
  `ℝ^K₊` that is *monotone* and *continuous* is represented by a *continuous* utility
  function — an existential conclusion (existence only, no uniqueness), one-directional.
- **Modeling:** commodity space `ℝ^K₊` = `↥(nonnegOrthant K)` (`L04-D1`), `≿` =
  `WeakPreference` (`L01-D2`); monotonicity = `w.IsMonotone` (`L04-D1`, **plain**, not strong)
  and continuity = `w.IsContinuous` (`L04-D4`, the Lecture-4 single-`ε` form); "`u` represents
  `≿`" = `Represents w u` (`L02-D1`). "`u` is continuous" is `IsContinuousOnOrthant u` — the
  **explicit ε-δ** metric continuity of `u` w.r.t. the same explicit Euclidean `d`
  (`√(∑ₖ (yₖ-xₖ)²)`) used by `L04-D3`/`L04-D4`, **not** Mathlib's `Continuous` (which would
  read against the inferred product topology and tie the carrier to a topology/metric
  instance). Full rationale in the file docstring (§ "Continuity of a real function …" and
  § "Existence of a Utility Representation").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, p. 48) | `{K : ℕ}` (implicit, inferred from `w`) | FAITHFUL | the standing commodity count, a free datum; no `K ≥ 1` imposed — the Claim is true for **every** `K`: at `K = 0` the carrier is a single point where `IsMonotone` is *unsatisfiable* (its strict clause fires on the vacuous `∀ k : Fin 0` antecedent yet demands the impossible `w.Strict p p`), so the theorem is vacuously true there; for `K ≥ 1` it is the book's genuine content. Leaving `K` free is a faithful *generalization* containing the book's claim (matches `L04-D1`–`L04-D4`); adding `K ≥ 1` would be an unnecessary hypothesis |
| commodity space `X = ℝ^K₊`, nonneg orthant of `ℝ^K` (setup, p. 48) | carrier `↥(nonnegOrthant K)` | FAITHFUL | reuses the `L04-D1` rendering of `{x : xₖ ≥ 0 ∀k}` |
| `≿` is a preference relation on `X` — complete + transitive (Lecture 1) | `(w : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the object studied; `WeakPreference` = `L01-D2` (refl + complete-on-distinct + trans), the audited faithful rendering of a Rubinstein preference relation — borne by the input's *type*, not an added premise |
| `≿` satisfies **monotonicity** (p. 49) | `(hmono : w.IsMonotone)` | FAITHFUL | the Claim's first "if …" input; `IsMonotone` = `L04-D1`, **plain** monotonicity (not strong monotonicity `L04-D2`) — the book writes "monotonicity", not strengthened |
| `≿` satisfies **continuity** (p. 49–50) | `(hcont : w.IsContinuous)` | FAITHFUL | the Claim's second "if …" input; `IsContinuous` = `L04-D4`, the Lecture-4 single-`ε` ε-ball continuity textually attached to this Claim |
| — (conclusion) — represented by **some** utility function `u` (`∃ u`) that (1) represents `≿` and (2) is continuous | `∃ u : ↥(nonnegOrthant K) → ℝ, Represents w u ∧ IsContinuousOnOrthant u` | FAITHFUL | the conclusion (to be proven), **not** a premise: existence of a witness `u` bundling `Represents w u` (`L02-D1`: `∀ x y, x ≿ y ↔ u x ≥ u y`) and `IsContinuousOnOrthant u` (ε-δ continuity of `u` w.r.t. the standard Euclidean `d`). Existence only, no uniqueness |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)`); the only orders/metrics used live on `ℝ` — the codomain of a bundle (`x.val k : ℝ`), the utility values `u x : ℝ`, and the distance/`ε`/`δ` in `ℝ`. In particular **no** `[MetricSpace]`/`[TopologicalSpace]` on the carrier (the explicit Euclidean `d` and the explicit ε-δ `IsContinuousOnOrthant` avoid it — a reuse of Mathlib's `Continuous` would rely on one).
- **Laundering:** the existence of a continuous representing `u` — the thing to be *proven* — sits entirely in the **conclusion** (`∃ u, …`), not among the hypotheses. The only hypotheses are the preference `w` (data), and its being monotone (`hmono`) and continuous (`hcont`) — the book's genuine "if …" inputs. Nothing determined-by-the-setup is disguised as a premise.
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls surfaced for gate (a): (i) "`u` continuous" rendered as the **explicit ε-δ** predicate `IsContinuousOnOrthant` w.r.t. the same explicit Euclidean `d` (`√(∑ₖ (yₖ-xₖ)²)`) used by `L04-D3`/`L04-D4` — **not** Mathlib's `Continuous` (which is provably equivalent via product-topology = Euclidean-topology, but would tie the carrier to a topology/metric instance and break the section's single-`d` consistency); ε-δ w.r.t. a metric *is* topological continuity, so it is neither stronger nor weaker; (ii) monotonicity is the **plain** `IsMonotone` (`L04-D1`), not strong (`L04-D2`); (iii) `K : ℕ` left free (no `K ≥ 1`) — the Claim is true for all `K`, vacuously at `K = 0`; (iv) reuses `Represents` (`L02-D1`) for "`u` represents `≿`".

---

### `L04-D5` — `Rubinstein.Lecture01.WeakPreference.IsConvex1`

- **Lean names:** `Rubinstein.Lecture01.WeakPreference.IsConvex1` (principal),
  `Rubinstein.Lecture04.convexCombination` (internal shared-vocabulary helper: the
  coordinatewise convex combination `α·x + (1−α)·y` of two bundles, as a bundle; not a
  book Definition, so unregistered — a modeling device shared by the three convexity
  definitions, per CLAUDE.md §2.8).
- **Book:** Lecture 4 "Consumer Preferences", printed p. 52 (PDF p. 62), § "Convexity",
  the **first** of three convexity definitions (Figure 4.2, left panel); standing setup
  on printed p. 48 (PDF p. 58). Stated in prose ("Convexity 1: …"), no book numbering. ·
  **Type:** Definition. · **Statement:** a preference relation `≿` on the commodity space
  `ℝ^K₊` *satisfies convexity 1* iff, for all bundles `x, y` and all `α ∈ (0, 1)`,
  `x ≿ y` implies `αx + (1 − α)y ≿ y` — a single one-way implication, both relations the
  weak `≿`.
- **Modeling:** commodity space `ℝ^K₊` = `↥(nonnegOrthant K)` (`L04-D1`), `≿` =
  `WeakPreference` (`L01-D2`) — reused unchanged. The convex combination `αx + (1−α)y` is
  `convexCombination α hα0.le hα1.le x y`: the **explicit coordinatewise** combination
  `k ↦ α·xₖ + (1−α)·yₖ` formed in the ambient `Fin K → ℝ` and repackaged into the orthant
  subtype (which is **not** a module, so Mathlib's `segment`/`•` do not act on the carrier),
  the orthant-convexity membership discharged **inside** the helper. `α ∈ (0, 1)` = the two
  strict bounds `0 < α`, `α < 1`. Full rationale in the file docstring (§ "The convex
  combination of two bundles" and § "Convexity 1").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, p. 48) | `{K : ℕ}` (implicit, inferred from `w`) | FAITHFUL | the standing commodity count, a free datum; no `K ≥ 1` imposed — a Definition has no conclusion to weaken, so staying `K`-general is faithful (matches `L04-D1`–`L04-D4`) |
| commodity space `X = ℝ^K₊`, nonneg orthant of `ℝ^K` (setup, p. 48) | carrier `↥(nonnegOrthant K)` = `{x : Fin K → ℝ // ∀ k, 0 ≤ x k}` | FAITHFUL | reuses the `L04-D1` rendering of `{x : xₖ ≥ 0 ∀k}` |
| `≿` is a preference relation on `X` — complete + transitive (Lecture 1) | `(w : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the object the property is about; `WeakPreference` = `L01-D2` (refl + complete-on-distinct + trans), borne by the input's *type*, not an added premise; the definiens references only `≿` (`w.rel`), so completeness/transitivity are carried-but-unused |
| all bundles `x, y ∈ X` (universal, quantifiers implicit in the book) | `∀ x y : ↥(nonnegOrthant K)` | FAITHFUL | the definiens' universal over bundles, the standard reading of the book's implicit `x, y` (extractor's `[Inferred — implicit universal quantifiers]`, resolved at gate (a)) |
| `α ∈ (0, 1)` (open unit interval, endpoints excluded) | `(α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)` | FAITHFUL | `α ∈ (0,1)` rendered as the two **strict** bounds (open interval), matching the `L04-D3`/`L04-D4` style of writing interval membership as explicit inequalities; endpoints excluded exactly as the book |
| hypothesis `x ≿ y` | `w.rel x y` (antecedent of the definition body) | FAITHFUL | the book's antecedent, verbatim: the **weak** `≿` (`w.rel`), verified `≿` (not `≻`, not `∼`) against the rendered page |
| `αx + (1−α)y ∈ X` — the combination lands in the orthant (orthant is convex; a **fact of the domain**, not a premise) | `convexCombination α hα0.le hα1.le x y : ↥(nonnegOrthant K)` (membership proved inside the helper from `0 ≤ α`, `α ≤ 1`, `x,y ∈ orthant`) | FAITHFUL | a faithful domain/well-definedness side condition, **not** a surfaced hypothesis: the extractor's "[Fact, not a hypothesis]". The helper's coefficient bounds `0 ≤ α`, `α ≤ 1` are *fed by* `hα0.le`, `hα1.le` (the `.le` weakenings of the definition's own `0 < α`, `α < 1`), so no bound beyond the book's `α ∈ (0,1)` is imposed on the predicate |
| — (definiens) — `∀ x y, ∀ α ∈ (0,1), x ≿ y → αx + (1−α)y ≿ y` | — (definition body) — `∀ x y α, 0 < α → α < 1 → w.rel x y → w.rel (convexCombination α hα0.le hα1.le x y) y` | FAITHFUL | the definiens verbatim: one-directional implication (no converse), conclusion `αx+(1−α)y ≿ y` the **weak** `w.rel`; the book's "`x ≿ y` and `α ∈ (0,1)`" antecedents rendered as curried `→`, logically identical to `∧ →` |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)`); the only orders/arithmetic used are `ℝ`'s, on a bundle's codomain (`x.val k : ℝ`) and on the scalar `α : ℝ`. In particular **no** module/`•`/`Convex` instance on the carrier — the convex combination is computed in the ambient `Fin K → ℝ` and repackaged (`convexCombination`).
- **Laundering:** this is a Definition — it has no conclusion to launder. The preference-relation laws (refl/complete/trans) are carried by the input's *type* (`WeakPreference`, `L01-D2`), not disguised as premises; the orthant-membership of `αx+(1−α)y` is discharged **inside** `convexCombination` as a domain fact, **not** surfaced as a premise (no spurious closure hypothesis); the implication is the definiens, not a proof obligation discharged elsewhere.
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls surfaced for gate (a): (i) the convex combination `αx+(1−α)y` rendered as the explicit coordinatewise `convexCombination` helper (into the orthant subtype, with orthant-convexity membership discharged inside) rather than a Mathlib `segment`/`•` — forced because the `Set`-subtype carrier is not a module; the membership is a *domain fact*, not a premise; (ii) `α ∈ (0,1)` = the two strict bounds `0 < α`, `α < 1` (open interval, endpoints excluded), the `.le` weakenings feeding the helper — no bound beyond the book's; (iii) both relations the weak `≿` (`w.rel`), verified against the rendered page; (iv) `K : ℕ` left free (no `K ≥ 1`), reusing the `L04-D1`/`L01-D2` renderings unchanged.

---

### `L04-D6` — `Rubinstein.Lecture01.WeakPreference.IsConvex2`

- **Book:** Lecture 4 "Consumer Preferences", printed p. 52 (PDF p. 62), § "Convexity",
  the **second** of three convexity definitions; standing setup on printed p. 48
  (PDF p. 58). Stated in prose ("Convexity 2: …"), no book numbering. · **Type:**
  Definition. · **Statement:** a preference relation `≿` on the commodity space `ℝ^K₊`
  *satisfies convexity 2* iff, for all bundles `x, y, z` such that `z = αx + (1 − α)y`
  for some `α ∈ (0, 1)`, `z ≿ x` or `z ≿ y` — a single one-way implication, both
  disjuncts the weak `≿`.
- **Modeling:** commodity space `ℝ^K₊` = `↥(nonnegOrthant K)` (`L04-D1`), `≿` =
  `WeakPreference` (`L01-D2`) — reused unchanged. The convex combination `αx + (1−α)y`
  is the shared `convexCombination` helper (`L04-D5`; coordinatewise `k ↦ α·xₖ + (1−α)·yₖ`
  into the orthant subtype, orthant-convexity membership discharged inside). "For some
  `α ∈ (0, 1)`" is a literal existential hypothesis `∃ (α) (hα0 : 0 < α) (hα1 : α < 1),
  z = convexCombination …` (the two strict bounds are the open interval; the `.le`
  weakenings feed the helper). The combination sits in the **hypothesis** (constraining
  the *given* bundle `z`), not the conclusion — the shape distinguishing Convexity 2
  from Convexity 1. Full rationale in the file docstring (§ "Convexity 2").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, p. 48) | `{K : ℕ}` (implicit, inferred from `w`) | FAITHFUL | the standing commodity count, a free datum; no `K ≥ 1` imposed — a Definition has no conclusion to weaken, so staying `K`-general is faithful (matches `L04-D1`–`L04-D5`) |
| commodity space `X = ℝ^K₊`, nonneg orthant of `ℝ^K` (setup, p. 48) | carrier `↥(nonnegOrthant K)` = `{x : Fin K → ℝ // ∀ k, 0 ≤ x k}` | FAITHFUL | reuses the `L04-D1` rendering of `{x : xₖ ≥ 0 ∀k}` |
| `≿` is a preference relation on `X` — complete + transitive (Lecture 1) | `(w : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the object the property is about; `WeakPreference` = `L01-D2` (refl + complete-on-distinct + trans), borne by the input's *type*, not an added premise; the definiens references only `≿` (`w.rel`), so completeness/transitivity are carried-but-unused |
| all bundles `x, y, z ∈ X` ("for all `x, y`, and `z`") | `∀ x y z : ↥(nonnegOrthant K)` | FAITHFUL | the definiens' universal over the **three** bundles, verbatim; `z` is a genuine bound variable (not eliminated), the combination constraining it lives in the hypothesis |
| "such that `z = αx + (1 − α)y` for **some** `α ∈ (0, 1)`" (existential premise on the triple) | `(∃ (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1), z = convexCombination α hα0.le hα1.le x y)` (antecedent of the definition body) | FAITHFUL | the book's "for some `α`" is a literal `∃`; `α ∈ (0,1)` the two **strict** bounds (open interval, endpoints excluded, `L04-D5` style); `αx+(1−α)y` the shared `convexCombination` (`L04-D5`); equality is subtype (componentwise `.val`, `Subtype.ext_iff`), so the helper's membership proofs are irrelevant to it. `z`'s own orthant-membership is carried by its type — **no** closure side condition is surfaced (the extractor's "z ∈ X automatic") |
| — (definiens) — `∀ x y z, (∃ α ∈ (0,1), z = αx+(1−α)y) → (z ≿ x ∨ z ≿ y)` | — (definition body) — `∀ x y z, (∃ α (hα0 : 0<α) (hα1 : α<1), z = convexCombination α hα0.le hα1.le x y) → (w.rel z x ∨ w.rel z y)` | FAITHFUL | the definiens verbatim: one-directional implication (no converse), conclusion `z ≿ x ∨ z ≿ y` the inclusive disjunction of the **weak** `w.rel` (both disjuncts `≿`, verified against the rendered page, not `≻`). This literal existential-in-hypothesis form is logically equivalent to the per-`α` universal form `∀ x y, ∀ α ∈ (0,1), (αx+(1−α)y ≿ x) ∨ (αx+(1−α)y ≿ y)` (conclusion is `α`-independent: `(∃α, Pα) → Q ↔ ∀α, Pα → Q`, `exists_imp`); the book's literal "for all `x, y, z` … for some `α`" shape is kept (extractor quantifier flag, resolved at gate (a)) |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)`); the only orders/arithmetic used are `ℝ`'s, on a bundle's codomain (`x.val k : ℝ`) and on the scalar `α : ℝ`. In particular **no** module/`•`/`Convex` instance on the carrier — the convex combination is computed in the ambient `Fin K → ℝ` and repackaged (`convexCombination`).
- **Laundering:** this is a Definition — it has no conclusion to launder. The preference-relation laws (refl/complete/trans) are carried by the input's *type* (`WeakPreference`, `L01-D2`), not disguised as premises; the "for some `α`" existential is a genuine premise on the triple `(x,y,z)` (satisfiable — e.g. `z` the midpoint at `α = 1/2`), not a proof obligation; the orthant-membership of `z` is carried by its type, **not** surfaced as a spurious closure premise; the implication is the definiens.
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls surfaced for gate (a): (i) reuses the shared `convexCombination` helper (`L04-D5`) for `αx+(1−α)y` and the `L04-D1`/`L01-D2` renderings of `ℝ^K₊`/`≿` unchanged; (ii) "for some `α`" is a literal existential hypothesis, `α ∈ (0,1)` the two strict bounds — logically equivalent to the per-`α` universal form (the extractor's quantifier flag), the book's literal three-bundle shape kept; (iii) both disjuncts the **weak** `≿` (`w.rel`), verified against the rendered page; (iv) the combination sits in the **hypothesis** constraining a given `z` (vs Convexity 1's conclusion) — `z`'s orthant-membership carried by its type, no closure premise; (v) `K : ℕ` left free (no `K ≥ 1`).

---

### `L04-D7` — `Rubinstein.Lecture01.WeakPreference.IsConvex3`

- **Book:** Lecture 4 "Consumer Preferences", printed p. 52 (PDF p. 62), § "Convexity",
  the **third** of three convexity definitions (Figure 4.2, right panel; stated after the
  recalled convex-set notion); standing setup on printed p. 48 (PDF p. 58). Stated in
  prose ("Convexity 3: …"), no book numbering. · **Type:** Definition. · **Statement:**
  a preference relation `≿` on the commodity space `ℝ^K₊` *satisfies convexity 3* iff, for
  every reference bundle `y`, the upper contour set `AsGoodAs(y) = {z ∈ X | z ≿ y}` is a
  convex set — equivalently (unfolding the book's convex-set notion), for all bundles
  `a, b` and all `α ∈ (0, 1)`, `a ≿ y` and `b ≿ y` imply `αa + (1 − α)b ≿ y`; all three
  relations the weak `≿`.
- **Modeling:** commodity space `ℝ^K₊` = `↥(nonnegOrthant K)` (`L04-D1`), `≿` =
  `WeakPreference` (`L01-D2`) — reused unchanged. "AsGoodAs(y) is convex" is rendered by
  **unfolding the book's own recalled convex-set definition** (`λa + (1−α)b ∈ A` for all
  `a, b ∈ A`, `λ ∈ (0,1)`) against `A = AsGoodAs(y)`: `a, b ∈ AsGoodAs(y)` become the two
  premises `a ≿ y`, `b ≿ y`, and `λa + (1−α)b ∈ AsGoodAs(y)` becomes the conclusion
  `αa + (1−α)b ≿ y` (its `∈ X` half discharged inside `convexCombination`). No separate
  `AsGoodAs`/`IsConvexSet` helper is introduced — the `Set`-subtype carrier is **not** a
  module, so Mathlib's set-convexity (`Convex`, `segment`) does not act on it (same reason
  `convexCombination` exists, `L04-D5`), and a bespoke predicate would only re-wrap this
  identical unfolded form. `αa + (1−α)b` is the shared `convexCombination` helper; `α ∈ (0,1)`
  the two strict bounds. Full rationale in the file docstring (§ "Convexity 3").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, p. 48) | `{K : ℕ}` (implicit, inferred from `w`) | FAITHFUL | the standing commodity count, a free datum; no `K ≥ 1` imposed — a Definition has no conclusion to weaken, so staying `K`-general is faithful (matches `L04-D1`–`L04-D6`) |
| commodity space `X = ℝ^K₊`, nonneg orthant of `ℝ^K` (setup, p. 48) | carrier `↥(nonnegOrthant K)` = `{x : Fin K → ℝ // ∀ k, 0 ≤ x k}` | FAITHFUL | reuses the `L04-D1` rendering of `{x : xₖ ≥ 0 ∀k}` |
| `≿` is a preference relation on `X` — complete + transitive (Lecture 1) | `(w : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the object the property is about; `WeakPreference` = `L01-D2` (refl + complete-on-distinct + trans), borne by the input's *type*, not an added premise; the definiens references only `≿` (`w.rel`), so completeness/transitivity are carried-but-unused |
| "for all `y`" — the reference bundle whose upper contour set must be convex | `∀ y : ↥(nonnegOrthant K)` | FAITHFUL | the definiens' outer universal over the reference bundle `y`, verbatim from "for all `y` the set `AsGoodAs(y)` is convex" |
| `a, b ∈ AsGoodAs(y)` — the two set members in the convex-set condition (`a, b ∈ A`) | `∀ a b : ↥(nonnegOrthant K)`, with premises `w.rel a y`, `w.rel b y` | FAITHFUL | unfolding `AsGoodAs(y) = {z ∈ X \| z ≿ y}`: membership beyond being a bundle is exactly `≿ y`, so `a, b ∈ A` become the antecedents `a ≿ y`, `b ≿ y` — the **weak** `≿` (`w.rel`), verified `≿` (not `≻`, not `∼`) against the rendered page; `a, b ∈ X` carried by their type |
| `λ ∈ (0, 1)` (open unit interval, endpoints excluded; book's scalar `λ`) | `(α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)` | FAITHFUL | `λ ∈ (0,1)` rendered as the two **strict** bounds (open interval), matching `L04-D5`/`L04-D6`; `λ` renamed `α` (a Lean keyword clash, immaterial); the `.le` weakenings feed `convexCombination` — no bound beyond the book's |
| `λa + (1−α)b ∈ AsGoodAs(y)` — the combination lands in the set; its `∈ X` half is a **fact of the domain** (orthant convex), not a premise | `convexCombination α hα0.le hα1.le a b : ↥(nonnegOrthant K)` (membership proved inside the helper from `0 ≤ α`, `α ≤ 1`, `a,b ∈ orthant`) | FAITHFUL | a faithful domain/well-definedness side condition, **not** a surfaced hypothesis (extractor's "[Fact, not a hypothesis]"): the `∈ X` component of set-membership is discharged inside `convexCombination`; the substantive `≿ y` component is the conclusion below |
| — (definiens) — `∀ y, AsGoodAs(y) convex` ≡ `∀ y a b, ∀ λ ∈ (0,1), a ≿ y → b ≿ y → λa+(1−α)b ≿ y` | — (definition body) — `∀ y a b α, 0 < α → α < 1 → w.rel a y → w.rel b y → w.rel (convexCombination α hα0.le hα1.le a b) y` | FAITHFUL | the definiens verbatim: the book's convex-set definition unfolded with `A = AsGoodAs(y)`; a single one-way implication (no converse), conclusion `λa+(1−α)b ≿ y` the **weak** `w.rel`; the book's "`a,b ∈ A` and `λ ∈ (0,1)`" premises rendered as curried `→`, logically identical to `∧ →` |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)`); the only orders/arithmetic used are `ℝ`'s, on a bundle's codomain (`x.val k : ℝ`) and on the scalar `α : ℝ`. In particular **no** module/`•`/`Convex` instance on the carrier — the convex combination is computed in the ambient `Fin K → ℝ` and repackaged (`convexCombination`).
- **Laundering:** this is a Definition — it has no conclusion to launder. The preference-relation laws (refl/complete/trans) are carried by the input's *type* (`WeakPreference`, `L01-D2`), not disguised as premises; the orthant-membership of `αa+(1−α)b` is discharged **inside** `convexCombination` as a domain fact, **not** surfaced as a premise (no spurious closure hypothesis); the `a ≿ y`, `b ≿ y` premises are the unfolded set-membership `a, b ∈ AsGoodAs(y)`, and the implication is the definiens, not a proof obligation discharged elsewhere. Non-vacuity checked on `↥(nonnegOrthant 1)`: the all-indifferent preference **satisfies** it (upper contour sets = all of `X`), and the "prefers-far-from-2" preference `u = |x₀−2|` **violates** it (non-convex upper contour set) — so the predicate is neither unsatisfiable nor trivially always-true.
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls surfaced for gate (a): (i) "AsGoodAs(y) is convex" rendered by **unfolding the book's recalled convex-set definition** against `A = AsGoodAs(y)` (giving the direct `convexCombination` implication) rather than a Mathlib `Convex`/set-helper — forced because the `Set`-subtype carrier is not a module (same reason as `L04-D5`'s `convexCombination`), and a bespoke `AsGoodAs`/`IsConvexSet` would only re-wrap the identical form; matches the sibling `L04-D5`/`L04-D6` unfolded style; (ii) **printed "vλa + (1 − λ)b"** read as `λa + (1 − λ)b` (the stray leading "v" verified in the printed text — extractor flag resolved at gate (a)); (iii) `λ ∈ (0,1)` = the two strict bounds `0 < α`, `α < 1` (open interval, endpoints excluded), the scalar `λ` renamed `α` (Lean keyword clash); (iv) all three relations the weak `≿` (`w.rel`), verified against the rendered page; (v) `K : ℕ` left free (no `K ≥ 1`), reusing the `L04-D1`/`L01-D2` renderings unchanged.

---

### `L04-C2` — `Rubinstein.Lecture01.WeakPreference.isConvex_tfae`

- **Book:** Lecture 4 "Consumer Preferences", printed p. 53 (PDF p. 63), the `Claim:`
  immediately following the three convexity definitions. Stated in prose as "Claim", no
  book numbering. · **Type:** Claim. · **Statement:** for a single **fixed** preference
  relation `≿` on the commodity space `ℝ^K₊`, the three convexity properties (Convexity 1,
  Convexity 2, Convexity 3) are mutually equivalent — if `≿` satisfies any one of them it
  satisfies the other two.
- **Modeling:** the three-way equivalence rendered by Mathlib's **`List.TFAE`** on
  `[w.IsConvex1, w.IsConvex2, w.IsConvex3]` (the three Definitions `L04-D5`/`L04-D6`/`L04-D7`);
  `≿` = `WeakPreference` (`L01-D2`), commodity space `ℝ^K₊` = `↥(nonnegOrthant K)` (`L04-D1`).
  Full rationale in the file docstring (§ "The three convexity definitions are equivalent").

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, p. 48) | `{K : ℕ}` (implicit, inferred from `w`) | FAITHFUL | the standing commodity count, a free datum; no `K ≥ 1` imposed — the equivalence holds `K`-generally, matching the three Definitions `L04-D5`–`L04-D7` |
| `≿` a single **fixed** preference relation on `X = ℝ^K₊` — complete + transitive, and (for this Claim's proof) reflexive (Lecture 1) | `(w : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the one genuine input; `WeakPreference` = `L01-D2` (refl + complete-on-distinct + trans) on the carrier `↥(nonnegOrthant K)` = `L04-D1`'s `{x : Fin K → ℝ // ∀ k, 0 ≤ x k}`. All three laws are load-bearing in the **proof** (reflexivity in `3⇒1`, completeness in `1⇒2`, transitivity in `2⇒3` — the two-case completeness split over *all* pairs and `y ≿ y` both derive from the fields), but remain carried by the *type*, not surfaced as premises. The Claim equates the three predicates of this *same* fixed `w` — it adds no new quantified variable |
| — (conclusion) — the three convexity properties are equivalent | `[w.IsConvex1, w.IsConvex2, w.IsConvex3].TFAE` (`= ∀ p ∈ l, ∀ q ∈ l, p ↔ q`) | FAITHFUL | the conclusion (to be proven), **not** a premise: the full three-way (mutual) equivalence of Convexity 1/2/3, rendered by Mathlib `List.TFAE`. Each `IsConvexN` = `L04-D5`/`L04-D6`/`L04-D7`, the audited faithful renderings of the book's three convexity definitions; any single direction is recovered downstream via `TFAE.out` |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)`); no typeclass constraint on `w` or on the carrier — the only orders/arithmetic used live on `ℝ` (a bundle's codomain `x.val k`, the scalar `α`). In particular **no** monotonicity / strong-monotonicity / continuity / finiteness hypothesis is present (the extractor's "must not add").
- **Laundering:** the equivalence lives entirely in the **conclusion** (`List.TFAE`), never disguised among the premises. The single input `w` carries only the standing preference-relation laws (refl / complete / trans, `L01-D2`) by its *type* — none of Convexity 1/2/3 is smuggled in as a hypothesis; each is a conjunct of the conclusion, to be proven. Non-vacuity checked on `↥(nonnegOrthant K)`: `WeakPreference ↥(nonnegOrthant K)` is inhabited (the all-indifferent relation `fun _ _ => True` is refl / complete / trans), so the premise is satisfiable; and the three predicates are **not** identically-true — the all-indifferent `w` satisfies all three, whereas a `w` with a non-convex upper contour set (utility `u = |x₀−2|`, `L04-D7`) satisfies none — so the equivalence is a genuine claim, neither vacuous nor trivially always-true.
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls surfaced for gate (a): (i) "the three are equivalent" rendered by Mathlib **`List.TFAE`** on `[IsConvex1, IsConvex2, IsConvex3]` — the idiomatic "are equivalent" vocabulary (`= ∀ p ∈ l, ∀ q ∈ l, p ↔ q`, pairwise biconditional), matching the book's `1 ⇒ 2 ⇒ 3 ⇒ 1` cycle proof; a hand-written conjunction of iffs is logically equivalent, `List.TFAE` preferred as the standard reusable form; (ii) the three `IsConvexN` reuse `L04-D5`–`L04-D7` and the `L04-D1`/`L01-D2` renderings of `ℝ^K₊`/`≿` unchanged; (iii) a **single fixed** `w` (no new quantifier), all three preference laws load-bearing in the proof but borne by `w`'s type; (iv) `K : ℕ` left free (no `K ≥ 1`), no monotonicity/continuity added.

---

### `L04-D8` — `Rubinstein.Lecture01.WeakPreference.IsStrictlyConvex`

- **Book:** Lecture 4 "Consumer Preferences", printed p. 53 (PDF p. 63), § "Convexity",
  the boxed **Strict Convexity** definition immediately following the convexity
  equivalence Claim, introduced by "Convexity also has a stronger version:"; standing
  setup on printed p. 48 (PDF p. 58). Stated in prose, no book numbering. · **Type:**
  Definition. · **Statement:** a preference relation `≿` on the commodity space `ℝ^K₊`
  *satisfies strict convexity* iff, for all bundles `a, b, y` and all `λ ∈ (0, 1)`,
  `a ≿ y`, `b ≿ y`, and `a ≠ b` imply `λa + (1 − λ)b ≻ y` — a single one-way
  implication whose two membership hypotheses are the **weak** `≿` but whose conclusion
  is the **strict** `≻`.
- **Modeling:** commodity space `ℝ^K₊` = `↥(nonnegOrthant K)` (`L04-D1`), `≿` =
  `WeakPreference` (`L01-D2`), `≻` = `WeakPreference.Strict` (`L01`) — all reused
  unchanged. This is exactly `IsConvex3` (`L04-D7`) with the conclusion strengthened
  from `≿` (`w.rel`) to `≻` (`w.Strict`) and the added distinctness antecedent
  `a ≠ b` (bundle/subtype inequality). `λa + (1 − λ)b` is the shared `convexCombination`
  helper (`L04-D5`; coordinatewise `k ↦ α·aₖ + (1−α)·bₖ` into the orthant subtype,
  orthant-convexity membership discharged inside); `λ ∈ (0,1)` the two strict bounds
  (`λ` renamed `α`). Full rationale in the file docstring (§ "Strict convexity").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, p. 48) | `{K : ℕ}` (implicit, inferred from `w`) | FAITHFUL | the standing commodity count, a free datum; no `K ≥ 1` imposed — a Definition has no conclusion to weaken, so staying `K`-general is faithful (matches `L04-D1`–`L04-D7`) |
| commodity space `X = ℝ^K₊`, nonneg orthant of `ℝ^K` (setup, p. 48) | carrier `↥(nonnegOrthant K)` = `{x : Fin K → ℝ // ∀ k, 0 ≤ x k}` | FAITHFUL | reuses the `L04-D1` rendering of `{x : xₖ ≥ 0 ∀k}` |
| `≿` is a preference relation on `X` — complete + transitive (Lecture 1) | `(w : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the object the property is about; `WeakPreference` = `L01-D2` (refl + complete-on-distinct + trans), borne by the input's *type*, not an added premise; the definiens references only `≿` (`w.rel`) and its induced `≻` (`w.Strict`), so completeness/transitivity are carried-but-unused |
| `≻` = induced strict preference `p ≻ q := p ≿ q ∧ ¬ q ≿ p` (Lecture 1) | `w.Strict` (`= w.rel _ y ∧ ¬ w.rel y _`), the conclusion | FAITHFUL | exact book definition of the induced `≻` (`L01`, `WeakPreference.Strict`); the conclusion is the **strict** `≻`, verified against the rendered page (the weak `≿` renders as `%`, so the conclusion's dropped glyph is `≻`, not `≿`) |
| all bundles `a, b, y ∈ X` (universal, quantifiers implicit in the book) | `∀ a b y : ↥(nonnegOrthant K)` | FAITHFUL | the definiens' universal over the three bundles, the standard reading of the book's implicit `a, b, y` (extractor's mild-inferred quantifier flag, resolved at gate (a)) |
| `λ ∈ (0, 1)` (open unit interval, endpoints excluded; book's scalar `λ`) | `(α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)` | FAITHFUL | `λ ∈ (0,1)` rendered as the two **strict** bounds (open interval), matching `L04-D5`–`L04-D7`; `λ` renamed `α` (Lean keyword clash, immaterial); the `.le` weakenings feed `convexCombination` — no bound beyond the book's |
| hypothesis `a ≿ y` (**weak**) | `w.rel a y` (antecedent of the definition body) | FAITHFUL | the book's first antecedent, verbatim: the **weak** `≿` (`w.rel`), verified `≿` (not `≻`) against the rendered page |
| hypothesis `b ≿ y` (**weak**) | `w.rel b y` (antecedent of the definition body) | FAITHFUL | the book's second antecedent, verbatim: the **weak** `≿` (`w.rel`), verified `≿` (not `≻`) against the rendered page |
| hypothesis `a ≠ b` (distinct bundles) | `a ≠ b` (on the carrier `↥(nonnegOrthant K)`) | FAITHFUL | the book's third antecedent, verbatim: bundle inequality; subtype equality is componentwise (`a = b ↔ a.val = b.val`), so this is exactly "differ in ≥1 coordinate" (the book's vector `≠`), matching `L04-D2`'s `x ≠ y`, not a `≻`/`∼` negation. **Only** `a ≠ b` — **not** `a ≠ y` or `b ≠ y` (the book permits `a = y` or `b = y`; extractor flag, resolved at gate (a)) |
| `λa + (1−λ)b ∈ X` — the combination lands in the orthant (orthant is convex; a **fact of the domain**, not a premise) | `convexCombination α hα0.le hα1.le a b : ↥(nonnegOrthant K)` (membership proved inside the helper from `0 ≤ α`, `α ≤ 1`, `a,b ∈ orthant`) | FAITHFUL | a faithful domain/well-definedness side condition, **not** a surfaced hypothesis (extractor's standing fact); the `.le` weakenings of the definition's own `0 < α`, `α < 1` feed the helper's coefficient bounds, so no bound beyond the book's `λ ∈ (0,1)` is imposed |
| — (definiens) — `∀ a b y, ∀ λ ∈ (0,1), a ≿ y → b ≿ y → a ≠ b → λa+(1−λ)b ≻ y` | — (definition body) — `∀ a b y α, 0 < α → α < 1 → w.rel a y → w.rel b y → a ≠ b → w.Strict (convexCombination α hα0.le hα1.le a b) y` | FAITHFUL | the definiens verbatim: a single one-way implication (no converse), the two membership antecedents the **weak** `w.rel` and the conclusion `λa+(1−λ)b ≻ y` the induced **strict** `w.Strict`; the book's four antecedents (`a ≿ y`, `b ≿ y`, `a ≠ b`, `λ ∈ (0,1)`) rendered as curried `→`, logically identical to `∧ →`. The weak-hypothesis / strict-conclusion asymmetry (plus `a ≠ b`) is the entire content that makes this stronger than `IsConvex3` — neither relation collapsed |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)`); the only orders/arithmetic used are `ℝ`'s, on a bundle's codomain (`x.val k : ℝ`) and on the scalar `α : ℝ`. In particular **no** module/`•`/`Convex` instance on the carrier — the convex combination is computed in the ambient `Fin K → ℝ` and repackaged (`convexCombination`).
- **Laundering:** this is a Definition — it has no conclusion to launder. The preference-relation laws (refl/complete/trans) are carried by the input's *type* (`WeakPreference`, `L01-D2`), not disguised as premises; the orthant-membership of `λa+(1−λ)b` is discharged **inside** `convexCombination` as a domain fact, **not** surfaced as a premise (no spurious closure hypothesis); `a ≠ b`, `a ≿ y`, `b ≿ y` are the book's own antecedents; the implication is the definiens, not a proof obligation discharged elsewhere. Non-vacuity checked on `↥(nonnegOrthant 1)`: the predicate is **satisfiable** — the strictly-monotone preference `u = x₀` satisfies it (`a₀,b₀ ≥ y₀` with `a₀ ≠ b₀` and `λ ∈ (0,1)` force `λa₀+(1−λ)b₀ > y₀`, i.e. `λa+(1−λ)b ≻ y`) — and **not identically-true** — the all-indifferent relation `fun _ _ => True` **fails** it (with `a ≠ b` the conclusion demands a strict `≻`, impossible when all bundles are indifferent) — so the property is genuine, neither unsatisfiable nor trivially always-true.
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls surfaced for gate (a): (i) strict convexity rendered as `IsConvex3` (`L04-D7`) with the conclusion strengthened from the weak `≿` (`w.rel`) to the induced strict `≻` (`w.Strict`) and the added distinctness antecedent `a ≠ b` — the load-bearing weak-hypothesis / strict-conclusion asymmetry preserved (neither relation collapsed; conclusion glyph verified strict `≻`, the weak `≿` renders as `%`); (ii) **only** `a ≠ b` required — **not** `a ≠ y` or `b ≠ y` (the book permits `a = y` or `b = y`), rendered as bundle/subtype inequality (matches `L04-D2`); (iii) reuses the shared `convexCombination` helper (`L04-D5`) for `λa+(1−λ)b` (orthant-membership a domain fact discharged inside, not a premise) and the `L04-D1`/`L01-D2` renderings of `ℝ^K₊`/`≿` unchanged; (iv) `λ ∈ (0,1)` = the two strict bounds `0 < α`, `α < 1` (open interval, endpoints excluded; `λ` renamed `α`); (v) `K : ℕ` left free (no `K ≥ 1`), matching `L04-D1`–`L04-D7`.

---

### `L04-C3` — `Rubinstein.Lecture04.isConvex1_iff_quasiconcave_of_represents`

- **Lean names:** `Rubinstein.Lecture04.isConvex1_iff_quasiconcave_of_represents` (principal),
  `Rubinstein.Lecture04.IsQuasiconcaveOnOrthant` (internal statement-vocabulary predicate:
  quasi-concavity of `u : ℝ^K₊ → ℝ`, the book's "for all `y`, `{x | u(x) ≥ u(y)}` convex"
  unfolded like `IsConvex3`; not a book Definition, so unregistered — a modeling device for
  the Claim's RHS, mirroring `IsContinuousOnOrthant` for `L04-C1`, per CLAUDE.md §2.8).
- **Book:** Lecture 4 "Consumer Preferences", printed p. 53 (PDF p. 63), the sentence
  "If a preference relation is represented by a utility function, then it is convex iff the
  utility function is quasi-concave", in the paragraph "the properties of the utility
  representations of convex preferences" (quasi-concavity recalled in the preceding
  "Concavity and Quasi-Concavity" reminder box: "*`u` is quasi-concave if for all `y` the
  set `{x | u(x) ≥ u(y)}` is convex*"); standing setup on printed p. 48 (PDF p. 58). Stated
  in running text, no book numbering. · **Type:** Claim. · **Statement:** for a preference
  relation `≿` on the commodity space `ℝ^K₊` represented by a utility function `u`, `≿` is
  convex **iff** `u` is quasi-concave — a genuine biconditional (scope: assertion (A) only;
  the passage's separate (B) "convexity does not force a *concave* `u`" and (C) the `ℝ`
  no-concave-representation counterexample are **not** part of this item — (C) is `L04-C4`).
  **Where (B) stands, recorded so no reader infers a home it does not have.** Printed
  p. 53's closing sentence, *"However, the convexity of ≿ does not imply that a utility
  function representing ≿ is concave"*, is registered **nowhere**: it is not this item, and
  it is **not** `L04-C4` either — `L04-C4` registers printed p. 54's existence Claim about
  *some* preference on `ℝ`, a different sentence about a different carrier, and no
  declaration anywhere in `Rubinstein/` states (B). Whether (B) is taken up as an item of its
  own is a **scoping call no gate has made**; it is owed to the L04 manager, to open at the
  extractor if taken up. Nothing is claimed here about (B)'s truth.
- **Modeling:** "`≿` convex" = `IsConvex1` (`L04-D5`), the book's headline convexity
  definition, unconditionally interchangeable with `IsConvex2`/`IsConvex3` via `L04-C2`
  (`isConvex_tfae`); "`u` quasi-concave" = `IsQuasiconcaveOnOrthant u`, the book's own
  upper-contour form ("for all `y`, `{x | u(x) ≥ u(y)}` convex") with the recalled
  convex-set notion unfolded against `A = {x | u x ≥ u y}` — `IsConvex3`'s body with `w.rel`
  replaced by `≥` on `ℝ` (not Mathlib `QuasiconcaveOn`: the `Set`-subtype carrier is not a
  module, the same reason `convexCombination`/`IsConvex1`–`3` avoid Mathlib set-convexity);
  "`u` represents `≿`" = `Represents w u` (`L02-D1`). Full rationale in the file docstring
  (§ "Convexity of a preference ⟺ quasi-concavity of its utility").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, p. 48) | `{K : ℕ}` (implicit, inferred from `w`) | FAITHFUL | the standing commodity count, a free datum; no `K ≥ 1` imposed — the biconditional holds `K`-generally (at `K = 0` the carrier is a single point where both sides are trivially true, so the `iff` holds; for `K ≥ 1` it is the book's content). Leaving `K` free is a faithful generalization containing the book's claim (matches `L04-D1`–`L04-D8`, `L04-C1`/`L04-C2`) |
| commodity space `X = ℝ^K₊`, nonneg orthant of `ℝ^K` (setup, p. 48) | carrier `↥(nonnegOrthant K)` | FAITHFUL | reuses the `L04-D1` rendering of `{x : xₖ ≥ 0 ∀k}`. (A) uses only that `X` is a convex set; no extra `ℝ^K₊` structure is added |
| `≿` is a preference relation on `X` — complete + transitive (Lecture 1) | `(w : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the object studied; `WeakPreference` = `L01-D2` (refl + complete-on-distinct + trans), the audited faithful rendering of a Rubinstein preference relation — borne by the input's *type*, not an added premise. Under `Represents` these laws are automatic (inherited from `≥` on `ℝ`), never surfaced as premises (extractor's "completeness + transitivity redundant for (A)") |
| the utility function `u` representing `≿` ("represented by *a utility function*") | `(u : ↥(nonnegOrthant K) → ℝ)` | FAITHFUL | the Claim's genuine free datum — the representing function the caller supplies; a real-valued function on the commodity space, no injectivity/monotonicity/continuity imposed (reuses `L02-D1`'s `U : X → ℝ`) |
| antecedent "**represented by** a utility function" (`u` represents `≿`) | `(hrep : Represents w u)` | FAITHFUL | the book's "if …" input, a genuine external premise (the caller supplies `u` and the proof it represents `≿`), **not** laundering — nothing determined-by-the-setup is disguised as a premise. `Represents w u` = `L02-D1`: `∀ x y, x ≿ y ↔ u x ≥ u y`; under it the upper contour set `{x \| u x ≥ u y}` is literally `AsGoodAs(y) = {x \| x ≿ y}`, which is exactly why (A) holds |
| — (conclusion) — `≿` is **convex** iff `u` is **quasi-concave** | `w.IsConvex1 ↔ IsQuasiconcaveOnOrthant u` | FAITHFUL | the biconditional to be proven, **not** a premise. LHS `IsConvex1` = `L04-D5` (book's headline "≿ convex"; interchangeable with `IsConvex2`/`IsConvex3` via `L04-C2`, so the representative choice is immaterial). RHS `IsQuasiconcaveOnOrthant u` = the book's quasi-concavity ("for all `y`, `{x \| u(x) ≥ u(y)}` convex", reminder box p. 53) unfolded like `IsConvex3` (`L04-D7`) with `w.rel` replaced by `≥` on `ℝ`, via the shared `convexCombination`, `α ∈ (0,1)` the two strict bounds |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)`); no typeclass constraint on `w`, `u`, or the carrier — the only orders/arithmetic used live on `ℝ` (a bundle's codomain `x.val k`, the utility values `u x`, the scalar `α`). In particular **no** monotonicity / continuity / finiteness hypothesis and **no** module/`•`/`Convex` instance (the extractor's "must not add monotonicity or continuity; no extra `ℝ^K₊` structure").
- **Laundering:** the biconditional lives entirely in the **conclusion** (`↔`), never disguised among the premises. The only inputs are the preference `w` (data), the function `u` (data), and the representation `hrep : Represents w u` — the book's genuine "if represented by a utility function" antecedent, a free caller input, not an obligation to be proven. Completeness/transitivity of `w` are carried by its *type* (`L01-D2`) and are automatic under `Represents`, not surfaced. Nothing meant to be proven sits in the hypotheses. Non-vacuity checked on `↥(nonnegOrthant 1)`: the hypotheses are **jointly satisfiable** — any `u` induces a `WeakPreference` (`rel x y := u x ≥ u y`, refl/complete/trans from `≥` on ℝ) with `Represents w u` holding by `Iff.rfl`; on the linear `u = x₀` both sides are **True** (`IsConvex1` and `IsQuasiconcaveOnOrthant` both hold), so `P ↔ Q` is genuine True↔True, not vacuous nor `False`; and the RHS is **not identically-true** — the parabolic `u = (x₀−2)²` (prefers extremes) has `IsQuasiconcaveOnOrthant u` **false** (at `y = a = (0)`, `b = (4)`, `α = 1/2` the midpoint value `0 < 4`), so the biconditional tracks a genuine property.
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls surfaced for gate (a): (i) "`u` quasi-concave" rendered as the book's own upper-contour form `IsQuasiconcaveOnOrthant` ("for all `y`, `{x | u(x) ≥ u(y)}` convex", the reminder box verbatim) unfolded like `IsConvex3` with the shared `convexCombination` — **not** Mathlib `QuasiconcaveOn` (which needs a module/`SMul` on the domain the `Set`-subtype carrier lacks, the same reason `convexCombination` exists); the "for all `y`, thresholds `u(y)`" family is the standard quasi-concavity (equivalent to the all-thresholds and the `min`-form); (ii) "`≿` convex" = `IsConvex1` (`L04-D5`, headline), interchangeable with `IsConvex2`/`IsConvex3` via `L04-C2` — the proof routes through the `IsConvex3` form that matches quasi-concavity; (iii) **no** monotonicity, **no** continuity, no extra `ℝ^K₊` structure ((A) needs only that `X` is convex — the extractor's "must not add"); (iv) reuses `Represents` (`L02-D1`) for "represented by", and the `L04-D1`/`L01-D2` renderings of `ℝ^K₊`/`≿` unchanged; (v) `K : ℕ` left free (no `K ≥ 1`).

---

### `L04-D10` — `Rubinstein.Lecture01.WeakPreference.IsLambdaConvex`

- **Lean names:** `Rubinstein.Lecture01.WeakPreference.IsLambdaConvex` (principal),
  `Rubinstein.Lecture01.WeakPreference.IsCriticalOrderingAt` (the companion "critical
  ordering at `y`" predicate, which `IsLambdaConvex` is phrased over).
- **Book:** Lecture 4 "Consumer Preferences", printed p. 54 (PDF p. 64), § "Another
  Perspective on the Convexity of Preferences" → **Λ-Convexity**, the in-prose
  definition ("A preference relation `≿` on `X` is Λ-convex if …"). Introduced in
  prose, no book numbering. · **Type:** Definition. · **Statement:** given an
  externally fixed family `Λ` of criteria (orderings over `X`, each with a strict part
  `▷`), a preference relation `≿` on `X` is **Λ-convex** iff for every `y ∈ X` there
  is a (perhaps not unique) criterion `⊵ ∈ Λ` such that advancing it is a *necessary*
  condition for being strictly preferred to `y` — i.e. `{x | x ≻ y} ⊆ {x | x ▷ y}`;
  such a witnessing criterion is a **critical ordering at `y`**.
- **Modeling:** `X` a **general** type, **not** the commodity space `ℝ^K₊` — the
  definition is stated generically in `X` (the following Claim specializes `X` to a
  finite set); no typeclass on `X`. `≿` = `WeakPreference` (`L01-D2`), `≻` =
  `WeakPreference.Strict` (`L01`). **`Λ` = `Set (X → X → Prop)`, each member rendered
  directly as its strict part `▷`** (only `▷` enters the condition), with **no**
  completeness/transitivity/asymmetry/strictness imposed on members (the general
  definition leaves "ordering" unqualified). Inclusion `{x | x ≻ y} ⊆ {x | x ▷ y}`
  rendered as a literal `Set ⊆`. `IsLambdaConvex` = "every `y` has a critical
  ordering", phrased over `IsCriticalOrderingAt` (the book's own restatement). Full
  rationale in the file docstring (§ "Λ-Convexity and the critical ordering at `y`").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `X` ambient set — the definition is stated generically in `X` (**not** `ℝ^K₊`; the following Claim takes `X` finite) | `{X : Type*}` (implicit, inferred from `w`); **no** typeclass instance | FAITHFUL | general carrier; the book imposes nothing on `X` in this definition — **no** finiteness, order, decidability, or nonemptiness (§7 red lines 4–6). Finiteness / strict orderings appear only in the *next* item (the Claim), not here (extractor flag 3, resolved at gate (a)) |
| `≿` a preference relation on `X` — complete + transitive (Lecture 1) | `(w : WeakPreference X)` | FAITHFUL | the object the property is about; `WeakPreference` = `L01-D2` (refl + complete-on-distinct + trans), borne by the input's *type*, not an added premise; the definiens references only the induced strict `≻` (`w.Strict`), so `≽`'s completeness / transitivity are carried-but-unused |
| `Λ` a **set of orderings over `X`** — an arbitrary externally given family of criteria; each member an ordering `⊵` with strict part `▷` | `(Λ : Set (X → X → Prop))`, each member interpreted as the strict relation `▷` | FAITHFUL | the genuine external input (the family of criteria, a free caller datum); each member rendered **directly as its strict part `▷`** — a bare binary relation `X → X → Prop` — because the Λ-convexity condition references **only** `▷` (extractor flag 2). **No** condition (completeness/transitivity/reflexivity/asymmetry/strictness) is imposed on `Λ`'s members: the general definition leaves "ordering" deliberately unqualified (extractor flag 1) — imposing any would be a silent strengthening (§7 red line 4). Identifying an ordering with its strict part loses nothing the definition consults |
| a candidate criterion `⊵` and reference point `y` (`IsCriticalOrderingAt` only) | `(r : X → X → Prop) (y : X)` (`IsCriticalOrderingAt`) | FAITHFUL | the criterion whose criticality at `y` is asserted (its strict part `▷`) and the reference point `y`; free data of the companion predicate |
| — (definiens, `IsCriticalOrderingAt`) — `⊵ ∈ Λ` **and** `{x \| x ≻ y} ⊆ {x \| x ▷ y}` | — `r ∈ Λ ∧ {x \| w.Strict x y} ⊆ {x \| r x y}` | FAITHFUL | the book's "such an ordering `⊵ ∈ Λ` [with] `{x \| x ≻ y} ⊆ {x \| x ▷ y}`": `≻` = `w.Strict` (`L01`), `▷` = `r`, the inclusion the literal `Set ⊆`; the membership `r ∈ Λ` is included (the book's "`⊵ ∈ Λ`") so a critical ordering is by definition a *member* of the family |
| — (definiens, `IsLambdaConvex`) — `∀ y ∈ X, ∃ ⊵ ∈ Λ, {x \| x ≻ y} ⊆ {x \| x ▷ y}` | — `∀ y : X, ∃ r : X → X → Prop, w.IsCriticalOrderingAt Λ r y` | FAITHFUL | the book's Λ-convexity verbatim, phrased as "every `y` has a critical ordering" (the book's own restatement, "We refer to such an ordering … as a critical ordering at `y`"); the `∃ r` ranges over all relations but the `r ∈ Λ` inside `IsCriticalOrderingAt` restricts it, so it is exactly `∃ ⊵ ∈ Λ`; `∀ y` / `∀ x` range over the whole type `X` (the book's `∀ y ∈ X` and set-builder `{x \| …}` over `X`) |

- **Instances:** none. No typeclass on the carrier `X`, on `Λ : Set (X → X → Prop)`, on the criterion `r : X → X → Prop`, or on `y : X` — the definition uses only set membership (`∈`), set-builder / `⊆`, and the Lecture-1 relations `w.rel` / `w.Strict`; nothing demands finiteness, order, or decidability.
- **Laundering:** this is a Definition — it has no conclusion to launder. The preference-relation laws (refl/complete/trans) are carried by the input's *type* (`WeakPreference`, `L01-D2`), not disguised as premises; **no** property is imposed on `Λ`'s members (the one place a silent strengthening could enter — deliberately avoided). Non-vacuity checked on `Fin 2` with the preference `w2` where `1 ≻ 0` (`rel a b := a = b ∨ (a = 1 ∧ b = 0)`): the predicate is **satisfiable** — `Λ = {w2.Strict}` is Λ-convex (every `y` critically ordered by `w2.Strict` via subset-reflexivity) — and **not identically-true** — `Λ = ∅` fails, and the **content-ful** `Λ = {⊥}` (the always-false criterion) fails at `y = 0` because `1 ≻ 0` yet `¬ (1 ▷ 0)`, so the `≻ ⊆ ▷` inclusion genuinely bites — the property is genuine, neither unsatisfiable nor trivially always-true.
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls surfaced for gate (a): (i) each `Λ` member rendered directly as its **strict part `▷` : `X → X → Prop`** (only `▷` is used), with **no** condition imposed on members — completeness/transitivity/asymmetry/strictness deliberately **not** added, keeping "ordering" unqualified as the book does (extractor flags 1–2); (ii) `X` a **general** type with **no** typeclass — not committed to `ℝ^K₊`; finiteness / strict orderings belong to the *next* item, the Claim (extractor flag 3); (iii) `≻` = `w.Strict` (`L01`), `≽`'s laws carried-but-unused; (iv) the inclusion rendered as a literal `Set ⊆` mirroring the book; (v) `IsLambdaConvex` phrased over the companion `IsCriticalOrderingAt` (the book's own "every `y` has a critical ordering" restatement); (vi) scope limited to Λ-convex + critical ordering — **Λ-strictly convex is the separate sibling `L04-D11`**, not rendered here (extractor flag 4).

---

### `L04-D11` — `Rubinstein.Lecture01.WeakPreference.IsLambdaStrictlyConvex`

- **Lean names:** `Rubinstein.Lecture01.WeakPreference.IsLambdaStrictlyConvex` (principal),
  `Rubinstein.Lecture01.WeakPreference.IsStrictCriticalOrderingAt` (the companion
  strict-convexity variant of "critical ordering at `y`", which `IsLambdaStrictlyConvex`
  is phrased over).
- **Book:** Lecture 4 "Consumer Preferences", printed p. 54 (PDF p. 64), § "Another
  Perspective on the Convexity of Preferences" → **Strict Λ-convexity**, the in-prose
  definition immediately after Λ-convexity (`L04-D10`) — "A preference relation `≿` on `X`
  is **Λ-strictly convex** if for every `y ∈ X` there is `⊵ ∈ Λ` such that
  `{x | x ≿ y and x ≠ y} ⊆ {x | x ▷ y}`". Introduced in prose, no book numbering. ·
  **Type:** Definition. · **Statement:** given the same externally fixed family `Λ` of
  criteria (orderings over `X`, each with a strict part `▷`) as `L04-D10`, a preference
  relation `≿` on `X` is **Λ-strictly convex** iff for every `y ∈ X` there is a (perhaps
  not unique) criterion `⊵ ∈ Λ` such that advancing it is *necessary* for moving
  beneficially from `y` to any *distinct* alternative at least as good as `y` — i.e.
  `{x | x ≿ y ∧ x ≠ y} ⊆ {x | x ▷ y}`. The book's *stronger* companion of Λ-convexity.
- **Modeling:** reuses `L04-D10`'s **exact** `Λ`/`▷` encoding unchanged — `X` a **general**
  type (no typeclass), `≿` = `WeakPreference` (`L01-D2`), `Λ = Set (X → X → Prop)` with each
  member rendered directly as its strict part `▷` and **no** completeness/transitivity/
  asymmetry/strictness imposed on members. The **sole** change from `L04-D10` is the
  **left-hand set** of the inclusion: `{x | w.rel x y ∧ x ≠ y}` (weak `≿` = `w.rel`,
  conjoined with distinctness `x ≠ y`) in place of `{x | w.Strict x y}` (strict `≻`); the
  right-hand set `{x | r x y}` is **identical**. Mirrors `L04-D10`'s factored form: the
  companion predicate `IsStrictCriticalOrderingAt` is `IsCriticalOrderingAt` with only that
  left set changed, and `IsLambdaStrictlyConvex` = "every `y` has a strict critical ordering",
  phrased over it. Full rationale in the file docstring (§ "Strict Λ-convexity and the strict
  critical ordering at `y`").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `X` ambient set — the definition is stated generically in `X` (**not** `ℝ^K₊`; the following Claim takes `X` finite) | `{X : Type*}` (implicit, inferred from `w`); **no** typeclass instance | FAITHFUL | general carrier; the book imposes nothing on `X` in this definition — **no** finiteness, order, decidability, or nonemptiness (§7 red lines 4–6). Same as the sibling `L04-D10` (extractor flag A) |
| `≿` a preference relation on `X` — complete + transitive (Lecture 1) | `(w : WeakPreference X)` | FAITHFUL | the object the property is about; `WeakPreference` = `L01-D2` (refl + complete-on-distinct + trans), borne by the input's *type*, not an added premise; the definiens references only the **weak** `≿` (`w.rel`) and `=`, so `≽`'s completeness / transitivity and the induced `≻` are carried-but-unused (extractor hyp 2) |
| `Λ` a **set of orderings over `X`** — an arbitrary externally given family of criteria; each member an ordering `⊵` with strict part `▷` | `(Λ : Set (X → X → Prop))`, each member interpreted as the strict relation `▷` | FAITHFUL | the genuine external input (the family of criteria, a free caller datum); each member rendered **directly as its strict part `▷`** — a bare binary relation `X → X → Prop`, because the condition references **only** `▷` (extractor flag B). **No** condition (completeness/transitivity/reflexivity/asymmetry/strictness) is imposed on `Λ`'s members: the general definition leaves "ordering" deliberately unqualified — imposing any would be a silent strengthening (§7 red line 4). **Identical** to `L04-D10`'s `Λ` (extractor: "reuse D10's EXACT `Λ`/`▷` encoding") |
| a candidate criterion `⊵` and reference point `y` (`IsStrictCriticalOrderingAt` only) | `(r : X → X → Prop) (y : X)` (`IsStrictCriticalOrderingAt`) | FAITHFUL | the criterion whose strict-criticality at `y` is asserted (its strict part `▷`) and the reference point `y`; free data of the companion predicate |
| — (definiens, `IsStrictCriticalOrderingAt`) — `⊵ ∈ Λ` **and** `{x \| x ≿ y ∧ x ≠ y} ⊆ {x \| x ▷ y}` | — `r ∈ Λ ∧ {x \| w.rel x y ∧ x ≠ y} ⊆ {x \| r x y}` | FAITHFUL | the book's strict-convexity inclusion: **left set** `{x \| x ≿ y and x ≠ y}` = `{x \| w.rel x y ∧ x ≠ y}` (weak `≿` = `w.rel`, verified `≿` not `≻` against the rendered page, conjoined with distinctness `x ≠ y`); `▷` = `r`; the inclusion the literal `Set ⊆`; `r ∈ Λ` the book's "`⊵ ∈ Λ`". Differs from `L04-D10`'s `IsCriticalOrderingAt` in the left set **only** (`w.rel x y ∧ x ≠ y` vs `w.Strict x y`) — the entire content that makes this the stronger notion |
| — (definiens, `IsLambdaStrictlyConvex`) — `∀ y ∈ X, ∃ ⊵ ∈ Λ, {x \| x ≿ y ∧ x ≠ y} ⊆ {x \| x ▷ y}` | — `∀ y : X, ∃ r : X → X → Prop, w.IsStrictCriticalOrderingAt Λ r y` | FAITHFUL | the book's Λ-strict-convexity verbatim, phrased as "every `y` has a strict critical ordering" (mirroring `L04-D10`'s restatement); the `∃ r` ranges over all relations but the `r ∈ Λ` inside `IsStrictCriticalOrderingAt` restricts it, so it is exactly `∃ ⊵ ∈ Λ`; `∀ y` / `∀ x` range over the whole type `X` (the book's `∀ y ∈ X` and set-builder `{x \| …}` over `X`) |

- **Instances:** none. No typeclass on the carrier `X`, on `Λ : Set (X → X → Prop)`, on the criterion `r : X → X → Prop`, or on `y : X` — the definition uses only set membership (`∈`), set-builder / `⊆`, equality `=`, and the Lecture-1 relation `w.rel`; nothing demands finiteness, order, or decidability.
- **Laundering:** this is a Definition — it has no conclusion to launder. The preference-relation laws (refl/complete/trans) are carried by the input's *type* (`WeakPreference`, `L01-D2`), not disguised as premises; **no** property is imposed on `Λ`'s members (the one place a silent strengthening could enter — deliberately avoided, identical to `L04-D10`). Non-vacuity checked on `Fin 2` with the **all-indifferent** preference `wI` (`rel _ _ = True`, so every distinct pair is `∼`, never `≻`): the predicate is **satisfiable** — with the universal criterion `Λ = {⊤}` (`fun _ _ => True`), `wI` is Λ-strictly convex (each `y`'s weak-and-distinct left set is trivially `⊆ {x | True}`) — and **not identically-true / the inclusion genuinely bites** — with `Λ = {wI.Strict}` it **fails** at `y = 0`, since `x = 1` is weak-and-distinct (`1 ≿ 0`, `1 ≠ 0`) yet not strict (`¬ 1 ≻ 0`, all indifferent), so `{x | x ≿ 0 ∧ x ≠ 0} ⊄ {x | x ≻ 0}`. The **same** `wI`/`Λ = {wI.Strict}` **is** Λ-convex (`L04-D10`) — the strict upper sets are empty — confirming the left-set change is real and D11 is strictly stronger than D10 (the book's "stronger version", extractor flag D).
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls surfaced for gate (a): (i) reuses `L04-D10`'s **exact** `Λ`/`▷` encoding — each member its **strict part `▷` : `X → X → Prop`** with **no** condition imposed, `X` a general type with no typeclass, the inclusion a literal `Set ⊆` (extractor flags A/B/C); (ii) the **sole** change from `L04-D10` is the **left-hand set** `{x | x ≿ y ∧ x ≠ y}` (weak `w.rel` + distinctness `x ≠ y`) in place of `{x | x ≻ y}` (`w.Strict`) — the right-hand set `{x | r x y}` identical, verified `≿` (not `≻`) against the rendered page; (iii) mirrors `L04-D10`'s factored form via the companion `IsStrictCriticalOrderingAt` (= `IsCriticalOrderingAt` with only the left set changed) — "strict" names the strict-convexity variant of the condition, **not** a strictness property of the ordering `r`; (iv) this is the book's *stronger* companion of Λ-convexity (extractor flag D), confirmed by the sniff-test.

---

### `L04-C5` — `Rubinstein.Lecture01.WeakPreference.isLambdaConvex_iff_isBottomUpConstructible`

- **Lean names:** `Rubinstein.Lecture01.WeakPreference.isLambdaConvex_iff_isBottomUpConstructible`
  (principal), `Rubinstein.Lecture01.WeakPreference.IsBottomUpConstructible` (the statement-smith's
  encoding of "constructed from the bottom up using the procedure", the biconditional's right-hand
  side).
- **Book:** Lecture 4 "Consumer Preferences", printed p. 54–55 (PDF p. 64–65), the first of the
  three Λ-convex examples following the Λ-convexity / strict-Λ-convexity definitions ("**Claim:**
  Let `X` be a finite set and `Λ` a set of strict orderings on `X`. Preferences are Λ-convex if
  and only if they can be constructed from the bottom up using the following procedure …").
  Unnumbered Claim. · **Type:** Claim. · **Statement:** for a finite `X` and a family `Λ` of
  strict (total) orderings on `X`, a preference relation `≿` is Λ-convex **iff** it arises from
  some execution of the bottom-up placement procedure (at each step place a `Λ`-minimal
  not-yet-ranked alternative weakly or strictly above the previous ones).
- **Modeling:** the "bottom-up construction" is encoded (`IsBottomUpConstructible`) as the existence
  of a **placement order** `p : X → X → Prop` (`p a b` = "`a` ranked before `b`") that is a strict
  total order (`IsCompleteOrdering p`, `PS1-P4`), with (i) `∀ a b, p a b → w.rel b a` ("placed
  weakly-or-strictly above the previous ones") and (ii) `∀ a, ∃ r ∈ Λ, ∀ z, p a z → r z a` ("each
  placed element `Λ`-minimal among the not-yet-placed"). The strict/weak choice is recorded
  *implicitly in `w`* (no separate bit — see docstring), and "strict ordering" / "`Λ`-minimal" both
  use `IsCompleteOrdering` (strict total order; resolves the extractor's minimal-vs-minimum flag).
  Full rationale + the two ambiguity resolutions in the file docstring (§ "The finite bottom-up
  characterization of Λ-convexity").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| **`X` a finite set** ("Let `X` be a finite set") — load-bearing (the "only if" bottom-up induction consumes it) | `[Finite X]` (instance) | FAITHFUL | the book's explicit "finite set `X`"; `[Finite X]` (pure `Prop`-level finiteness, no computable enumeration — playbook A3) is the faithful rendering, and a genuine premise, not a smuggled instance (§2.5). Attached to the **theorem** only, not to `IsBottomUpConstructible` (the definition and the "if" direction never consume it) |
| `X` the ambient set the Claim is about | `{X : Type*}` (implicit, inferred from `w`) | FAITHFUL | the carrier; bears **no** typeclass beyond `[Finite X]` above — the `Λ` members and placement order are bare relations, their strict-total-order structure carried by `IsCompleteOrdering` hypotheses, not carrier instances (§7 red lines 4–6) |
| `≿` a preference relation on `X` — complete + transitive (Lecture 1) | `(w : WeakPreference X)` | FAITHFUL | the object studied; `WeakPreference` = `L01-D2` (refl + complete-on-distinct + trans), borne by the input's *type*, not an added premise |
| `Λ` a **set of strict orderings on `X`** — a family of criteria, each a strict ordering | `(Λ : Set (X → X → Prop))` | FAITHFUL | the family of criteria, a free caller datum; each member is a relation `X → X → Prop` (its strict part `▷`), exactly as `L04-D10`. The "strict ordering" *qualification* is carried by the separate `hΛ` row below (the general `IsLambdaConvex`/`IsBottomUpConstructible` leave members unqualified; this Claim adds the qualifier) |
| every member of `Λ` is a **strict ordering** — "a complete, asymmetric, and transitive binary relation" (Rubinstein's gloss, printed p. 11), i.e. a strict **total** (linear) order | `(hΛ : ∀ r ∈ Λ, IsCompleteOrdering r)` | FAITHFUL | the book's "`Λ` a set of **strict orderings**", rendered by reusing the audited `IsCompleteOrdering` (`PS1-P4`: complete-on-distinct + asymmetric + transitive) = exactly Rubinstein's three-condition strict ordering. Completeness is **load-bearing** and deliberately included (resolves extractor Ambiguity 2 — strict *linear* order, so "`▷`-minimal" = unique `▷`-minimum); a strict *partial*-order reading would be the weaker alternative the extractor flagged, not taken |
| — (conclusion, LHS) — `≿` is **Λ-convex** | — `w.IsLambdaConvex Λ` (`L04-D10`) | FAITHFUL | the biconditional's left side (to be proven), not a premise; the audited `L04-D10` rendering |
| — (conclusion, RHS) — `≿` **can be constructed from the bottom up** by the procedure | — `w.IsBottomUpConstructible Λ` = `∃ p, IsCompleteOrdering p ∧ (∀ a b, p a b → w.rel b a) ∧ (∀ a, ∃ r ∈ Λ, ∀ z, p a z → r z a)` | FAITHFUL | the biconditional's right side (to be proven), not a premise; the encoding of the book's procedure — placement order `p` a strict total order, each element placed weakly-or-strictly above previous (`p a b → b ≿ a`) and `Λ`-minimal among not-yet-placed (`∀ z, p a z → r z a`). Strict/weak choice recorded implicitly in `w` (extractor Ambiguity 1 resolution, see docstring); `IsCompleteOrdering p` internal to the conclusion, not a hypothesis |

- **Instances:** `[Finite X]` (the only typeclass on the carrier). `IsCompleteOrdering` occurs only as an explicit `Prop` hypothesis (`hΛ`) and inside the RHS conclusion (`IsBottomUpConstructible`), never as a carrier instance.
- **Laundering:** the two sides of the iff are both in the **conclusion**, not among the hypotheses — nothing meant to be proven is disguised as a premise. `[Finite X]` and `hΛ` are the only premises, both genuine book inputs (finite `X`; `Λ` strict orderings). The placement order's existence and its `IsCompleteOrdering`/minimality properties live **inside** the RHS existential `IsBottomUpConstructible` (to be derived in the "only if" proof), not laundered in as hypotheses. Sniff-test on `Fin 2` (`Λ = {(· > ·)}`, a genuine strict ordering): hypotheses jointly satisfiable (`IsCompleteOrdering (· > ·)` holds); the iff has content — for `w` with `1 ≻ 0` **both** sides hold (LHS Λ-convex; RHS constructible via placement `p a b := a < b`), while for the reverse `w'` (`0 ≻ 1`) the **LHS fails**, so the equivalence genuinely bites (neither vacuous nor identically-true).
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls surfaced for gate (a): (i) `[Finite X]` renders "finite set `X`" (playbook A3 — `[Finite]` not `[Fintype]`), attached to the theorem only, not the definition; (ii) "`Λ` a set of strict orderings" = `hΛ : ∀ r ∈ Λ, IsCompleteOrdering r`, reusing the audited `PS1-P4` strict-ordering notion — completeness load-bearing (extractor Ambiguity 2, strict *linear* order, "minimal" = unique minimum); (iii) the "bottom-up construction" encoded as `IsBottomUpConstructible` (∃ a strict-total placement order, each element placed weakly-or-strictly above previous and `Λ`-minimal among not-yet-placed), with the strict/weak placement choice captured **implicitly by `w`** rather than a separate bit (extractor Ambiguity 1 resolution — see docstring); (iv) both sides of the biconditional are conclusion, no laundering.

---

### `L04-D12` — `Rubinstein.Lecture01.WeakPreference.IsSinglePeaked`

- **Book:** Lecture 4 "Consumer Preferences", printed p. 55 (PDF p. 65), § "Single-Peak
  Orderings", the boxed definition. Introduced in prose, no book numbering. ·
  **Type:** Definition. · **Statement:** a preference relation `≿` on the unit interval
  `X = [0, 1]` is *single-peaked* iff it has a unique `≿`-maximum (the *peak* `p`) and is
  strictly increasing below the peak and strictly decreasing above it.
- **Modeling:** carrier `X = [0, 1]` = Mathlib's `unitInterval` (`= Set.Icc (0:ℝ) 1`),
  via its subtype `↥unitInterval`, reusing L02's `ApproximatelyTheSame.lean` idiom; the
  book's "usual order" on `[0, 1]` is the subtype's inherited `LinearOrder` from `ℝ`
  (supplying `<`/`≤`). `≿` = `WeakPreference` (`L01-D2`); `≻` = `WeakPreference.Strict`
  (`L01`). "Maximum point (peak)" = a `≿`-greatest element (`∀ x, p ≿ x`) with an explicit
  uniqueness clause. Full rationale (carrier, endpoint inclusion in (ii), absence of
  `Λ`/continuity/convexity) in the file/section docstring (§ "Single-peaked preferences on `[0,1]`").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `X = [0, 1]`, the unit interval with its **usual (linear) order** (setup, p. 55) | carrier `↥unitInterval` (= `↥(Set.Icc (0:ℝ) 1)`), with its inherited `LinearOrder` from `ℝ` supplying `<`/`≤` | FAITHFUL | literal rendering of the book's `X = [0, 1]`; the order **is** structure the book itself puts on `X` (the definition speaks of "below/above the peak", "increasing/decreasing"), so the carrier's inherited order is the book's own — a faithful carrier structure (playbook A2 carrier exception), not an added abstraction over a free carrier. The carrier is **concrete**, so this is not a free `[LinearOrder X]` weakening; no `[Fintype]`/`[DecidableEq]`/topology instance is used (§7 red lines 4–6) |
| `≿` is a preference relation on `X` — complete + transitive (Lecture 1) | `(w : WeakPreference ↥unitInterval)` | FAITHFUL | the object the property is about; `WeakPreference` = `L01-D2`, the audited faithful rendering of a Rubinstein preference relation (refl + complete-on-distinct + trans) — borne by the input's *type*, not an added premise |
| `≻` = induced strict preference `x ≻ y := x ≿ y ∧ ¬ y ≿ x` (Lecture 1) | `w.Strict` (`= w.rel x y ∧ ¬ w.rel y x`), used in both clauses of (ii) | FAITHFUL | exact book definition of the induced `≻` (`L01`, `WeakPreference.Strict`); the "strictly increasing/decreasing" of (ii) is the strict `≻`, corroborated by the book's proof (`y < x < M … y ≺ x`) |
| (i) `≿` has a **maximum point (peak) `p`** — `p ≿ x` for all `x` | — (definition body) — `∃ p, (∀ x, w.rel p x) ∧ …` | FAITHFUL | the peak is a `≿`-greatest element (`∀ x, p ≿ x`), the book's "maximum point"; under completeness a maximum is maximal, so the literal `≿`-greatest rendering matches. The single `∃ p` binds both (ii) clauses (which refer to the same `p`) |
| (i) the peak is **unique** ("a *unique* maximum point") | — (definition body) — `∀ q, (∀ x, w.rel q x) → q = p` | FAITHFUL | the uniqueness half of (i), transcribed as the book lists it: any `≿`-maximum equals `p`. (Already forced by (ii) — a second maximum would, by transitivity, dominate everything, contradicting strict monotonicity — but the book states it, so it is stated) |
| (ii) `≿` is **strictly increasing below the peak** | — (definition body) — `∀ a b, a < b → b ≤ p → w.Strict b a` | FAITHFUL | for `a < b ≤ p`, the higher (closer-to-peak) point is strictly preferred: `b ≻ a`. Endpoint-inclusive `≤ p` (the `b = p` case) is the natural reading, resolved at the human checkpoint; it defines the same predicate as the strict `a < b < p` reading, since (i)'s unique peak already forces `p ≻ a` for `a ≠ p` (see docstring) |
| (ii) `≿` is **strictly decreasing above the peak** | — (definition body) — `∀ a b, p ≤ a → a < b → w.Strict a b` | FAITHFUL | for `p ≤ a < b`, the lower (closer-to-peak) point is strictly preferred: `a ≻ b`. Endpoint-inclusive `p ≤ a` (the `a = p` case) is the natural reading, resolved at the human checkpoint; same predicate as the strict `p < a < b` reading, for the same reason as the below-peak row |

- **Instances:** the carrier `↥unitInterval` carries its inherited `LinearOrder`/`Preorder` from `ℝ` — the book's "usual order" on `[0, 1]`, used for `<`/`≤` in clause (ii). There is **no** `[LinearOrder X]` binder on a free `X` (the carrier is the concrete `↥unitInterval`), and **no** `[Fintype]`/`[DecidableEq]`/topology instance. Unlike the sibling `ℝ^K₊` definitions, this definition genuinely uses the order **on** the carrier, because single-peakedness is intrinsically about the order of points in `[0, 1]` — and that order is the book's own.
- **Laundering:** this is a Definition — it has no conclusion to launder. The preference-relation laws (refl/complete/trans) are carried by the input's *type* (`WeakPreference`, `L01-D2`), not disguised as premises; the whole `∃ p, … ∧ … ∧ … ∧ …` body is the definiens (the meaning of "single-peaked"), not a proof obligation discharged elsewhere. The uniqueness clause is part of the book's definition (i), not a smuggled proof target. Sniff-test (carrier real-valued, so a concrete satisfiability witness, not `decide`): the interior-peaked "tent" preference `x ≿ y ⟺ |x − ½| ≤ |y − ½|` (peak at `½`) satisfies `IsSinglePeaked` — verified in scratch, exercising uniqueness of the peak **and both** monotonicity clauses (so the predicate is non-vacuous/satisfiable and the two clause directions are not flipped).
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls surfaced for gate (a): (i) carrier `X = [0, 1]` = `↥unitInterval` (Mathlib, reusing L02); its inherited `LinearOrder` from `ℝ` renders the book's usual order on `[0, 1]` — a **faithful carrier instance** (the book's own structure, playbook A2 exception), the concrete carrier meaning it is no free-carrier weakening; (ii) "maximum point (peak)" = `≿`-greatest element (`∀ x, p ≿ x`) plus an explicit uniqueness clause, both as the book lists them; (iii) **endpoint inclusion** in (ii) — `a < b ≤ p`, `p ≤ a < b` (the `≤` at the peak), the natural reading resolved at the human checkpoint, defining the identical predicate to the strict `< p`/`p <` reading since (i) forces the peak to strictly dominate; (iv) `Λ = {▷_L, ▷_R}`, continuity, and convexity are **deliberately absent** — they belong to the accompanying Claim `L04-C6` (single-peaked ⟺ Λ-strictly convex, for continuous preferences), not to this definition, and including them would be over-specification.

---

### `L04-C6` — `Rubinstein.Lecture04.isLambdaStrictlyConvex_iff_isSinglePeaked`

- **Lean names:** `Rubinstein.Lecture04.isLambdaStrictlyConvex_iff_isSinglePeaked` (principal),
  `Rubinstein.Lecture01.WeakPreference.IsContinuousOnUnitInterval` (the statement-smith's
  hypothesis-vocabulary predicate — the book's metric continuity `L04-D4` re-instantiated for the
  `[0, 1]` carrier; **not** a separate book Definition, so unregistered, per CLAUDE.md §2.8, mirroring
  `L04-C1`'s internal `IsContinuousOnOrthant`).
- **Book:** Lecture 4 "Consumer Preferences", printed p. 55 (PDF p. 65), § "Single-Peak Orderings",
  the boxed **Claim** immediately after the single-peaked definition; standing setup on printed p. 48
  (PDF p. 58) and the `[0, 1]` fix on p. 55. Unnumbered Claim. · **Type:** Claim. · **Statement:**
  for a **continuous** preference relation `≿` on `X = [0, 1]`, `≿` is `Λ`-strictly convex — for the
  two-criteria family `Λ = {⊵_L, ⊵_R}` (rank farther-left / farther-right higher) — **if and only if**
  it is single-peaked. A biconditional, universal over continuous preferences on `[0, 1]`.
- **Modeling:** carrier `X = [0, 1]` = `↥unitInterval` and `≿`/`≻` = `WeakPreference`/`WeakPreference.Strict`
  (reused from `L04-D12`); `Λ`-strict convexity = `w.IsLambdaStrictlyConvex Λ` (`L04-D11`, each `Λ`
  member used **directly** as the strict part `▷`); single-peaked = `w.IsSinglePeaked` (`L04-D12`).
  `Λ = {(· > ·), (· < ·)}` — the strict parts `▷_R = (· > ·)`, `▷_L = (· < ·)` on `↥unitInterval`
  (extractor flag F2: members written as weak `≥`/`≤`, but the inclusion consults only their strict
  parts). Continuity is `IsContinuousOnUnitInterval` — the single-`ε` open-ball form of `L04-D4` with
  `d(x, a) = |↑x − ↑a|` (the book's `d` on `[0, 1]`, written explicitly on `ℝ`, not `dist`). Full
  rationale in the file/section docstrings (§ "Continuity on `[0, 1]` and the `Λ = {⊵_L, ⊵_R}`
  characterization").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `X = [0, 1]`, the unit interval with its **usual (linear) order** and standard metric `d(x,y)=\|x−y\|` (setup, p. 55) | carrier `↥unitInterval` (= `↥(Set.Icc (0:ℝ) 1)`), with its inherited `LinearOrder` from `ℝ` (used for `<`/`≤`/`>`); **no** `[MetricSpace]` referenced | FAITHFUL | literal rendering of the book's `X = [0, 1]`; the order **is** structure the book itself puts on `X` (below/above the peak; the `⊵_L`/`⊵_R` criteria), so the inherited order is faithful (playbook A2 carrier exception), and the carrier is **concrete** (no free `[LinearOrder X]` weakening). The book's metric is used **only** through the explicit `\|↑x − ↑a\|` on `ℝ` inside `IsContinuousOnUnitInterval`, so **no** `[MetricSpace ↥unitInterval]` is relied on; no `[Fintype]`/`[DecidableEq]`/topology instance (§7 red lines 4–6) |
| `≿` a preference relation on `X` — complete + transitive (Lecture 1) | `(w : WeakPreference ↥unitInterval)` | FAITHFUL | the object studied; `WeakPreference` = `L01-D2` (refl + complete-on-distinct + trans), borne by the input's *type*, not an added premise; `≻` = `WeakPreference.Strict` (`L01`) |
| `≿` is **continuous** (Lecture 4 metric sense, p. 49/55) — H1 of the Claim | `(hcont : w.IsContinuousOnUnitInterval)` | FAITHFUL | the Claim's genuine "if …" input; `IsContinuousOnUnitInterval` = the book's continuity (`L04-D4`, single-`ε` open-ball) re-instantiated for `[0, 1]` with `d = \|↑· − ↑·\|`. **Carried globally** on the biconditional though used only in the (⟹) direction (a `≿`-maximum exists by compactness of `[0, 1]` + continuity); the (⟸) direction uses none — but the book states the biconditional under continuity (extractor flag F1), so it stays a hypothesis of the whole statement, not dropped |
| `Λ = {⊵_L, ⊵_R}` — the **fixed** two-criteria family (rank farther-left / farther-right higher); each member consulted via its strict part `▷` | `{(· > ·), (· < ·)}` (a fixed `Set (↥unitInterval → ↥unitInterval → Prop)` in the conclusion's LHS, **not** a hypothesis binder) | FAITHFUL | the book's specific `Λ` (not a universally-quantified family): `⊵_R`↦`▷_R = (· > ·)`, `⊵_L`↦`▷_L = (· < ·)`, per `L04-D11`'s members-are-strict-parts encoding. Weak-vs-strict (F2) is immaterial on the inclusion — its left set carries `x ≠ y`, and off the diagonal `≥`/`>`, `≤`/`<` agree; the set `{>, <}` is unordered, so the `⊵_R`/`⊵_L` labelling carries no orientation risk. Not a laundered premise: it is a constant appearing in the conclusion |
| — (conclusion) — `≿` is `Λ`-strictly convex `⟺` `≿` is single-peaked | `w.IsLambdaStrictlyConvex {(· > ·), (· < ·)} ↔ w.IsSinglePeaked` | FAITHFUL | the biconditional (to be proven), both sides in the conclusion: LHS `IsLambdaStrictlyConvex` (`L04-D11`) at the fixed `Λ`, RHS `IsSinglePeaked` (`L04-D12`). Neither side is a premise |

- **Instances:** the carrier `↥unitInterval` carries its inherited `LinearOrder`/`Preorder` from `ℝ` (the book's usual order on `[0, 1]`, used via `<`/`≤`/`>`), and Mathlib's ambient `MetricSpace ↥unitInterval` exists but is **not referenced** (continuity is written with the explicit `|↑· − ↑·|` on `ℝ`). No `[LinearOrder X]` binder on a free `X` (the carrier is concrete), and **no** `[Fintype]`/`[DecidableEq]`/`[MetricSpace]`/topology instance on the signature (§7 red lines 4–6).
- **Laundering:** both sides of the iff sit in the **conclusion**, not among the hypotheses — nothing meant to be proven is disguised as a premise. The only hypotheses are `w` (data) and `hcont` (the book's continuity input); `Λ` is a fixed constant in the conclusion, not a laundered premise. Sniff-test (carrier real-valued, so a concrete satisfiability witness, not `decide`): the rightmost-best preference `x ≿ y ⟺ (x:ℝ) ≥ (y:ℝ)` on `[0, 1]` **non-vacuously** satisfies `IsContinuousOnUnitInterval` (`ε = (↑a − ↑b)/2` for `a ≻ b`, so the `ε`-part is genuinely inhabited, not vacuous via an empty `Strict`) **and** `IsSinglePeaked` (peak `1`) — verified in scratch — so the hypotheses are jointly satisfiable and the `IsSinglePeaked` side is inhabited (the LHS is the theorem's content, left to the proof).
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls surfaced for gate (a): (i) continuity rendered by the internal `IsContinuousOnUnitInterval` — the book's metric continuity (`L04-D4`, single-`ε` open-ball) re-instantiated for the `[0, 1]` carrier with the explicit `d = |↑· − ↑·|` on `ℝ` (= `dist` on `↥unitInterval`), so **no** `[MetricSpace]` instance is relied on (mirrors `L04-C1`'s `IsContinuousOnOrthant`); it is a genuine "if …" input, carried on the whole biconditional though used only in (⟹) (extractor flag F1); (ii) `Λ = {⊵_L, ⊵_R} = {(· > ·), (· < ·)}`, the members rendered directly as strict parts `▷` (`L04-D11` encoding), a **fixed** family in the conclusion (not universally quantified, not a premise); weak-vs-strict (F2) immaterial on the inclusion and the label order irrelevant (the set is unordered); (iii) carrier `↥unitInterval` with its inherited `LinearOrder` (the book's usual order on `[0, 1]`, playbook A2 exception; concrete carrier, no free-carrier weakening); (iv) both sides of the iff are conclusion, no laundering.

---

### `L04-D13` — `Rubinstein.Lecture04.Psi`

- **Lean names:** `Rubinstein.Lecture04.Psi` (principal — the family `Ψ`),
  `Rubinstein.Lecture04.algLinearOrder` (the book's weak `≥_v`),
  `Rubinstein.Lecture04.algLinearStrictOrder` (its strict part `>_v`, what `Ψ` stores),
  `Rubinstein.Lecture04.linearValue` (internal modeling helper: the Euclidean value
  `v·x = Σ_k v_k x_k`; unregistered, per CLAUDE.md §2.8, like `convexCombination`).
- **Book:** Lecture 4 "Consumer Preferences", printed p. 56 (PDF p. 66), § "Euclidean
  Space with Algebraic Linear Orderings", the in-prose definition ("For any vector
  `v ≠ 0`, define the algebraic linear ordering `≥_v` as `x ≥_v y` if `v · x ≥ v · y`
  … Let `Ψ` be the set of all algebraic linear orderings"); standing setup on printed
  p. 48 (PDF p. 58). Introduced in prose, no book numbering. · **Type:** Definition. ·
  **Statement:** for a nonzero value vector `v`, the **algebraic linear ordering**
  `≥_v` scores each bundle by the Euclidean value `v·x` and ranks bundles by that
  scalar (`x ≥_v y ⟺ v·x ≥ v·y`); **`Ψ`** is the family of all such orderings.
- **Modeling:** commodity space `X = ℝ^K₊` = `↥(nonnegOrthant K)` (`L04-D1`, reused
  unchanged); `v·x = Σ_k v_k x_k` the explicit Euclidean inner product `linearValue`
  (not `Matrix.dotProduct` / `EuclideanSpace.inner` — the sibling files'
  explicit-formula convention). **The book defines the weak
  `≥_v` (`algLinearOrder`), but `Ψ` stores its members as the STRICT parts `>_v`
  (`algLinearStrictOrder`)** — the design call: the Λ-convexity framework (`L04-D10`)
  represents each criteria-family member by its strict part `▷`, and the book's own
  Ψ-convexity condition consults `>_v`; storing weak `≥_v` would make `IsLambdaConvex
  w Ψ` a strictly weaker, different predicate. `>_v` is exactly the strict/asymmetric
  part of `≥_v`, so this loses nothing (same reasoning as `L04-D10`; precedent
  `L04-C6`). Full rationale in the file docstring (§ "Algebraic linear orderings
  `≥_v` and the family `Ψ`").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, p. 48) | `{K : ℕ}` (implicit, inferred from the carrier / the explicit `K` of `Psi`) | FAITHFUL | the standing commodity count, a free datum; no `K ≥ 1` imposed — a Definition has no conclusion to weaken, so staying `K`-general is faithful (matches `L04-D1`–`L04-D12`). At `K = 0` there is no nonzero `v`, so `Ψ = ∅` — a faithful degenerate reading, not a defect |
| commodity space `X = ℝ^K₊`, nonneg orthant of `ℝ^K` (setup, p. 48) | carrier `↥(nonnegOrthant K)` = `{x : Fin K → ℝ // ∀ k, 0 ≤ x k}` | FAITHFUL | reuses the `L04-D1` rendering of `{x : xₖ ≥ 0 ∀k}` |
| value vector `v` with **`v ≠ 0`** — ONLY nonzero, no nonnegativity (verified: `v` any nonzero real vector, negatives essential) | `(v : Fin K → ℝ)` (the parameter of `algLinearOrder`/`algLinearStrictOrder`) and `v ≠ 0` (inside `Psi`) | FAITHFUL | `v` a raw `ℝ^K` vector (not a bundle, not orthant-restricted); the sole condition is `v ≠ 0` (the zero function of `Fin K → ℝ`). **No** `v ≥ 0` / `v ∈ ℝ^K₊` is imposed — negative components are admissible and essential (the downstream separating-hyperplane normal need not lie in the positive orthant; extractor `[VERIFIED]`). Adding any nonnegativity would be a silent strengthening (§7 red line 4). Ambient `v ∈ ℝ^K` forced by `v·x = Σ v_k x_k` (extractor `[INFERRED]`, resolved at gate (a)) |
| Euclidean inner product `v·x = Σ_{k} v_k x_k` | `linearValue v x = ∑ k, v k * x.val k` | FAITHFUL | the standard Euclidean inner product written as the explicit finite sum (= `Matrix.dotProduct v x.val` / `EuclideanSpace.inner`), chosen as the explicit formula — the same encoding call as `L04-D3`/`L04-D4`'s explicit `Real.sqrt (∑ …)` over `EuclideanSpace.dist`; no mathematics changed |
| — (definition body, `≥_v`) — `x ≥_v y ⟺ v·x ≥ v·y` | `algLinearOrder v := fun x y => linearValue v y ≤ linearValue v x` | FAITHFUL | the book's **weak** algebraic linear ordering verbatim (`v·y ≤ v·x` is `v·x ≥ v·y`). It is reflexive/transitive/complete but **not** antisymmetric (distinct bundles on a level set `v·x = c` are `≥_v`-equivalent) — a complete *preorder*, the book's "linear ordering" read loosely (extractor `[NOTE]`); deliberately **not** over-modeled as an antisymmetric `LinearOrder` |
| — (definition body, `>_v`) — the strict part `x >_v y ⟺ v·x > v·y` (book writes `>_v`, used in the Ψ-convexity condition) | `algLinearStrictOrder v := fun x y => linearValue v y < linearValue v x` | FAITHFUL | the strict (asymmetric) part of `≥_v`: `v·x > v·y ↔ (v·x ≥ v·y ∧ ¬ v·y ≥ v·x)`, rendered directly as `v·x > v·y` to match the book's `>_v` notation. Not a separate book Definition (its strict part), but the relation `Ψ` stores — see the design-call row below |
| — (definition body, `Ψ`) — `Ψ` = the set of all algebraic linear orderings `{ ≥_v : v ≠ 0 }` | `Psi K := { r \| ∃ v : Fin K → ℝ, v ≠ 0 ∧ r = algLinearStrictOrder v }` | FAITHFUL | the family, as a `Set` of relations on the commodity space. **Design call (surfaced for gate (a)):** members are stored as the **strict parts** `>_v` (`algLinearStrictOrder`), not the weak `≥_v`. Rationale: (1) the Λ-convexity framework represents each criteria-family member by its strict part `▷` — audited FAITHFUL for `L04-D10`/`L04-D11`, precedent `L04-C6` (`{⊵_L,⊵_R}` stored as strict `{>,<}`); `Ψ` exists only as the family `Λ = Ψ` for that framework; (2) the book's own Ψ-convexity condition consults `>_v` ("`x >_v y` for every `x ∈ U(y)`"); (3) storing weak `≥_v` would make `IsLambdaConvex w Ψ` a *strictly weaker* predicate (inclusion into `{v·x ≥ v·y}` admits level-set points the book's `{v·x > v·y}` excludes) — a subtle unfaithfulness. `>_v` = the strict part of `≥_v`, so this loses nothing the framework consults (same reasoning as `L04-D10`). The book's weak `≥_v` is still rendered in full as `algLinearOrder` |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)`); the only orders/arithmetic used live on `ℝ` — the value `v·x : ℝ`, its `≤`/`<`, and the products/sum in `linearValue`. In particular **no** inner-product-space / `EuclideanSpace` / `Fintype` / `LinearOrder` instance on the carrier.
- **Laundering:** these are Definitions — they have no conclusion to launder. `v ≠ 0` is the book's genuine condition on the free datum `v` (not a laundered proof obligation); no nonnegativity on `v` is smuggled in; `Ψ` collects the strict parts of the `≥_v` (a faithful framework-representation choice, documented), not a disguised proof target. Sniff-test (real-valued, so concrete satisfiability witnesses, not `decide`) on `↥(nonnegOrthant 2)`: with the **negative-component** `v = (1, −1)` (`v ≠ 0`), `algLinearStrictOrder v ∈ Ψ 2` — so `Ψ` is genuinely inhabited at `K ≥ 1` and admits a `v` outside the positive orthant (confirming `v ≥ 0` is correctly not required); that member is neither the empty relation (`(1,0) >_v (0,1)` holds: `1 > −1`) nor the full one (`¬ (0,1) >_v (1,0)`); and weak `≥_v` is reflexive yet **non-antisymmetric** (the distinct bundles `(1,1) ≠ (2,2)` both on the level set `v·x = 0` are mutually `≥_v`, so `≥_v` is a genuine complete preorder, not over-modeled as a linear order) — verified in scratch, so the objects are non-vacuous and neither `False` nor trivial.
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls surfaced for gate (a): (i) **`Ψ` stores the STRICT parts `>_v`, not the weak `≥_v`** — the one call to confirm: forced by the Λ-convexity framework's members-are-strict-parts convention (`L04-D10`, precedent `L04-C6`) and the book's own Ψ-convexity condition (which uses `>_v`); the book's weak `≥_v` is nonetheless rendered in full as `algLinearOrder`, with `>_v` its strict/asymmetric part; (ii) `v ≠ 0` only — **no** nonnegativity on `v` (`v` any nonzero real `ℝ^K` vector, negatives essential); (iii) `v·x` the explicit Euclidean inner product `linearValue` (not `Matrix.dotProduct`/`EuclideanSpace.inner`, matching `L04-D3`/`L04-D4`); (iv) `≥_v` a complete *preorder* (not over-modeled as antisymmetric); (v) `K : ℕ` left free (no `K ≥ 1`; `Ψ = ∅` at `K = 0`), reusing the `L04-D1` `ℝ^K₊` rendering unchanged.

---

### `L04-C7` — `Rubinstein.Lecture04.psiConvex_imp_isConvex1`

- **Lean names:** `Rubinstein.Lecture04.psiConvex_imp_isConvex1` (principal — the TRUE
  reverse direction of the book's biconditional), `Rubinstein.Lecture04.isConvex1_psiConvex_forward_is_false`
  (a registered **disproof** of the book's forward Claim — a failure under the recorded reading).
- **Book:** Lecture 4 "Consumer Preferences", printed p. 56 (PDF p. 66), § "Euclidean
  Space with Algebraic Linear Orderings", the boxed **Claim** closing the subsection
  ("Let `≿` be a continuous preference relation on `X = ℝ^K₊`. The preferences are
  convex by the standard definition if and only if they are Ψ-convex"); standing setup
  on printed p. 48 (PDF p. 58). Stated as a boxed Claim, no book numbering. · **Type:**
  Claim (a biconditional). · **Statement:** the book claims a *continuous* preference
  relation `≿` on `ℝ^K₊` is convex by the standard definition **iff** it is Ψ-convex.
  **Only the reverse (⇐) direction is true; the forward (⇒) direction is false**, so the item is rendered as two Lean declarations: the true
  reverse implication and an explicit disproof of the forward one.
- **Modeling:** "convex by the standard definition" = `w.IsConvex1` (`L04-D5`), the
  book's headline convexity definition — unconditionally interchangeable with
  `IsConvex2`/`IsConvex3` by the three-way equivalence `L04-C2` (`isConvex_tfae`), so
  the choice of representative is immaterial to faithfulness. "Ψ-convex" =
  `w.IsLambdaConvex (Psi K)` — Λ-convexity (`L04-D10`) at the concrete criteria family
  `Λ = Ψ` (`L04-D13`); "Ψ-convex" is not a separate book Definition, so it is written
  inline (no new predicate). Continuity = `w.IsContinuous` (`L04-D4`), strong monotonicity
  = `w.IsStronglyMonotone` (`L04-D2`). Full rationale in the file docstring (§ "Standard
  convexity vs. Ψ-convexity …").
- **Failure under the recorded reading (fully disclosed — supersedes the earlier `hmono` DRIFT-repair):** the
  book's forward direction (convex ⇒ Ψ-convex) is **false**, and the strong-monotonicity
  hypothesis that was earlier ratified as a repair is now **proven insufficient**, so it
  is *removed* — the item no longer carries any DRIFT. Two verified counterexamples, both
  at `K = 2`, `y = (0,1) ∈ ∂ℝ²₊`: (i) *as literally printed* (continuous + convex, no
  monotonicity) — `u(x₁,x₂) = ½·[(x₁+x₂−1)+√((x₁+x₂−1)²+4x₁)]`, where `U(y) = {x | x ≻ y}`
  is nonempty yet **no** nonzero `v` separates `y` from it (`(1/n,0)∈U(y)` force `v₂≤0`;
  `(0,t)∈U(y)`, `t>1`, force `v₂>0`); (ii) *even with strong monotonicity added* —
  `u(x₁,x₂) = x₂ + √x₁`, which is continuous, **strongly monotone**, and `IsConvex1`, yet
  **not** Ψ-convex (for any nonzero `v`, the curve `x_t = (t², 1−t+t²)`,
  `t = v₂/(2(v₁+v₂))∈(0,1)`, has `x_t ≻ y` but `v·x_t < v·y`; numerically `v=(1,1)`,
  `t=¼`: `x_t=(1/16,13/16)`, `u=17/16>1`, `v·x_t=7/8<1`). The **minimal correct hypothesis** is open. Both
  counterexamples verified (scratch `Counterexample.lean` / earlier boundary check); see
  the section docstring's "The forward direction fails under the recorded reading" section.

**Reverse direction — `psiConvex_imp_isConvex1` (the TRUE half):** `w.IsLambdaConvex (Psi K) → w.IsConvex1`.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, p. 48) | `{K : ℕ}` (implicit, inferred from `w`) | FAITHFUL | the standing commodity count, a free datum. The reverse direction holds for **every** `K` — at `K = 0`, `Psi 0 = ∅` makes the antecedent unsatisfiable and the implication vacuously true — so **no** `K ≥ 1` is imposed or needed (unlike the book's full biconditional, which is false at `K = 0`) |
| commodity space `X = ℝ^K₊`, nonneg orthant of `ℝ^K` (setup, p. 48) | carrier `↥(nonnegOrthant K)` | FAITHFUL | reuses the `L04-D1` rendering of `{x : xₖ ≥ 0 ∀k}` |
| `≿` is a preference relation on `X` — complete + transitive (Lecture 1) | `(w : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the object studied; `WeakPreference` = `L01-D2` (refl + complete-on-distinct + trans), borne by the input's *type*, not an added premise |
| Ψ-convex (the antecedent of the book's reverse implication) | `w.IsLambdaConvex (Psi K)` (the `→`-antecedent) | FAITHFUL | the genuine free input of the reverse implication; `IsLambdaConvex` (`L04-D10`) at `Λ = Ψ` (`L04-D13`). **No** continuity, `0 < K`, or monotonicity accompanies it — the reverse direction needs none (purely algebraic), so none is added (§2.5, §7 red line 4) |
| — (conclusion) — convex by the standard definition | `w.IsConvex1` | FAITHFUL | the conclusion to be proven, **not** a premise: `IsConvex1` (`L04-D5`, ⟺ `IsConvex2`/`IsConvex3` via `L04-C2`) |

**Forward direction — `isConvex1_psiConvex_forward_is_false` (the registered DISPROOF / failure under the recorded reading):** `¬ (∀ K, 0 < K → ∀ w, w.IsContinuous → w.IsStronglyMonotone → w.IsConvex1 → w.IsLambdaConvex (Psi K))`.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| — (the disproof is a **closed negative statement** — no premises) | *(none — the theorem has no hypotheses)* | FAITHFUL | nothing is assumed; the whole content is the negated universal in the conclusion |
| — (conclusion) — the book's forward Claim FAILS even under continuity **and** strong monotonicity | `¬ (∀ K, 0 < K → ∀ w, w.IsContinuous → w.IsStronglyMonotone → w.IsConvex1 → w.IsLambdaConvex (Psi K))` | FAITHFUL | faithfully records the **failure under the recorded reading**: the forward direction is false. The `0 < K` / `IsContinuous` / `IsStronglyMonotone` / `IsConvex1` are conditions on the universally-quantified `w` that the disproof **grants** (making it the *sharpest* disproof — even under all of them Ψ-convexity can fail), **not** premises of our theorem. `IsStronglyMonotone` = `L04-D2`, `IsContinuous` = `L04-D4` |

- **Instances:** none on the carrier `↥(nonnegOrthant K)` for either theorem; the only orders/metrics used live on `ℝ` — a bundle's codomain (`x.val k : ℝ`) and the value `v·x`. In particular **no** `[MetricSpace]`/`[Fintype]`/module instance on the carrier.
- **Laundering:** *Reverse* (`psiConvex_imp_isConvex1`) — the conclusion `IsConvex1` sits in the conclusion; the sole premise `IsLambdaConvex (Psi K)` is a genuine free input; nothing determined-by-the-setup is disguised as a premise, and no continuity/monotonicity/`0 < K` is smuggled in (the reverse direction genuinely needs none). *Disproof* (`isConvex1_psiConvex_forward_is_false`) — no premises to launder; the `IsContinuous`/`IsStronglyMonotone`/`IsConvex1` conditions sit **inside the negated ∀** (granted to the quantified `w`, then defeated), not among the theorem's hypotheses. **Sniff-test** (real-valued, so concrete witnesses, not `decide`): (a) **reverse non-vacuity** (scratch `SniffRev.lean`) — the linear preference on `ℝ^1₊` (`u(x)=∑ₖ xₖ`) satisfies the antecedent `IsLambdaConvex (Psi 1)` (via `v=(1)`) **and** the consequent `IsConvex1`, so the antecedent is satisfiable and consistent with the consequent — the implication is non-vacuous and not false; (b) **disproof genuinely true** (scratch `Counterexample.lean`, zero `sorry`) — the `u = x₂ + √x₁` preference at `y=(0,1)` is a concrete witness making the negated ∀ true (`0<2 ∧ IsContinuous ∧ IsStronglyMonotone ∧ IsConvex1 ∧ ¬ IsLambdaConvex (Psi 2)`), so the disproof is neither vacuous nor false — the class it quantifies over (continuous, strongly-monotone, `IsConvex1`, `K>0`) is non-empty (the linear preference is in it), so the disproof is not trivially true "because no such `w` exists" but true because a specific such `w` violates the conclusion.
- **Verdict:** **all rows FAITHFUL; no DRIFT, no LEAN-ONLY.** The earlier `hmono : w.IsStronglyMonotone` DRIFT-repair is **retired** — it was proven insufficient (counterexample ii), so it is removed from every positive claim: the reverse direction (`psiConvex_imp_isConvex1`) carries the minimal faithful hypotheses only (no continuity, no `0 < K`, no monotonicity), and the forward direction is recorded as a **fully-disclosed failure under the recorded reading** with an explicit disproof (`isConvex1_psiConvex_forward_is_false`) rather than a strengthened positive Claim. This is a cleaner, more honest state than the previous DRIFT-carrying biconditional. Design calls surfaced for gate (a): (i) **the book's forward Claim is FALSE** — registered as an explicit disproof, both counterexamples verified; minimal correct hypothesis open; (ii) the true reverse direction registered with **no** side hypotheses — faithful, minimal; (iii) "convex by the standard definition" = `IsConvex1` (`L04-D5`, ⟺ `IsConvex2`/`IsConvex3` via `L04-C2`), representative immaterial; (iv) "Ψ-convex" written inline as `IsLambdaConvex (Psi K)` (`L04-D10` at `Λ = Ψ`, `L04-D13`), no new predicate.

---

### `L04-C7-interior` — `Rubinstein.Lecture04.exists_isCriticalOrderingAt_psi_of_interior`

- **Lean names:** `Rubinstein.Lecture04.exists_isCriticalOrderingAt_psi_of_interior`
  (`book/lean/Rubinstein/Lecture04/PsiConvexityInterior.lean`). Reused unchanged: `WeakPreference`
  (`L01-D2`), `nonnegOrthant` (`L04-D1`), `IsContinuous` (`L04-D4`), `IsConvex1` (`L04-D5`),
  `IsCriticalOrderingAt` (`L04-D10`), `Psi` (`L04-D13`).
- **Book:** Lecture 4 "Consumer Preferences", § "Euclidean Space with Algebraic Linear
  Orderings"; its printed text is transcribed once, with its page, under **[C1]**, **[Λ]** and
  **[P]** below. · **Type:** Claim — the corrected self-set target of `CLAUDE.md` §2.8's
  two-entry discipline, paired with the book-literal record `L04-C7-book`. · **Statement:** for
  `K ≥ 1`, a continuous preference relation on `X = ℝ^K₊` that is convex by the standard
  definition has, at every bundle `y` with every commodity strictly positive, a critical
  ordering in `Ψ`.
- **Modeling:** [Λ]'s `y` is the binder `y` restricted by `hy`, and the conclusion is
  `IsCriticalOrderingAt` (`L04-D10`) at that `y`; no `def` is registered.
- **Precedent keys** (`_precedents.md`): `P-3` (*A book-absent added condition carried on a
  corrected / owner-elected self-set target paired with a book-literal record*) — the `hK` and
  `hy` rows; `P-111` (*A book-silent lower bound on a printed index count*) — the `hK` row; each
  recorded in that key's citing column and filed under no key while it stands `⟨unset⟩`.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| **[C1]** printed p. 56 (PDF p. 66), verbatim: *"Claim: Let ≿ be a continuous preference relation on X = ℝ^K₊. The preferences are convex by the standard definition if and only if they are Ψ-convex."* — its commodity count `K` | `{K : ℕ}` (implicit) | FAITHFUL | box 1 — a free datum |
| — | `(hK : 0 < K)` | BOOK-ISSUE | box 3 — [C1] prints no lower bound on `K` (the `{K : ℕ}` row). Deleting `hK`, the statement still elaborates and is false: at `K = 0` the only `v : Fin 0 → ℝ` is `0`, so `Psi 0 = ∅` and no `w` has a critical ordering in `Psi 0` at the one bundle, while every `w` on that one-point carrier is `IsContinuous` and `IsConvex1`. Paired book-literal record: `L04-C7-book`. `P-111`'s situation and `P-3`'s, recorded in those keys' citing columns and filed under no key |
| [C1] — its preference relation on the commodity space | `(w : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | box 1 — `WeakPreference` (`L01-D2`) on the carrier `nonnegOrthant K` (`L04-D1`) |
| [C1] — its continuity clause | `(hcont : w.IsContinuous)` | FAITHFUL | box 1 — `IsContinuous` (`L04-D4`) |
| [C1] — its convexity clause, the antecedent of the forward implication | `(hconv : w.IsConvex1)` | FAITHFUL | box 1 — `IsConvex1` (`L04-D5`), interchangeable with `IsConvex2` / `IsConvex3` by `isConvex_tfae` (`L04-C2`) |
| **[Λ]** printed p. 54 (PDF p. 64), verbatim: *"That is, for every y ∈ X there is ⊵ ∈ Λ such that {x \| x ≻ y} ⊆ {x \| x ▷ y}. We refer to such an ordering ⊵ ∈ Λ as a critical ordering at y."* — its `y` | `(y : ↥(nonnegOrthant K))` | FAITHFUL | box 1 — [Λ]'s `y`, at `Λ = Ψ` ([C1]'s Ψ-convexity) |
| — | `(hy : ∀ k, 0 < y.val k)` | BOOK-ISSUE | box 3 — [Λ] ranges `y` over all of `X` (the `y` row). Deleting `hy`, the statement still elaborates and is false: at `K = 2`, `cexW` is `IsContinuous` (`cexW_isContinuous`) and `IsConvex1` (`cexW_isConvex1`) and is not `IsLambdaConvex (Psi 2)` (`cexW_not_psiConvex`), all in `book/lean/Rubinstein/Lecture04/PsiConvexity.lean`. Paired book-literal record: `L04-C7-book`. `P-3`'s situation, recorded in that key's citing column and filed under no key |
| — (conclusion) — **[P]** printed p. 56 (PDF p. 66), the proof of [C1], verbatim: *"Proof: Assume ≿ is convex by the standard definition. By Problem 10, the set U_≻(y) = {z \| z ≻ y} is convex. By continuity, it is open and does not include y. By a separating hyperplane theorem, there exists ≥_v ∈ Ψ such that x >_v y for every x ∈ U_≻(y). That is, ≥_v is a critical ordering at y."* | `∃ r, w.IsCriticalOrderingAt (Psi K) r y` | FAITHFUL | box 1 — [P]'s conclusion at `y`: `IsCriticalOrderingAt` (`L04-D10`) at `Λ = Psi K` (`L04-D13`), whose members are the `>_v` (`algLinearStrictOrder`) [P] prints; the conclusion, not a premise |

- **Instances:** none.
- **Laundering:** none — `hK` and `hy` are free choices of `K` and of the bundle, rowed box 3; the critical ordering sits in the conclusion.
- **Verdict:** two **BOOK-ISSUE** rows — `(hK : 0 < K)` and `(hy : ∀ k, 0 < y.val k)`, each paired with the book-literal record `L04-C7-book`; every other row **FAITHFUL**; no LEAN-ONLY, no DRIFT, no `OUR-ANSWER`.

---

### `L04-C7-book` — `Rubinstein.Lecture04.isConvex1_iff_psiConvex_book`

- **Lean names:** `Rubinstein.Lecture04.isConvex1_iff_psiConvex_book`
  (`book/lean/Rubinstein/Lecture04/PsiConvexityInterior.lean`), written from the registered vocabulary
  STEP 3 below names; this entry registers no `def`.
- **Book:** Lecture 4 "Consumer Preferences", § "Euclidean Space with Algebraic Linear
  Orderings"; the printed Claim is transcribed once, with its page, at `L04-C7-interior`'s row
  **[C1]**. · **Type:** Claim — the book-literal record of `CLAUDE.md` §2.8's two-entry
  discipline, paired with the corrected self-set target `L04-C7-interior`. · **Statement:**
  [C1]'s printed Claim, with no condition added.
- **Eligibility — the vocabulary test, run at filing; the audit gate re-derives it
  independently.**
  - **STEP 1 — LOCATE.** [C1]'s sentence stands at printed p. 56 (PDF p. 66) of our own copy,
    read on a `pdftotext -layout` extraction of that page, located by the case-sensitive string
    `if and only if they are`, and on a 200-dpi `pdftoppm` render (`pdftotext` prints `≿` as
    `%`). The coordinate is bare, so by S-a it denotes `[TARGET-2025]` and is checked under
    Floor F2. The sentence is grammatically complete.
  - **STEP 2 — INK TEST: NO DELETION ⇒ trigger A is CLOSED.** Printings **examined**, one line
    each (S-c). `[TARGET-2025]` — our own `book/rubinstein.pdf`, sha256
    `bbca1f091da852f145ec9c34c9ba9c19a187d9aab8cf659f32bc1e5f9a173161`, 194 pp, `Creator:
    BaKoMa TeX 11.40 27711P1748/166517659`, `Producer: Ariel Rubinstein` — carries [C1] at
    printed p. 56. `[PUP2020]` — sha256
    `fe3ee9fd16c9a596c9dad33c33d1e1ecf7a98a09e67ffc19440b1f57109484a2`, 187 pp, carrying the
    same two TeX strings as our file and therefore the nearest fingerprinted obtainable
    ancestor — does not carry [C1]: its printed p. 54 (PDF p. 68, on my 120-dpi render) passes
    from *"… relation on the set ℝ defined by x ≿ y if x ≥ y or y < 0."* to the heading
    *"Special Classes of Preferences"*. `[2E-2015]` — sha256
    `f7cea2c4f48c77d93dd25c30bbda83e051c6562a589256aac8cba1b5084a33f8`, 172 pp, `Creator:
    PDFCreator Version 1.7.3`, `Producer: GPL Ghostscript 9.10` — does not carry [C1]. [C1] is
    therefore an addition in our copy, which carries every clause its ancestors carry: there is
    **no deletion**, and [C1] does not break off on its face ⇒ STEP 3. Register rows **not
    examined**, named per S-c with nothing claimed of them: `[2E-PUP-PRINT]`, `[1E-2005]`, and
    the unobtained `[REV-2007-CH13]`, `[PRE2015-UNMAPPED]`, `[2E-PRINT-2007]`, `[SCAN-2019]`,
    `[2024-ANNOUNCED]`. **Procedure:** `curl` fetch of `PUP2020.pdf`, and of
    `Rubinstein2007.pdf` from `arielrubinstein.tau.ac.il/Rubinstein2007.pdf`; `shasum -a 256`
    and `pdfinfo` fingerprints; `pdftotext -layout` extraction of the three whole files, on
    which the case-sensitive strings `if and only if they are` and `convex by the` return 1 and
    2 hits in ours and 0 and 0 in each ancestor.
  - **STEP 3 — VOCABULARY ⇒ ORDINARY SHAPE.** Every term of [C1] has a registered rendering
    applicable at the object type [C1] applies it to, each type as `#check` prints it. [C1]'s
    preference relation on `X`: `WeakPreference` (`L01-D2`) at the carrier
    `↥(nonnegOrthant K)` (`L04-D1`), `nonnegOrthant : (K : ℕ) → Set (Fin K → ℝ)`. Its
    continuity clause: `WeakPreference.IsContinuous` (`L04-D4`),
    `{K : ℕ} → WeakPreference ↑(nonnegOrthant K) → Prop`. Its convexity clause:
    `WeakPreference.IsConvex1` (`L04-D5`), of that same type. Its Ψ-convexity clause:
    `WeakPreference.IsLambdaConvex` (`L04-D10`),
    `{X : Type u_1} → WeakPreference X → Set (X → X → Prop) → Prop`, at `Λ = Psi K`
    (`L04-D13`), `Psi : (K : ℕ) → Set (↑(nonnegOrthant K) → ↑(nonnegOrthant K) → Prop)`. This
    change adds no `def`, `abbrev` or `structure`: `grep -nE
    '^\+\s*(noncomputable )?(def|abbrev|structure) '` over its diff of `Rubinstein/` returns no
    line. Every slot's Lean cell names those declarations applied to this record's binders.
    **Inherited election, disclosed (STEP 3's mandatory disclosure).** **(1)** `Psi K` stores
    the strict parts `>_v` (`algLinearStrictOrder`), not the weak `≥_v` (`algLinearOrder`).
    Electing entry `L04-D13`, its row whose Lean cell defines `Psi K`; gate artifact: the
    entry headed 2026-07-07 — audit of `L04-D13` (`Rubinstein.Lecture04.Psi`,
    `algLinearOrder`, `algLinearStrictOrder`, `linearValue`), in
    `ledger/audit-log/Lecture04.md @ 25092a7e`, whose Verdict line reads **PASS** and whose
    *Faithful* bullet reads *"Design call — `Ψ` stores STRICT parts `>_v`, verified
    FAITHFUL"*.
  - **STEP 4 — NO BINDER STANDS FOR AN UNDETERMINED TOKEN.** `#check
    @Rubinstein.Lecture04.isConvex1_iff_psiConvex_book` prints
    `∀ {K : ℕ} (w : WeakPreference ↑(nonnegOrthant K)), w.IsContinuous → (w.IsConvex1 ↔ w.IsLambdaConvex (Psi K))`:
    its binders are the commodity count, the preference and [C1]'s continuity clause in
    registered vocabulary, and none is predicate-valued.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| **[C1]**, transcribed with its page at `L04-C7-interior`'s `{K : ℕ}` row — its commodity count `K` | `{K : ℕ}` (implicit) | FAITHFUL | box 1 — a free datum; no bound is added |
| [C1] — its preference relation on the commodity space | `(w : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | box 1 — `WeakPreference` (`L01-D2`) on the carrier `nonnegOrthant K` (`L04-D1`) |
| [C1] — its continuity clause | `(hcont : w.IsContinuous)` | FAITHFUL | box 1 — `IsContinuous` (`L04-D4`) |
| — (conclusion) — [C1]'s biconditional, its convexity clause on the left and its Ψ-convexity clause on the right | `w.IsConvex1 ↔ w.IsLambdaConvex (Psi K)` | FAITHFUL | box 1 — the printed biconditional, nothing added: `IsConvex1` (`L04-D5`), interchangeable with `IsConvex2` / `IsConvex3` by `isConvex_tfae` (`L04-C2`); `IsLambdaConvex` (`L04-D10`) at `Λ = Psi K` (`L04-D13`), inheriting election (1); the conclusion, not a premise |

- **— (falsity of the printed sentence) —** The registered statement is **false**, which earns
  this item its `BOOK-ISSUE`, on two instances stated plainly. **At `K = 0`:** the carrier has
  one bundle, every preference on it is `IsContinuous` and `IsConvex1`, and none is
  `IsLambdaConvex (Psi 0)`, since the only `v : Fin 0 → ℝ` is `0` and so `Psi 0 = ∅`. This
  instance does not turn on election (1): a family of weak `≥_v` over nonzero `v` is empty at
  `K = 0` too. It is conditional only on `K = 0` lying in the range of [C1]'s `K`, which the
  `{K : ℕ}` row leaves unbounded. **At `K = 2`:** `cexW` is `IsContinuous`
  (`cexW_isContinuous`) and `IsConvex1` (`cexW_isConvex1`) and is not
  `IsLambdaConvex (Psi 2)` (`cexW_not_psiConvex`), all in
  `book/lean/Rubinstein/Lecture04/PsiConvexity.lean`. This instance is established on the registered
  `Psi`, so it is conditional on election (1).
- **Instances:** none.
- **Laundering:** none — no condition is added to [C1]; the added conditions `hK` and `hy` stand only on the paired corrected target `L04-C7-interior`.
- **Verdict:** every row **FAITHFUL** to the printed sentence; no LEAN-ONLY, no BOOK-ISSUE row, **no DRIFT**. The **item** is **`BOOK-ISSUE`** and **never `DONE`**, earned by the instances on the falsity line — a terminal state (`OWNER RULING 2026-08-10`: the printed sentence is never amended). Its paired corrected target is **`L04-C7-interior`**.

---

### `L04-C4` — `Rubinstein.Lecture04.exists_continuous_convex_no_concave_representation`

- **Lean names:** `Rubinstein.Lecture04.exists_continuous_convex_no_concave_representation` (principal),
  `Rubinstein.Lecture04.IsContinuousReal` and `Rubinstein.Lecture04.IsConvex1Real` (internal
  statement-vocabulary predicates: the book's p. 49 continuity / p. 52 Convexity 1 notions
  specialized to the carrier `X = ℝ`; not book Definitions — the book gives no separate `ℝ`
  definitions, it reuses the orthant notions — so unregistered, a modeling device per
  CLAUDE.md §2.8, mirroring `IsContinuousOnOrthant` for `L04-C1`).
  **Reuse relation, recorded because the warrant above is incomplete on its own:**
  `IsContinuousReal` is **propositionally equivalent** to the registered `L02-D3`
  (`Rubinstein.Lecture01.WeakPreference.Continuous`) at every `w : WeakPreference ℝ` — that
  predicate is generic over `[MetricSpace X]` and therefore applies at `X = ℝ` unchanged,
  so the orthant-boundness of `L04-D4`/`L04-D5` is not by itself a reason to mint a new
  predicate. It is **kept** (a deliberate election, not an oversight) because it renders
  *this page's own* sentence literally — printed p. 49's single `ε` and its two strict `≻`s
  with `d(x, y) = ` the real absolute value — and the equivalence means no mathematics turns
  on the choice. `IsConvex1Real` is filed by **this** entry as an **unregistered** modeling
  device. The candidate enumeration behind that filing — the search actually run, the closed
  list of declarations it returned, each candidate's `#check`ed type, and the criterion each
  candidate fails — is recorded once, in `L04-C4-book`'s STEP 3, term 1, and is not restated
  here. It is that enumeration, taken with STEP 3's own asymmetry (*doubt resolves to the
  no-declaration form, never to a declaration*), that fixes the shape of the paired record
  `L04-C4-book`. All of it is stated in the code docstrings; artifact provenance is the
  tracked audit-log slice `ledger/audit-log/Lecture04.md`.
- **Book:** Lecture 4 "Consumer Preferences", printed p. 54 (PDF p. 64), the paragraph
  closing the "Concavity and Quasi-Concavity" discussion. Sentence 1 — the Claim this entry
  registers — reads "Furthermore, continuous and convex preferences might not have a utility
  representation by any concave function."; sentence 2 offers an example, "For example,
  consider the relation on the set `ℝ` defined by `x ≿ y` if `x ≥ y` or `y < 0`.", and is
  registered separately, verbatim and untouched, as **`L04-C4-book`**. (Both relation glyphs
  read off a 1200-dpi render of printed p. 54: the `≥` carries its bar and the `<` does not;
  `pdftotext` prints `≿` as `%`.) Stated in prose, no book numbering. · **Type:** Claim
  (existence / counterexample) — the **corrected self-set target** paired with the
  book-literal record `L04-C4-book`. · **Statement:** there exists a preference relation on
  `X = ℝ` that is continuous and convex yet is represented by no concave utility function.
  **Scope, stated because a neighbouring record once read otherwise:** this item registers
  printed p. 54's sentence 1 **only**. Printed p. 53's closing sentence (assertion (B),
  *"However, the convexity of ≿ does not imply that a utility function representing ≿ is
  concave"*) is a different sentence about the commodity space and is **not** registered
  here, nor anywhere else — see the note under `L04-C3`.
- **Modeling:** a **closed existence claim** (`∃ w : WeakPreference ℝ, …`) with every
  witness datum bundled inside the existential (playbook A5), so **no** typeclass instance
  lands on the signature. Full rationale in the file module/section
  docstrings.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| — (no premises: the book's Claim, printed p. 54 sentence 1, is a closed existence statement — *"continuous and convex preferences might not have a utility representation by any concave function"*) | *(none — the theorem has no hypotheses)* | FAITHFUL | nothing is assumed; the whole content is the existentially-quantified conclusion below. No `{K : ℕ}`, no instance, no monotonicity |
| carrier: the **whole real line**, printed p. 54 verbatim — *"the relation on the set ℝ"* (not the nonneg orthant) | `w : WeakPreference ℝ` (existentially bound) — carrier `ℝ` | FAITHFUL | the book's set `ℝ` literally; `ℝ` is the specific carrier the book names, not an abstract carrier given an extra instance (§7 red line 6 N/A — no added constraint). Deliberately **not** `↥(nonnegOrthant K)` |
| `≿` is a preference relation — **complete + transitive** (Lecture 1 standing meaning) | borne by the `WeakPreference ℝ` type (`L01-D2`: refl + complete-on-distinct + trans), **proven in the witness** | FAITHFUL | completeness + transitivity (extractor's standing-assumption flag) are the *type* of the existential witness, discharged in the construction — in the **conclusion**, **not** laundered as premises |
| the printed example, printed p. 54, verbatim: "For example, consider the relation on the set `ℝ` defined by `x ≿ y` if `x ≥ y` or `y < 0`." | `Rubinstein.Lecture04.noConcaveWitness`'s body — `fun x y => x ≥ y ∨ y ≤ 0` (the existential's witness) | BOOK-ISSUE | **box 3, computed in order.** Box 1 fails: the page prints `y < 0` — read off my own 1200-dpi render of printed p. 54, where the `≥` carries its bar and the `<` does not, in the same line. Box 2 fails: the printed relation **elaborates** in Lean as a genuine `WeakPreference ℝ`, and the substitution changes mathematics, so LEAN-ONLY is closed. Box 3 **fires** on its own gloss — the book's printed sentence is defective. Box 4 is never reached. **Compiling counterexample (what earns the box):** the printed relation is reflexive, complete on distinct pairs and transitive, **is** convex 1 on `ℝ`, and **has** no concave representation, yet is **not continuous** at `(a, b) = (0, −1)` — `0 ≻ −1`, but for every `ε > 0` the point `−ε/2` lies within `ε` of `0` while `−1 ≿ −ε/2` via the right disjunct — and that failure holds under printed p. 49's continuity sentence transcribed directly in the ambient metric, under `IsContinuousReal`, **and** under the registered `WeakPreference.Continuous` (`L02-D3`). So continuity is the **sole** failing conjunct and the page's "For example" ascription is false as printed. **Not a glyph fix:** `−1 ≿ 0` holds for our witness and fails for the printed one; `0 ≻ −1` holds for the printed one and fails for ours; the two relations differ exactly on `{(x, 0) : x < 0}`, so the indifference classes change. **Paired book-literal record: `L04-C4-book`** — the printed sentence registered verbatim and untouched, `BOOK-ISSUE`, **never `DONE`**. Disclosed openly in the module, section, witness and theorem docstrings and in `STATUS.md`. Artifact provenance: the tracked audit-log slice `ledger/audit-log/Lecture04.md`. |
| — (conclusion, conjunct 1) — `≿` **continuous** (p. 49 notion, `d(x,y)=\|x−y\|` on `ℝ`): `∀ a b, a≻b → ∃ε>0, ∀ x y, (\|x−a\|<ε ∧ \|y−b\|<ε) → x≻y` | `IsContinuousReal w` | FAITHFUL | the book's single-`ε` open-ball continuity (`L04-D4` shape) on `X = ℝ` with the standard real distance `\|·\|` (extractor's metric-specialization flag); `≻` = `WeakPreference.Strict` (`L01`). A property proven of the witness, not a premise |
| — (conclusion, conjunct 2) — `≿` **convex** (Convexity 1, p. 52): `∀ x y, ∀ α∈(0,1), x≿y → αx+(1−α)y ≿ y` | `IsConvex1Real w` | FAITHFUL | the book's Convexity 1 (`L04-D5` shape) on `X = ℝ`; both relations the **weak** `≿` (`w.rel`); on `ℝ` (a module) the combination is the plain `α*x+(1−α)*y`, no orthant-membership side condition. Proven of the witness, not a premise |
| — (conclusion, conjunct 3) — **no concave `u` represents `≿`** (p. 53–54): for every concave `u : ℝ → ℝ`, `u` does not represent `≿` | `∀ u : ℝ → ℝ, ConcaveOn ℝ Set.univ u → ¬ Represents w u` | FAITHFUL | the negated existential "no concave `u` with `∀ x y, x≿y ↔ u x ≥ u y`"; `ConcaveOn ℝ Set.univ` = the book's p. 53 concavity reminder (faithful Mathlib reuse, bundled `Convex ℝ Set.univ` trivially true, imposes nothing on `u`); `Represents` = `L02-D1`. The conclusion, not a premise |

- **Instances:** **none** on the existential witness's carrier beyond `ℝ`'s own built-in structure (the book's carrier *is* `ℝ`). No `[Fintype]`, `[DecidableEq]`, module, or `[MetricSpace]` added on any abstract carrier; `ConcaveOn ℝ Set.univ` uses `ℝ`'s standard ordered-field/module structure on the codomain, exactly the book's setting. No `{K : ℕ}` and no `↥(nonnegOrthant K)` (this is the whole-line counterexample).
- **Laundering:** the theorem is a **closed existence claim with no hypotheses** — there is nothing to launder into a premise. Everything (the witness being a genuine preference, i.e. complete + transitive; its continuity; its convexity; the non-existence of a concave representation) sits in the existentially-quantified **conclusion** and is proven in the construction. **Sniff-test** (real-valued, so a concrete witness rather than `decide`): the registered witness `x ≿ y :⟺ (x ≥ y) ∨ (y ≤ 0)` is a genuine `WeakPreference ℝ` (refl / complete-on-distinct / trans all hold), so `∃ w : WeakPreference ℝ` is **instantiable** — non-vacuous at the type level; its induced strict is `a ≻ b ⟺ a > 0 ∧ a > b`; `0 ∼ −1`; `IsConvex1Real` holds; `IsContinuousReal` holds (`ε = min a ((a−b)/2)` for `a ≻ b`), and so does printed p. 49's continuity sentence transcribed directly in the ambient metric; and **no concave `u` represents it** (concavity at `0 = ½(−1) + ½·1` forces `u 0 ≥ ½u(−1) + ½u 1 = ½u 0 + ½u 1`, i.e. `u 0 ≥ u 1`, contradicting `u 1 > u 0` since `1 ≻ 0`). **Non-degeneracy of that third conjunct**: the witness **is** represented, by `x ↦ max x 0`, so the conjunct is a genuine *concavity* obstruction and not "nothing represents it". Statement is neither `False` nor vacuous. Artifact provenance: the tracked audit-log slice `ledger/audit-log/Lecture04.md`.
- **Verdict:** one **BOOK-ISSUE** row — the substituted witness `noConcaveWitness` (`fun x y => x ≥ y ∨ y ≤ 0`) against the printed p. 54 example's `y < 0` — earned by the compiling counterexample named in that row and **paired with the book-literal record `L04-C4-book`** (the printed sentence, verbatim and untouched, `BOOK-ISSUE`, **never `DONE`**). Every other row **FAITHFUL**; **no DRIFT**, no LEAN-ONLY, no `OUR-ANSWER` (not a Route-D item). This entry is **our corrected self-set target** — faithful to *our* target and never presented as the book's printed example; the sentence it states, the passage's Claim, is the book's own and is unchanged.

---

### `L04-C4-book` — (no Lean declaration: the book defines no "convex" at this object type)

- **Lean names:** none, and that is the record's content.
  RECORD-SHAPE: NO DECLARATION — the book defines no "convex" at this object type; nothing is registered under this ID.
  This entry is the book-side half of the two-entry discipline (`CLAUDE.md` §2.8) for the
  printed p. 54 **example** sentence, filed in the **declaration-free book-literal record**
  shape of `_format.md`'s *undetermined-content* exception — **trigger B** (owner-delegated
  panel verdict of 2026-08-02, as amended by its Amendment No. 1); the heading carries that
  spec's fixed string with the term named. It is **not** the printing-damage record
  (trigger A): our copy's ink is undamaged and matches its ancestor exactly, as STEP 2 below
  establishes.
- **Why this record exists at all.** The 2026-07-07 disposition filed the printed sentence's
  defect as a *"disclosed typo correction"* inside `L04-C4`, with no paired record and every
  row FAITHFUL. The owner withdrew that disposition on 2026-08-06. The printed sentence is
  now registered here, verbatim and untouched, and `L04-C4` stands as the corrected self-set
  target with the substitution rowed **BOOK-ISSUE** — the ordinary two-entry shape this file
  already carries for `L04-D15` / `L04-D15-book`.
- **Eligibility — the vocabulary test, run at filing; the audit gate re-derives it
  independently.**
  - **STEP 1 — LOCATE.** The printed sentence stands at printed p. 54 (PDF p. 64) of our own
    copy and is quoted verbatim in the Statement below; read twice — a `pdftotext -layout`
    extraction of that page and a **1200-dpi** `pdftoppm` render read glyph by glyph, on
    which the `≥` carries its bar and the `<` does not, in the same line (`pdftotext` prints
    `≿` as `%`). The sentence is **grammatically complete** and the ink undamaged. The
    coordinate is bare, so it denotes the target and is checked under Floor F2; the quoted
    text is on that page on my own extraction and render.
  - **STEP 2 — INK TEST: NO DELETION ⇒ trigger A is CLOSED.** Printings **examined**, one
    line each (S-c). `[TARGET-2025]` — our own `book/rubinstein.pdf`, sha256
    `bbca1f091da852f145ec9c34c9ba9c19a187d9aab8cf659f32bc1e5f9a173161`, 194 pp, `Creator:
    BaKoMa TeX 11.40 27711P1748/166517659`, `Producer: Ariel Rubinstein` — carries the
    sentence at printed p. 54. `[PUP2020]` — sha256
    `fe3ee9fd16c9a596c9dad33c33d1e1ecf7a98a09e67ffc19440b1f57109484a2`, 187 pp, carrying the
    **same** TeX `Creator`/`Producer` strings as our file and therefore the nearest
    fingerprinted obtainable ancestor — carries the sentence at its own printed p. 54,
    reading *"… relation on the set ℝ defined by `x ≿ y` if `x ≥ y` or `y < 0`."* **The
    diff: word-for-word and glyph-for-glyph identical, the bare strict `<` included** (my own
    900-dpi render of the ancestor's page). Our copy carries every clause its ancestor
    carries, so there is **no deletion**, this is no printing-damage record, and the `<` is
    **not** damage in our printing. Register rows **not examined**, named per S-c with
    nothing claimed of them: `[2E-2015]`, `[2E-PUP-PRINT]`, `[1E-2005]`, and the unobtained
    `[REV-2007-CH13]`, `[PRE2015-UNMAPPED]`, `[2E-PRINT-2007]`, `[SCAN-2019]`,
    `[2024-ANNOUNCED]`. **Procedure:** `curl` fetch and `shasum -a 256` / `pdfinfo`
    fingerprint of the ancestor; `pdftotext -layout` extraction of both files, the passage
    located by the case-sensitive string `concave function`, each printed number read off
    that page's own running head; both pages additionally rendered (ours at 1200 dpi, the
    ancestor's at 900 dpi) and read glyph by glyph.
  - **STEP 3 — VOCABULARY: for terms 1 and 2 the recorded searches return a closed candidate
    list on which each named candidate fails the criterion ⇒ trigger B.** The test is the
    mechanical one STEP 3 states — *does a `book-reference/`
    entry (a Definition item, or a gate-passed `— (definiens) —` row), cited by entry ID,
    carry a declaration applicable **at the object type this sentence applies the term
    to**?* — and it is answered by **registration**, never by whether the term's meaning is
    mathematically settled. Each bullet below records the search it actually ran and the
    closed list that search returned, names each candidate with the type `#check` prints and
    the criterion it fails, and then reaches its outcome through STEP 3's own asymmetry. It
    asserts nothing about candidates the recorded search did not return.
    - **Term 1 — "convex"** (the term this record is named for). **Slot:** the property the
      example sentence ascribes to the relation it names, inherited from sentence 1's
      *"continuous and convex preferences"*. **Object type:**
      `Rubinstein.Lecture01.WeakPreference ℝ` — a preference relation on the **whole real
      line**, which the sentence names explicitly (*"the relation on the set ℝ"*).
      **Search actually run, and the closed list it returned.** The command is
      `grep -rnE '^\s*(noncomputable )?(def|abbrev|structure) .*([Cc]onvex|[Cc]onstructible)' Rubinstein/`
      → **11 lines**. One of them (in `book/lean/Rubinstein/Lecture06/Technology.lean`) is a docstring
      line inside a comment block, not a declaration. The other **10** are the candidates,
      each named below with the type my own `#check` prints and the criterion it fails.
      - `WeakPreference.IsConvex1` (`L04-D5`), `WeakPreference.IsConvex2` (`L04-D6`),
        `WeakPreference.IsConvex3` (`L04-D7`), `WeakPreference.IsStrictlyConvex` (`L04-D8`) —
        each `{K : ℕ} → WeakPreference ↑(Rubinstein.Lecture04.nonnegOrthant K) → Prop`.
        **Criterion failed:** the carrier is `↥(nonnegOrthant K)`, so they do not elaborate
        at `WeakPreference ℝ`. (The book's own definitions here are printed on p. 52 inside
        Lecture 4's standing setup, the commodity space `ℝ^K₊`, printed p. 48.)
      - `WeakPreference.IsLambdaConvex` (`L04-D10`), `WeakPreference.IsLambdaStrictlyConvex`
        (`L04-D11`), `WeakPreference.IsBottomUpConstructible` (`L04-C5`) — each
        `{X : Type _} → WeakPreference X → Set (X → X → Prop) → Prop`. These **do** elaborate
        at the carrier:
        `example (w : WeakPreference ℝ) (L : Set (ℝ → ℝ → Prop)) : Prop := w.IsLambdaConvex L`
        compiles, and so do the same probes for the other two. **Criterion failed:** the free
        parameter `Λ`, which the printed sentence supplies nowhere. At `ℝ` the type is
        `WeakPreference ℝ → Set (ℝ → ℝ → Prop) → Prop`, **not** `WeakPreference ℝ → Prop`, so
        neither is a predicate of `w` alone; and both ways of absolutizing the parameter away
        are degenerate — `∃ Λ, w.IsLambdaConvex Λ` holds for any `w : WeakPreference ℝ` (take
        `Λ = {⊤}`), while `∀ Λ, w.IsLambdaConvex Λ` fails as soon as `w` has a single strict
        pair (take `Λ = {⊥}`) — so an absolutized reading would ascribe the property either
        to everything or to nothing. `L04-C5` registers `IsBottomUpConstructible` as its
        biconditional's right-hand side, *"constructed from the bottom up using the
        procedure"*, and proves it equivalent to Λ-convexity, so the same free parameter
        disqualifies it.
      - `Rubinstein.Lecture04.convexCombination` —
        `{K : ℕ} → (α : ℝ) → 0 ≤ α → α ≤ 1 → ↑(nonnegOrthant K) → ↑(nonnegOrthant K) → ↑(nonnegOrthant K)`.
        **Criterion failed:** data on the orthant, not a predicate of a preference.
      - `Rubinstein.Lecture05.IsConvexSet` — `{K : ℕ} → Set ↑(nonnegOrthant K) → Prop`.
        **Criterion failed:** a predicate of a set of bundles, not of a preference.
      - `Rubinstein.Lecture04.IsConvex1Real` — `WeakPreference ℝ → Prop`. It elaborates and
        is a predicate of `w` alone; it is the file-local device this counterexample
        introduces, and `L04-C4`'s Lean-names bullet files it **unregistered**.
      Each candidate the recorded search returned therefore fails the criterion, and under
      the rule's own asymmetry — **doubt resolves to the no-declaration form, never to a
      declaration** — nothing is registered under this ID. Every `#check`, every elaboration
      probe and both degeneracy facts above are compiling artifacts; provenance is the
      tracked audit-log slice `ledger/audit-log/Lecture04.md`.
    - **Term 2 — "concave function". Slot:** the property of the utility function in the
      conclusion *"no utility representation by any concave function"* (sentence 1, as
      applied to this example). **Object type:** a utility function on the carrier, `ℝ → ℝ`.
      **Searches actually run, and the closed lists they returned.**
      *(a) Declarations.*
      `grep -rniE '^\s*(noncomputable )?(def|abbrev|structure) .*concav' Rubinstein/` →
      **3 lines**, each named here with the type my own `#check` prints and the criterion it
      fails: `Rubinstein.Lecture04.noConcaveWitness : WeakPreference ℝ` — a relation, not a
      predicate of a function; `Rubinstein.Lecture04.IsQuasiconcaveOnOrthant :
      {K : ℕ} → (↑(nonnegOrthant K) → ℝ) → Prop` — quasi-concavity, and its domain is the
      orthant, not `ℝ`; `Rubinstein.Lecture08.IsConcaveTransformOn :
      (ℝ → ℝ) → (ℝ → ℝ) → Set ℝ → Prop` — a two-function relation (*"`u₂` is a concave
      transform of `u₁`"*), not a predicate of a single `u`. The rendering this development
      applies at `ℝ → ℝ` is therefore Mathlib's
      `ConcaveOn : (𝕜 : Type _) → … → Set E → (E → β) → Prop`, used as `ConcaveOn ℝ Set.univ`
      (`#check fun (u : ℝ → ℝ) => ConcaveOn ℝ Set.univ u` prints `(ℝ → ℝ) → Prop`).
      *(b) Registration of that rendering — Definition items.*
      `grep -rniE '^### .*concav' ledger/book-reference/` → **4 headings**: `L08-C2`,
      `L04-C3`, `L04-C4`, `L04-C12` — each of the four a **Claim** item, so not a Definition
      item registering a concavity predicate; the probe
      `grep -rn "^### .L04-D9" ledger/book-reference/` returns **exit 1** (zero matching
      lines), so it is not registered under that ID either.
      *(c) Registration of that rendering — `— (definiens) —` rows.*
      `PS8-P2(c)`. **Criterion failed:** it is not gate-passed — gate (b) round 2
      returned `DEFECT` on it, recorded in the `2026-08-12 — AUDIT-VERDICT of PS8-P2(c)
      (Rubinstein.Lecture08.Lottery.secondOrderStochDom_iff_partialSum), gate (b) round 2`
      entry of `ledger/audit-log/ProblemSet8.md` — and STEP 3 counts a
      `— (definiens) —` row as a registration when it is gate-passed.
      Each candidate the recorded searches returned therefore fails the criterion, and the
      same asymmetry settles term 2 as settles term 1. Trigger B
      is unchanged by this — it fires on term 1 already and fires on this term too; the
      record's heading names term 1, the term whose object-type gap the shape is about.
    - **The terms that ARE registered**, at the object type this sentence applies them to:
      "continuous" → `WeakPreference.Continuous` (`L02-D3`),
      `{X} → [MetricSpace X] → WeakPreference X → Prop`, applicable at `X = ℝ` unchanged (my
      `#check`), with its sibling `WeakPreference.ContinuousGraph` (`L02-D4`) at the same type
      and proven equivalent to it by `L02-C5`, so no election arises there and none is
      inherited; "utility representation" → `Represents` (`L02-D1`),
      `{X} → WeakPreference X → (X → ℝ) → Prop`; "preferences" → `WeakPreference` (`L01-D2`).
    - **No new definiens** is introduced by this change
      (`grep -nE '^\+\s*(noncomputable )?(def|abbrev|structure) '` over its diff of
      `Rubinstein/` → no hit).
  - **STEP 4 — NO BINDER, IN THE RECORD.** Nothing is registered under this ID, so the record
    states no proposition of its own: no binder stands for either unregistered term, and
    there is nothing for a binder to erase.
  - **Artifact provenance** — the item's **tracked** audit-log slice
    `ledger/audit-log/Lecture04.md`, entries `2026-08-06 — AUDIT-FINDINGS of L04-C4` and
    `2026-08-06 — AUDIT-VERDICT of L04-C4`.
- **Book:** Lecture 4 "Consumer Preferences", printed p. 54 (PDF p. 64), the second sentence
  of the paragraph closing the "Concavity and Quasi-Concavity" discussion; the continuity
  notion it invokes is printed p. 49 (PDF p. 59), the convexity notions printed p. 52 (PDF
  p. 62), the concavity reminder printed p. 53 (PDF p. 63); standing setup printed p. 48
  (PDF p. 58). Stated in running prose, no book numbering. · **Type:** Claim (worked
  example) — **the record of the book's printed example**, registered verbatim and untouched,
  paired with `L04-C4` (our corrected self-set target). · **Statement (printed sentence,
  verbatim):**

  > For example, consider the relation on the set ℝ defined by `x ≿ y` if `x ≥ y` or `y < 0`.

  Read in the context its *"For example"* fixes: the named relation is offered as an instance
  of the preceding sentence's *"continuous and convex preferences [that] might not have a
  utility representation by any concave function"*, i.e. as a preference relation on `ℝ` that
  is continuous, is convex, and has no concave utility representation.
- **Modeling:** none — nothing is modeled here. This record exists so that the corrected
  witness registered in `L04-C4` can never be mistaken for what the book prints, and so that
  substituting a working example does not quietly erase the fact that the printed one does
  not work.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| carrier: *"the relation on the set ℝ"* — the **whole real line**, printed p. 54 | `none` | FAITHFUL | box 1 — printed in this very sentence, transcribed. The faithful rendering of it, the carrier `ℝ`, is registered and classified under `L04-C4`; this record adds nothing to it and narrows nothing (a restriction to `ℝ₊` would make the relation the plain `≥` and the example vacuous, and the page prints *"the set ℝ"*) |
| [standing, printed p. 48 / Lecture 1] `≿` is a preference relation — complete + transitive: the sentence's subject is *"preferences"* (printed p. 54, sentence 1) | `none` | FAITHFUL | box 1 — printed standing datum; rendered and classified as `WeakPreference` under `L01-D2`. The printed relation **does** satisfy it: it is reflexive, complete on distinct pairs and transitive, so nothing here is defective |
| the relation's definiens, printed p. 54 verbatim: `x ≿ y` if `x ≥ y` or `y < 0` | `none` | FAITHFUL | box 1 — the printed formula, transcribed, with its bare strict `<` confirmed at 1200 dpi on our copy and at 900 dpi on the fingerprinted ancestor `[PUP2020]`. Nothing is completed, weakened or repaired here; the `≤` reading lives only in the paired entry `L04-C4` and is rowed there |
| — (conclusion, conjunct 1) — the named relation is **continuous** (the p. 49 notion, applied on `ℝ` with the standard distance) | `none` | BOOK-ISSUE | **box 3, computed in order.** Box 1 fails: the page ascribes continuity to this relation and the ascription is **false**, so what is printed is not a faithful premise but a defect. Box 2 fails: the sentence elaborates — the printed relation **is** a genuine `WeakPreference ℝ` and the continuity predicate is registered at that object type (`L02-D3`) — so nothing here is a Lean-only need. Box 3 **fires** on its own gloss, *"the book's printed sentence is defective"*, and is earned by the compiling counterexample named on the falsity line below, never by prose. Box 4 is never reached. **Paired corrected target:** `L04-C4`, which states the (true) Claim of sentence 1 and discloses its substituted witness in its own BOOK-ISSUE row. **No reading is elected and no condition is added here** — the printed sentence stays exactly as printed |
| — (conclusion, conjunct 2) — the named relation is **convex** | `none` | FAITHFUL | box 1 — the page ascribes convexity to this relation and the ascription is **true** under the readings named in this cell, of which the row claims it and of no others. **The readings named:** the three the book prints on p. 52 — *Convexity 1:*, *Convexity 2:*, *Convexity 3:* (my own `pdftotext -layout` of PDF p. 62). Read at the carrier `ℝ`, these three coincide for a `WeakPreference ℝ` (reflexivity / completeness / transitivity are all it takes) and the printed relation satisfies them — compiling artifacts, provenance the tracked audit-log slice `ledger/audit-log/Lecture04.md`. **Two other printed notions are named and excluded rather than covered:** *Strict Convexity* (printed p. 53), which the book itself introduces as *"Convexity also has a stronger version:"* and so is not a reading of this sentence's bare word; and **Λ-convexity** (printed p. 54, registered `L04-D10` / `L04-D11`), which is a predicate of `w` **and** a family `Λ` and is Λ-dependent on the printed relation itself — it holds at `Λ = {⊤}` and fails at `Λ = {⊥}`, both compiling artifacts of mine — so it is likewise not a reading of the bare word. Recorded plainly because "convex" is the term this record's *shape* is named for and the two must not be conflated: what STEP 3 above establishes is that the searches it records return no candidate **registered** at `WeakPreference ℝ` in the form this sentence needs — a gap in registration, not in meaning. That silence is **not** a defect of the printed sentence, and filing this row BOOK-ISSUE would assert a falsity that our own artifact refutes |
| — (conclusion, conjunct 3) — the named relation has **no utility representation by any concave function** | `none` | FAITHFUL | box 1 — printed conclusion of sentence 1 as applied to this example, transcribed, and shown as a conclusion so it is visibly not among the hypotheses. The ascription is **true** of the printed relation as well as of ours; rendered and classified under `L04-C4` (`∀ u, ConcaveOn ℝ Set.univ u → ¬ Represents w u`, `L02-D1` + Mathlib `ConcaveOn`) |

- **— (falsity of the printed sentence) —** The printed example sentence is **false inside
  its own printed scope**, and that is what earns this item its `BOOK-ISSUE`. **Earning
  artifact:** the printed relation, transcribed verbatim and uncorrected as a
  `WeakPreference ℝ` whose `rel` is `fun x y => x ≥ y ∨ y < 0` — reflexivity, completeness on
  distinct pairs and transitivity all discharged, so it elaborates and is **consistent** —
  is refuted on the continuity conjunct under **three independent renderings**: the project's
  `IsContinuousReal`, the registered `WeakPreference.Continuous` (`L02-D3`), and printed
  p. 49's sentence transcribed independently in the ambient metric
  (`∀ a b, a ≻ b → ∃ ε > 0, ∀ x y, dist x a < ε → dist y b < ε → x ≻ y`). The witness pair is
  `(a, b) = (0, −1)`: `0 ≻ −1` holds, and for every `ε > 0` the point `−ε/2` lies within `ε`
  of `0` while `−1 ≿ −ε/2` through the right disjunct, so no `ε` separates the two
  neighbourhoods. **Continuity is the sole failing conjunct** — the same artifact proves the
  printed relation convex 1 on `ℝ`, and that no concave `u` represents it (concavity at
  `−1 = ½·(−2) + ½·0`, with all strictly-negative points mutually indifferent and `0 ≻ −1`).
  **Provenance:** the tracked audit-log slice `ledger/audit-log/Lecture04.md`, entries
  `2026-08-06 — AUDIT-FINDINGS of L04-C4` (whose `AuditA2.printed_NOT_continuous` and the
  four-reading `AuditA3` family carry the same refutation) and `2026-08-06 — AUDIT-VERDICT of
  L04-C4` (whose `JudgeL04C4.book_witness_NOT_continuous_p49`, `book_witness_NOT_C1` and
  `book_witness_NOT_C2` carry the judge's own independent one).
  **What the claim is conditional on, stated plainly:** on **nothing** about the word
  "convex" — the falsity is carried entirely by the continuity conjunct, whose vocabulary is
  registered, and the printed relation is convex under **all three** of the book's p. 52
  readings, which coincide at `ℝ` (conjunct 2's row), so no convexity reading has to be
  elected for the refutation to stand — and none could be, there being nothing to elect. It
  is conditional only on
  reading "continuous" as the book's own p. 49 sentence, which the artifact does three ways
  (the page transcribed directly, the project's `IsContinuousReal`, and the registered
  `L02-D3`), all three agreeing. Nothing is conditional on a condition **added** to the
  printed sentence: none is added.
- **Instances:** none (there is no Lean declaration under this item).
- **Laundering:** nothing is rendered ⇒ nothing is laundered; in particular no convexity
  reading is elected and no continuity-repairing condition is smuggled into any registered
  signature under this item's name, and none is added to the printed sentence recorded here.
  The `≤` witness that *does* work is registered elsewhere, openly, as `L04-C4`'s own
  BOOK-ISSUE row.
- **Verdict:** one **BOOK-ISSUE** row — the printed sentence's **continuity** ascription,
  false as printed. Every other row is **FAITHFUL** to the printed sentence; **zero DRIFT**;
  no LEAN-ONLY, and no `OUR-ANSWER` (not a Route-D item). The **item** is `BOOK-ISSUE`,
  earned by the compiling counterexample named on the falsity line above, and is **never
  `DONE`**: the printed sentence is never amended. Its paired corrected target is **`L04-C4`**.

---

### `L04-C4-refute` — `Rubinstein.Lecture04.exists_ge_or_neg_weakPreference_not_continuous`

- **Book:** Lecture 4 "Consumer Preferences", printed p. 54 (PDF p. 64), the sentence
  transcribed in the `— (conclusion, conjunct 1) —` row below; the continuity sentence of
  printed p. 49 (PDF p. 59), transcribed in the `— (conclusion, conjunct 2) —` row. ·
  **Type:** Claim (refutation) — a self-set target: the refutation the book-literal record
  `L04-C4-book` claims (owner instruction 2026-10-11; scope: `ledger/panel-rulings.md`,
  entry `2026-10-12 — PANEL RULING on L08-C4-refute OPEN-2`). · **Statement:** the relation
  printed on p. 54 is a preference relation on `ℝ`, and it is not continuous under each
  continuity rendering rowed below.
- **Modeling:** one closed `∃ w : WeakPreference ℝ` whose `w.rel` is the printed definiens,
  each continuity rendering a negated conjunct of the conclusion; no `def` is registered.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| — (no premises: a closed statement about the printed relation) | *(none — the theorem has no hypotheses)* | FAITHFUL | — |
| — (conclusion, conjunct 1) — printed p. 54, verbatim: "For example, consider the relation on the set ℝ defined by `x ≿ y` if `x ≥ y` or `y < 0`." — the named relation, a preference relation | `∃ w : WeakPreference ℝ, w.rel = (fun x y => x ≥ y ∨ y < 0)` | FAITHFUL | the transcription the `L04-C4-book` falsity line names (`rel` is `fun x y => x ≥ y ∨ y < 0`); on my 600-dpi render of printed p. 54 the `≥` carries its bar and the `<` does not; preference laws: `WeakPreference` (`L01-D2`) |
| — (conclusion, conjunct 2) — continuity, printed p. 49 (PDF p. 59), verbatim: "We will use the topological structure of `ℝ^K₊` (with the standard distance function `d`) in order to apply the definition of continuity discussed in Lecture 2. We say that the preferences `≿` satisfy *continuity* if for all `a, b ∈ X`, `a ≻ b` implies that there is an `ε > 0` such that `x ≻ y` for any `x` and `y` such that `d(x, a) < ε` and `d(y, b) < ε`." — negated, at the carrier `ℝ` | `¬ (∀ a b : ℝ, w.Strict a b → ∃ ε > 0, ∀ x y : ℝ, dist x a < ε → dist y b < ε → w.Strict x y)` | FAITHFUL | the rendering the `L04-C4-book` falsity line writes out; `≻` = `WeakPreference.Strict`; `d` = `dist` of `Real.pseudoMetricSpace` |
| — (conclusion, conjunct 3) — the conjunct-2 notion at `ℝ` with `d(x, y) = \|x − y\|`, negated | `¬ IsContinuousReal w` | FAITHFUL | `Rubinstein.Lecture04.IsContinuousReal` (`L04-C4` Lean names), named on the `L04-C4-book` falsity line |
| — (conclusion, conjunct 4) — continuity C1, registered `L02-D3`, negated | `¬ w.Continuous` | FAITHFUL | named on the `L04-C4-book` falsity line |
| — (conclusion, conjunct 5) — continuity C2, registered `L02-D4`, negated | `¬ w.ContinuousGraph` | FAITHFUL | carried in the audit-log entry the `L04-C4-book` falsity line cites — `ledger/audit-log/Lecture04.md`, entry `2026-08-06 — AUDIT-FINDINGS of L04-C4 (Rubinstein.Lecture04.exists_continuous_convex_no_concave_representation)`, finding F1 |
| — (conclusion, conjunct 6) — continuity C3, closed contours, registered `PS2-P1` (d), negated | `¬ w.ContinuousContours` | FAITHFUL | carried in the same audit-log entry and finding |
| — (conclusion, conjunct 7) — continuity C4, open strict contours, registered `PS2-P1` (d), negated | `¬ w.ContinuousStrictContours` | FAITHFUL | carried in the same audit-log entry and finding |

- **Instances:** none — the theorem has no binder; `[MetricSpace ℝ]` in `L02-D3`, `L02-D4` and `PS2-P1` (d) resolves to `Real.metricSpace`.
- **Laundering:** no hypotheses — the printed relation's preference laws and every non-continuity sit in the conclusion.
- **Verdict:** every row FAITHFUL; no DRIFT, no LEAN-ONLY, no BOOK-ISSUE, no `OUR-ANSWER`.

---

### `L04-D14` — `Rubinstein.Lecture01.WeakPreference.IsHomothetic`

- **Lean names:** `Rubinstein.Lecture01.WeakPreference.IsHomothetic` (principal),
  `Rubinstein.Lecture04.scaleBundle` (internal shared-vocabulary helper: the coordinatewise
  scalar multiple `t·x = (t·x₁, …, t·x_K)` of a bundle by a nonnegative real, as a bundle;
  not a book Definition, so unregistered — a modeling device mirroring `convexCombination`
  (`L04-D5`), per CLAUDE.md §2.8).
- **Book:** Lecture 4 "Consumer Preferences", printed p. 57 (PDF p. 67), § "Special Classes
  of Preferences" → "Homothetic Preferences" (Figure 4.3); standing setup on printed p. 48
  (PDF p. 58). Stated in prose ("The preferences `≿` are homothetic if …"), no book
  numbering. · **Type:** Definition. · **Statement:** a preference relation `≿` on the
  commodity space `ℝ^K₊` is *homothetic* iff, for all bundles `x, y` and all `t ≥ 0`,
  `x ≿ y` implies `tx ≿ ty` — a single one-way implication, both relations the weak `≿`.
- **Modeling:** commodity space `ℝ^K₊` = `↥(nonnegOrthant K)` (`L04-D1`), `≿` =
  `WeakPreference` (`L01-D2`) — reused unchanged. The scalar multiple `tx` is
  `scaleBundle t ht x`: the **explicit coordinatewise** tuple `k ↦ t·xₖ` formed in the
  ambient `Fin K → ℝ` and repackaged into the orthant subtype (which is **not** a module, so
  Mathlib's `•` does not act on the carrier), the orthant-membership (`t ≥ 0` ⇒ `t·xₖ ≥ 0`)
  discharged **inside** the helper. `t ≥ 0` = the single bound `0 ≤ t`, fed to `scaleBundle`
  for both `tx` and `ty`. Full rationale in the file docstrings (§ "The scalar multiple of a
  bundle" and § "Homothetic preferences").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, p. 48) | `{K : ℕ}` (implicit, inferred from `w`) | FAITHFUL | the standing commodity count, a free datum; no `K ≥ 1` imposed — a Definition has no conclusion to weaken, so staying `K`-general is faithful (matches `L04-D1`–`L04-D13`) |
| commodity space `X = ℝ^K₊`, nonneg orthant of `ℝ^K` (setup, p. 48) | carrier `↥(nonnegOrthant K)` = `{x : Fin K → ℝ // ∀ k, 0 ≤ x k}` | FAITHFUL | reuses the `L04-D1` rendering of `{x : xₖ ≥ 0 ∀k}` |
| `≿` is a preference relation on `X` — complete + transitive (Lecture 1) | `(w : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the object the property is about; `WeakPreference` = `L01-D2` (refl + complete-on-distinct + trans), borne by the input's *type*, not an added premise; the definiens references only `≿` (`w.rel`), so completeness/transitivity are carried-but-unused |
| all bundles `x, y ∈ X` (universal, quantifiers implicit in the book) | `∀ x y : ↥(nonnegOrthant K)` | FAITHFUL | the definiens' universal over bundles, the standard reading of the book's implicit `x, y` |
| all scalars `t ≥ 0` (`t = 0` included) | `(t : ℝ) (ht : 0 ≤ t)` | FAITHFUL | the book's scalar range verbatim — exactly `t ≥ 0` (`t = 0` included), **not** `t > 0`, **not** all reals; the same `ht` feeds `scaleBundle` for both `tx`, `ty` |
| hypothesis `x ≿ y` | `w.rel x y` (antecedent of the definition body) | FAITHFUL | the book's antecedent, verbatim: the **weak** `≿` (`w.rel`), verified `≿` (not `≻`, not the figure caption's `∼`) against the rendered page |
| `tx = (t·x₁, …, t·x_K) ∈ X` — the scaled bundle lands in the orthant (`t ≥ 0` ⇒ `t·xₖ ≥ 0`; a **fact of the domain**, not a premise) | `scaleBundle t ht x : ↥(nonnegOrthant K)` (membership proved inside the helper from `0 ≤ t`, `x ∈ orthant`) | FAITHFUL | a faithful domain/well-definedness side condition, **not** a surfaced hypothesis; the helper's bound `0 ≤ t` is *fed by* the definition's own `ht`, so no bound beyond the book's `t ≥ 0` is imposed |
| — (definiens) — `∀ x y, ∀ t ≥ 0, x ≿ y → tx ≿ ty` | — (definition body) — `∀ x y t, 0 ≤ t → w.rel x y → w.rel (scaleBundle t ht x) (scaleBundle t ht y)` | FAITHFUL | the definiens verbatim: one-directional implication (no converse — **not** an iff), conclusion `tx ≿ ty` the **weak** `w.rel`; the book's "`x ≿ y` … for all `t ≥ 0`" rendered as curried `∀`/`→`, logically identical |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)`); the only arithmetic used is `ℝ`'s, on a bundle's codomain (`x.val k : ℝ`) and on the scalar `t : ℝ`. In particular **no** module/`•` instance on the carrier — the scalar multiple is computed in the ambient `Fin K → ℝ` and repackaged (`scaleBundle`).
- **Laundering:** this is a Definition — it has no conclusion to launder. The preference-relation laws (refl/complete/trans) are carried by the input's *type* (`WeakPreference`, `L01-D2`), not disguised as premises; the orthant-membership of `tx` is discharged **inside** `scaleBundle` as a domain fact, **not** surfaced as a premise; the implication is the definiens, not a proof obligation discharged elsewhere. **Sniff-test** (real-valued, so concrete witnesses, not `decide`; verified in scratch `HomotheticSniff.lean` on `K = 1`): the predicate is **satisfiable** — the linear preference `u(x) = x₀` is homothetic (`mul_le_mul_of_nonneg_left`), so the class is nonempty — and **discriminating** — the single-peaked preference `u(x) = -(x₀-1)²` is **not** homothetic (`x=(2) ∼ y=(0)` yet `2x=(4) ≺ 2y=(0)`), so the predicate is not trivially true for every `w`. Neither `False` nor vacuous.
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls surfaced for gate (a): (i) the scalar multiple `tx` rendered as the explicit coordinatewise `scaleBundle` helper (into the orthant subtype, orthant-membership discharged inside from `t ≥ 0`) rather than a Mathlib `•` — forced because the `Set`-subtype carrier is not a module; the membership is a *domain fact*, not a premise; (ii) both relations the weak `≿` (`w.rel`), verified against the rendered page — **not** the strict `≻`, and **not** the indifference `∼` of Figure 4.3's caption (the definition text is the `≿`-form); (iii) the implication **one-directional** (no converse / not an iff), scalar range exactly `t ≥ 0` (`t = 0` included, not `t > 0`); (iv) the bare definition carries **no** continuity/monotonicity/convexity/utility-representation — those are the following Claim's hypotheses, not this Definition's; (v) `K : ℕ` left free (no `K ≥ 1`), reusing the `L04-D1`/`L01-D2` renderings unchanged.

---

### `L04-C8` — `Rubinstein.Lecture04.exists_continuous_homogeneous_utility_representation`

- **Lean names:** `Rubinstein.Lecture04.exists_continuous_homogeneous_utility_representation`
  (principal). Reuses two unregistered internal devices: `IsContinuousOnOrthant` (`L04-C1`'s
  conclusion-vocabulary predicate: ε-δ continuity of `u : ℝ^K₊ → ℝ` w.r.t. the explicit
  Euclidean `d`) for "`u` is continuous", and `scaleBundle` (`L04-D14`'s helper: the
  coordinatewise `t·x`) for the degree-one-homogeneity conjunct — neither a book Definition,
  so both unregistered (CLAUDE.md §2.8).
- **Book:** Lecture 4 "Consumer Preferences", printed p. 57 (PDF p. 67), § "Special Classes of
  Preferences" → "Homothetic Preferences", the boxed **Claim** ("Any homothetic, continuous,
  and monotonic preferences on the commodity bundle space can be represented by a continuous
  utility function that is homogeneous of degree one"); standing setup on printed p. 48 (PDF
  p. 58). Stated as a boxed Claim, no book numbering. · **Type:** Claim. · **Statement:** every
  preference relation `≿` on the commodity space `ℝ^K₊` that is *homothetic*, *continuous*, and
  *monotonic* is represented by a *continuous, degree-one homogeneous* utility function — an
  existential conclusion (existence only, no uniqueness), one-directional.
- **Modeling:** commodity space `ℝ^K₊` = `↥(nonnegOrthant K)` (`L04-D1`), `≿` = `WeakPreference`
  (`L01-D2`); homotheticity = `w.IsHomothetic` (`L04-D14`), continuity = `w.IsContinuous`
  (`L04-D4`), monotonicity = `w.IsMonotone` (`L04-D1`, **plain**, not strong `L04-D2`); "`u`
  represents `≿`" = `Represents w u` (`L02-D1`); "`u` continuous" = `IsContinuousOnOrthant u`
  (reused from `L04-C1`, the explicit ε-δ metric continuity w.r.t. the same Euclidean
  `d = √(∑ₖ (yₖ-xₖ)²)`, **not** Mathlib's `Continuous`); "`u` homogeneous of degree one" =
  `u(tx) = t·u(x)` (the book's `u(tx) = tᵏ·u(x)` at `λ = 1`), with `tx = scaleBundle t ht x`
  (`L04-D14` helper). Strengthens `L04-C1` by the added homogeneity conjunct under the extra
  homotheticity hypothesis. Full rationale in the file docstring (§ "Continuous, degree-one
  homogeneous representation").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, p. 48) | `{K : ℕ}` (implicit, inferred from `w`) | FAITHFUL | the standing commodity count, a free datum; no `K ≥ 1` imposed — the Claim is true for **every** `K`: at `K = 0` the carrier is a single point where `IsMonotone` is *unsatisfiable* (its strict clause fires on the vacuous `∀ k : Fin 0` antecedent yet demands the impossible `w.Strict p p`), so the theorem is vacuously true there; for `K ≥ 1` it is the book's genuine content. Leaving `K` free is a faithful *generalization* containing the book's claim (matches `L04-D1`–`L04-D4`, `L04-D14`, `L04-C1`); adding `K ≥ 1` would be an unnecessary hypothesis |
| commodity space `X = ℝ^K₊`, nonneg orthant of `ℝ^K` (setup, p. 48) | carrier `↥(nonnegOrthant K)` | FAITHFUL | reuses the `L04-D1` rendering of `{x : xₖ ≥ 0 ∀k}` |
| `≿` is a preference relation on `X` — complete + transitive (Lecture 1) | `(w : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the object studied; `WeakPreference` = `L01-D2` (refl + complete-on-distinct + trans), the audited faithful rendering of a Rubinstein preference relation — borne by the input's *type*, not an added premise |
| `≿` is **homothetic** (p. 57) | `(hhom : w.IsHomothetic)` | FAITHFUL | the Claim's first "if …" input; `IsHomothetic` = `L04-D14` (`∀ x y t ≥ 0, x ≿ y → tx ≿ ty`) |
| `≿` is **continuous** (p. 49–50) | `(hcont : w.IsContinuous)` | FAITHFUL | the Claim's second "if …" input; `IsContinuous` = `L04-D4`, the Lecture-4 single-`ε` ε-ball continuity |
| `≿` is **monotonic** (p. 57) | `(hmono : w.IsMonotone)` | FAITHFUL | the Claim's third "if …" input; `IsMonotone` = `L04-D1`, **plain** monotonicity (**not** strong `L04-D2`) — the book writes "monotonic", not strengthened; plain monotonicity is genuinely sufficient (existence of the indifferent diagonal point uses the weak clause, its uniqueness the strict clause), so strengthening to strong would be a §2.5 red-line violation |
| — (conclusion) — represented by **some** utility function `u` (`∃ u`) that (1) represents `≿`, (2) is continuous, (3) is homogeneous of degree one | `∃ u : ↥(nonnegOrthant K) → ℝ, Represents w u ∧ IsContinuousOnOrthant u ∧ ∀ x t (ht : 0 ≤ t), u (scaleBundle t ht x) = t * u x` | FAITHFUL | the conclusion (to be proven), **not** a premise: existence of a witness `u` bundling `Represents w u` (`L02-D1`: `∀ x y, x ≿ y ↔ u x ≥ u y`), `IsContinuousOnOrthant u` (ε-δ continuity of `u` w.r.t. the standard Euclidean `d`, reused from `L04-C1`), and degree-one homogeneity `u(tx) = t·u(x)` over exactly the book's `t ≥ 0` (`(t : ℝ) (ht : 0 ≤ t)`, matching the homotheticity quantifier), `tx = scaleBundle t ht x`. Existence only, no uniqueness |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)`); the only orders/metrics/arithmetic used live on `ℝ` — a bundle's codomain (`x.val k : ℝ`), the utility values `u x : ℝ`, the distance/`ε`/`δ` and the scalar `t : ℝ`. In particular **no** `[MetricSpace]`/`[TopologicalSpace]` on the carrier (the explicit Euclidean `d` and the explicit ε-δ `IsContinuousOnOrthant` avoid it) and **no** module/`•` instance (the scalar multiple is the ambient-space `scaleBundle` repackaging).
- **Laundering:** the existence of a continuous, degree-one homogeneous representing `u` — the thing to be *proven* — sits entirely in the **conclusion** (`∃ u, …`), not among the hypotheses. The three conjuncts (`Represents`, continuity, homogeneity) are all inside the existential; the `scaleBundle`'s `0 ≤ t` bound in the homogeneity conjunct is *fed by* the conclusion's own `∀ t (ht : 0 ≤ t)`, a domain fact, not a smuggled premise. The only hypotheses are the preference `w` (data) and its being homothetic/continuous/monotone — the book's genuine "if …" inputs. Nothing determined-by-the-setup is disguised as a premise. **Sniff-test** (real-valued, so a concrete satisfiability witness, not `decide`; verified in scratch `SniffL04C8.lean` on `K = 1`): the three hypotheses are **jointly satisfiable** — the linear preference `u(x) = x₀` is simultaneously homothetic (`mul_le_mul_of_nonneg_left`), continuous (ε = ½·(a₀−b₀) works, `d` = `|·−·|` for `K = 1`), and monotone — so the statement is **not vacuous**; and the statement is **not false** — its conclusion holds for that witness (`u = x₀` represents it, is continuous, and satisfies `u(tx) = t·u(x)`). Neither `False` nor vacuous.
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls surfaced for gate (a): (i) monotonicity is the **plain** `IsMonotone` (`L04-D1`), **not** strong (`L04-D2`) — the book writes "monotonic" and plain is genuinely sufficient (do not strengthen, §2.5 red line); (ii) "`u` continuous" reuses `L04-C1`'s explicit ε-δ predicate `IsContinuousOnOrthant` (same explicit Euclidean `d`, no `[MetricSpace]` on the carrier), consistent with `L04-C1` whose witness this Claim's proof reuses; (iii) "homogeneous of degree one" is `u(tx) = t·u(x)` (the book's `tᵏ` at `λ = 1`), quantified over exactly `t ≥ 0` with the `scaleBundle` helper (carrier not a module), in the **conclusion**; (iv) `K : ℕ` left free (no `K ≥ 1`) — the Claim is true for all `K`, vacuously at `K = 0`; (v) reuses `Represents` (`L02-D1`), `IsHomothetic` (`L04-D14`), `IsContinuous` (`L04-D4`), `IsMonotone` (`L04-D1`) unchanged.

---

### `L04-D15` — `Rubinstein.Lecture01.WeakPreference.IsQuasiLinear`

- **Lean names:** `Rubinstein.Lecture01.WeakPreference.IsQuasiLinear` (principal),
  `Rubinstein.Lecture04.shiftFirst` (internal shared-vocabulary helper: the **ambient**
  first-coordinate shift *tuple* `x + εe₁` = `(x₁ + ε, x₂, …, x_K) : Fin K → ℝ`, total in
  `ε` and therefore not orthant-valued), `Rubinstein.Lecture04.addToFirst` (its
  nonnegative-shift bundling, used by the Lemma / Claim machinery of this file). Neither
  helper is a book Definition, so both are unregistered — modeling devices mirroring
  `scaleBundle` (`L04-D14`), per CLAUDE.md §2.8.
  **Mathlib reuse search (§2.1, §7 red line 7), recorded — `Function.update` *does* render
  this shift:** the "one coordinate differs" primitive Mathlib carries is `Function.update`,
  and it expresses the commodity-1 shift at a **free** `K`, with no `NeZero K` and no added
  instance of any kind: for `h : 0 < K`,
  `shiftFirst ε x = Function.update x.val ⟨0, h⟩ (x.val ⟨0, h⟩ + ε)`; at `K = 0` there is no
  coordinate to shift at all. **Nothing is declared Mathlib-absent here.** That equation is a
  **recorded correspondence, not a declaration** — it is stated, with the reuse search, in the
  `shiftFirst` § "Mathlib reuse" section docstring of `QuasiLinear.lean`, and the compiling
  artifacts behind it were produced independently by each stage of this item's audit gate,
  whose provenance is the tracked slice `ledger/audit-log/Lecture04.md`, entries
  `2026-08-03 — AUDIT-FINDINGS` and `2026-08-03 — AUDIT-VERDICT of L04-D15 / L04-D15-book /
  L04-D16` on the `F1 REUSE-WARRANT-CONTRADICTED` leg.
  **What warrants the helper — and it is not that equation:** (i) it is *named statement
  vocabulary* for the book's own operation `x + εe₁` (§2.2, mirroring `scaleBundle`,
  `L04-D14`), with `addToFirst` adding the orthant repackaging — an element of
  `↥(nonnegOrthant K)` carrying its membership proof — for which the ambient
  `Function.update x.val … : Fin K → ℝ` has no counterpart; and (ii) presentation: the `Nat`
  test `k.val = 0` needs no index term and **no case split on `0 < K`**, so one formula serves
  every `K` (`K = 0` included) and unfolds in one step, where the alternative must produce an
  index — either a `0 < K` proof (costing no instance) or, for the **numeral** `(0 : Fin K)`,
  an `OfNat (Fin K) 0` instance that `Fin K` carries only under a `NeZero K` this entry
  deliberately refuses (`K` free, `K = 0` admitted; §7 red line 6). Neither is a mathematical
  difference — the two denote the same tuple — so this entry's registered Definition has the
  same content either way and no row of the table below turns on the choice.
  **Withdrawn, recorded rather than quietly dropped:** an earlier version of this bullet,
  and of that section docstring, said `Function.update` **cannot** render `shiftFirst` at a
  free `K`; the equation above refutes it, and the claim is withdrawn. Provenance: the
  tracked audit-log slice `ledger/audit-log/Lecture04.md`, entry `2026-08-03 —
  AUDIT-VERDICT of L04-D15 / L04-D15-book / L04-D16`, finding
  `F1 REUSE-WARRANT-CONTRADICTED`.
- **Book:** Lecture 4 "Consumer Preferences", printed p. 58 (PDF p. 68), § "Special Classes
  of Preferences" → "Quasi-Linear Preferences" (Figure 4.4); standing setup on printed p. 48
  (PDF p. 58). Stated in prose, no book numbering. Our own copy — the 2025 printing — prints the sentence with
  the `ε`-range clause missing ("… where `e₁ = (1, 0, …, 0)` and ε."); the clause is carried
  intact by the printing our file descends from — the **2020 printing** (sha256
  `fe3ee9fd…`), printed p. 55: "… `(y + εe₁)` **(where `e₁ = (1, 0, …, 0)` and ε is a real
  number (see fig. 4.4).**" ·
  **Type:** Definition — the book's p. 58 Definition. The 2025 printing's damaged sentence is
  kept **verbatim and untouched** as the separate record **`L04-D15-book`** (`BOOK-ISSUE`,
  never `DONE`), so that recovering the clause never erases the fact that the edition this
  project formalizes is damaged at that spot (owner ruling 2026-07-30, half 2). ·
  **Statement:** a preference relation `≿` on the commodity space `ℝ^K₊` is *quasi-linear in
  commodity 1* iff, for all bundles `x, y` and all **real** `ε` for which both shifted
  bundles stay in `ℝ^K₊`, `x ≿ y` implies `(x + εe₁) ≿ (y + εe₁)` — a one-way implication as
  printed, both relations the weak `≿`, `x + εe₁` adding `ε` to the first coordinate only.
- **Modeling:** the signed shift is a **partial** operation on `ℝ^K₊`, so the shifted tuple
  `shiftFirst ε x` is formed in the ambient space and repackaged under two explicit
  orthant-membership arguments (the domain guard, rowed below); full rationale — the printing
  evidence, the guard, and the two-way consequence — is in the `IsQuasiLinear` docstring and
  in § "The `ε` range" of the `QuasiLinear.lean` file docstring, and is not restated here.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, p. 48) | `{K : ℕ}` (implicit, inferred from `w`) | FAITHFUL | the standing commodity count, a free datum; no `K ≥ 1` imposed — a Definition has no conclusion to weaken, so staying `K`-general is faithful (matches `L04-D1`–`L04-D14`) |
| commodity space `X = ℝ^K₊`, nonneg orthant of `ℝ^K` (setup, p. 48) | carrier `↥(nonnegOrthant K)` = `{x : Fin K → ℝ // ∀ k, 0 ≤ x k}` | FAITHFUL | reuses the `L04-D1` rendering of `{x : xₖ ≥ 0 ∀k}` |
| `≿` is a preference relation on `X` — complete + transitive (Lecture 1) | `(w : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the object the property is about; `WeakPreference` = `L01-D2` (refl + complete-on-distinct + trans), borne by the input's *type*, not an added premise; the definiens references only `≿` (`w.rel`), so completeness/transitivity are carried-but-unused |
| all bundles `x, y ∈ X` (universal, quantifiers implicit in the book) | `∀ x y : ↥(nonnegOrthant K)` | FAITHFUL | the definiens' universal over bundles, the standard reading of the book's implicit `x, y` |
| **the `ε`-range clause, transcribed from both printings.** **2020 printing** (sha256 `fe3ee9fd…`), **printed p. 55** — the printing our file descends from — verbatim: "… `(y + εe₁)` **(where `e₁ = (1, 0, …, 0)` and ε is a real number (see fig. 4.4).**" · **our own copy — the 2025 printing — printed p. 58**, verbatim: "… where `e₁ = (1, 0, …, 0)` **and ε.**" — the clause is gone and the sentence ends mid-clause. (Superseded: the 2005 first edition, sha256 `d464dd80…`, printed p. 47, prints the earlier "… (where `e₁ = (1, 0, …, 0)` and ε > 0). (See fig. 4.4.)", which the 2018/2020 revision replaced.) | `(ε : ℝ)` — unrestricted | FAITHFUL | **box 1 — the book prints this range.** Under the owner's ruling of **2026-07-30** (*"An earlier, intact printing is a legitimate source for box 1 … a row so grounded is FAITHFUL — not a completion of ours"*, with half 2: *"the 2025 printing's defect is recorded anyway, and separately"*) the recovered clause **is** book text, and it reads *"ε is a real number"* — exactly the binder registered here. **Which printing supplies the recovery is decided by descent, not by headcount:** our file and the 2020 printing carry the identical TeX fingerprint (`Creator: BaKoMa TeX 11.40 27711P1748/166517659`, `Producer: Ariel Rubinstein`) where the 2015-and-earlier files come from an entirely different toolchain, and our sentence is the 2020 sentence minus the opening "`(`" and the run "is a real number (see fig. 4.4)" — so the run our page lost is the 2020 clause, not the first edition's `ε > 0`. On content this is the delegated-debate verdict of record, 2026-07-30 (`STATUS.md`): *"the quasi-linearity range is TWO-WAY. The 2026-07-28 one-way ruling is REVERSED ON CONTENT."* **This row replaces the earlier `DRIFT` filing of the narrowed binder `(ε : ℝ) (hε : 0 ≤ ε)`: that drift is repaired by widening the signature, not re-labelled.** The widening is not cosmetic — the capped-numeraire preference `x ≿ y ↔ min(y₁,1) ≤ min(x₁,1)` satisfies the old `ε ≥ 0` rendering and **fails** this one (at `x = (1)`, `y = (2)`, `ε = −1` both capped values are `1`, both shifted bundles `(0)` and `(1)` lie in `ℝ^K₊`, and `(0) ⋡ (1)`), so the registered class is now strictly smaller and is the book's. Over the signed range the printed "implies" also runs backwards (apply it at the shifted bundles with `−ε`), so the notion is a two-way translation invariance — a consequence of the printed sentence, not an addition to it. Both facts are stated here in full — the witness, the point, the shift — so this row is re-derivable from itself without any external artifact. **Filing standard:** this is the single row carrying the range (S1) and its Book cell transcribes both printings in the fixed order (S2), per the ε-range filing standard of the 2026-08-02 delegated panel (`STATUS.md`); **no figure text enters this cell** — the `(see fig. 4.4)` inside the quotation is part of the quoted sentence. **One bound on this warrant, recorded rather than hidden:** a **2024** build exists — announced by the author and never seen by anyone here — sitting between the 2020 printing and ours behind the author's registration gate, which no agent may bypass (`STATUS.md`). Were that build to have changed the clause again, this recovery would have to be redone; nothing else in this row depends on it. |
| — (no book premise: the book states no membership condition; it applies `≿` to `x + εe₁` and `y + εe₁`, which presupposes both are bundles of `X`) | `(hx : shiftFirst ε x ∈ nonnegOrthant K) (hy : shiftFirst ε y ∈ nonnegOrthant K)` — and the conclusion's two bundles `⟨shiftFirst ε x, hx⟩`, `⟨shiftFirst ε y, hy⟩` | LEAN-ONLY | **box 2 — a partial operation, and nothing else.** Over the book's signed range `x + εe₁` is **partial** on `X = ℝ^K₊` (for `ε < −x₁` it has a negative first coordinate and is no bundle), while `≿` is a relation on `X`. Without these two arguments there is no term of type `↥(nonnegOrthant K)` to apply `w.rel` to, so the conclusion **does not elaborate** — box 2's own named case ("partial functions"). **No mathematical content changes:** the guard asserts nothing about `≿`; it restricts the universal exactly to the triples `(x, y, ε)` at which the printed conclusion denotes, which is the only place the printed sentence can assert anything. Box 3 is not reachable — its test ("without it the theorem is false or vacuous") presupposes a statement, and without the guard there is none — and box 1 is refused deliberately: the Book cell transcribes no membership sentence, and the *no book-absent FAITHFUL binder* law bars a binder row with no book text. The guard is **not** vacuous: at `ε = −1`, `x = (1)`, `y = (2)` on `K = 1` both memberships hold, so negative-`ε` instances genuinely fire at `ε = −1`, `x = (1)`, `y = (2)` on `K = 1` the shifted tuples are `(0)` and `(1)`, both in `ℝ¹₊`; and for `ε ≥ 0` both hold automatically. |
| hypothesis `x ≿ y` | `w.rel x y` (antecedent of the definition body) | FAITHFUL | the book's antecedent, verbatim: the **weak** `≿` (`w.rel`), verified `≿` (not the strict `≻` of Figure 4.4's caption) against the rendered page |
| — (definiens: the connective and the two relations) — "… if `x ≿ y` **implies** `(x + εe₁) ≿ (y + εe₁)`" (printed p. 58, verbatim; identical in the 2020 and 2005 printings) | — (definition body, under the binders rowed above) — `w.rel x y → w.rel ⟨shiftFirst ε x, hx⟩ ⟨shiftFirst ε y, hy⟩` | FAITHFUL | **box 1** — the printed **connective and relations** are rendered verbatim: p. 58 prints "`x ≿ y` **implies** …", one-directional (no converse — **not** an iff), antecedent and conclusion both the **weak** `w.rel` (verified against the rendered page — not the strict `≻` of Figure 4.4's caption), the book's "`x ≿ y` implies …" curried as `∀`/`→`, logically identical. So this Book cell **does** transcribe book text; and a `— (definiens) —` row is not a binder or instance row, so the *no book-absent FAITHFUL binder* law does not reach it. **The `ε` range and the domain guard are not part of this row** — each is a separate proposition, rowed once above, and this Lean cell is deliberately written *under* the `∀ x y ε hx hy` binders so that each is classified exactly once in this table |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)`); the only arithmetic used is `ℝ`'s, on a bundle's codomain (`x.val k : ℝ`) and on the shift `ε : ℝ`. In particular **no** module/`•` instance on the carrier — the shift is computed in the ambient `Fin K → ℝ` (`shiftFirst`) and repackaged.
- **Laundering:** this is a Definition — it has no conclusion to launder. The preference-relation laws (refl/complete/trans) are carried by the input's *type* (`WeakPreference`, `L01-D2`), not disguised as premises; the orthant-membership of the two shifted bundles is a **domain guard** rowed and classified above (box 2), never presented as a book premise and never widening what the definition asserts; the implication is the definiens, not a proof obligation discharged elsewhere. **Sniff-test** (real-valued, so concrete witnesses, not `decide`; re-run for this re-file on `K = 1`): the registered predicate is **satisfiable** — the linear numeraire preference `x ≿ y ↔ y₁ ≤ x₁` is a genuine `WeakPreference` that satisfies it — and **discriminating** — the capped-numeraire preference `x ≿ y ↔ min(y₁,1) ≤ min(x₁,1)` does **not**, so the predicate is not trivially true for every `w`; the same witness satisfies the pre-repair `ε ≥ 0` rendering, so the widening is a real narrowing of the class and not a re-spelling. The **domain guard is non-vacuous**: the negative shift `ε = −1` at `x = (1)`, `y = (2)` satisfies both memberships, so the widened quantifier is inhabited where it matters. Neither `False` nor vacuous. Every witness named in this entry is stated in full where it is used, so the entry stands on its own text.
- **Verdict:** one **LEAN-ONLY** row — the two orthant-membership arguments on the shifted bundles (box 2: over the book's signed range the shift is a partial operation on `ℝ^K₊`, so without them the printed conclusion does not elaborate; no mathematical content changes). Every other row **FAITHFUL**; **no DRIFT, no BOOK-ISSUE on this entry** — the earlier DRIFT on the narrowed `ε` binder is repaired in the signature, and the 2025 printing's damaged sentence is recorded separately, verbatim and untouched, as **`L04-D15-book`** (owner ruling 2026-07-30, half 2). Design calls of record: (i) **the `ε` range is the book's**, recovered from the printing our file descends from and rendered unrestricted, never a completion of ours; (ii) the shift `x + εe₁` is rendered as the ambient tuple `shiftFirst ε x` repackaged under the explicit domain guard — the honest shape of a partial operation on a `Set`-subtype carrier, and the reason the guard is rowed rather than hidden inside a helper; (iii) both relations the weak `≿` (`w.rel`), verified against the rendered page — **not** the strict `≻` of Figure 4.4's caption; (iv) the implication **one-directional** as printed (no converse / not an iff) — note that over the signed range the one-way connective *yields* the converse, so the notion is two-way while the printed connective stays "implies", and the predicate coincides with the translation-*iff* on nonnegative shifts under which the same condition is rendered locally for `PS4-P2`; (v) the bare definition carries **no** continuity/monotonicity/strong-monotonicity/utility-representation — those are the following Claim's (`L04-C9`) hypotheses, not this Definition's; (vi) `K : ℕ` left free (no `K ≥ 1`), reusing the `L04-D1`/`L01-D2` renderings unchanged. **Recorded divergence, never a ground — Figure 4.4:** the rendered sentence's two relations are both the **weak** `≿` while the figure's in-panel annotation is the **strict** `x ≻ y ⇒ x' ≻ y'` — a different sentence; the figure carries no weight in this entry in either direction, a printed figure never being book text a `Book hypothesis` cell transcribes (delegated panel verdict of 2026-08-02, `STATUS.md`).

---

### `L04-D15-book` — (no Lean declaration: the sentence as printed determines no predicate)

- **Lean names:** none, and that is the record's content. **As our own copy prints it** the
  sentence leaves the quantifier range of `ε` blank, so *that* sentence determines no
  proposition to declare, and a declaration attached here could only be produced by filling
  the blank — the silent fix `CLAUDE.md` §2.5 / §7 red line 5 forbid. The author's clause is
  **not** withheld: it is recovered from the printing our file descends from and rendered by
  the paired entry **`L04-D15`**, so this record's `none` is about the ink on our page, never
  about the availability of the content. This is `_format.md`'s **unrenderable book-literal
  record** form — the heading carries that spec's fixed string verbatim, as amended by the
  owner-delegated panel verdict of **2026-07-30** ("whether the unrenderable book-literal
  record form stands"; the earlier string, *"the printed sentence is unrenderable"*, is
  retired and this heading is re-filed to the amended one). The spec's own first trigger, "a
  blank quantifier range", is exactly this record's situation; the table's *Lean* cell reads
  `none`, and the Reason states what is missing and how that was established.
- **Book:** Lecture 4 "Consumer Preferences", printed p. 58 (PDF p. 68), § "Special Classes
  of Preferences" → "Quasi-Linear Preferences" (Figure 4.4); standing setup on printed p. 48
  (PDF p. 58). · **Type:** Definition — **the record of our 2025 printing's damaged
  sentence**, registered verbatim and untouched, paired with `L04-D15` (the book's Definition
  as rendered). It stands under the owner's ruling of **2026-07-30**, half 2: *"the 2025
  printing's defect is recorded anyway, and separately."* · **Statement:** the printed
  sentence, quoted exactly as it stands in the 2025 revised edition (weak `≿` in both places,
  verified on a 1200-dpi render; `pdftotext` renders both glyphs as `%`):

  > A preference is quasi-linear in commodity 1 (referred to as the "numeraire") if `x ≿ y`
  > implies `(x + εe₁) ≿ (y + εe₁)` where `e₁ = (1, 0, …, 0)` and ε.

- **Modeling:** none — nothing is modeled here. This record exists so that the rendering in
  `L04-D15` can never be mistaken for what *our* copy prints, and so that recovering the lost
  clause from another printing does not quietly erase the damage in the edition this project
  formalizes: both facts stay on the record — what the author wrote, and what our copy prints.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| — (definiens as our copy prints it) — "… `x ≿ y` implies `(x + εe₁) ≿ (y + εe₁)` where `e₁ = (1, 0, …, 0)` **and ε.**" (printed p. 58, verbatim; the sentence ends at "ε." with the range clause gone) | `none` | BOOK-ISSUE | **box 3 — and the defect is *this printing's*, not the author's sentence.** **What is missing:** the quantifier **range of `ε`** — our page's sentence ends "and ε." — so *as our copy prints it* it fixes no range and hence no predicate; that, and only that, is why the Lean cell is `none`. **What is no longer claimed here, and was before this re-file:** that the sentence is unrenderable *in principle*. It is not. The clause is carried intact by the **2020 printing** our file descends from (printed p. 55: "… `(y + εe₁)` **(where `e₁ = (1, 0, …, 0)` and ε is a real number (see fig. 4.4).**"), that signed reading **elaborates** in Lean (with the orthant membership of the two shifted bundles carried as an explicit domain proviso), and under the owner's ruling of **2026-07-30** the recovered clause **is** book text. The book's Definition is therefore rendered — in the paired entry **`L04-D15`** — and nothing is withheld here. **Why this record still stands:** that same ruling's half 2: recovering the content does not erase the damage in the edition this project formalizes. **How the defect was established** — a direct diff of the two printings, both downloaded and transcribed for this re-file: our 2025 p. 58 sentence is the 2020 p. 55 sentence minus the opening "`(`" and the run "is a real number (see fig. 4.4)", and descent is fixed by the identical TeX fingerprint (`Creator: BaKoMa TeX 11.40 27711P1748/166517659`, `Producer: Ariel Rubinstein`), which the 2015-and-earlier files do not carry. Corroborations needing no second printing: a **600-dpi render of printed p. 58** shows the sentence ending at "ε." with the grammar incomplete (both relations the **weak** `≿`, confirmed at 1200 dpi), and the **sibling definition one page earlier**, printed p. 57, carries exactly the clause shape p. 58 lacks — "The preferences ≿ are homothetic if `x ≿ y` implies that `tx ≿ ty` **for all t ≥ 0 (see fig. 4.3)**". (The publisher's posted **first edition**, printed p. 47, prints an *earlier* version of the clause — "and ε > 0). (See fig. 4.4.)" — replaced by the 2018/2020 revision, so it corroborates that a clause belongs there without supplying the one our page lost.) **Two corroborations withdrawn (recorded, not quietly dropped):** an earlier version of this cell also cited a `pdftotext -bbox` xMax measurement and the absence of any "fig. 4.4" cross-reference in the 2025 text. Neither carries force and both are withdrawn — the "ε." line is *paragraph-final*, so a short xMax is expected; and re-counting gives "fig. 4.5" = 0 as well, with Figure 4.5 present and never truncated, so a zero count is not evidence of a deletion. **On box 3's artifact requirement, stated plainly rather than stretched:** §2.8 asks a box-3 row for a *compiling counterexample*, and against a blank there can be none — a blank is not a false sentence. What this record holds instead is the **printing diff** above plus a compiling **separating witness** that the blank is not harmless: the capped-numeraire preference `x ≿ y ↔ min(y₁,1) ≤ min(x₁,1)` satisfies the `ε ≥ 0` completion yet fails the recovered signed clause (at `x = (1)`, `y = (2)`, `ε = −1` both capped values are `1`, both shifted bundles lie in `ℝ^K₊`, and `(0) ⋡ (1)`), so different completions define **strictly different** classes. That mismatch between box 3's mandated artifact form and this defect type stands recorded as open in `STATUS.md`; it is not resolved here. Artifact provenance: the tracked audit-log slice `ledger/audit-log/Lecture04.md`. **Paired entry:** **`L04-D15`** (`Rubinstein.Lecture01.WeakPreference.IsQuasiLinear`), which renders the recovered clause as the **unrestricted** binder `(ε : ℝ)` — box 1, **FAITHFUL**. (That entry once registered the *narrowed* binder `(ε : ℝ) (hε : 0 ≤ ε)` and rowed it **DRIFT** against the recovered clause; commit **`f686418`** repaired that drift by **widening the signature**, not by re-labelling the row, so `L04-D15` now carries no DRIFT and its own Verdict records none.) **Disposition:** this record stays verbatim and untouched and is **never `DONE`**. |

- **Instances:** none (there is no declaration).
- **Laundering:** nothing is laundered — this record adds no condition to the printed
  sentence and supplies nothing it lacks. Its whole function is to keep our own printing's
  damaged sentence visible as such, so that the recovered clause rendered by `L04-D15` is
  never attributed to the page in front of us.
- **Verdict:** one **BOOK-ISSUE** row (our 2025 printing's definiens, damaged as printed),
  paired with **`L04-D15`**, which renders the recovered clause as the **unrestricted**
  binder `(ε : ℝ)` (box 1, **FAITHFUL**) and itself carries **no DRIFT** — the earlier
  narrowed `ε ≥ 0` binder was repaired by widening that signature, not re-labelled. This
  record is **never `DONE`**.

---

### `L04-L1` — `Rubinstein.Lecture04.exists_numeraireValue_indiff`

- **Lean names:** `Rubinstein.Lecture04.exists_numeraireValue_indiff` (principal). Supporting
  vocabulary (all unregistered as Definitions — the book states none of them as a Definition,
  CLAUDE.md §2.8):
  `Rubinstein.Lecture01.WeakPreference.IsStronglyMonotoneComm1` (the **reader-supplied
  formalization of an undefined book term** "strongly monotonic in commodity 1" — see flag B
  and the `hsm1` row; a named first-class `def` because `L04-C9` reuses it, but **not** a book
  Definition, so no own `L04-Dxx` entry);
  `Rubinstein.Lecture04.zeroFirst` (the bundle `(0, x₂, …, x_K)` — numeraire zeroed) and
  `Rubinstein.Lecture04.firstAxisPoint` (the bundle `(v, 0, …, 0) = v·e₁` on the first
  commodity axis) — statement-vocabulary helpers mirroring `addToFirst` (`L04-D15`).
- **Book:** Lecture 4 "Consumer Preferences", printed p. 59 (PDF p. 69), the prose **Lemma**
  stated just before the quasi-linear-representation Claim (`L04-C9`), no book numbering.
  Standing setup on printed p. 48. · **Type:** Lemma. · **Statement:** for a preference
  relation `≿` on `ℝ^K₊` that is monotonic, continuous, quasi-linear, and strongly monotonic
  in commodity 1, every tail `(x₂, …, x_K)` admits a value `v ≥ 0` with
  `(0, x₂, …, x_K) ∼ (v, 0, …, 0)` — pure existence (no uniqueness), the relation indifference.
- **Modeling:** commodity space `ℝ^K₊` = `↥(nonnegOrthant K)` (`L04-D1`), `≿` = `WeakPreference`
  (`L01-D2`), `∼` = `WeakPreference.Indiff` (`L01`) — reused unchanged. "for every
  `(x₂, …, x_K)`" is `∀ x : ↥(nonnegOrthant K)` with the numeraire discarded by `zeroFirst x`
  = `(0, x₂, …, x_K)` (so the `∀` ranges over exactly the book's tails, `x₁` redundant — no
  domain side condition); the axis point `(v, 0, …, 0)` is `firstAxisPoint v hv`. The full
  rationale (scope flag A, term flag B, `v ≥ 0` flag D, no-uniqueness flag E) lives in the
  code docstring (§ "The Lemma supporting the quasi-linear representation" and § "Strong
  monotonicity in commodity 1").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, p. 48; a numeraire "commodity 1" presupposes `K ≥ 1`) | `{K : ℕ}` (implicit, inferred from `w`) | FAITHFUL | the commodity count, a free datum; **no `K ≥ 1`** imposed — the statement holds for every `K` (degenerately at `K = 0`, a one-point orthant), so dropping `K ≥ 1` is a faithful *generalization*, not a strengthening; matches `L04-D1`–`L04-D15` |
| commodity space `X = ℝ^K₊` (setup, p. 48) | carrier `↥(nonnegOrthant K)` = `{x : Fin K → ℝ // ∀ k, 0 ≤ x k}` | FAITHFUL | reuses the `L04-D1` rendering |
| `≿` is a preference relation on `X` — complete + transitive (Lecture 1) | `(w : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the object studied; `WeakPreference` = `L01-D2` (refl + complete-on-distinct + trans), the caller's free datum (which preference) |
| `≿` is **monotonic** | `(hmono : w.IsMonotone)` | FAITHFUL | the book's "monotonic" — **plain** monotonicity (`L04-D1`), **not** strong (`L04-D2`). Do not strengthen (§2.5) |
| `≿` is **continuous** | `(hcont : w.IsContinuous)` | FAITHFUL | the book's "continuous" — `L04-D4` (single-`ε` open-ball form, explicit Euclidean `d`), reused unchanged |
| `≿` is **quasi-linear** (in commodity 1) | `(hql : w.IsQuasiLinear)` | FAITHFUL | the book's "quasi-linear" — `L04-D15`, reused unchanged (mild flag C: the section's sole notion is quasi-linear *in commodity 1*, resolved at the extractor's gate) |
| `≿` is **strongly monotonic in commodity 1** (a term the book **uses but never defines**) | `(hsm1 : w.IsStronglyMonotoneComm1)` — `∀ x, ∀ ε > 0, (x + εe₁) ≻ x` | FAITHFUL | a genuine listed hypothesis of the Lemma, rendered by the **reader-supplied** predicate inferred from the proof's case (ii) (`(x*₁,0) ≿ (0,m) ⟹ (x*₁+1,0) ≻ (0,m)`). The *presence* of the hypothesis is faithful (the book lists it); its *content* is an inferred formalization of an **undefined book term** (flag B) — **disclosed, not silent**, and surfaced for gate (a). Reuses `addToFirst`; `ε > 0` (strict) is essential. Modeling note → code docstring |
| — (conclusion) — for every tail there is `v` with `v ≥ 0` (well-formedness of `(v,0,…,0) ∈ ℝ^K₊`) and `(0, x₂,…,x_K) ∼ (v, 0,…,0)` | `∀ x, ∃ v : ℝ, ∃ hv : 0 ≤ v, w.Indiff (zeroFirst x) (firstAxisPoint v hv)` | FAITHFUL | the conclusion (to be proven), **not** a premise: pure **existence** of `v` (extractor flag E — **no uniqueness**; derivable but not the stated conclusion, so not added), `v ≥ 0` an in-existential **well-formedness** witness (flag D — `(v,0,…,0)` is a bundle only for `v ≥ 0`; `firstAxisPoint` needs `hv` to be built at all), relation **indifference** `∼` (verified `∼`, not `≻`/`≿`) |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)`).
- **Laundering:** the existence of the numeraire value `v` — the thing to be *proven* — sits entirely in the **conclusion** (`∀ x, ∃ v, …`), not among the hypotheses. The four hypotheses `IsMonotone`/`IsContinuous`/`IsQuasiLinear`/`IsStronglyMonotoneComm1` are the book's genuine "if …" inputs (which preference the caller studies and which properties it has), none determined-by-the-setup; the `hv : 0 ≤ v` inside the existential is *fed by* the conclusion's own witness (a domain fact of `(v,0,…,0)`), not a smuggled premise; the preference laws are borne by `w`'s type. Nothing laundered. **Sniff-test** (real-valued, so a concrete satisfiability witness, not `decide`; verified in scratch `SniffL04L1.lean` on `K = 1`): the four hypotheses are **jointly satisfiable** — the linear preference `u(x) = x₀` (`x ≿ y ↔ x₀ ≥ y₀`) is simultaneously monotonic, continuous (`ε = ½·(a₀−b₀)`, `d = |·−·|` at `K = 1`), quasi-linear, and strongly monotonic in commodity 1 — so the statement is **not vacuous**; and the statement is **not false** — its conclusion holds for that witness (every zero-numeraire bundle `(0)` is indifferent to `(0,…,0)`, i.e. `v = 0`). Neither `False` nor vacuous.
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls surfaced for gate (a): **(A) SCOPE** — the book **states the Lemma for general `K`** but proves only `K = 2` ("The proof is given for `K = 2`. The general proof is left to the problem set."); we register the **general-`K` statement** (the Lemma *as stated*), since narrowing to `K = 2` would drop the generality the book claims (§2.5, §6.1) and the `K = 2` restriction is an explicit *proof*-scope remark, not a statement-scope one. Durable consequence (a book fact, not our proof-status): the book hands over only a `K = 2` argument and leaves the general case to its problem set, so the prover is **not** spoon-fed the general proof — this bears on proof difficulty, **not** on the faithful statement. **(B) TERM** — "strongly monotonic in commodity 1" is a book term **never formally defined**; `IsStronglyMonotoneComm1` (`∀ x, ∀ ε > 0, (x + εe₁) ≻ x`) is the **reader-supplied formalization** inferred from the proof's case (ii), unregistered as a Definition. **(D) `v ≥ 0`** is in-existential well-formedness, not a strengthening. **(E) NO uniqueness** — existence only, matching the book's conclusion. Reuses `IsMonotone`/`IsContinuous`/`IsQuasiLinear`/`WeakPreference.Indiff` unchanged; `K` left free.

---

### `L04-C9` — `Rubinstein.Lecture04.exists_quasiLinear_utility_representation`

- **Lean names:** `Rubinstein.Lecture04.exists_quasiLinear_utility_representation` (principal).
  Supporting vocabulary (unregistered as a Definition — not a book Definition, CLAUDE.md §2.8):
  `Rubinstein.Lecture04.firstCoord` (the **numeraire amount** `x₁` of a bundle — the scalar
  companion to `zeroFirst`, `= ∑ k, if k.val = 0 then x.val k else 0`, `K`-general, = `x.val ⟨0,_⟩`
  for `K ≥ 1`); reuses `Rubinstein.Lecture04.zeroFirst` (`= (0, x₂, …, x_K)`, `L04-L1`) and
  `Rubinstein.Lecture02.Represents` (`L02-D1`).
- **Book:** Lecture 4 "Consumer Preferences", printed p. 58 (PDF p. 68), § "Quasi-Linear
  Preferences", the boxed **Claim** ("Any monotonic and continuous preference relation that also
  satisfies strong monotonicity and quasi-linearity in commodity 1 can be represented by a utility
  function of the form `x₁ + v(x₂, …, x_K)`"). Standing setup on printed p. 48; the supporting
  Lemma + proof on p. 59. No book numbering. · **Type:** Claim. · **Statement:** a preference
  relation `≿` on `ℝ^K₊` that is monotonic, continuous, strongly monotonic in commodity 1, and
  quasi-linear in commodity 1 is represented by a utility function of the form
  `u(x) = x₁ + v(x₂, …, x_K)` — existence of `v` only (no uniqueness).
- **Modeling:** commodity space `ℝ^K₊` = `↥(nonnegOrthant K)` (`L04-D1`), `≿` = `WeakPreference`
  (`L01-D2`); the four hypotheses reuse `IsMonotone` (`L04-D1`, **plain**), `IsContinuous`
  (`L04-D4`), `IsStronglyMonotoneComm1` (`L04-L1`, commodity-1-only), `IsQuasiLinear` (`L04-D15`)
  unchanged. "`u` represents `≿`" = `Represents w u` (`L02-D1`). The utility `u(x) = x₁ + v(x₂,…,x_K)`
  is rendered `fun x => firstCoord x + v (zeroFirst x)`: `firstCoord x = x₁`, and `v (zeroFirst x)`
  = `v` on `(0, x₂,…,x_K)`, so composing `v` with `zeroFirst` (the numeraire-zeroing map) forces
  the second summand to depend on the **tail only** — the `zeroFirst` is **load-bearing** (a bare
  `v x` would trivialize the Claim), and `v` over the full orthant is a faithful domain (only its
  restriction to zeroed-first bundles is read). Full rationale in the code docstring (§ "The
  quasi-linear representation Claim" and § "The numeraire (commodity-1) amount `x₁`").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, p. 48; a numeraire "commodity 1" presupposes `K ≥ 1`) | `{K : ℕ}` (implicit, inferred from `w`) | FAITHFUL | the commodity count, a free datum; **no `K ≥ 1`** imposed — the Claim holds for every `K` (vacuously at `K = 0`, where `IsStronglyMonotoneComm1` is unsatisfiable: it demands `w.Strict x x` on the one-point orthant, false by irreflexivity), so dropping `K ≥ 1` is a faithful *generalization*; matches `L04-D1`–`L04-L1` |
| commodity space `X = ℝ^K₊` (setup, p. 48) | carrier `↥(nonnegOrthant K)` = `{x : Fin K → ℝ // ∀ k, 0 ≤ x k}` | FAITHFUL | reuses the `L04-D1` rendering |
| `≿` is a preference relation on `X` — complete + transitive (Lecture 1) | `(w : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the object studied; `WeakPreference` = `L01-D2` (refl + complete-on-distinct + trans), the caller's free datum (which preference), borne by the input's *type* |
| `≿` is **monotonic** | `(hmono : w.IsMonotone)` | FAITHFUL | the Claim's "monotonic" — **plain** monotonicity (`L04-D1`), **not** strong (`L04-D2`). Do not strengthen (§2.5) |
| `≿` is **continuous** | `(hcont : w.IsContinuous)` | FAITHFUL | the Claim's "continuous" — `L04-D4` (single-`ε` open-ball form, explicit Euclidean `d`), reused unchanged |
| `≿` is **strongly monotonic in commodity 1** (book phrase, extractor **flag ii**) | `(hsm1 : w.IsStronglyMonotoneComm1)` — `∀ x, ∀ ε > 0, (x + εe₁) ≻ x` | FAITHFUL | **the key reading call.** The book's "… strong monotonicity **and** quasi-linearity **in commodity 1** …" is ambiguous; **Reading B — strong monotonicity in commodity 1 only** (the reader-supplied `IsStronglyMonotoneComm1` of `L04-L1`) is operative, forced by all internal evidence: (1) the supporting Lemma is explicitly "in commodity 1"; (2) the Claim's proof says "in the first commodity" twice, never global. **Disclosed for gate (a).** |
| `≿` is **quasi-linear** (in commodity 1) | `(hql : w.IsQuasiLinear)` | FAITHFUL | the Claim's "quasi-linear" — `L04-D15`, reused unchanged (the section's sole quasi-linearity notion is in commodity 1) |
| — (conclusion) — represented by a utility function of the form `u(x) = x₁ + v(x₂, …, x_K)` (existence of `v`; no uniqueness, no sign condition) | `∃ v : ↥(nonnegOrthant K) → ℝ, Represents w (fun x => firstCoord x + v (zeroFirst x))` | FAITHFUL | the conclusion (to be proven), **not** a premise: pure **existence** of `v` (extractor **flag E** — no uniqueness). `firstCoord x` = `x₁`; `v (zeroFirst x)` = `v(0, x₂,…,x_K)`, tail-only via the load-bearing `zeroFirst` (a bare `v x` would trivialize it); `v` over the full orthant is faithful (only its zeroed-first restriction is read, and the `∃` is equivalent to `∃ ṽ : ℝ^{K−1}₊ → ℝ` over the genuine tail). No sign condition on `v` (the book's `v ≥ 0` is a fact of the `L04-L1` construction, not part of the Claim — extractor **flag D**). `Represents` = `L02-D1` (`∀ x y, x ≿ y ↔ u x ≥ u y`) |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)`).
- **Laundering:** the existence of the representing `v` of the quasi-linear form — the thing to be *proven* — sits entirely in the **conclusion** (`∃ v, Represents w …`), not among the hypotheses. The four hypotheses (`IsMonotone`, `IsContinuous`, `IsStronglyMonotoneComm1`, `IsQuasiLinear`) are the book's genuine "if …" inputs (which preference the caller studies and which properties it has), none determined-by-the-setup; the preference laws are borne by `w`'s type. Nothing laundered. **Sniff-test** (real-valued via `Represents`, so a concrete satisfiability witness, not `decide`; verified in scratch on `K = 1`): the four hypotheses are **jointly satisfiable** — the linear preference `u(x) = x₀` (`x ≿ y ↔ x₀ ≥ y₀`) is simultaneously monotonic, continuous (`ε = ½·(a₀−b₀)`, `d = |·−·|` at `K = 1`), strongly monotonic in commodity 1, and quasi-linear — so the statement is **not vacuous**.
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls surfaced for gate (a): **(ii) THE READING** — "strong monotonicity in commodity 1" is read as the **commodity-1-only** form (`IsStronglyMonotoneComm1`, `L04-L1`), forced by the Lemma and the proof's wording. **(D) NO sign condition** on `v` (the book's `v ≥ 0` is a Lemma-construction fact, not part of the Claim). **(E) EXISTENCE only** (no uniqueness of `v`). **Encoding** — `u(x) = x₁ + v(x₂,…,x_K)` = `firstCoord x + v (zeroFirst x)`, the `zeroFirst` load-bearing (forces tail-only dependence), `v` over the full orthant a faithful domain. Reuses `IsMonotone`/`IsContinuous`/`IsStronglyMonotoneComm1`/`IsQuasiLinear`/`Represents`/`zeroFirst` unchanged; `K` left free.

---

### `L04-D16` — `Rubinstein.Lecture01.WeakPreference.IsQuasiLinearAll`

- **Lean names:** `Rubinstein.Lecture01.WeakPreference.IsQuasiLinearAll` (principal),
  `Rubinstein.Lecture04.shiftCoord` (internal shared-vocabulary helper: the **ambient**
  `k`-th-coordinate shift *tuple* `x + εe_k` = `(…, xₖ + ε, …) : Fin K → ℝ`, total in `ε`
  and therefore not orthant-valued — the straight generalization of `shiftFirst`
  (`L04-D15`) to an arbitrary commodity), `Rubinstein.Lecture04.addToCoord` (its
  nonnegative-shift bundling, used by the proof machinery of this file). Neither is a book
  Definition, so both are unregistered, per CLAUDE.md §2.8.
  **Mathlib reuse search (§2.1, §7 red line 7), recorded — `shiftCoord` *is*
  `Function.update`:** at every `K`, every commodity `k`, every real `ε` and every bundle
  `x`, `shiftCoord k ε x = Function.update x.val k (x.val k + ε)`. Here the index
  `k : Fin K` is supplied as a datum, so — unlike at commodity 1, where an index must first
  be built from a proof of `0 < K` (`L04-D15`'s bullet) — no index has to be produced and
  the primitive applies with no case split and no instance binder (`Fin K`'s `DecidableEq` is
  already there); at either commodity this is Mathlib's update primitive specialized to
  "add `ε` at coordinate `k`", **not a notion Mathlib lacks, and nothing is declared
  Mathlib-absent here.** That equation is a **recorded correspondence, not a declaration** —
  it is stated in the `shiftCoord` docstring and in the § "Mathlib reuse" section docstring
  above it in `QuasiLinear.lean`, and the compiling artifacts behind it were produced
  independently by each stage of this item's audit gate, whose provenance is the tracked slice
  `ledger/audit-log/Lecture04.md`, entries `2026-08-03 — AUDIT-FINDINGS` and `2026-08-03 —
  AUDIT-VERDICT of L04-D15 / L04-D15-book / L04-D16` on the `F1 REUSE-WARRANT-CONTRADICTED`
  leg.
  **What warrants the helper — and it is not that equation:** it is *named statement
  vocabulary* for the book's own operation `x + εe_k` (§2.2, mirroring `shiftFirst` and
  `scaleBundle`), and `addToCoord` adds the orthant repackaging — an element of
  `↥(nonnegOrthant K)` carrying its membership proof — for which the ambient
  `Function.update x.val … : Fin K → ℝ` has no counterpart. It changes no row of this table:
  `shiftCoord` is statement vocabulary, the registered Definition's meaning is the same tuple
  either way.
- **Book:** Lecture 4 "Consumer Preferences", printed p. 60 (PDF p. 70), § "Quasi-linearity in
  all commodities" (the section heading + descriptive sentence just before the Claim `L04-C10`);
  the shift range it inherits is stated with the per-commodity sentence on printed p. 58 (PDF
  p. 68); standing setup on printed p. 48 (PDF p. 58). A **used-but-undefined** term — no boxed
  definition, no book numbering, in either of the two printings examined — our own copy (the 2025
  printing) and the 2020 printing (sha256 `fe3ee9fd…`), each read on a page render; no other
  printing was examined. · **Type:** Definition — the reader-supplied reading of the book's term,
  with the `ε`-range clause **recovered from the 2020 printing our file descends from**
  (printed p. 55: "… and ε is a real number (see fig. 4.4)."). Our own copy — the 2025 printing — prints that
  clause truncated ("… and ε."), and that damaged sentence is kept **verbatim and untouched**
  as the separate record **`L04-D15-book`** (`BOOK-ISSUE`, never `DONE`, paired there with
  `L04-D15`), so that recovering the clause never erases the fact that the edition this project
  formalizes is damaged at that spot (owner ruling 2026-07-30, half 2).
  **No `L04-D16-book` record exists and none is owed** — p. 60 prints no definitional sentence
  of its own in either of the two printings examined, so there is no second printed sentence to register,
  and this entry carries no BOOK-ISSUE row. · **Statement:** a preference relation
  `≿` on the commodity space `ℝ^K₊` is *quasi-linear in all commodities* iff it is quasi-linear
  in commodity `k` for **every** commodity `k ∈ {1, …, K}`: for all `k`, all bundles `x, y`, and
  all **real** `ε` for which both shifted bundles stay in `ℝ^K₊`, `x ≿ y` implies
  `(x + εe_k) ≿ (y + εe_k)` — the conjunction over all `k` of the single-commodity condition of
  `L04-D15` (`e₁ → e_k`), each conjunct a single one-way implication with both relations the
  weak `≿`.
- **Modeling:** the whole notion is a **reader-supplied formalization of an undefined book
  term** (the section only *characterizes* it via the represented utility `α·x = Σₖ αₖxₖ`; its
  operational meaning is read off the printed per-commodity uses in the `L04-C10` proofs), and
  the signed shift is a **partial** operation on `ℝ^K₊`, so the shifted tuple `shiftCoord k ε x`
  is formed in the ambient space and repackaged under two explicit orthant-membership arguments
  (the domain guard, rowed below); full rationale is in the `IsQuasiLinearAll` docstring and in
  § "The `ε` range" of the `QuasiLinear.lean` file docstring, and is not restated here.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, p. 48) | `{K : ℕ}` (implicit, inferred from `w`) | FAITHFUL | the standing commodity count, a free datum; no `K ≥ 1` imposed — a Definition has no conclusion to weaken, so staying `K`-general is faithful (at `K = 0` the `∀ k : Fin 0` is vacuous, so the predicate is degenerately true — a faithful generalization; matches `L04-D1`–`L04-D15`) |
| commodity space `X = ℝ^K₊`, nonneg orthant of `ℝ^K` (setup, p. 48) | carrier `↥(nonnegOrthant K)` = `{x : Fin K → ℝ // ∀ k, 0 ≤ x k}` | FAITHFUL | reuses the `L04-D1` rendering of `{x : xₖ ≥ 0 ∀k}` |
| `≿` is a preference relation on `X` — complete + transitive (Lecture 1) | `(w : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the object the property is about; `WeakPreference` = `L01-D2` (refl + complete-on-distinct + trans), borne by the input's *type*, not an added premise; the definiens references only `≿` (`w.rel`), so completeness/transitivity are carried-but-unused |
| printed p. 60, verbatim — the section heading **"Quasi-linearity in all commodities"**, the Claim's *"…satisfying strong monotonicity and quasi-linearity **in all commodities**…"*, and the same page's two proofs instantiating it **per commodity**: *"By the quasi-linearity **in commodity 1**, … and by the quasi-linearity **in commodity 2** …"* (Proof 1), *"By quasi-linearity **in good 1**, … and by quasi-linearity **in good 2**, …"* (Proof 2) | `∀ k : Fin K` (outermost binder) | FAITHFUL | **box 1** — the "all commodities" universal is printed, and the page itself uses the notion one commodity at a time (commodities 1 and 2 in the `K = 2` proofs), which is exactly what this binder quantifies; commodities `1, …, K` are the `Fin K` indices `0, …, K−1`. This single `∀ k` is the **entire content difference** from `L04-D15` (which fixes commodity 1). What is *not* printed is a definitional sentence for the term — the book never boxes one — so the reading "quasi-linear in commodity `k`, for every `k`" is ours, read off the printed per-commodity uses above; disclosed at verdict flag (i), never silent |
| all bundles `x, y ∈ X` (universal, quantifiers implicit in the book) | `∀ x y : ↥(nonnegOrthant K)` | FAITHFUL | the per-commodity definiens' universal over bundles, as in `L04-D15` |
| **the `ε`-range clause, transcribed from both printings.** **2020 printing** (sha256 `fe3ee9fd…`), **printed p. 55** — the printing our file descends from — verbatim: "… `(y + εe₁)` **(where `e₁ = (1, 0, …, 0)` and ε is a real number (see fig. 4.4).**" · **our own copy — the 2025 printing — printed p. 58**, verbatim: "… where `e₁ = (1, 0, …, 0)` **and ε.**" — the clause is gone and the sentence ends mid-clause. (Superseded: the 2005 first edition, sha256 `d464dd80…`, printed p. 47: "… (where `e₁ = (1, 0, …, 0)` and ε > 0). (See fig. 4.4.)", the version the 2018/2020 revision replaced.) **Where the range for *this* notion is printed:** with that per-commodity sentence and nowhere else — printed p. 60 prints **no definitional sentence and no range** for the all-commodities term in either printing examined, so there is no lost p. 60 clause to recover and none is claimed | `(ε : ℝ)` — unrestricted (the shift binder of the definition body) | FAITHFUL | **box 1 — the book prints this range.** Under the owner's ruling of **2026-07-30** (*"An earlier, intact printing is a legitimate source for box 1 … a row so grounded is FAITHFUL — not a completion of ours"*, with half 2: *"the 2025 printing's defect is recorded anyway, and separately"*) the recovered clause **is** book text, and it reads *"ε is a real number"* — exactly the binder registered here, read at every commodity as the printed per-commodity uses read it. **Which printing supplies the recovery is decided by descent, not by headcount:** our file and the 2020 printing carry the identical TeX fingerprint (`Creator: BaKoMa TeX 11.40 27711P1748/166517659`, `Producer: Ariel Rubinstein`) where the 2015-and-earlier files come from an entirely different toolchain, and our sentence is the 2020 sentence minus the opening "`(`" and the run "is a real number (see fig. 4.4)". On content this is the delegated-debate verdict of record, 2026-07-30 (`STATUS.md`). **This row replaces the earlier `DRIFT` filing of the narrowed binder `(ε : ℝ) (hε : 0 ≤ ε)`: that drift is repaired by widening the signature, not re-labelled.** The widening is not cosmetic — built on the **all-commodities** predicate at `K = 2` so the `∀ k` genuinely ranges over two commodities, the **capped-total** preference `x ≿ y ↔ min(x₁+x₂, 1) ≥ min(y₁+y₂, 1)` on `ℝ²₊` is a genuine `WeakPreference` satisfying the old `ε ≥ 0` rendering at both commodities and **failing** this one at commodity 1 (at `x = (1,0)`, `y = (2,0)` both capped totals are `1` so `x ≿ y`, while the `ε = −1` shift there gives `(0,0) ⋡ (1,0)` with both shifted bundles inside `ℝ²₊`), so the registered class is now strictly smaller and is the book's. Over the signed range the printed "implies" also runs backwards at every commodity, so the notion is a two-way translation invariance — a consequence of the printed sentence, not an addition to it. The witness is stated here in full, so this row is re-derivable from itself. **One description, one situation:** this row is filed exactly as `L04-D15`'s ε-range row — the same printed sentence, the same box, the same wording, in the same file — under the ε-range filing standard of the 2026-08-02 delegated panel (`STATUS.md`), whose S1 puts the range on **exactly one** row of an entry that *renders* the condition (this row) and whose S2 fixes the two-printing transcription order used in the Book cell above; **no figure text enters this cell**. **One bound on this warrant, recorded rather than hidden:** a **2024** build exists — announced by the author and never seen by anyone here — sitting between the 2020 printing and ours behind the author's registration gate, which no agent may bypass (`STATUS.md`). Were that build to have changed the clause again, this recovery would have to be redone. |
| — (no book premise: the book states no membership condition; it applies `≿` to `x + εe_k` and `y + εe_k`, which presupposes both are bundles of `X`) | `(hx : shiftCoord k ε x ∈ nonnegOrthant K) (hy : shiftCoord k ε y ∈ nonnegOrthant K)` — and the conclusion's two bundles `⟨shiftCoord k ε x, hx⟩`, `⟨shiftCoord k ε y, hy⟩` | LEAN-ONLY | **box 2 — a partial operation, and nothing else** — filed exactly as `L04-D15`'s corresponding row, the same situation at an arbitrary commodity. Over the book's signed range `x + εe_k` is **partial** on `X = ℝ^K₊` (for `ε < −xₖ` it has a negative `k`-th coordinate and is no bundle), while `≿` is a relation on `X`; without these two arguments there is no term of type `↥(nonnegOrthant K)` to apply `w.rel` to, so the conclusion **does not elaborate** — box 2's own named case ("partial functions"). **No mathematical content changes:** the guard asserts nothing about `≿`; it restricts the universal exactly to the triples at which the printed conclusion denotes. Box 3 is not reachable — its test presupposes a statement, and without the guard there is none — and box 1 is refused deliberately: the Book cell transcribes no membership sentence, and the *no book-absent FAITHFUL binder* law bars a binder row with no book text. The guard is **not** vacuous: at `K = 2`, commodity 1, `ε = −1`, `x = (1,0)`, `y = (2,0)` both memberships hold the shifted tuples are `(0,0)` and `(1,0)`, both in `ℝ²₊`; for `ε ≥ 0` both hold automatically. |
| hypothesis `x ≿ y` | `w.rel x y` (antecedent of the definition body) | FAITHFUL | the per-commodity antecedent, verbatim: the **weak** `≿` (`w.rel`), as in `L04-D15` |
| — (definiens) — **no single printed definitional sentence exists**: p. 60 introduces the term without defining it. What *is* printed and rendered here — the per-commodity definition on p. 58, verbatim: "… if `x ≿ y` **implies** `(x + εe₁) ≿ (y + εe₁)` where `e₁ = (1, 0, …, 0)` **and ε.**" (the range blank in our own printing, recovered in the row above), with `e₁` read as `e_k` and conjoined over the commodities exactly as p. 60's own proofs use it: *"By the quasi-linearity in commodity 1, … and by the quasi-linearity in commodity 2 …"* | — (definition body, under the binders rowed above) — `w.rel x y → w.rel ⟨shiftCoord k ε x, hx⟩ ⟨shiftCoord k ε y, hy⟩` | FAITHFUL | **box 1** — what this row transcribes *is* printed: the **direction** ("implies" — one-directional, no converse, **not** an iff), both relations the **weak** `≿` (`w.rel`, verified against the rendered p. 58 — not the strict `≻` of Figure 4.4's caption), and the **per-commodity conjunction** (p. 60's two proofs invoke quasi-linearity in commodity/good 1 and in commodity/good 2 as separate facts). The book's "`x ≿ y` implies …" is curried as `∀`/`→`, logically identical. A `— (definiens) —` row is moreover **not** a binder or instance row, so the *no book-absent FAITHFUL binder* law does not reach it. **Three components are explicitly outside this row's box and are rowed separately:** the **`ε` range**, the **domain guard**, and the **`∀ k`** universal (the last with the disclosure that the book boxes no definition of the term) |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)`); the only arithmetic used is `ℝ`'s, on a bundle's codomain (`x.val k : ℝ`) and on the shift `ε : ℝ`. In particular **no** module/`•` instance on the carrier — the shift is computed in the ambient `Fin K → ℝ` (`shiftCoord`) and repackaged — and the coordinate test `j = k` uses `Fin K`'s built-in `DecidableEq` (no added instance).
- **Laundering:** this is a Definition — it has no conclusion to launder. The preference-relation laws (refl/complete/trans) are carried by the input's *type* (`WeakPreference`, `L01-D2`), not disguised as premises; the orthant-membership of the two shifted bundles is a **domain guard** rowed and classified above (box 2), never presented as a book premise; the `∀ k` implication is the definiens, not a proof obligation. **Sniff-test** (real-valued, so concrete witnesses, not `decide`; re-run for this re-file on `K = 2`, so the `∀ k` conjunction genuinely ranges over two commodities): the predicate is **satisfiable** — the linear-total preference `x ≿ y ↔ y₁+y₂ ≤ x₁+x₂` is a genuine `WeakPreference` that satisfies it at every commodity — and **discriminating** — the capped-total preference `x ≿ y ↔ min(x₁+x₂,1) ≥ min(y₁+y₂,1)` does **not**, so the predicate is not trivially true for every `w`; that same capped-total witness satisfies the pre-repair `ε ≥ 0` rendering at both commodities, so the widening is a real narrowing of the class. The **domain guard is non-vacuous**: at commodity 1 the negative shift `ε = −1` at `x = (1,0)`, `y = (2,0)` satisfies both memberships. Neither `False` nor vacuous. Every witness named in this entry is stated in full where it is used, so the entry stands on its own text.
- **Verdict:** one **LEAN-ONLY** row — the two orthant-membership arguments on the shifted bundles (box 2: over the book's signed range the shift is a partial operation on `ℝ^K₊`, so without them the printed conclusion does not elaborate; no mathematical content changes), filed word-for-word as `L04-D15`'s identical row. Every other row **FAITHFUL**; **no DRIFT, no BOOK-ISSUE on this entry** — the earlier DRIFT on the narrowed `ε` binder is repaired in the signature, the 2025 printing's damaged p. 58 sentence is recorded separately, verbatim and untouched, as **`L04-D15-book`** (owner ruling 2026-07-30, half 2), and no `L04-D16-book` exists or is owed because p. 60 prints no definitional sentence to register. Design calls of record: **(i) THE NOTION IS USED-BUT-UNDEFINED** — the book never boxes a definition; the section (p. 60) only *characterizes* "quasi-linearity in all commodities" via the represented utility `α·x = Σₖ αₖxₖ`, and its operational meaning is read off the printed per-commodity uses in the `L04-C10` proofs. The **reader-supplied reading** — quasi-linear in commodity `k` for **every** `k`, the `∀ k` conjunction of `L04-D15` (`e₁ → e_k`) — is disclosed, not a silent fix (parallels `L04-L1`'s reader-supplied `IsStronglyMonotoneComm1`). **(ii)** the shift `x + εe_k` is the ambient tuple `shiftCoord k ε x` repackaged under the explicit domain guard (generalizing `shiftFirst`; `Fin K` decidable coordinate test). **(iii)** both relations the **weak** `≿` and the implication **one-directional** as printed on p. 58 ("implies") — note that over the signed range the one-way connective *yields* the converse, so the notion is two-way at every commodity while the printed connective stays "implies". **(iv)** the **`ε` range is the book's**, recovered from the printing our file descends from and rendered unrestricted, and filed exactly as `L04-D15`'s identical binder is: one printed sentence, one description. **(v)** the bare definition carries **no** monotonicity / continuity / strong-monotonicity / utility-representation — those are the following Claim's (`L04-C10`) hypotheses / conclusion, not this Definition's. **(vi)** `K : ℕ` left free (no `K ≥ 1`). **Recorded divergence, never a ground — Figure 4.4:** it supports no part of this entry in either direction.

---

### `L04-C10` — `Rubinstein.Lecture04.exists_positiveLinear_utility_representation`

- **Lean names:** `Rubinstein.Lecture04.exists_positiveLinear_utility_representation` (principal).
  Reuses `Rubinstein.Lecture04.linearValue` (`v·x = ∑ₖ vₖxₖ`, the book's p. 56 inner product,
  unregistered internal helper of `AlgebraicLinearOrdering.lean`) to render `α·x`, and
  `Rubinstein.Lecture02.Represents` (`L02-D1`).
- **Book:** Lecture 4 "Consumer Preferences", printed p. 60 (PDF p. 70), § "Quasi-linearity in
  all commodities", the boxed **Claim** ("Any continuous preference relation `≿` on `ℝ^K₊`
  satisfying strong monotonicity and quasi-linearity in all commodities can be represented by a
  utility function of the form `α·x = ∑ₖ αₖxₖ`"); the section's intro sentence adds "where all
  coefficients are positive". Standing setup on printed p. 48. No book numbering. · **Type:**
  Claim. · **Statement:** a continuous, strongly monotonic, quasi-linear-in-all-commodities
  preference `≿` on `ℝ^K₊` is represented by a *positive linear* utility `u(x) = α·x = ∑ₖ αₖxₖ`
  with every `αₖ > 0` — existence of `α` only (no uniqueness).
- **Modeling:** commodity space `ℝ^K₊` = `↥(nonnegOrthant K)` (`L04-D1`), `≿` = `WeakPreference`
  (`L01-D2`); the three hypotheses reuse `IsContinuous` (`L04-D4`), `IsStronglyMonotone` (`L04-D2`,
  the **GLOBAL** notion — see the `hsm` row), `IsQuasiLinearAll` (`L04-D16`) unchanged. "`u`
  represents `≿`" = `Represents w u` (`L02-D1`); `u(x) = α·x = ∑ₖ αₖxₖ` = `linearValue α`. Full
  rationale in the code docstring (§ "The all-commodities linear representation Claim").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, p. 48) | `{K : ℕ}` (implicit, inferred from `w`) | FAITHFUL | the commodity count, a free datum; **no `K ≥ 1`** imposed — the Claim holds for every `K` (at `K = 0` the one-point orthant satisfies all three hypotheses and the conclusion holds with the empty coefficient vector — `∑ over Fin 0 = 0`, `≿` total on one point — so it is *true*, not vacuous-false), so dropping `K ≥ 1` is a faithful generalization; matches `L04-D1`–`L04-D16`/`L04-C9` |
| commodity space `X = ℝ^K₊` (setup, p. 48) | carrier `↥(nonnegOrthant K)` = `{x : Fin K → ℝ // ∀ k, 0 ≤ x k}` | FAITHFUL | reuses the `L04-D1` rendering |
| `≿` is a preference relation on `X` — complete + transitive (Lecture 1) | `(w : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the object studied; `WeakPreference` = `L01-D2` (refl + complete-on-distinct + trans), the caller's free datum, borne by the input's *type* |
| `≿` is **continuous** | `(hcont : w.IsContinuous)` | FAITHFUL | the Claim's "continuous" — `L04-D4` (single-`ε` open-ball form, explicit Euclidean `d`), reused unchanged |
| `≿` satisfies **strong monotonicity** (bare, no per-commodity qualifier) | `(hsm : w.IsStronglyMonotone)` — `(∀k, xₖ ≥ yₖ) ∧ x ≠ y → x ≻ y` | FAITHFUL | **the key reading call.** The book writes bare "strong monotonicity", so the faithful literal rendering is the book's *defined* term (p. 49) = **GLOBAL** `IsStronglyMonotone` (`L04-D2`). This deliberately **diverges from the sibling `L04-C9`** (which reads its own bare "strong monotonicity" as the commodity-1-only `IsStronglyMonotoneComm1`). **Disclosed for gate (a).** |
| `≿` satisfies **quasi-linearity in all commodities** | `(hqla : w.IsQuasiLinearAll)` | FAITHFUL | the Claim's third input — `L04-D16` (the `∀ k` conjunction of the single-commodity condition), reused unchanged |
| — (no separate "monotonic" hypothesis) — | — (none added) — | FAITHFUL | the book's C10 Claim does **not** list "monotonic" separately (unlike `L04-C9`); we add **no** `IsMonotone` (would be a hypothesis the book omits — §7 red line 4). Plain monotonicity is *subsumed* by the global `hsm` for `0 < K` (`aux_stronglyMonotone_monotone`), so nothing is dropped either |
| — (conclusion) — represented by a **positive linear** utility `u(x) = α·x = ∑ₖ αₖxₖ` with all `αₖ > 0` (existence of `α`; no uniqueness) | `∃ α : Fin K → ℝ, (∀ k, 0 < α k) ∧ Represents w (linearValue α)` | FAITHFUL | the conclusion (to be **proven**), **not** a premise: existence of a value vector `α` bundling (1) coefficient positivity `∀ k, 0 < α k` — the book's intro "all coefficients are positive" — and (2) `Represents w (linearValue α)` (`L02-D1`: `∀ x y, x ≿ y ↔ α·x ≥ α·y`), with `linearValue α = ∑ₖ αₖ·xₖ` the book's `α·x`. Existence only, no uniqueness of `α` (extractor flag 3, Reading A) |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)`).
- **Laundering:** the existence of the positive linear representing `α` — the thing to be *proven* — sits entirely in the **conclusion** (`∃ α, (∀ k, 0 < α k) ∧ Represents w (linearValue α)`), not among the hypotheses; **coefficient positivity is a conclusion conjunct, not a premise**. The three hypotheses (`IsContinuous`, `IsStronglyMonotone`, `IsQuasiLinearAll`) are the book's genuine "if …" inputs, none determined-by-the-setup; the preference laws are borne by `w`'s type; no `IsMonotone` is smuggled in (subsumed by `hsm` for `0 < K` — `aux_stronglyMonotone_monotone`). Nothing laundered. **Sniff-test** (real-valued via `Represents`, so a concrete satisfiability witness, not `decide`; verified in scratch `SniffL04C10.lean` on `K = 2`, so global strong mono and the `∀ k` quasi-linearity genuinely range over two commodities): the three hypotheses are **jointly satisfiable** — the "total" preference `x ≿ y ↔ x₀ + x₁ ≥ y₀ + y₁` is simultaneously continuous (`ε = (u a − u b)/4`, coordinate deviations bounded by the Euclidean `d`), globally strongly monotone, and quasi-linear in all commodities — and the **conclusion holds on it** (`α = (1,1)`, both positive, `linearValue (1,1) = x₀ + x₁` represents it), so the statement is **neither vacuous nor `False`** on this model.
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls surfaced for gate (a): **THE READING** — "strong monotonicity" is read as the **GLOBAL** `IsStronglyMonotone` (`L04-D2`), the literal book term, *diverging* from `L04-C9`'s commodity-1 reading; **no** `IsMonotone` is added (plain monotonicity is subsumed by the global `hsm` for `0 < K` — `aux_stronglyMonotone_monotone`). **POSITIVITY** `∀ k, 0 < α k` is a **conclusion conjunct** (extractor flag 3, Reading A: the book's "all coefficients positive", proven not premised). **EXISTENCE only** (no uniqueness of `α`). **SCOPE** — the **general-`K`** statement is registered (the Claim as the book states it, "`≿` on `ℝ^K₊`"); the book's two proofs cover **only `K = 2`** and leave the general case (via **Cauchy's functional equation**) to the problem set — a durable proof-difficulty fact for the planner/prover, **not** a reason to narrow the statement (narrowing would drop the generality the book claims, §2.5/§6.1); same scope decision as `L04-L1`/`L04-C9`. **ENCODING** — `α·x = ∑ₖ αₖxₖ` = `linearValue α` (reused from `AlgebraicLinearOrdering.lean`, book p. 56, imported one-way — p. 56 precedes p. 60). Reuses `IsContinuous`/`IsStronglyMonotone`/`IsQuasiLinearAll`/`Represents`/`linearValue` unchanged; `K` left free.

---

### `L04-D17` — `Rubinstein.Lecture04.valueEvalSet`

- **Lean names:** `Rubinstein.Lecture04.valueEvalSet` (principal). Reuses
  `Rubinstein.Lecture04.IsFeasibleDirection` (the feasible-direction cone at `x`, unregistered
  internal statement-vocabulary — the book's standing convention on moves, printed p. 61 (quoted
  verbatim on its `— (definiens, feasibility conjunct) —` row below),
  the **same** feasibility notion `L04-D18`'s `IsImprovement` folds in) and
  `Rubinstein.Lecture04.linearValue` (`d·w = ∑ₖ dₖwₖ`, book p. 56, unregistered internal helper
  of `AlgebraicLinearOrdering.lean`) to render the dot product `d·v(x)`, and transitively the
  commodity space `nonnegOrthant K` (`L04-D1`).
- **Book:** Lecture 4 "Consumer Preferences", printed p. 61 (PDF p. 71), § "Differentiable
  Preferences", the inline definition ("Given the function `v : X → ℝ^K₊`, define
  `D_v(x) = {d | d·v(x) > 0}` to be the set of directions that the consumer considers to be
  improvements relative to `x`"). Standing setup on printed p. 48. No book numbering. · **Type:**
  Definition. · **Statement:** for a value function `v : X → ℝ^K₊` and a bundle `x`, `D_v(x)` is
  the set of directions `d ∈ ℝ^K` whose value-weighted change `d·v(x) = Σₖ dₖ v(x)ₖ` is strictly
  positive.
- **Modeling:** commodity space `X = ℝ^K₊` = `↥(nonnegOrthant K)` (`L04-D1`); the value function's
  codomain `ℝ^K₊` = `↥(nonnegOrthant K)` (nonnegativity in the type, mirroring `v : X → ℝ^K₊`); the
  direction domain `ℝ^K` = `Fin K → ℝ` (full space, negatives admitted — **not** the orthant); the
  dot product `d·v(x)` = `linearValue d (v x)` (`AlgebraicLinearOrdering.lean`, book p. 56, `d` in
  the raw-vector slot, `v x` in the bundle slot). **Feasibility restriction:** `D_v(x)` is the
  half-space `{d | d·v(x) > 0}` **intersected with the feasible-direction cone**
  `{d | IsFeasibleDirection x d}` — the book's p. 61 standing convention that a move `x + εd` is
  always assumed feasible for small `ε > 0`, the **same** feasibility notion `L04-D18` folds in, so
  `D_v(x)` and `D_≿(x)` are subsets of the same cone and can be equated at boundary bundles
  (`L04-D19`, `L04-C12`). Full rationale in the code docstring (§ "The value-vector evaluation set
  `D_v(x)`").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, p. 48) | `{K : ℕ}` (implicit) | FAITHFUL | the commodity count, a free datum; **no `K ≥ 1`** imposed — a Definition has no conclusion to weaken, so staying `K`-general is the faithful, minimal choice (at `K = 0` the set is `∅ ⊆` the one-point `ℝ⁰`, a faithful degenerate reading); matches `L04-D1`–`L04-C10` |
| value function `v : X → ℝ^K₊` — a given nonneg-valued value function on the commodity space | `(v : ↥(nonnegOrthant K) → ↥(nonnegOrthant K))` | FAITHFUL | `v`'s **book type**, rendered literally: domain `X = ℝ^K₊` (`L04-D1`) and codomain `ℝ^K₊` = `↥(nonnegOrthant K)` (nonnegativity carried in the type, exactly `v : X → ℝ^K₊`). Not an added premise — it is what `v` *is*; the set-builder does not consume `v(x) ≥ 0`, but carrying it keeps the downstream differentiability def faithful (there `v` is existentially quantified `∃ v : X → ℝ^K₊`, so nonnegativity must live on `v`'s type — dropping it would enlarge that existential and weaken differentiability) |
| bundle `x ∈ X` — the point the move starts from | `(x : ↥(nonnegOrthant K))` | FAITHFUL | the bundle argument of `D_v(x)`, a free datum in the commodity space (`L04-D1`) |
| — (definiens, feasibility conjunct) — the p. 61 standing convention: a move `x + εd` is **feasible** for small `ε > 0` | `IsFeasibleDirection x d` = `∃ λ*>0, ∀ λ∈(0,λ*), x.val + λ•d ∈ nonnegOrthant K` | FAITHFUL | the book's p. 61 convention, stated **inside the `D_v` paragraph** ("*when referring to a move … it is always assumed that the move is feasible in the sense that `x + εd ∈ X` for small enough `ε > 0`*") and governing `D_v(x)` (defined as improvements "*according to the above evaluation*"), before `D_≿` is even introduced. Rendered as the **same** feasibility notion `L04-D18` folds into `IsImprovement` per `λ`, so `D_v(x) ⊆` the feasible-direction cone exactly as `D_≿(x)` is. Vacuous at interior `x`; excludes out-of-orthant directions at the boundary — **this is what makes `D_≿(x) = D_v(x)` (`L04-D19`) and the Claim (`L04-C12`) hold at every `x ∈ X`** (extractor determination, reading (i)) |
| — (definiens, value conjunct) — `d·v(x) > 0` (strict) | `0 < linearValue d (v x)` | FAITHFUL | the book's `{d \| d·v(x) > 0}` value test: **strict `> 0`** (verified against the rendered page — an improving direction gives a *positive* value change, not `≥`), with `d·v(x) = Σₖ dₖ v(x)ₖ = linearValue d (v x)`; **direction `d` over the full `ℝ^K = Fin K → ℝ`** (negatives admitted — the downstream `D_≿(x) = D_v(x)` takes `d ∈ ℝ^K`); result `Set (Fin K → ℝ)`. **No `v(x) ≠ 0`**: if `v(x) = 0` then `D_v(x) = ∅` (the book's `min{·}` example has `v = (0,1,0,0)`, a value vector with zeros) — a faithful degenerate reading, not a defect (extractor flag 3) |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)` and on the direction space `Fin K → ℝ`).
- **Laundering:** this is a Definition — it has **no conclusion to launder**. The value function's
  nonnegativity is borne by `v`'s *type* (`↥(nonnegOrthant K)` codomain), not disguised as a
  premise; the feasibility conjunct is the book's own p. 61 convention (a domain restriction the
  book states), not a smuggled hypothesis; the direction `d` is bound *inside* the set-builder.
  **Sniff-test** (real-valued `Set`, `decide` cannot run — concrete membership witnesses on the
  extractor's own counterexample model `K = 2`, `x = (0,1)` a **boundary** bundle, `v ≡ (1,1)`,
  verified in scratch `SniffL04D17corr.lean`): the set is **non-empty** (the inward `d = (1,0)`,
  feasible with `d·v = 1 > 0`, is a member) and the **feasibility restriction is load-bearing** —
  the counterexample direction `d = (-1,2)`, which the *old feasibility-free* `D_v` wrongly
  admitted (`d·v = 1 > 0`), is now **excluded** (it is infeasible at `(0,1)`: `x + λd = (-λ, 1+2λ)`
  leaves the orthant for every `λ > 0`), and the value test stays **strict** (the feasible
  `d = (0,-1)` with `d·v = -1` is excluded). Neither vacuous nor ill-formed; the exclusion is
  exactly the counterexample's dissolution.
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls surfaced for gate
  (a): **(i) DIRECTION DOMAIN** — `d` ranges over the **full** `ℝ^K = Fin K → ℝ` (the book writes
  no domain for `d` in this set-builder; inferred from the next-page `D_≿(x)`'s `d ∈ ℝ^K` and the
  differentiability equality `D_≿(x) = D_v(x)`; extractor flag 1, ratified reading), so
  `valueEvalSet _ _ : Set (Fin K → ℝ)`, **not** over the orthant — negatives are essential.
  **(ii) FEASIBILITY RESTRICTION** — `D_v(x)` is the half-space `{d | d·v(x) > 0}` **intersected
  with the feasible-direction cone** `{d | IsFeasibleDirection x d}`, the book's p. 61 standing
  convention ("a move … is *always* assumed feasible: `x + εd ∈ X` for small `ε > 0`"), stated
  inside the `D_v` paragraph and governing `D_v(x)` ("improvements … according to the above
  evaluation"). This is the **same** feasibility notion `L04-D18`'s `IsImprovement` folds in, so
  `D_v(x)` and `D_≿(x)` are subsets of the same cone and equal at boundary bundles — the reading
  that makes `L04-D19`/`L04-C12` hold at **every** `x ∈ X` (extractor determination, reading (i)).
  *(Corrects an earlier feasibility-free reading of this set — the "full open half-space" — which
  had dropped the book's p. 61 convention: a condition drop (a §2.5 DRIFT) that made `L04-C12`
  false at boundary bundles. The dropped book condition is now restored, so this row is FAITHFUL.)*
  **(iii) STRICT `> 0`** (verified page, not `≥`). **(iv) NO `v(x) ≠ 0`** — if `v(x) = 0` then
  `D_v(x) = ∅`, permitted (extractor flag 3; the `min{·}` example's `v = (0,1,0,0)`).
  **(v) CODOMAIN of `v`** rendered as `↥(nonnegOrthant K)` (nonnegativity in the type,
  `v : X → ℝ^K₊`) — faithful to `v`'s book type and required so the downstream differentiability
  def's `∃ v : X → ℝ^K₊` stays faithful. **(vi) ENCODING** — `d·v(x)` = `linearValue d (v x)`
  (reused from `AlgebraicLinearOrdering.lean`, book p. 56, imported one-way — p. 56 precedes
  p. 61); feasibility = `IsFeasibleDirection` (the same notion as `L04-D18`). `K` left free (no
  `K ≥ 1`). Supports the downstream `L04-D18`/`L04-D19` (`D_≿(x)`,
  differentiability).

---

### `L04-D18` — `Rubinstein.Lecture04.improvementDirSet`

- **Lean names:** `Rubinstein.Lecture04.improvementDirSet` (principal — the set `D_≽(x)`),
  `Rubinstein.Lecture01.WeakPreference.IsImprovement` (definition (1), the improvement
  predicate), `Rubinstein.Lecture01.WeakPreference.IsImprovementDirection` (definition (2),
  the improvement-direction predicate, which reuses `IsImprovement` on `λd`). Reuses the
  commodity space `nonnegOrthant K` (`L04-D1`) and the induced strict `WeakPreference.Strict`
  (`≻`, `L01`); the set `improvementDirSet` is the direct counterpart of `valueEvalSet`
  (`L04-D17`, `D_v(x)`).
- **Book:** Lecture 4 "Consumer Preferences", printed p. 62 (PDF p. 72), heading *Improving
  directions under a preference relation `≽` at `x`* (the three inline definitions:
  improvement `z`, improvement direction `d`, and `D_≽(x)`). Standing setup on printed p. 48.
  No book numbering. · **Type:** Definition (three linked sub-definitions). · **Statement:**
  (1) a vector `z ∈ ℝ^K` is an *improvement* at `x` iff `x + z ≻ x`; (2) `d ∈ ℝ^K` is an
  *improvement direction* at `x` iff there is `λ* > 0` such that for every `λ ∈ (0, λ*)` the
  vector `λd` is an improvement; (3) `D_≽(x)` is the set of all improvement directions at `x`.
- **Modeling:** commodity space `X = ℝ^K₊` = `↥(nonnegOrthant K)` (`L04-D1`); `≽` =
  `WeakPreference` (`L01-D2`), `≻` = `WeakPreference.Strict` (`L01`); the improvement/direction
  vectors `z, d` range over the **full** `ℝ^K` = `Fin K → ℝ` (negatives admitted, **not** the
  orthant), so `improvementDirSet x : Set (Fin K → ℝ)` matches `valueEvalSet v x` (`L04-D17`);
  `x + z` / `x + λd` = ordinary vector `+` / scalar `•` in `Fin K → ℝ`. **Key call —
  feasibility folded into the strict comparison:** since `≻` lives on `X` but `x + z` may leave
  the orthant, `x + z ≻ x` is rendered `∃ h : x.val + z ∈ nonnegOrthant K, w.Strict ⟨x.val+z,h⟩ x`
  (feasibility *and* strict preference), the extractor's primary reading (a), matching the book's
  standing convention on moves, printed p. 61 (quoted verbatim on the `— (definiens (1)) —` row
  below). Full rationale in the code docstring (§ "Improvement,
  improvement direction, and `D_≽(x)`").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, p. 48) | `{K : ℕ}` (implicit, inferred from `w`) | FAITHFUL | the commodity count, a free datum; **no `K ≥ 1`** imposed — a Definition has no conclusion to weaken, so staying `K`-general is faithful (matches `L04-D1`–`L04-D17`) |
| commodity space `X = ℝ^K₊`, nonneg orthant of `ℝ^K` (setup, p. 48) | carrier `↥(nonnegOrthant K)` | FAITHFUL | reuses the `L04-D1` rendering of `{x : xₖ ≥ 0 ∀k}` |
| `≽` is a preference relation on `X` — complete + transitive (Lecture 1) | `(w : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the object the definitions are about; `WeakPreference` = `L01-D2` (refl + complete-on-distinct + trans), borne by the input's *type*, not an added premise. No monotonicity/convexity/continuity is added — `D_≽(x)` is well-defined for **any** preference (the four "Note that" observations are the separate `L04-C11`) |
| bundle `x ∈ X` — the point the moves start from ("*… at `x`*") | `(x : ↥(nonnegOrthant K))` | FAITHFUL | the base bundle at which improvement is evaluated, a free datum in the commodity space (`L04-D1`) |
| improvement vector `z ∈ ℝ^K` (def (1); negatives admitted) | `(z : Fin K → ℝ)` | FAITHFUL | the improvement vector, ranging over the **full** `ℝ^K = Fin K → ℝ` exactly as the book writes `z ∈ ℝ^K` (not confined to the orthant) |
| direction vector `d ∈ ℝ^K` (def (2); negatives admitted) | `(d : Fin K → ℝ)` | FAITHFUL | the direction vector, ranging over the **full** `ℝ^K = Fin K → ℝ` exactly as the book writes `d ∈ ℝ^K` (a direction can decrease a commodity) |
| — (definiens (1)) — `z` is an improvement iff `x + z ≻ x` | — (`IsImprovement` body) — `∃ h : x.val + z ∈ nonnegOrthant K, w.Strict ⟨x.val + z, h⟩ x` | FAITHFUL | `x + z ≻ x` verbatim, with **feasibility folded into the strict comparison**: the shifted bundle `x + z` must lie in `X` (`h`) *and* be strictly `≻`-preferred to `x` (`w.Strict`, `L01`). This is a faithful domain/well-definedness side condition the dependency already carries — `w.Strict` only relates bundles of `X`, so a `z` leaving the orthant simply fails to be an improvement (the existential is unsatisfiable). The extractor's primary reading (a) (feasibility carried by the strict comparison), consistent with the book's standing convention on moves, printed p. 61, verbatim: *"(When referring to a move from x in the direction d it is always assumed that the move is feasible in the sense that x + εd ∈ X for small enough ε > 0)"*; reading (b) (separate side condition) coincides here since `≻` off `X` is undefined. **Not** laundering — a definiens, not a proof obligation |
| — (definiens (2)) — `d` is an improvement direction iff `∃ λ* > 0, ∀ λ ∈ (0,λ*), λd is an improvement` | — (`IsImprovementDirection` body) — `∃ lamStar : ℝ, 0 < lamStar ∧ ∀ lam : ℝ, 0 < lam → lam < lamStar → w.IsImprovement x (lam • d)` | FAITHFUL | the definiens verbatim: `λ*` existential and positive; the interval `(0, λ*)` open at **both** ends (`0 < λ` and `λ < λ*`); "the vector `λd` is an improvement" literally reuses definition (1) on `λd = λ • d` (`w.IsImprovement x (lam • d)`, so feasibility of `x + λd` is folded in *per `λ`*), exactly as the book composes def (1) into def (2). `λd` is scalar `•` in `Fin K → ℝ` |
| — (definiens (3)) — `D_≽(x)` = { `d` : `d` is an improvement direction at `x` } | — (`improvementDirSet` body) — `{ d \| w.IsImprovementDirection x d } : Set (Fin K → ℝ)` | FAITHFUL | the set-builder verbatim: all improvement directions at `x`. Typed `Set (Fin K → ℝ)` — the **same** type as `valueEvalSet v x` (`L04-D17`), with `d` over the full `ℝ^K`, so the downstream differentiability equality `D_≽(x) = D_v(x)` (`L04-D19`) typechecks. `d` is bound inside the set-builder, not surfaced |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)` and on the vector space `Fin K → ℝ`).
- **Laundering:** these are Definitions — they have **no conclusion to launder**. The preference-relation laws (refl/complete/trans) are carried by the input's *type* (`WeakPreference`, `L01-D2`); the feasibility of `x + z` / `x + λd` is a **domain side condition folded into the existential** (`∃ h : … ∈ nonnegOrthant K`), **not** a surfaced spurious hypothesis; the vectors `z`, `d` and the scalars `λ*`, `λ` are bound by the definiens/set-builder, not surfaced. **Sniff-test** (real-valued, `w.Strict`-based, so `decide` cannot run — concrete witnesses on `K = 1`, model `a ≽ b ⟺ b₀ ≤ a₀`, `x = (0)`, verified in scratch `SniffD18.lean`): **`IsImprovement` is inhabited** (`z = (1)` is an improvement: `x + z = (1) ∈ X` and `0 < 1`), **the feasibility fold is load-bearing** (`z = (-1)` is **not** an improvement — `x + z = (-1)` leaves the orthant, so the predicate is not vacuously true), and **`improvementDirSet w x` is non-empty** (`d = (1) ∈ D_≽(x)` via `λ* = 1`). Neither empty nor vacuously true; well-formed.
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls surfaced for gate (a): **(i) FEASIBILITY folded into the strict comparison** — `x + z ≻ x` rendered `∃ h : x.val + z ∈ nonnegOrthant K, w.Strict ⟨x.val+z,h⟩ x` (feasible *and* `≻`), the extractor's primary reading (a), matching the book's standing convention on moves (printed p. 61, quoted verbatim on the `— (definiens (1)) —` row); a `z`/`λd` leaving the orthant is simply not an improvement. **(ii) DIRECTION DOMAIN** — `z, d` over the **full** `ℝ^K = Fin K → ℝ` (negatives admitted, book writes `z, d ∈ ℝ^K`), so `improvementDirSet _ _ : Set (Fin K → ℝ)` = the type of `valueEvalSet` (`L04-D17`), required for the `L04-D19` equality `D_≽(x) = D_v(x)`. **(iii) COMPOSITION** — def (2) reuses def (1)'s `IsImprovement` on `λd = λ • d`, exactly as the book ("the vector `λd` is an improvement"); the interval `(0, λ*)` open both ends. **(iv) NO monotonicity/convexity/continuity** — imposed nowhere; `D_≽(x)` is well-defined for any preference (the four "Note that" claims are the separate `L04-C11`). `K` left free (no `K ≥ 1`). Supports the downstream `L04-D19` (differentiability: `∃ v, D_≽(x) = D_v(x)`).

---

### `L04-C11` — `Rubinstein.Lecture04.smul_mem_improvementDirSet`

- **Lean names:** `Rubinstein.Lecture04.smul_mem_improvementDirSet` (principal — remark 1),
  `Rubinstein.Lecture04.improvement_mem_improvementDirSet_of_strictlyConvex` (remark 2),
  `Rubinstein.Lecture04.improvement_mem_improvementDirSet_of_stronglyMonotone_continuous_convex`
  (remark 3),
  `Rubinstein.Lecture04.posDirection_mem_improvementDirSet_of_monotone` (remark 4). Reuse
  `improvementDirSet` / `IsImprovement` (`L04-D18`), `IsStrictlyConvex` (`L04-D8`),
  `IsStronglyMonotone` (`L04-D2`), `IsContinuous` (`L04-D4`), `IsConvex3` (`L04-D7`),
  `IsMonotone` (`L04-D1`).
- **Book:** Lecture 4 "Consumer Preferences", printed p. 62 (PDF p. 72), the four "Note that:"
  observations immediately after the improvement / improvement-direction / `D_≽(x)` definitions.
  Standing setup on printed p. 48. No book numbering (a bulleted list of four claims, each with a
  proof). · **Type:** Claim (four separate claims). · **Statement:** (1) `d ∈ D_≽(x) → λd ∈ D_≽(x)`
  for every `λ > 0`; (2) if `≽` is strictly convex, every improvement is an improvement direction;
  (3) if `≽` is strongly monotone, continuous, and convex, every improvement is an improvement
  direction; (4) if `≽` is monotone, then `d ∈ D_≽(x)` whenever `dₖ > 0` for all `k`.
- **Modeling:** commodity space `X = ℝ^K₊` = `↥(nonnegOrthant K)` (`L04-D1`), `≽` = `WeakPreference`
  (`L01-D2`); `D_≽(x)` / improvement / improvement-direction reuse `L04-D18` unchanged; `λd = λ • d`
  scalar `•` in `Fin K → ℝ`. **"any improvement is also an improvement direction"** (remarks 2/3) is
  the **same** vector `z`/`d` in both roles (`w.IsImprovement x z → z ∈ improvementDirSet w x`), i.e.
  `{z | x + z ≻ x} ⊆ D_≽(x)` — **not** a nonemptiness claim. **Remark 3's "convexity" = `IsConvex3`**
  (the upper-contour form the book's own proof invokes), interchangeable with `IsConvex1`/`IsConvex2`
  via `L04-C2` (`isConvex_tfae`, unconditional). **Remark 4 uses plain `IsMonotone`, not strong.**
  Full rationale in the code docstring (§ "The four 'Note that' remarks on `D_≽(x)`").

**Remark 1 — `smul_mem_improvementDirSet` (ray closure).** Statement: `d ∈ D_≽(x) → λ > 0 → λ•d ∈ D_≽(x)`.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, p. 48) | `{K : ℕ}` (implicit) | FAITHFUL | free datum; no `K ≥ 1` (matches `L04-D18`) |
| commodity space `X = ℝ^K₊` (setup, p. 48) | carrier `↥(nonnegOrthant K)` | FAITHFUL | reuses `L04-D1`; order on codomain `ℝ`, vector `•` on ambient `Fin K → ℝ` |
| `≽` a preference relation on `X` (Lecture 1) | `(w : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | `L01-D2` (refl + complete-on-distinct + trans), by the input's *type*. **No** monotonicity/convexity/continuity — remark 1 holds for any preference (the book uses none: it just rescales the witness `λ*` to `λ*/λ`) |
| base bundle `x ∈ X` | `(x : ↥(nonnegOrthant K))` | FAITHFUL | the point moves start from (`L04-D18`) |
| direction `d ∈ ℝ^K` | `(d : Fin K → ℝ)` | FAITHFUL | full `ℝ^K` (negatives admitted), as `L04-D18` |
| scalar `λ` | `(lam : ℝ)` | FAITHFUL | the rescaling factor, a real (book's `λ`) |
| `λ > 0` | `(hlam : 0 < lam)` | FAITHFUL | the book's "for any `λ > 0`", verbatim |
| `d ∈ D_≽(x)` (antecedent) | `(hd : d ∈ improvementDirSet w x)` | FAITHFUL | the book's "If `d ∈ D_≽(x)`", verbatim (`L04-D18`) |
| — (conclusion) — `λd ∈ D_≽(x)` | `lam • d ∈ improvementDirSet w x` | FAITHFUL | the conclusion (to be proven), `λ • d` scalar `•` in `Fin K → ℝ` |

**Remark 2 — `improvement_mem_improvementDirSet_of_strictlyConvex`.** Statement: `IsStrictlyConvex → IsImprovement x z → z ∈ D_≽(x)`.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`, `X = ℝ^K₊`, `≽` (as remark 1) | `{K : ℕ}`, carrier `↥(nonnegOrthant K)`, `(w : WeakPreference …)` | FAITHFUL | identical to remark 1's first three rows (`L04-D1`/`L01-D2`) |
| `≽` **strictly convex** (p. 53) | `(hconv : w.IsStrictlyConvex)` | FAITHFUL | the remark's "if the preferences are strictly convex", verbatim; `IsStrictlyConvex` = `L04-D8` |
| base bundle `x ∈ X` | `(x : ↥(nonnegOrthant K))` | FAITHFUL | `L04-D18` |
| improvement `z ∈ ℝ^K` | `(z : Fin K → ℝ)` | FAITHFUL | full `ℝ^K`, `L04-D18` |
| `z` is an improvement (`x + z ≻ x`) | `(hz : w.IsImprovement x z)` | FAITHFUL | "any improvement" = the hypothesis that this **same** `z` is an improvement (`L04-D18`, feasibility folded in) — not a nonemptiness claim |
| — (conclusion) — `z` is an improvement direction | `z ∈ improvementDirSet w x` | FAITHFUL | the conclusion; the same `z` is in `D_≽(x)` (`w.IsImprovementDirection x z`), the book's "also an improvement direction" |

**Remark 3 — `improvement_mem_improvementDirSet_of_stronglyMonotone_continuous_convex`.** Statement: `IsStronglyMonotone → IsContinuous → IsConvex3 → IsImprovement x d → d ∈ D_≽(x)`.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`, `X = ℝ^K₊`, `≽` (as remark 1) | `{K : ℕ}`, carrier `↥(nonnegOrthant K)`, `(w : WeakPreference …)` | FAITHFUL | identical to remark 1's first three rows (`L04-D1`/`L01-D2`) |
| `≽` satisfies **strong monotonicity** (p. 49) | `(hmono : w.IsStronglyMonotone)` | FAITHFUL | remark's first hypothesis, verbatim; `IsStronglyMonotone` = `L04-D2` (the book's "strong monotonicity", used to get `x + λd ≻ λz + (1−λ)x`) |
| `≽` satisfies **continuity** (p. 49) | `(hcont : w.IsContinuous)` | FAITHFUL | remark's second hypothesis, verbatim; `IsContinuous` = `L04-D4` (used to pick `z ≻ x` coordinatewise-dominated by `x + d`) |
| `≽` satisfies **convexity** (p. 52) | `(hconv : w.IsConvex3)` | FAITHFUL | remark's third hypothesis; the book writes unqualified "convexity", and its own proof uses the **upper-contour** form (`z ≿ x ∧ x ≿ x ⇒ λz+(1−λ)x ≿ x`) = `IsConvex3` (`L04-D7`). By `L04-C2` (`isConvex_tfae`, unconditional) `IsConvex1`/`IsConvex2`/`IsConvex3` are interchangeable, so pinning `IsConvex3` is **neither stronger nor weaker** than "convexity" — the faithful rendering of the book's word, chosen to match the proof's own use |
| base bundle `x ∈ X` | `(x : ↥(nonnegOrthant K))` | FAITHFUL | `L04-D18` |
| improvement `d ∈ ℝ^K` | `(d : Fin K → ℝ)` | FAITHFUL | full `ℝ^K`, `L04-D18` |
| `d` is an improvement (`x + d ≻ x`) | `(hd : w.IsImprovement x d)` | FAITHFUL | "any improvement" = this **same** `d` is an improvement (the book's "assume that `x + d ≻ x`"); feasibility folded in (`L04-D18`) |
| — (conclusion) — `d` is an improvement direction | `d ∈ improvementDirSet w x` | FAITHFUL | the conclusion; witness `λ* = 1` (book) |

**Remark 4 — `posDirection_mem_improvementDirSet_of_monotone`.** Statement: `IsMonotone → (∀k, 0 < dₖ) → d ∈ D_≽(x)`.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`, `X = ℝ^K₊`, `≽` (as remark 1) | `{K : ℕ}`, carrier `↥(nonnegOrthant K)`, `(w : WeakPreference …)` | FAITHFUL | identical to remark 1's first three rows (`L04-D1`/`L01-D2`) |
| `≽` satisfies **monotonicity** (p. 49) | `(hmono : w.IsMonotone)` | FAITHFUL | the remark's "Monotonicity implies …", verbatim: **plain** `IsMonotone` (`L04-D1`), **not** strong (`L04-D2`) — the book writes "Monotonicity", unstrengthened; its strict clause (strict-in-every-coordinate ⇒ `≻`) is exactly what `dₖ > 0 ∀k` supplies |
| base bundle `x ∈ X` | `(x : ↥(nonnegOrthant K))` | FAITHFUL | `L04-D18` |
| direction `d ∈ ℝ^K` | `(d : Fin K → ℝ)` | FAITHFUL | full `ℝ^K`, `L04-D18` |
| `dₖ > 0` for all `k` (antecedent) | `(hd : ∀ k, 0 < d k)` | FAITHFUL | the book's "any `d` such that `dₖ > 0` for all `k`", verbatim. There is **no** hypothesis that `d` is an improvement (the book asserts none — `(x + λd)ₖ > xₖ ∀k` directly, any `λ*`) |
| — (conclusion) — `d ∈ D_≽(x)` | `d ∈ improvementDirSet w x` | FAITHFUL | the conclusion (to be proven) |

- **Instances:** none, on any of the four (carrier `↥(nonnegOrthant K)` / vector space `Fin K → ℝ`).
- **Laundering:** none. Each remark's structural conditions are genuine free "if …" inputs — `hd : d ∈ D_≽(x)` (remark 1), `hconv` (remark 2), `hmono`/`hcont`/`hconv` (remark 3), `hmono` (remark 4) — and the improvement hypotheses `hz`/`hd` are the book's "any improvement" antecedent (the **same** vector in both roles), not the conclusion. The conclusion `_ ∈ improvementDirSet w x` (the thing to be *proven*) sits in the conclusion of every one, never among the premises; the preference laws are carried by `w`'s *type* (`L01-D2`), and feasibility of the shifted bundles is folded into `IsImprovement` (`L04-D18`), not surfaced. **Sniff-test** (real-valued, `IsImprovement`/`Strict`-based, so `decide` cannot run — one concrete witness on `K = 1`, model `wc : a ≽ b ⟺ b₀ ≤ a₀`, `x0 = (0)`, `d1 = (1)`, verified in scratch `SniffL04C11.lean`): all four remarks' hypotheses are **jointly satisfiable** — `wc.IsMonotone`, `wc.IsStronglyMonotone`, `wc.IsConvex3`, `wc.IsStrictlyConvex`, `wc.IsContinuous` all hold; `d1` **is** an improvement at `x0` (`wc.IsImprovement x0 d1`); and the conclusion type is **reachable** — `d1 ∈ improvementDirSet wc x0` (witness `λ* = 1`). So none of the four is vacuous or `False`. (`decide` cannot run; the scratch exhibits concrete satisfiability + a reachable conclusion, and the auditor's independent stage-5 non-vacuity check is separate.)
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls surfaced for gate (a): **(i)** "any improvement is also an improvement direction" (remarks 2/3) = the **same** vector `z`/`d` in both roles (`IsImprovement x z → z ∈ D_≽(x)`), **not** a nonemptiness claim; **(ii)** remark 3's unqualified "convexity" rendered as **`IsConvex3`** (the upper-contour form the proof uses), FAITHFUL because interchangeable with `IsConvex1`/`IsConvex2` via `L04-C2` (`isConvex_tfae`, unconditional) — neither stronger nor weaker than "convexity"; **(iii)** remark 4 uses **plain** `IsMonotone` (`L04-D1`), **not** strong `IsStronglyMonotone` — the book writes "Monotonicity", unstrengthened, and carries **no** improvement hypothesis; **(iv)** feasibility of `x + z` / `x + λd` / the intermediate `x + λz = λ(x + z) + (1 − λ)x` is folded into `IsImprovement` / discharged inside the proof (orthant convexity), never a surfaced premise. `K` left free (no `K ≥ 1`).

---

### `L04-D19` — `Rubinstein.Lecture01.WeakPreference.IsDifferentiable`

- **Lean names:** `Rubinstein.Lecture01.WeakPreference.IsDifferentiable` (principal — the
  global notion), `Rubinstein.Lecture01.WeakPreference.IsDifferentiableAt` (the pointwise
  notion, `∃ v, D_≿(x) = D_v(x)`). Reuse `improvementDirSet` (`L04-D18`, `D_≿(x)`),
  `valueEvalSet` (`L04-D17`, `D_v(x)`, whose first argument is a value function
  `X → ℝ^K₊`), the commodity space `nonnegOrthant K` (`L04-D1`), and `WeakPreference`
  (`≿`, `L01-D2`).
- **Book:** Lecture 4 "Consumer Preferences", printed p. 62 (PDF p. 72), heading
  *Differentiable Preferences* (the "(nonconventional) formal definition"). Standing setup
  on printed p. 48. No book numbering. · **Type:** Definition (two linked predicates). ·
  **Statement:** `≿` is *differentiable at `x`* iff there is a value function
  `v : X → ℝ^K₊` with `D_≿(x) = D_v(x)`; `≿` is *differentiable* iff it is differentiable
  at every `x ∈ X`.
- **Modeling:** commodity space `X = ℝ^K₊` = `↥(nonnegOrthant K)` (`L04-D1`); `≿` =
  `WeakPreference` (`L01-D2`); `D_≿(x)` = `improvementDirSet w x` (`L04-D18`),
  `D_v(x)` = `valueEvalSet v x` (`L04-D17`). **`valueEvalSet` (`D_v`) carries the p. 61
  feasibility convention (`L04-D17`, corrected from an earlier feasibility-free reading) —
  the same restriction `D_≿(x)` folds in — so this set-equality `D_≿(x) = D_v(x)` is the
  faithful boundary-inclusive notion: both sides are subsets of the feasible-direction cone
  and the equality is meaningful at every `x ∈ X`, boundary included.** D19's code is
  unchanged (it references `valueEvalSet` by name); only the *meaning* of the `D_v` side
  sharpened. **Two design calls** (both surfaced for gate (a); full rationale in the code
  docstring, § "Differentiable preferences"): **(1)** the
  witness `v` is quantified **literally as the book's function** `X → ℝ^K₊`
  (`↥(nonnegOrthant K) → ↥(nonnegOrthant K)`), fed to `valueEvalSet` — equivalent to the
  single-vector reading `∃ w ∈ ℝ^K₊, D_≿(x) = {d | d·w > 0}` (since `D_v(x)` depends only
  on `v(x)`), neither stronger nor weaker; **(2)** the book's confinement "*monotonicity
  and convexity*" is the **ambient class**, **not** part of the formal definiens (which is
  purely the set equality) — the predicate is rendered without it, a faithful
  generalization supplied downstream where consumed.

**`IsDifferentiableAt` (pointwise).** Statement: `IsDifferentiableAt w x := ∃ v : X → ℝ^K₊, D_≿(x) = D_v(x)`.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, p. 48) | `{K : ℕ}` (implicit, inferred from `w`) | FAITHFUL | the commodity count, a free datum; **no `K ≥ 1`** — a Definition has no conclusion to weaken, so staying `K`-general is faithful (matches `L04-D1`–`L04-D18`) |
| commodity space `X = ℝ^K₊`, nonneg orthant of `ℝ^K` (setup, p. 48) | carrier `↥(nonnegOrthant K)` | FAITHFUL | reuses the `L04-D1` rendering of `{x : xₖ ≥ 0 ∀k}` |
| `≿` a preference relation on `X` — complete + transitive (Lecture 1) | `(w : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the object the property is about; `WeakPreference` = `L01-D2` (refl + complete-on-distinct + trans), borne by the input's *type*, not an added premise |
| bundle `x ∈ X` — the point where differentiability is evaluated ("*at `x`*") | `(x : ↥(nonnegOrthant K))` | FAITHFUL | the definition's genuine free parameter, a bundle in the commodity space (`L04-D1`) |
| confinement "the preferences satisfy **monotonicity**" (p. 62, framing sentence) | — (**not** a predicate hypothesis) | FAITHFUL | the confinement is a scoping remark on the **ambient class** Rubinstein discusses, **not** a conjunct of the formal definiens ("We say `≿` is differentiable at `x` if there is `v` … such that `D_≿(x) = D_v(x)`" contains no monotonicity). Omitting it from the predicate is a faithful *generalization* (a Definition has no conclusion to weaken; every sibling L04 def omits ambient section assumptions); it agrees with the book on the confined class and extends harmlessly, and lands downstream where consumed (the Claim, a monotone `≿`). **Plain** monotonicity (`L04-D1`), not strong. **Key design call — gate (a) to confirm** |
| confinement "the preferences satisfy **convexity**" (p. 62, framing sentence) | — (**not** a predicate hypothesis) | FAITHFUL | same as the monotonicity row: ambient-class scoping, not the formal definiens; a faithful generalization supplied downstream. **Plain** convexity (`L04-D5`/`L04-D6`/`L04-D7`), not strict. **Key design call — gate (a) to confirm** |
| witness "there is a **function** `v : X → ℝ^K₊`" | `∃ v : ↥(nonnegOrthant K) → ↥(nonnegOrthant K), …` | FAITHFUL | the book's witness rendered **literally** as the function `X → ℝ^K₊` (domain `X`, codomain `ℝ^K₊` = `↥(nonnegOrthant K)`), fed to `valueEvalSet` (`L04-D17`, whose first argument is exactly such a function). Equivalent to the single-vector reading `∃ w ∈ ℝ^K₊, …` (build a constant function from a vector; read `v(x)` from a function) — neither stronger nor weaker; the literal function form is the book's text and reuses `valueEvalSet` verbatim (design call, gate (a)) |
| — (definiens) — `D_≿(x) = D_v(x)` | — (definition body) — `improvementDirSet w x = valueEvalSet v x` | FAITHFUL | the set equality verbatim, book's direction (LHS `D_≿(x)` = `improvementDirSet`, RHS `D_v(x)` = `valueEvalSet v x`); both `Set (Fin K → ℝ)` (`L04-D17`/`L04-D18`), so the equality typechecks. With `valueEvalSet` now carrying the p. 61 feasibility convention (`L04-D17`, corrected), the two sides are subsets of the **same** feasible-direction cone, so this is the faithful boundary-inclusive equality (not the old feasibility-free reading, under which `D_v` could stick out of the cone and the equality fail at boundary bundles). Not a proof obligation discharged elsewhere — the definiens |

**`IsDifferentiable` (global).** Statement: `IsDifferentiable w := ∀ x, IsDifferentiableAt w x`.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`, `X = ℝ^K₊`, `≿` (as pointwise) | `{K : ℕ}`, carrier `↥(nonnegOrthant K)`, `(w : WeakPreference …)` | FAITHFUL | identical to the pointwise table's first three rows (`L04-D1`/`L01-D2`); confinement handled identically (ambient class, not a predicate hypothesis) |
| — (definiens) — "differentiable at **any** `x ∈ X`" | — (definition body) — `∀ x : ↥(nonnegOrthant K), w.IsDifferentiableAt x` | FAITHFUL | the book's global notion verbatim: the pointwise predicate holds at every bundle. The book imposes **no** continuity/smoothness on `v` to separate "one function everywhere" from "some vector at each `x`", so quantifying the pointwise predicate is faithful |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)` and on the direction space `Fin K → ℝ`).
- **Laundering:** these are Definitions — they have **no conclusion to launder**. The preference-relation laws (refl/complete/trans) are carried by the input's *type* (`WeakPreference`, `L01-D2`); the value function `v` is **existentially quantified inside** the definiens (`∃ v, …`), the witness whose existence *is* differentiability — not a surfaced premise; the bundle `x` is a genuine free parameter. The monotonicity+convexity confinement is deliberately **not** a predicate hypothesis (ambient class, argued FAITHFUL above), so nothing determined-by-the-setup is disguised as a premise, and nothing meant to be a premise is dropped in a way that changes the formal definiens. **Sniff-test** (real-valued set equality `D_≿(x) = D_v(x)`, so `decide` cannot run — one concrete satisfiability witness on `K = 1`, verified in scratch `SniffL04D19.lean`): the **total-indifference** preference `wTot` (`a ≽ b ⟺ True`, so `≻` is empty) is **differentiable everywhere** — `wTot.IsDifferentiable` holds via the **zero value function** `v ≡ 0` (`D_≿(x) = ∅` since no `z` is an improvement, and `D_v(x) = {d | IsFeasibleDirection x d ∧ 0 < 0} = ∅`, the value conjunct `0 < 0` failing regardless of feasibility). So `IsDifferentiable`/`IsDifferentiableAt` are **satisfiable** (the `∃ v` is genuinely inhabited, ruling out an encoding bug that made it always-false); and they are **non-trivial** — the book's own `min{x₁,…,xₖ}` example is *not* differentiable at diagonal points, so the predicate discriminates (not always-true). (`decide` cannot run; the scratch exhibits a concrete satisfiability witness, and the auditor's independent stage-5 non-vacuity check is separate.)
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls surfaced for gate (a): **(i) WITNESS `v`** quantified **literally as the book's function** `v : X → ℝ^K₊` (`↥(nonnegOrthant K) → ↥(nonnegOrthant K)`), fed to `valueEvalSet` — equivalent to the single-vector reading `∃ w ∈ ℝ^K₊, D_≿(x) = {d | d·w > 0}` (neither stronger nor weaker, since `D_v(x)` depends only on `v(x)`), chosen because it is the book's text verbatim and reuses `valueEvalSet` directly; **(ii) CONFINEMENT** "monotonicity and convexity" treated as the **ambient class**, **not** baked into the predicate — the formal definiens is purely the set equality `D_≿(x) = D_v(x)`, so a confinement-free predicate is a faithful *generalization* (Definition has no conclusion to weaken), with **plain** monotonicity + **plain** convexity (not strong/strict, not continuity) supplied downstream where consumed (the Claim). *This is the single call most needing gate-(a) confirmation — the alternative reading bakes `w.IsMonotone ∧ w.IsConvex` into the predicate; I chose the literal-formal-definiens reading and disclose it.* **(iii) FEASIBILITY MEANING-SHIFT** — the `D_v` side (`valueEvalSet`, `L04-D17`) now carries the p. 61 feasibility convention (corrected from an earlier feasibility-free reading), the same restriction `D_≿` folds in, so this set-equality is sharpened to the faithful boundary-inclusive notion. D19's **code is unchanged** (only the `D_v` meaning); all rows remain **FAITHFUL**. `K` left free (no `K ≥ 1`). Supports the downstream Claim (differentiable + strongly-monotone + quasi-concave utility ⇒ `≿` differentiable).

---

### `L04-C12` — `Rubinstein.Lecture04.isDifferentiable_of_represents_differentiable_stronglyIncreasing_quasiconcave`

- **Internal vocabulary (unregistered, per CLAUDE.md §2.8 — statement-vocabulary for
  this Claim, like `IsQuasiconcaveOnOrthant`/`convexCombination`; nature noted in code
  docstrings):** `Rubinstein.Lecture04.HasGradientField` (`g = ∇u`), `IsDifferentiableUtility`
  (`∃ g, HasGradientField u g`), `IsStronglyIncreasingOnOrthant`. Reuses `Represents`
  (`L02-D1`, H1), `IsQuasiconcaveOnOrthant` (`L04-C3`, H4), `WeakPreference.IsDifferentiable`
  (`L04-D19`, conclusion), the commodity space `nonnegOrthant K` (`L04-D1`).
- **Book:** Lecture 4 "Consumer Preferences", printed p. 63 (PDF p. 73), the **Claim**
  immediately following the definition of differentiable preferences (`L04-D19`). Unnumbered.
  · **Type:** Claim. · **Statement:** any preference `≿` represented by a differentiable,
  strongly monotonic, quasi-concave utility function `u` is differentiable at **every**
  `x ∈ X = ℝ^K₊` (boundary included) — i.e. at each `x` there is **some** value function
  `v : X → ℝ^K₊` with `D_≿(x) = D_v(x)`, `D_v(x) = {d | d·v(x) > 0}` over the **feasible**
  directions (`L04-D17`). (Rubinstein's proof proposes `v = ∇u`; see the modeling note —
  that witness is refuted at boundary residues.)
- **Modeling:** commodity space `X = ℝ^K₊` = `↥(nonnegOrthant K)` (`L04-D1`); `≿` =
  `WeakPreference` (`L01-D2`). The conclusion `w.IsDifferentiable` (`L04-D19`) is the
  **all-`x`** claim (every `x ∈ X`, boundary included) asking for **some** `v`; with
  `D_v` = `valueEvalSet` carrying the p. 61 feasibility convention (`L04-D17`, corrected
  from an earlier feasibility-free reading) it is the faithful boundary-inclusive notion —
  an out-of-orthant direction `d` is excluded from *both* sides (the feasibility-free `D_v`
  was a genuine DRIFT). Four utility-side hypotheses (H1 represents, H2 differentiable, H3
  strongly increasing, H4 quasi-concave); **continuity / convexity / strong monotonicity of
  `≿` are DERIVED in the proof (extractor flag C), never hypotheses**; the gradient's
  nonnegativity `∇u(x) ≥ 0` is likewise **derived from H3 (flag B), not assumed** — so
  `HasGradientField` types `∇u` as a raw `Fin K → ℝ`. H2's directional derivative is the
  **explicit ε-δ limit** of the difference quotient over **feasible** `ε` (`x + εd ∈ X`),
  one-sided at the boundary (flag D) — the **elementary** (non-C¹) differentiability;
  Mathlib `fderiv`/`gradient` are rejected (they force an inner-product/normed structure on
  the orthant carrier). Full rationale in the code docstring (§ "Differentiable utility ⇒
  differentiable preferences" and the three defs).
- **`∇u ≫ 0` re-examined and REJECTED as a DRIFT (not in the signature).** Reading H3's
  "strong monotonic" as the *differential* `∇u ≫ 0` (every partial strictly positive) would
  make Rubinstein's `v = ∇u` route go through, but it **strengthens** the ordinal H3
  (`∇u ≫ 0 ⇒` strongly increasing, **not** conversely: the `u = w²` model below is strongly
  increasing yet has `∂₂u(0,0) = 0`). So `∇u ≫ 0` is a §7-red-line-4 strengthening and is
  **not adopted** — H3 stays the ordinal `IsStronglyIncreasingOnOrthant`. (C¹/continuity of
  `∇u` is likewise a rejected strengthening; the elementary H2 permits a discontinuous
  gradient field.)
- **Rubinstein's `v = ∇u` proof route is REFUTED at boundary residues.**
  On `ℝ²₊`, `u(x₁,x₂) = w²` with `w` the nonnegative root of `w² − x₂w − x₁ = 0` satisfies
  all four hypotheses, yet `∇u(0,0) = (1,0)` (from `u(s,0) = s`, `u(0,t) = t²`). At the
  origin `D_≿(0) = {d ≥ 0, d ≠ 0}` (`e₂` improves: `u(0,λ) = λ² > 0`), but
  `D_{∇u}(0) = {d ≥ 0, d₁ > 0}` **omits the feasible in-orthant direction `e₂`**
  (`e₂ · ∇u = 0`) — a failure the feasibility restriction cannot fix. Hence the internal
  crux the `v = ∇u` route reduces to — **`aux_no_zero_gradient_at_residue`** ("at a residue
  no partial is zero") — is now **known mathematically FALSE** (this origin is a
  counterexample), a dead proof route, not merely open debt. **The faithful statement is NOT
  thereby disproved:** the conclusion needs only *some* `v`, and the repaired positive
  witness `v(0) = (1,1)` gives `D_{(1,1)}(0) = D_≿(0)`. Closing the weak statement in general
  reduces to `D_≿(x)` being a single feasible half-space (a *unique* supporting hyperplane of
  the convex improving cone) at every degenerate bundle — existence is standard, but
  uniqueness needs second-order (Hessian-type) information the book's elementary
  differentiability does not grant and Mathlib does not supply (no wedge counterexample is
  known either). Full counterexample in the code
  docstring (§ "Differentiable utility ⇒ differentiable preferences").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` = number of commodities (setup, p. 48) | `{K : ℕ}` (implicit, inferred from `w`) | FAITHFUL | the standing commodity count, a free datum; **no `K ≥ 1`** imposed (the Claim holds `K`-generally; content lives at `K ≥ 1`), matching every sibling L04 item |
| commodity space `X = ℝ^K₊` (setup, p. 48) | carrier `↥(nonnegOrthant K)` | FAITHFUL | reuses the `L04-D1` rendering of `{x : xₖ ≥ 0 ∀k}` — in particular the differentiability is rendered without an `EuclideanSpace`/`WithLp` retyping |
| `≿` a preference relation on `X` — complete + transitive (Lecture 1) | `(w : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the preference the Claim is about; `WeakPreference` = `L01-D2` (refl + complete-on-distinct + trans), borne by the input's *type*, not an added premise; under `Represents` these laws are automatic |
| the utility function `u` (the object represented by) | `(u : ↥(nonnegOrthant K) → ℝ)` | FAITHFUL | the book's `u : X → ℝ`, a genuine free input |
| **H1** — `u` **represents** `≿` (`x ≿ y ⟺ u(x) ≥ u(y)`) | `(hrep : Represents w u)` | FAITHFUL | the book's "represented by a utility function"; `Represents` = `L02-D1` (`∀ x y, w.rel x y ↔ u x ≥ u y`), a genuine free input (caller supplies `u` and the representation proof) |
| **H2** — `u` is **differentiable** (partials `∂u/∂xₖ`, and `lim_{ε→0}[u(x+εd)−u(x)]/ε = d·∇u(x)` for every `d`) | `(hdiff : IsDifferentiableUtility u)` = `∃ g, HasGradientField u g` | FAITHFUL | the book's elementary differentiability (p. 63): a gradient field `∇u` (existentially bound — `∇u` is determined by `u`) with the directional-derivative formula. Rendered as the explicit ε-δ limit over **feasible** `ε` (flag D: one-sided at boundary, and forced since `u` is defined only on `X`). `∇u` typed **raw** `Fin K → ℝ` — nonnegativity is **not** assumed (flag B: derived from H3), so the value is the explicit `∑ k, d k · g(x)ₖ`. Design call (Mathlib `fderiv`/`gradient` rejected — they demand a normed/inner-product domain the orthant lacks); disclosed for gate (a) |
| **H3** — `u` is **strongly monotonic** (strongly increasing: `(∀k, xₖ ≥ yₖ) ∧ x ≠ y ⇒ u(x) > u(y)`) | `(hmono : IsStronglyIncreasingOnOrthant u)` | FAITHFUL | the book's "strong monotonic … utility function `u`", read (extractor flag A) as `u` strongly increasing — the utility-side analogue of `IsStronglyMonotone` (`L04-D2`), equivalent to `w.IsStronglyMonotone` under H1; stated on `u` because the Claim's hypothesis is on `u` |
| **H4** — `u` is **quasi-concave** (`{x \| u(x) ≥ u(y)}` convex for every `y`) | `(hqc : IsQuasiconcaveOnOrthant u)` | FAITHFUL | the book's "quasi-concave … utility function"; `IsQuasiconcaveOnOrthant` (`L04-C3`) is the book's own upper-contour quasi-concavity, reused verbatim |
| continuity of `≿` (used in the book's proof "by continuity …") | — (**not** a hypothesis) | FAITHFUL | **derived** in the proof from H2 (`u` differentiable ⇒ continuous) + H1 (represented by a continuous `u` ⇒ `≿` continuous), exactly as the book says it follows; adding it as a premise on `≿` would be a silent strengthening (flag C) — a DRIFT — so it is **absent** |
| convexity of `≿` (used "by convexity of `≿`") | — (**not** a hypothesis) | FAITHFUL | **derived** from H4 (`u` quasi-concave ⇒ `≿` convex, via `L04-C3`); not a premise (flag C) |
| strong monotonicity of `≿` (used "by strong monotonicity of `≿`") | — (**not** a hypothesis) | FAITHFUL | **derived** from H3 (`u` strongly increasing ⇒ `≿` strongly monotone, under H1); not a premise (flag C) |
| gradient nonnegativity `∇u(x) ∈ ℝ^K₊` (needed so `v = ∇u` is a legal value function) | — (**not** a hypothesis) | FAITHFUL | **derived** from H3 (strong monotonicity ⇒ partials `≥ 0`) inside the proof (flag B); `HasGradientField`'s gradient is typed raw `Fin K → ℝ`, so this is not laundered into H2 |
| — (conclusion) — `≿` is **differentiable** | `w.IsDifferentiable` (`L04-D19`) | FAITHFUL | the book's conclusion `∀ x, ∃ v : X → ℝ^K₊, D_≿(x) = D_v(x)` (`L04-D19`), the witness `v` a whole function, quantified as **some** `v` (**not** pinned to `v = ∇u` — Rubinstein's `v = ∇u` route is refuted at boundary residues, see modeling note; the weak `∃ v` conclusion survives via a repaired positive witness). The book's quantifier is **any `x ∈ X`** (`X = ℝ^K₊`, boundary included); with `D_v` carrying the p. 61 feasibility convention (`L04-D17`, corrected) this is the faithful boundary-inclusive claim (the earlier feasibility-free reading of `D_v` made it false at boundary bundles). In the conclusion, not laundered into a premise |

- **Instances:** none (on the carrier `↥(nonnegOrthant K)` and on the direction/gradient space `Fin K → ℝ`).
- **Laundering:** the four premises H1–H4 are all genuine free inputs (properties of the supplied `u`, plus the representation). Nothing meant to be *proven* sits among them: continuity/convexity/strong-monotonicity of `≿` and the gradient's nonnegativity are **derived in the proof** (flags C, B), not premises; the value function `v` lives **inside the conclusion's `∃ v`** (`L04-D19`), not surfaced. The gradient `∇u` is existentially bound inside H2, typed **raw** (nonnegativity not smuggled). The preference laws are carried by `WeakPreference`'s type. **Sniff-test** (real-valued — difference quotients / directional derivatives, so `decide` cannot run — concrete joint-satisfiability witnesses): (a) on `K = 1`, the utility `u(x) = x₀` and the preference `x ≿ y ⟺ x₀ ≥ y₀` satisfy **all four** hypotheses simultaneously — H1 (`Represents`, by `rfl`), H2 (differentiable, constant gradient `∇u ≡ (1)`: the difference quotient is exactly `d₀ = ∑ₖ dₖ·1`), H3 (strongly increasing), H4 (quasi-concave, `u` linear); (b) the richer **boundary-degenerate** model `u = w²` on `ℝ²₊` (modeling note) also satisfies all four, with a vanishing partial at the origin — so the hypotheses are jointly satisfiable *and* genuinely reach the degenerate configuration. Hence the hypotheses are **jointly satisfiable** (not vacuous — no laundering made them jointly unsatisfiable) and the conclusion is a genuine (non-trivial) claim. (`decide` cannot run; these witnesses exhibit concrete satisfiability, and the auditor's independent stage-5 non-vacuity check is separate.)
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls surfaced for gate (a): **(i)** H2's differentiability rendered as an **explicit ε-δ directional-derivative limit over feasible `ε`** (one-sided at the boundary, flag D), with the gradient `∇u` **existentially bound and typed raw `Fin K → ℝ`** (its nonnegativity derived from H3, flag B — *not* assumed), and the dot product the explicit `∑ dₖ·∇u(x)ₖ`; Mathlib `fderiv`/`gradient`/`HasDerivWithinAt` were rejected (they force an inner-product/normed or totalized structure the orthant carrier lacks — consistent with the lecture's explicit-distance/`linearValue` convention). **(ii)** H3 read as `u` **strongly increasing** (flag A). **(iii)** continuity / convexity / strong monotonicity of `≿` are the book's own *consequences* of H1–H4 (flag C) and are **kept out of the hypotheses** — the load-bearing faithfulness point (any of them added on `≿` would be a silent strengthening / DRIFT). **(iv)** the conclusion is the **all-`x` claim** (every `x ∈ X = ℝ^K₊`, boundary included, per the book's "differentiable at any `x`") asking for **some** `v`, faithful at boundary bundles because `D_v` (`valueEvalSet`, `L04-D17`) carries the p. 61 feasibility convention (corrected from an earlier feasibility-free reading that made the Claim false at boundary bundles — out-of-orthant directions excluded from both sides). **(v)** `∇u ≫ 0` and C¹ were **re-examined and REJECTED as DRIFTs** (strengthenings of the ordinal H3 / of the elementary H2), so they do **not** appear in the signature; and Rubinstein's own `v = ∇u` proof route is **refuted at boundary residues** (the crux `aux_no_zero_gradient_at_residue` is now known mathematically FALSE, `u = w²` counterexample in the modeling note / code docstring) — but this refutes the *route*, not the *statement* (the weak `∃ v` conclusion survives via a repaired positive witness), and closing the faithful weak statement needs a supporting-hyperplane-uniqueness / second-order argument beyond the book's elementary differentiability and Mathlib. The Claim's registered signature is exactly the four faithful hypotheses, **unchanged**. `K` left free (no `K ≥ 1`).
