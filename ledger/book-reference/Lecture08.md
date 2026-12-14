# book-reference — Lecture 08 (Risk Aversion)

Faithfulness ledger for Lecture 08. **Format spec + example entry live in
[`_format.md`](_format.md).** Every entry keeps its per-hypothesis
FAITHFUL / LEAN-ONLY / OUR-ANSWER / BOOK-ISSUE / DRIFT table (`OUR-ANSWER` only on an
authored deliverable, per `_format.md`). When working an item, read `_format.md` + `_precedents.md` +
this file only.

---

### `L08-C1` — `Rubinstein.Lecture08.Lottery.firstOrderStochDom_iff_tailProb_ge`

- **Lean names:** `Rubinstein.Lecture08.Lottery.firstOrderStochDom_iff_tailProb_ge`
  (principal — the `G`-formulation, the one the book proves) and
  `Rubinstein.Lecture08.Lottery.firstOrderStochDom_iff_cdf_le` (the book's
  parenthetical alternative `F`-formulation, asserted in the same Claim), plus the
  lecture's setup vocabulary defined with them in
  `book/lean/Rubinstein/Lecture08/MonetaryLotteries.lean`:
  `Rubinstein.Lecture08.Lottery` (the space `L(Z)` of finite-support lotteries
  over a set `Z` of real numbers, printed p. 113),
  `Rubinstein.Lecture08.Lottery.expectedUtility` (the book's
  `Eu(p) = Σ_{z∈Z} p(z)u(z)`, printed p. 113),
  `Rubinstein.Lecture08.Lottery.FirstOrderStochDom` (the dominance relation
  `p D₁ q`, printed p. 114),
  `Rubinstein.Lecture08.Lottery.tailProb` (the book's `G(p, x) = Σ_{z≥x} p(z)`,
  printed p. 114), and `Rubinstein.Lecture08.Lottery.cdf` (the book's
  `F(p, x) = Σ_{z≤x} p(z)`, the CDF, printed p. 114).
- **Book:** Lecture 8 "Risk Aversion", section *First-Order Stochastic
  Dominance*, stated printed p. 114 (PDF p. 124), the section's first **"Claim"**
  (unnumbered); standing setup (`Z` a set of reals, possibly infinite;
  finite-support lotteries; `Eu`) printed p. 113; `D₁`, `G`, `F` introduced
  printed p. 114. · **Type:** Claim. · **Statement:** `p D₁ q` iff for all `x`,
  `G(p, x) ≥ G(q, x)` (alternatively, `p D₁ q` iff for all `x`,
  `F(p, x) ≤ F(q, x)`) — a biconditional over generic lotteries `p, q ∈ L(Z)`,
  both formulations asserted by the book.
- **Modeling:** `D₁` is defined by the book's gloss (B) — `Eu(p) ≥ Eu(q)` for all
  increasing `u` — not by gloss (A) (quantification over vNM + money-monotone
  preferences), per the extractor's scope call; "increasing" read as **strict**
  (`StrictMonoOn u Z`), `u`
  totalized to `ℝ → ℝ` but constrained and read only on `Z`, **no continuity**
  on `u` (gloss (B) as written); `L(Z)` a first-class structure (extension by
  zero to `ℝ`; finite support carrying total probability 1 — the intended
  reading of the book's literal `Y`-wording); sums are the finite-support `∑ᶠ`.
  Full rationale in the file docstrings
  (`book/lean/Rubinstein/Lecture08/MonetaryLotteries.lean`).
- **Precedent keys** (`_precedents.md`): cites `P-8` *not-carried* branch and
  `P-10`. Both citations added 2026-07-29, in the change that amended those two
  keys (`_precedents.md`'s re-filing rule). Neither adds a row: under `P-8` the
  p. 113 framing sentence is not imported (see the **Not carried** bullet below),
  and under `P-10` this item has **no `u` binder at all** — its `u` is quantified
  *inside* `D₁`, with `StrictMonoOn u Z`, so the totalization is recorded in
  prose and there is no row to classify.

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| standing (p. 113): the space of prizes `Z` is a set of real numbers — possibly infinite (the lecture's explicit point) | `{Z : Set ℝ}` (implicit) | FAITHFUL | the standing prize space, a free datum; **no finiteness** and no other constraint — `Z` is literally a set of reals, and all order/arithmetic lives on `ℝ` itself, so no typeclass instance lands anywhere |
| `p` a lottery in `L(Z)` (p. 113): a real function on `Z`, `p(z) ≥ 0` for all `z ∈ Z`, finite support, total probability 1 | `(p : Lottery Z)` | FAITHFUL | borne by the input's *type*; the structure's fields are exactly the book's conditions (`nonneg`, `support_subset`, `finite_support`, `total_one`), under the extension-by-zero rendering of "a real function on `Z`" and the intended finite-support reading of the book's literal "there is a finite set `Y` such that `Σ_{z∈Y} p(z) = 1`" (extractor flag 7 — the literal wording alone would not force vanishing outside `Y`) |
| `q` a lottery in `L(Z)`, same conditions | `(q : Lottery Z)` | FAITHFUL | same |
| — (conclusion, principal theorem) — "`p D₁ q` iff for all `x`, `G(p, x) ≥ G(q, x)`" | `p.FirstOrderStochDom q ↔ ∀ x : ℝ, p.tailProb x ≥ q.tailProb x` | FAITHFUL | the whole biconditional (both directions, to be proven), not a premise; the quantification over increasing `u` lives *inside* the definition of `D₁` (part of the statement's content, not a caller-supplied hypothesis); `∀ x` over all reals — the book defines `G` "for any lottery `p` and a number `x`" (extractor flag 5) |
| — (conclusion, alternative-formulation theorem) — "(alternatively, `p D₁ q` iff for all `x`, `F(p, x) ≤ F(q, x)`)" | `p.FirstOrderStochDom q ↔ ∀ x : ℝ, p.cdf x ≤ q.cdf x` | FAITHFUL | the book's parenthetical restatement, registered as its own theorem so the assertion is not silently dropped (extractor flag 6 — the book gives no separate argument for it, and only the fully `x`-quantified conditions correspond, not the pointwise ones) |

- **Not carried — the p. 113 framing sentence** (`P-8`, *not-carried* branch):
  `P-8` — **a framing sentence is not a hypothesis.**
  *"We will assume that `≿` satisfies **monotonicity**: if `a > b` then
  `[a] ≻ [b]`. **From hereon**, the discussion focuses on preference relations
  over the space of lotteries for which there is an **increasing and continuous**
  function `u`, such that the preference relation over lotteries is represented by
  the function `Eu(p) = Σ_{z∈Z} p(z)u(z)`."* (printed p. 113). Its rhetorical
  reach is lecture-global, but this item's hypotheses are exactly what its **own**
  printed sentence carries: p. 114's gloss reads *"`pD₁q` if `Eu(p) ≥ Eu(q)` for
  all **increasing** `u`"*, so "increasing" **is** carried (inside `D₁`, as
  `StrictMonoOn u Z`) and **continuity is not printed there and is not imported**.
  **No artifact is owed** — the burden falls on an *import*, never on the default.
- **Instances:** none — the signature carries no typeclass constraint on any free
  type (`Z : Set ℝ` is a plain set; `ℝ`'s order, arithmetic, and the
  finite-support sum `∑ᶠ` are Mathlib's fixed structure on the concrete type `ℝ`,
  not premises the caller must supply).
- **Laundering:** the theorems have **no Prop premises at all** — everything meant
  to be proven (both directions of each biconditional) is in the conclusion; the
  lotteries' well-formedness (nonnegativity, support in `Z`, finiteness, total 1)
  is the book's own definition of `L(Z)`, carried by the structure `Lottery`, not
  disguised as premises of the Claim; the quantifier over increasing `u` is part
  of `D₁`'s definitional content, not a hypothesis.
- **Verdict:** all rows **FAITHFUL**; **no DRIFT**, no LEAN-ONLY. Design calls
  surfaced for gate (a): (i) `D₁` defined by gloss (B) (`∀` increasing `u`,
  `Eu(p) ≥ Eu(q)`), the gloss the book's proof works with exclusively — gloss (A)
  (quantification over vNM + money-monotone preferences) is recorded in the
  docstring prose, not formalized (extractor flag 1, scope call delegated per the
  run policy);
  (ii) "increasing" = **strict** (`StrictMonoOn u Z`) — the book never says
  strict or weak; strict is the reading consistent with the strict monotonicity
  in money (`a > b ⇒ [a] ≻ [b]`, p. 113) and with the proof's all-increments-positive
  witness (extractor flag 2); (iii) **no continuity** on `u` — gloss (B) and the
  book's whole proof quantify over "all increasing `u`" with no continuity,
  though the standing p. 113 focus says "increasing and continuous" (extractor
  flag 3); (iv) `u` totalized to `ℝ → ℝ` with `StrictMonoOn u Z` — constrained
  and read only on `Z` (its finite supports), so this is exactly "an increasing
  function defined on `Z`", the extractor's inferred domain reading (flag 4);
  (v) `∀ x` ranges over **all reals** (the book defines `G` "for any … number
  `x`"; the alternative "`x ∈ Z`" reading was flagged — flag 5); (vi) the
  `F`-formulation registered as a **second theorem** of the same item (flag 6);
  (vii) `L(Z)` as a first-class structure — extension by zero, intended
  finite-support reading (flag 7) — after a Mathlib search found no match
  (`PMF` is `ℝ≥0∞`/`tsum`-based without finite support, `stdSimplex` needs
  `[Fintype]`, `Finsupp` has no probability conditions); Lecture 7's
  `Lottery` (= `stdSimplex`, `[Fintype Z]`) deliberately **not** reused — the
  lecture's explicit point is that `Z` may be infinite.

---

### `L08-C2` — `Rubinstein.Lecture01.WeakPreference.riskAverse_iff_concaveOn`

- **Lean names:** `Rubinstein.Lecture01.WeakPreference.riskAverse_iff_concaveOn`
  (principal; declared in `book/lean/Rubinstein/Lecture08/RiskAversion.lean`, placed in
  the `WeakPreference` namespace for dot-notation as Lecture 7's representation
  theorem was), plus the section's vocabulary defined with it in the same file:
  `Rubinstein.Lecture08.Lottery.degenerate` (the degenerate lottery `[x]`,
  recalled printed p. 113), `Rubinstein.Lecture08.Lottery.expectation` (the
  book's `E(p) = Σ_{z∈Z} p(z)·z`, printed p. 115), and
  `Rubinstein.Lecture01.WeakPreference.RiskAverse` (risk aversion of `≽`,
  printed p. 115).
- **Book:** Lecture 8 "Risk Aversion", section *Risk Aversion*, stated printed
  p. 116 (PDF p. 126) — the lecture's second **"Claim"** (unnumbered); `E(p)`
  and risk aversion introduced inline printed p. 115; `[x]` recalled printed
  p. 113. · **Type:** Claim — the **corrected self-set target**, paired with the
  book-literal record `L08-C2-book` (the printed p. 116 sentence over a generic
  prize space, registered verbatim and untouched, `BOOK-ISSUE`, never `DONE`). ·
  **Statement:** on a prize space closed under convex combination, a preference
  `≽` on `L(Z)` represented by the vNM utility function `u` (i.e. `Eu` represents
  `≽`) is risk averse iff `u` is concave — a genuine two-way biconditional.
- **Modeling:** `[E(p)]`'s presupposed membership **guarded** inside `RiskAverse`
  (not asserted, not hypothesized on `Z`); `hZ : Convex ℝ Z` added openly, its own
  BOOK-ISSUE row below; "concave" = Mathlib's `ConcaveOn ℝ Z u`; the p. 113
  framing sentence **not** imported (`P-8`); `u` totalized to `ℝ → ℝ` and read only
  on `Z` (`P-10`) — full rationale, book quotations and evidence in the
  docstrings of `book/lean/Rubinstein/Lecture08/RiskAversion.lean`.
- **Precedent keys** (`_precedents.md`): `P-7`, `RiskAverse` provision: `WeakPreference.RiskAverse`'s presupposed membership `E(p) ∈ Z` is **guarded** — a binder inside the universal (`∀ p (hE : E(p) ∈ Z), …`) — on `OWNER RULING 2026-08-05b` (`ledger/STATUS.md`), never hypothesized on `Z` (that is `P-2`). A **definiens component, not a hypothesis: no four-box row**, disclosed in the `def` docstring and in the entry row that carries the notion (its `— (conclusion) —` row, or its hypothesis row where the notion is a hypothesis).

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| standing (printed p. 113): *"the space of prizes `Z` is a set of real numbers"*, and *"While in Lecture 7 we assumed that the set `Z` is finite, we now apply the expected utility approach to an infinite set."* | `{Z : Set ℝ}` (implicit) | FAITHFUL | box 1: the standing prize space, a free datum (as in L08-C1); the binder places **no** condition on `Z` — no finiteness, no convexity — and no typeclass instance lands anywhere |
| Claim sentence: "Let `≿` be a preference on `L(Z)`" — the book's standing notion of preference (Lecture 1) | `(w : WeakPreference (Lottery Z))` | FAITHFUL | box 1: Lecture 1's Definition-2 bundle (reflexivity + completeness-on-distinct-pairs + transitivity), the standing meaning of "preference" every later lecture reuses; the lotteries' well-formedness (p. 113: nonneg, support ⊆ `Z`, finite support, total 1) is borne by the *type* `Lottery Z`, not by premises |
| the vNM utility function `u` (a real function on prizes) | `(u : ℝ → ℝ)` | FAITHFUL | box 1 (`P-10`): the book's `u` is a real function on the prizes; it is **totalized to `ℝ → ℝ` but constrained and read only on `Z`** — every occurrence of `u` in the statement is under `Eu` (which reads `u` only on a lottery's finite support ⊆ `Z`) or under a `…On … Z` predicate, so the values off `Z` are unconstrained and change nothing. The same rendering as L08-C1 / L08-C3 / L08-C4 |
| Claim sentence: "`≿` … represented by the vNM utility function `u`", i.e. `Eu(p) = Σ p(z)u(z)` represents `≽` | `(hrep : Represents w (Lottery.expectedUtility u))` | FAITHFUL | box 1: Lecture 2's `Represents`: `∀ p q, p ≽ q ↔ Eu(p) ≥ Eu(q)` — the *representation itself* is the given datum, not the vNM axioms plus the representation theorem (the book declines to extend that theorem to infinite `Z`, p. 113) |
| — (book-absent; **the condition we add**) | `(hZ : Convex ℝ Z)` | BOOK-ISSUE | box 3: absent from the printed p. 116 sentence and from the lecture's own setting — and **load-bearing: without it the statement as registered is false**. The book-literal record `L08-C2-book` is this signature with `hZ` deleted and nothing else changed, and it is refuted on an **infinite** prize space, so the warrant does not turn on how that p. 113 clause is read: take the book's own printed `Δ`-grid at `Δ = 1`, `Z = {x \| x = n for some integer n}` (*"a `Δ − grid` prize space `Z = {x \| x = nΔ for some integer n}`"*, printed p. 122 — infinite, and not convex), with `u = id`. Every hypothesis printed p. 116 carries is met there; the guarded `RiskAverse` **holds** (at `u = id` a lottery's expected utility is its expectation, so the comparison `u(E(p)) ≥ Eu(p)` is an equality wherever the guard fires) while `ConcaveOn ℝ Z id` **fails**, `Z` not being convex — so the biconditional is false. Further refuting instances, one of them under the **unguarded** printed inequality *"`u(αx + (1 − α)y) ≥ αu(x) + (1 − α)u(y)`"* (printed p. 116) rather than under `ConcaveOn`, are recorded with their compiling artifacts and provenance in this lecture's tracked audit log (`ledger/audit-log/Lecture08.md`). **The bound on the falsity claim, stated rather than left to be found:** it is conditional on the **guard** election of printed p. 115 — under the *asserted* reading the printed p. 116 Claim is a **theorem over an arbitrary prize space, with no condition on `Z`**, whose compiling witness is `printed_claim_is_a_theorem_under_assert`, with its provenance in the same tracked audit log — and on the **third** reading of *"concave"*, the printed inequality **guarded** by membership of the convex combination in `Z`, the `Δ`-grid instance is silent: at `u = id` the two sides of that inequality are the same number |
| — (conclusion) — "The preference relation `≿` is risk averse iff `u` is concave" | `w.RiskAverse ↔ ConcaveOn ℝ Z u` | FAITHFUL | the whole biconditional (both directions, to be proven), not a premise. **Two inherited elections, disclosed** (vocabulary test STEP 3), both electing between non-equivalent readings of the printed words, and this entry is the electing entry for both. **(1)** *"for any lottery `p`, `[E(p)] ≿ p`"* (printed p. 115) → **guarded**, not asserted: the printed sentence is an unrestricted universal with no antecedent and `[E(p)]` is a partial term, so it fixes neither placement, and **no row is FAITHFUL on that sentence alone**. Governing determination: the owner-delegated panel verdict (7) of 2026-08-02, implemented under `OWNER RULING 2026-08-05b` (`ledger/STATUS.md`). Gate artifact: `guard_reading_falsifies_the_printed_claim`, finding **F1** of the PASS-verdict `2026-08-02 — AUDIT-VERDICT of L08-C2 (…)` entry. **(2)** *"`u` is concave"* (printed p. 116, never defined there) → `ConcaveOn ℝ Z u`, which bundles `Convex ℝ Z`, rather than the printed inequality alone; the warrant is the book's own recalled property 2, *"The Jensen Inequality: For any finite sequence `(α_k)_{k=1,…,K}` of positive numbers that sum up to 1, `u(Σ_{k=1}^K α_k x_k) ≥ Σ_{k=1}^K α_k u(x_k)`"* (printed p. 115), which asserts the inequality **at the convex combination**. Gate artifact: finding **F2** of that same entry. On this statement election (2) is not load-bearing — `hZ` supplies the bundled conjunct outright. As for the weights, the book's proof establishes the inequality for `α ∈ (0,1)`; the endpoint cases `α ∈ {0,1}` are trivial equalities, so the two ranges coincide (Mathlib's own `concaveOn_iff_forall_pos`) |

- **Not carried — the p. 113 framing sentence** (`P-8`, *not-carried* branch):
  `P-8` — **a framing sentence is not a hypothesis.**
  *"We will assume that `≿` satisfies **monotonicity**: if `a > b` then
  `[a] ≻ [b]`. **From hereon**, the discussion focuses on preference relations
  over the space of lotteries for which there is an **increasing and continuous**
  function `u`, such that the preference relation over lotteries is represented by
  the function `Eu(p) = Σ_{z∈Z} p(z)u(z)`."* (printed p. 113). Its rhetorical
  reach is lecture-global, but this item's hypotheses are exactly what its **own**
  printed sentence carries — p. 116 prints a preference on `L(Z)` and its
  representation by `Eu`, and neither "increasing" nor "continuous" on `u` — so
  neither is imported and neither has a row. **No artifact is owed** — the burden
  falls on an *import*, never on the default.
- **Instances:** none — no typeclass constraint on any free type (`ConcaveOn` /
  `Convex` instantiate only `ℝ`'s own fixed structure).
- **Laundering:** none — both directions of the biconditional sit in the
  conclusion, the lotteries' well-formedness is borne by the type `Lottery Z`, and
  `hZ` is a free datum about the setting (which prize spaces we speak about), not
  a conclusion moved into the premises: it is stated openly as **ours**, and the
  printed sentence without it stays registered as `L08-C2-book`.
- **Verdict:** one **BOOK-ISSUE** row — `hZ : Convex ℝ Z`, book-absent and
  load-bearing, paired with the book-literal record **`L08-C2-book`**. Every other
  row **FAITHFUL**; no LEAN-ONLY, **no DRIFT**.

---

### `L08-C2-book` — `Rubinstein.Lecture01.WeakPreference.riskAverse_iff_concaveOn_book`

- **Lean names:** `Rubinstein.Lecture01.WeakPreference.riskAverse_iff_concaveOn_book`
  (declared in `book/lean/Rubinstein/Lecture08/RiskAversion.lean`, immediately after the
  corrected target); it reuses that item's registered vocabulary
  (`Lottery.degenerate`, `Lottery.expectation`, `WeakPreference.RiskAverse`)
  unchanged, and introduces no definiens of its own.
- **Book:** Lecture 8 "Risk Aversion", section *Risk Aversion*, stated printed
  p. 116 (PDF p. 126) — the lecture's second **"Claim"** (unnumbered). ·
  **Type:** Claim — the **book-literal record** of the printed sentence,
  registered verbatim and untouched and paired with the corrected self-set target
  `L08-C2`. · **Statement:** *"Let `≿` be a preference on `L(Z)` represented by
  the vNM utility function `u`. The preference relation `≿` is risk averse iff
  `u` is concave."*
- **Modeling:** none of its own — it is `L08-C2`'s statement with the added
  condition `hZ : Convex ℝ Z` **removed**, because that condition is ours and not
  the book's; every other rendering call is `L08-C2`'s, recorded there and in the
  code docstrings.
- **Eligibility (the vocabulary test, STEP 2 — the ink test): NO DELETION ⇒
  trigger A is CLOSED.** Printings **examined**, one line each (S-c).
  `[TARGET-2025]` — our own `book/rubinstein.pdf`, sha256
  `bbca1f091da852f145ec9c34c9ba9c19a187d9aab8cf659f32bc1e5f9a173161`, 194 pp,
  `Creator: BaKoMa TeX 11.40 27711P1748/166517659`, `Producer: Ariel Rubinstein`
  — carries the Claim at printed p. 116. `[PUP2020]` — sha256
  `fe3ee9fd16c9a596c9dad33c33d1e1ecf7a98a09e67ffc19440b1f57109484a2`, 187 pp,
  `Creator: BaKoMa TeX 11.40 27711P1748/166517659`, `Producer: Ariel Rubinstein`
  — the **same** two TeX strings as our file, hence the nearest fingerprinted
  obtainable ancestor — carries the Claim at its own printed p. 110, reading
  *"Let % be a preference on L(Z) represented by the vNM utility function u. The
  preference relation % is risk averse iff u is concave."* `[2E-2015]` — sha256
  `f7cea2c4f48c77d93dd25c30bbda83e051c6562a589256aac8cba1b5084a33f8`, 172 pp,
  `Creator: PDFCreator Version 1.7.3`, `Producer: GPL Ghostscript 9.10` — carries
  the Claim at its own printed p. 111, in those same words. (`pdftotext` prints
  `≽` as `%`.) **The diff: the registered sentence is word-for-word identical in
  all three printings**, so our copy carries every clause its ancestors carry,
  there is **no deletion**, and the sentence does not break off on its face ⇒
  this is no printing-damage record ⇒ STEP 3. Register rows **not examined**,
  named per S-c with nothing claimed of them: `[2E-PUP-PRINT]`, `[1E-2005]`, and
  the unobtained `[REV-2007-CH13]`, `[PRE2015-UNMAPPED]`, `[2E-PRINT-2007]`,
  `[SCAN-2019]`, `[2024-ANNOUNCED]`. **Procedure:** `curl` fetch plus
  `shasum -a 256` / `pdfinfo` fingerprint of both ancestors; `pdftotext -layout`
  extraction of all three files, the passage located by the case-sensitive string
  `risk averse iff`, each printed number read off that page's own running head,
  the three extracted sentences compared after collapsing whitespace and
  line-break hyphenation.
- **Eligibility (the vocabulary test, STEP 3 — ordinary shape).** Every term of
  the printed sentence has a **registered** rendering applicable at the object
  type this sentence applies it to, and the declaration is written from those and
  nothing else: *"a preference on `L(Z)`"* → `WeakPreference (Lottery Z)`
  (`L01-D2`); *"represented by the vNM utility function `u`"* →
  `Represents w (Lottery.expectedUtility u)`, whose two registered components are
  cited apart: `Represents` — registering entry `L02-D1` in
  `ledger/book-reference/Lecture02.md`, whose heading names
  `Rubinstein.Lecture02.Represents`; `Lottery.expectedUtility` — registering entry
  `L08-C1` in this file, whose **Lean names** bullet names
  `Rubinstein.Lecture08.Lottery.expectedUtility`; *"is risk averse"* →
  `WeakPreference.RiskAverse` (`L08-C2`); *"`u` is concave"* → `ConcaveOn ℝ Z u`
  (`L08-C2`, its `— (conclusion) —` row). This change introduces no new definiens.
- **Inherited elections, disclosed** (STEP 3's mandatory disclosure). **(1)**
  printed p. 115's *"for any lottery `p`, `[E(p)] ≿ p`"* → **guarded**, not
  asserted. Electing entry `L08-C2`, its `— (conclusion) —` row; gate artifact
  `guard_reading_falsifies_the_printed_claim` at finding **F1** of the
  `2026-08-02 — AUDIT-VERDICT of L08-C2
  (Rubinstein.Lecture01.WeakPreference.riskAverse_iff_concaveOn)` entry **whose
  Verdict line reads PASS** (`ledger/audit-log/Lecture08.md`); governing
  determination the owner-delegated panel verdict (7) of 2026-08-02, implemented
  under `OWNER RULING 2026-08-05b` (`ledger/STATUS.md`). **(2)** printed p. 116's
  *"concave"* → `ConcaveOn ℝ Z u` rather than the printed inequality alone.
  Electing entry `L08-C2`, same row; gate artifact finding **F2** of that same
  entry.

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| standing (printed p. 113): *"the space of prizes `Z` is a set of real numbers"*, and *"While in Lecture 7 we assumed that the set `Z` is finite, we now apply the expected utility approach to an infinite set."* — and the Claim's own sentence names no prize space | `{Z : Set ℝ}` (implicit) | FAITHFUL | box 1: the book's prize space, a free datum; the binder places **no** condition on `Z` — no finiteness, no convexity. **No binder places a condition on it, and none enters through a hypothesis's definiens either** — the reused `RiskAverse` guards the mean prize's availability rather than asserting it |
| Claim sentence: "Let `≿` be a preference on `L(Z)`" — the book's standing notion of preference (Lecture 1) | `(w : WeakPreference (Lottery Z))` | FAITHFUL | box 1: Lecture 1's Definition-2 bundle; the lotteries' well-formedness (p. 113) is borne by the *type* `Lottery Z`, not by premises |
| the vNM utility function `u` (a real function on prizes) | `(u : ℝ → ℝ)` | FAITHFUL | box 1: totalized to `ℝ → ℝ` but constrained and read only on `Z`, as in `L08-C2` |
| Claim sentence: "`≿` … represented by the vNM utility function `u`" | `(hrep : Represents w (Lottery.expectedUtility u))` | FAITHFUL | box 1: Lecture 2's `Represents` — the representation itself is the given datum (the book declines the vNM axiomatization on an infinite `Z`, p. 113) |
| — (conclusion) — "The preference relation `≿` is risk averse iff `u` is concave" | `w.RiskAverse ↔ ConcaveOn ℝ Z u` | FAITHFUL | the whole biconditional, exactly as printed, on a prize space carrying no condition; the two inherited elections are disclosed in the bullet above |

- **— (falsity of the printed sentence) —** The registered statement is **false**,
  and false on an **infinite** prize space, so the warrant does not turn on how
  printed p. 113's *"While in Lecture 7 we assumed that the set `Z` is finite, we
  now apply the expected utility approach to an infinite set."* is read. Take the
  book's own printed `Δ`-grid at `Δ = 1`, `Z = {x | x = n for some integer n}`
  (*"a `Δ − grid` prize space `Z = {x | x = nΔ for some integer n}`"*, printed
  p. 122 — infinite, and not convex), with `u = id`: every hypothesis printed
  p. 116 carries is met, the guarded `RiskAverse` **holds** (at `u = id` a
  lottery's expected utility is its expectation, so the comparison
  `u(E(p)) ≥ Eu(p)` is an equality wherever the guard fires) while
  `ConcaveOn ℝ Z id` **fails**, `Z` not being convex. Further refuting instances,
  one of them under the **unguarded** printed inequality
  *"`u(αx + (1 − α)y) ≥ αu(x) + (1 − α)u(y)`"* (printed p. 116) rather than under
  `ConcaveOn`, are recorded with their compiling artifacts and provenance in this
  lecture's tracked audit log (`ledger/audit-log/Lecture08.md`), finding **F1** of
  the PASS-verdict `2026-08-02 — AUDIT-VERDICT of L08-C2 (…)` entry among them.
  **What it is conditional on, and what it does not reach, both stated plainly:**
  it is conditional on the **guard** election of printed p. 115 — under the
  *asserted* reading this printed sentence is a **theorem over an arbitrary prize
  space, with no condition on `Z`**, whose compiling witness is
  `printed_claim_is_a_theorem_under_assert`, with its provenance in the same
  tracked audit log, and that reading is not the project's — and on the **third**
  reading of *"concave"*, that inequality **guarded** by membership of the convex
  combination in `Z`, the `Δ`-grid instance is silent: at `u = id` the two sides
  of that inequality are the same number.
- **Instances:** none — no typeclass constraint on any free type.
- **Laundering:** none — the record carries exactly the printed sentence's
  hypotheses and nothing else; the condition that would rescue it is registered
  only on the paired corrected target `L08-C2`, never here.
- **Verdict:** every row **FAITHFUL** to the printed sentence; no LEAN-ONLY, no
  BOOK-ISSUE row, **no DRIFT**. The **item** is `BOOK-ISSUE` and **never `DONE`**
  — earned by the counterexamples above — a **terminal** state, not a pending
  one (`OWNER RULING 2026-08-10`, `ledger/STATUS.md`: the printed sentence is
  never amended). Its paired corrected target is **`L08-C2`**, which carries
  `hZ : Convex ℝ Z` openly.

---

### `L08-C2-refute` — `Rubinstein.Lecture08.riskAverse_iff_concaveOn_book_is_false`

- **Lean names:** `Rubinstein.Lecture08.riskAverse_iff_concaveOn_book_is_false`
  (principal) and `Rubinstein.Lecture08.riskAverse_iff_unguarded_concave_ineq_is_false`
  (second), both declared in `book/lean/Rubinstein/Lecture08/RiskAversionRefutation.lean`. They are
  written in registered vocabulary — `WeakPreference` (`L01-D2`), `Represents` (`L02-D1`),
  `Lottery` and `Lottery.expectedUtility` (`L08-C1`), `WeakPreference.RiskAverse`
  (`L08-C2`) — and Mathlib's `ConcaveOn`, `Set.Infinite` and `Set.Ioo`, and introduce no
  definiens of their own.
- **Book:** Lecture 8 "Risk Aversion", section *Risk Aversion*, the Claim stated printed
  p. 116 (PDF p. 126). · **Type:** Theorem — a **self-set target**: the refutation the
  book-literal record `L08-C2-book` claims, registered as a library theorem (owner
  instruction 2026-10-11; scope fixed by the `2026-10-12 — PANEL RULING on L08-C4-refute
  OPEN-2` entry of `ledger/panel-rulings.md`, its `L08-C2` clause). · **Statement:** the
  Claim as `L08-C2-book` registers it fails on some infinite prize space; with the Claim's
  concavity read as the unguarded printed inequality, risk aversion still guarded, it fails
  too.
- **Inherited elections, disclosed.** **(1)** Risk aversion → `WeakPreference.RiskAverse`,
  **guarded**, in both declarations. Electing entry `L08-C2`, its `— (conclusion) —` row,
  election (1); gate artifact finding **F1** of the `2026-08-02 — AUDIT-VERDICT of L08-C2
  (Rubinstein.Lecture01.WeakPreference.riskAverse_iff_concaveOn)` entry whose Verdict line
  reads **PASS** (`ledger/audit-log/Lecture08.md`). **(2)** Concavity → `ConcaveOn ℝ Z u`,
  which bundles `Convex ℝ Z`, in the principal declaration only. Electing entry `L08-C2`,
  the same row, election (2); gate artifact finding **F2** of that same entry.

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| standing (printed p. 113): *"the space of prizes `Z` is a set of real numbers"* | `(Z : Set ℝ)` — existentially quantified in the principal declaration, under the negation in the second | FAITHFUL | box 1: the book's prize space — the refuted statement's `{Z : Set ℝ}` made an explicit binder; no typeclass instance lands on it |
| Claim (printed p. 116): *"Let `≿` be a preference on `L(Z)`"* | `∀ (w : WeakPreference (Lottery Z))`, under the negation (both declarations) | FAITHFUL | box 1: Lecture 1's preference (`L01-D2`); the lotteries' well-formedness is borne by the type `Lottery Z` (`L08-C1`) |
| Claim (printed p. 116): *"the vNM utility function `u`"* | `∀ (u : ℝ → ℝ)`, under the negation (both declarations) | FAITHFUL | **Principal declaration** — box 1 (`P-10`): the book's `u` is a real function on the prizes; it is **totalized to `ℝ → ℝ` but constrained and read only on `Z`** — every occurrence of `u` in the statement is under `Eu` (which reads `u` only on a lottery's finite support ⊆ `Z`) or under a `…On … Z` predicate, so the values off `Z` are unconstrained and change nothing. **Second declaration** — `P-10` does not reach it: the inequality transcribed at the `— (conclusion, second) —` row reads `u` at a combination of two prizes that need not lie in `Z`, so by that key's own last sentence the binder is four-boxed on its own — box 1, the book printing the function and that evaluation of it |
| Claim (printed p. 116): *"represented by"*, its object the function of the row above; the Claim's proof (printed p. 116): *"Eu represents `≿`"* | `Represents w (Lottery.expectedUtility u) →`, under the negation (both declarations) | FAITHFUL | box 1: Lecture 2's `Represents` (`L02-D1`) of `Lottery.expectedUtility u` (`L08-C1`) — the representation itself is the given datum |
| — (conclusion, principal) — Claim (printed p. 116): *"The preference relation `≿` is risk averse iff `u` is concave."* | `∃ Z : Set ℝ, Z.Infinite ∧ ¬ ∀ (w : WeakPreference (Lottery Z)) (u : ℝ → ℝ), Represents w (Lottery.expectedUtility u) → (w.RiskAverse ↔ ConcaveOn ℝ Z u)` | FAITHFUL | the refutation `L08-C2-book`'s `— (falsity of the printed sentence) —` bullet claims, at the infinite-prize-space scope it attaches: `Z.Infinite` is asserted of the prize space at which that record's registered statement fails, not assumed, and nothing is imported into the statement under the negation (`P-8`, *Not carried* bullet below); the printed biconditional stands under the negation, not as a premise; inherited elections (1) and (2) disclosed above. `P-7`, `RiskAverse` provision: `WeakPreference.RiskAverse`'s presupposed membership `E(p) ∈ Z` is **guarded** — a binder inside the universal (`∀ p (hE : E(p) ∈ Z), …`) — on `OWNER RULING 2026-08-05b` (`ledger/STATUS.md`), never hypothesized on `Z` (that is `P-2`). A **definiens component, not a hypothesis: no four-box row**, disclosed in the `def` docstring and in the entry row that carries the notion (its `— (conclusion) —` row, or its hypothesis row where the notion is a hypothesis). |
| — (conclusion, second) — the Claim's proof (printed p. 116): *"For all `α ∈ (0, 1)` and for all `x, y ∈ Z`, we have by risk aversion `[αx + (1 − α)y] ≿ αx ⊕ (1 − α)y` and thus `u(αx + (1 − α)y) ≥ αu(x) + (1 − α)u(y)`, that is, `u` is concave."* | `¬ ∀ (Z : Set ℝ) (w : WeakPreference (Lottery Z)) (u : ℝ → ℝ), Represents w (Lottery.expectedUtility u) → (w.RiskAverse ↔ ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Z, ∀ y ∈ Z, u (α * x + (1 - α) * y) ≥ α * u x + (1 - α) * u y)` | FAITHFUL | the refutation `L08-C2-book`'s `— (falsity of the printed sentence) —` bullet names under the **unguarded** printed inequality in place of `ConcaveOn`, risk aversion still guarded (inherited election (1), disclosed above): the inequality and its quantifier range written inline as this sentence prints them, with no membership condition on the combination. `P-7`, `RiskAverse` provision: `WeakPreference.RiskAverse`'s presupposed membership `E(p) ∈ Z` is **guarded** — a binder inside the universal (`∀ p (hE : E(p) ∈ Z), …`) — on `OWNER RULING 2026-08-05b` (`ledger/STATUS.md`), never hypothesized on `Z` (that is `P-2`). A **definiens component, not a hypothesis: no four-box row**, disclosed in the `def` docstring and in the entry row that carries the notion (its `— (conclusion) —` row, or its hypothesis row where the notion is a hypothesis). |

- **Not carried — a p. 113 framing sentence** (`P-8`, *not-carried* branch). `P-8` — **a framing
  sentence is not a hypothesis.** *"While in Lecture 7 we assumed that the set `Z` is finite, we
  now apply the expected utility approach to an infinite set."* (printed p. 113). Its rhetorical
  reach is lecture-global, but this item's hypotheses are exactly what its **own** printed
  sentence carries, and that sentence does not carry this condition. **No artifact is owed** —
  the burden falls on an *import*, never on the default.
- **Not carried — a p. 113 framing sentence** (`P-8`, *not-carried* branch). `P-8` — **a framing
  sentence is not a hypothesis.** *"We will assume that `≿` satisfies monotonicity: if `a > b` then
  `[a] ≻ [b]`. From hereon, the discussion focuses on preference relations over the space of
  lotteries for which there is an increasing and continuous function `u`, such that the preference
  relation over lotteries is represented by the function `Eu(p) = Σ_{z∈Z} p(z)u(z)`."* (printed
  p. 113). Its rhetorical reach is lecture-global, but this item's hypotheses are exactly what its
  **own** printed sentence carries, and that sentence does not carry this condition. **No artifact
  is owed** — the burden falls on an *import*, never on the default.

- **Instances:** none — no typeclass constraint on any free type.
- **Laundering:** none — neither declaration has a hypothesis; every condition of each refuted statement stands under its negation.
- **Verdict:** every row **FAITHFUL**; no LEAN-ONLY, no OUR-ANSWER, no BOOK-ISSUE row, **no DRIFT**.

---

### `L08-C3` — `Rubinstein.Lecture01.WeakPreference.moreRiskAverse_tfae`

- **Lean names:** `Rubinstein.Lecture01.WeakPreference.moreRiskAverse_tfae`
  (principal; declared in `book/lean/Rubinstein/Lecture08/MoreRiskAverse.lean`, placed in
  the `WeakPreference` namespace for dot-notation as L08-C2 was), plus the
  section's vocabulary defined with it in the same file:
  `Rubinstein.Lecture01.WeakPreference.IsCertaintyEquivalent` (the certainty
  equivalent `CE(p)` — a prize with `[CE(p)] ∼ p`, printed p. 116 — as a
  specification predicate),
  `Rubinstein.Lecture01.WeakPreference.MoreRiskAverse` (definition (1) of
  "`≿₁` is more risk averse than `≿₂`", printed p. 117),
  `Rubinstein.Lecture01.WeakPreference.MoreRiskAverseCE` (definition (2),
  printed p. 117), and `Rubinstein.Lecture08.IsConcaveTransformOn`
  (definition (3), printed p. 117 — a condition on the utilities `u₁`, `u₂`
  themselves, as the book states it).
- **Book:** Lecture 8 "Risk Aversion", section *The "More Risk Averse"
  Relation*, stated printed p. 118 (PDF p. 128) — the lecture's third
  **"Claim"** (unnumbered); the three definitions printed p. 117; the
  certainty equivalent printed p. 116 (section *Certainty Equivalence and the
  Risk Premium*). · **Type:** Claim. · **Statement:** if both `≽₁` and `≽₂`
  are preference relations on `L(Z)` represented by increasing and continuous
  vNM utility functions, and every lottery has a certainty equivalent under each —
  the condition the Claim's printed proof uses — then the three definitions of
  "`≿₁` is more risk averse than `≿₂`" are (pairwise) equivalent.
- **Modeling:** `CE` as the specification predicate `IsCertaintyEquivalent`
  (asserted membership, `P-7`); definition (2) read through it as a `∀∀`
  comparison; definition (3) as a `φ` satisfying the book's defining equation on
  `Z` with `ConcaveOn ℝ (u₂ '' Z) φ`; "the three definitions are equivalent" =
  `List.TFAE`; the printed proof's certainty-equivalent condition as `hCE`, at a
  prize `c ∈ Z` — full rationale in the docstrings of
  `book/lean/Rubinstein/Lecture08/MoreRiskAverse.lean`.

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| standing (printed p. 113): *"the space of prizes `Z` is a set of real numbers"*, and *"While in Lecture 7 we assumed that the set `Z` is finite, we now apply the expected utility approach to an infinite set."* | `{Z : Set ℝ}` (implicit) | FAITHFUL | the standing prize space, a free datum (as in L08-C1/C2); the binder places **no** condition on `Z` — no finiteness, no convexity — and no typeclass instance lands anywhere |
| Claim sentence: "both `≿₁` and `≿₂` are preference relations on `L(Z)`" — `≽₁` | `(w₁ : WeakPreference (Lottery Z))` | FAITHFUL | Lecture 1's Definition-2 bundle (reflexivity + completeness-on-distinct-pairs + transitivity), the standing meaning of "preference"; the lotteries' well-formedness (p. 113) is borne by the *type* `Lottery Z`, not by premises |
| same, `≽₂` | `(w₂ : WeakPreference (Lottery Z))` | FAITHFUL | same |
| the vNM utility function `u₁` | `(u₁ : ℝ → ℝ)` | FAITHFUL | box 1 (`P-10`): the book's `u₁` is a real function on the prizes; it is **totalized to `ℝ → ℝ` but constrained and read only on `Z`** — every occurrence of `u₁` in the statement is under `Eu` (which reads `u₁` only on a lottery's finite support ⊆ `Z`), under a `…On … Z` predicate or under a quantifier whose range is contained in `Z`, so the values off `Z` are unconstrained and change nothing; named data rather than `∃`-bound because the conclusion's definition (3) refers to these `u₁`, `u₂` (extractor flag 4, as extracted) |
| the vNM utility function `u₂` | `(u₂ : ℝ → ℝ)` | FAITHFUL | same, with `u₂` in place of `u₁` |
| "increasing" (`u₁`) | `(hmono₁ : StrictMonoOn u₁ Z)` | FAITHFUL | box 1 (`P-8`): printed in this item's **own** statement sentence (p. 118, *"represented by **increasing** and continuous vNM utility functions"*), and its printed proof uses it (*"Since `u₁` is increasing, `CE₂(p) ≥ CE₁(p)`"*). Read as **strict** — the reading the proof requires (extractor flag 1: `CE₂(p) ≥ CE₁(p)` is concluded from `u₁(CE₂(p)) ≥ u₁(CE₁(p))`, and definition (3)'s `u₂⁻¹` needs injectivity; the standing p. 113 monotonicity confirms) — the same reading fixed at L08-C1 |
| "increasing" (`u₂`) | `(hmono₂ : StrictMonoOn u₂ Z)` | FAITHFUL | same |
| "continuous" (`u₁`) | `(hcont₁ : ContinuousOn u₁ Z)` | FAITHFUL | box 1 (`P-8`): printed in this item's **own** statement sentence (p. 118, *"increasing and **continuous** vNM utility functions"*). Continuity of the function read on the prize set `Z` (the subspace sense — exactly "a continuous function defined on `Z`"); `ℝ`'s topology is Mathlib's fixed structure on the concrete type `ℝ`, no carrier instance |
| "continuous" (`u₂`) | `(hcont₂ : ContinuousOn u₂ Z)` | FAITHFUL | same |
| "represented by … vNM utility functions": `Eu₁` represents `≽₁` | `(hrep₁ : Represents w₁ (Lottery.expectedUtility u₁))` | FAITHFUL | Lecture 2's `Represents` — the representation itself is the given datum, not the vNM axioms plus the representation theorem (the book declines that extension to infinite `Z`, p. 113; as L08-C2) |
| `Eu₂` represents `≽₂` | `(hrep₂ : Represents w₂ (Lottery.expectedUtility u₂))` | FAITHFUL | same |
| the Claim's printed proof (printed p. 118): *"If (2), then (1): Consider a lottery `p` and a number `c` such that `p ≿₁ [c]`. By transitivity `[CE₁(p)] ≿₁ [c]` …"* and *"If (3), then (2): By definition, `Euᵢ(p) = uᵢ(CEᵢ(p))`."* | `(hCE : ∀ p : Lottery Z, (∃ c ∈ Z, Lottery.expectedUtility u₁ p = u₁ c) ∧ (∃ c ∈ Z, Lottery.expectedUtility u₂ p = u₂ c))` | FAITHFUL | box 1: printed in the result's own printed proof (`CLAUDE.md` §2.8, the printed context), and not in its own statement; imported (`P-8`) on a counterexample — the statement is false without it: `L08-C3-refute`'s principal declaration `Rubinstein.Lecture08.moreRiskAverse_tfae_without_ce_existence_is_false`, whose witness — `Z = {0, 1, 2, …}`, `u₁ x = max x (2x − 1)`, `u₂ = id` — meets every other hypothesis of `moreRiskAverse_tfae` and fails this one at the lottery `(2/5)[0] ⊕ (3/5)[3]`, whose `Eu₂ = 9/5` is `u₂` of no prize. Carried for every lottery and both preferences, at a prize `c ∈ Z`; under `hrepᵢ` the equation says exactly that `c` is a certainty equivalent of `p` (`Rubinstein.Lecture08.aux_isCE_iff`) |
| — (conclusion) — "the three definitions are equivalent" | `[w₁.MoreRiskAverse w₂, w₁.MoreRiskAverseCE w₂, IsConcaveTransformOn u₁ u₂ Z].TFAE` | FAITHFUL | the full pairwise equivalence (every direction, to be proven), not a premise; each list entry is the registered rendering of the book's definition (1) / (2) / (3), in the book's order. **Two elections, disclosed; this entry is the electing entry for both** (`_format.md`, *The election disclosure — the ELECTING entry's own row*). **Election, disclosed — the reading of definition (2).** Definition (2) (printed p. 117) reads *"`CE₂(p) ≥ CE₁(p)` for all `p`"*, comparing certainty equivalents that printed p. 116 defines as prizes and that need not exist, and it is rendered at the `∀∀` `MoreRiskAverseCE`: every certainty equivalent of `p` under `≽₁` is `≤` every certainty equivalent of `p` under `≽₂`. **Gate artifact:** finding **F2** of the `2026-08-02 — AUDIT-VERDICT of L08-C3-book (Rubinstein.Lecture01.WeakPreference.moreRiskAverse_tfae_book)` entry whose Verdict line reads *"one defect (F1)"*, of `ledger/audit-log/Lecture08.md`, landed in commit `7c909ac0`. The two readings not taken are not equivalent to this one, one computed separating instance each, both at `Z = {0, 2}` with `u₁ = exp`, `u₂ = id` and the preferences `Eu₁` and `Eu₂` represent, where `MoreRiskAverseCE` holds (a certainty equivalent `0` under `≽₂` forces the lottery `[0]`, whose only certainty equivalent under `≽₁` is `0`): **against the reading that asserts both certainty equivalents exist**, which fails there at `½[0] ⊕ ½[2]`, a lottery with no certainty equivalent under `≽₂`; **against the reading that takes `CEᵢ(p)` to be the real solution of `uᵢ(c) = Euᵢ(p)`**, which fails there at the same lottery, where it gives `CE₁ = log((1 + e²)/2) > 1 = CE₂`. **Does it bite here:** not against the first — under `hCE`, `hrep₁`, `hrep₂`, `hmono₁` and `hmono₂` every lottery has exactly one certainty equivalent under each preference, so `MoreRiskAverseCE` and that reading are the same condition on this statement; the second reads `uᵢ` off `Z`, where this statement places no condition on it (`P-10`). **Election, disclosed — the word *"concave"* of definition (3).** Definition (3) (printed p. 117) prints *"concave"* with no domain, and the Claim's printed proof executes it as an inequality at triples in the range of `u₂` (printed p. 118, quoted in the section comment *The three definitions of "more risk averse"* of `book/lean/Rubinstein/Lecture08/MoreRiskAverse.lean`); it is rendered at Mathlib's `ConcaveOn ℝ (u₂ '' Z) φ`, which bundles `Convex ℝ (u₂ '' Z)`. **Gate artifact:** the **F-3** bullet of the `2026-08-03 — AUDIT-VERDICT of L08-C3 (Rubinstein.Lecture01.WeakPreference.moreRiskAverse_tfae) — sixth gate round` entry of `ledger/audit-log/Lecture08.md`, landed in commit `c76452de`. That bare inequality is not equivalent to this one: at `Z = {0, 1, 2}` with `u₁ = u₂ = id` it holds with `φ = id`, while `IsConcaveTransformOn u₁ u₂ Z` fails, `u₂ '' Z` not being convex. **Does it bite here:** no — under `hCE` the set `u₂ '' Z` is convex, a convex combination of two of its points being `Eu₂` of a two-point lottery, which `hCE` places in it, so the two readings are the same condition on this statement. **`P-7` disclosure** (the row carrying the notion): list entry (2) is read through `IsCertaintyEquivalent`, whose prize-availability is **asserted inside the definiens** (`∃ hc : c ∈ Z, [c] ∼ p`) — never guarded, never hypothesized on `Z`; a definiens component, not a hypothesis, so **no four-box row** |

- **Not carried — the existence proviso of printed p. 116** (`P-8`, *not-carried* branch):
  `P-8` — **a framing sentence is not a hypothesis.** *"The existence of `CE(p)` is
  guaranteed by assuming that `≿` satisfies that there are `M > m` such that
  `[M] ≻ p ≻ [m]` and is continuous (in the sense that the sets `{c ∈ ℝ | [c] ≻ p}` and
  `{c ∈ ℝ | p ≻ [c]}` are open)."* (printed p. 116). Its rhetorical reach is the
  certainty equivalent of a lottery under a preference relation over `L(Z)`, but this
  item's **own** printed sentence does not carry this condition. **No artifact is owed**
  — the burden falls on an *import*, never on the default.
- **Instances:** none — no typeclass constraint on any free type (`ConcaveOn` /
  `ContinuousOn` / `List.TFAE` instantiate only `ℝ`'s own fixed structure and plain
  lists of `Prop`s).
- **Laundering:** none — the pairwise implications sit in the `TFAE` conclusion and the
  three definitions' content inside its list entries; `hCE` is not derivable from the
  other hypotheses, the witness of its row's counterexample meeting them all and failing
  it; the p. 113 framing monotonicity of `≽ᵢ` is not separately hypothesized (`P-8`).
- **Verdict:** every row **FAITHFUL**; no LEAN-ONLY, no BOOK-ISSUE row, **no DRIFT**.

---

### `L08-C3-refute` — `Rubinstein.Lecture08.moreRiskAverse_tfae_without_ce_existence_is_false`

- **Lean names:** `Rubinstein.Lecture08.moreRiskAverse_tfae_without_ce_existence_is_false` (principal),
  `Rubinstein.Lecture08.moreRiskAverse_iff_moreRiskAverseCE_is_false` (second) and
  `Rubinstein.Lecture08.moreRiskAverse_tfae_without_ce_existence_is_false_for_any_third_entry` (third), all
  declared in `book/lean/Rubinstein/Lecture08/MoreRiskAverseRefutation.lean`. They are written in
  registered vocabulary — `WeakPreference` (`L01-D2`), `Represents` (`L02-D1`), `Lottery`
  and `Lottery.expectedUtility` (`L08-C1`), `WeakPreference.MoreRiskAverse`,
  `WeakPreference.MoreRiskAverseCE` and `IsConcaveTransformOn` (`L08-C3`) — and Mathlib's
  `StrictMonoOn`, `ContinuousOn`, `Set.Infinite` and `List.TFAE`, and introduce no
  definiens of their own.
- **Book:** Lecture 8 "Risk Aversion", section *The "More Risk Averse" Relation*, the Claim
  stated printed p. 118 (PDF p. 128), its three definitions printed p. 117 (PDF p. 127).
  · **Type:** Theorem — a **self-set target**: the counterexample showing the Claim as
  `L08-C3` registers it false without its hypothesis `hCE`, registered as a library theorem
  (owner instruction 2026-10-11; scope fixed by the
  `2026-10-12 — PANEL RULING on L08-C4-refute OPEN-2` entry of `ledger/panel-rulings.md`,
  its `L08-C3` clause; described as the statement failing without that condition under
  `OWNER RULING 2026-12-12b`, `ledger/STATUS.md`, its rule 2). · **Statement:** the Claim as
  `L08-C3` registers it, with `hCE` deleted, fails on some infinite prize space; on some
  infinite prize space its first two definitions are then not equivalent; and with its third
  definition replaced by any proposition about `u₁`, `u₂` and `Z` it still fails on some
  infinite prize space.
- **Inherited elections, disclosed.** **(1)** Definition (2) → `WeakPreference.MoreRiskAverseCE`,
  the `∀∀` reading, in all three declarations. Electing entry `L08-C3`, its
  `— (conclusion) —` row, list entry (2); gate artifact finding **F2** of the
  `2026-08-02 — AUDIT-VERDICT of L08-C3-book (Rubinstein.Lecture01.WeakPreference.moreRiskAverse_tfae_book)`
  entry whose Verdict line reads *"one defect (F1)"* (`ledger/audit-log/Lecture08.md`).
  **(2)** The word *"concave"* of definition (3) → `IsConcaveTransformOn`, which bundles
  `Convex ℝ (u₂ '' Z)`, in the principal declaration only. Electing entry `L08-C3`, the
  same row, list entry (3); gate artifact the **F-3** bullet of the
  `2026-08-03 — AUDIT-VERDICT of L08-C3 (Rubinstein.Lecture01.WeakPreference.moreRiskAverse_tfae) — sixth gate round`
  entry (`ledger/audit-log/Lecture08.md`).

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| standing (printed p. 113): *"the space of prizes `Z` is a set of real numbers"* | `(Z : Set ℝ)` — existentially quantified (all three declarations) | FAITHFUL | box 1: the book's prize space — the refuted statement's `{Z : Set ℝ}` made an explicit binder; no typeclass instance lands on it |
| Claim (printed p. 118): *"If both `≿₁` and `≿₂` are preference relations on `L(Z)`"* — `≿₁` | `∀ (w₁ : WeakPreference (Lottery Z))`, under the negation (all three declarations) | FAITHFUL | box 1: Lecture 1's preference (`L01-D2`); the lotteries' well-formedness is borne by the type `Lottery Z` (`L08-C1`) |
| same, `≿₂` | `∀ (w₂ : WeakPreference (Lottery Z))`, under the negation (all three declarations) | FAITHFUL | same |
| Claim (printed p. 118): *"vNM utility functions"* — that of `≿₁` | `∀ (u₁ : ℝ → ℝ)`, under the negation (all three declarations) | FAITHFUL | **Principal and second declarations** — box 1 (`P-10`): the book's `u` is a real function on the prizes; it is **totalized to `ℝ → ℝ` but constrained and read only on `Z`** — every occurrence of `u` in the statement is under `Eu` (which reads `u` only on a lottery's finite support ⊆ `Z`) or under a `…On … Z` predicate, so the values off `Z` are unconstrained and change nothing. **Third declaration** — `P-10` does not reach it: the occurrence of `u₁` in its list entry `C u₁ u₂ Z` is under the binder `C`, which is not such an operator, so by that key's own last sentence the binder is four-boxed on its own — box 1, the book printing the function |
| same, that of `≿₂` | `∀ (u₂ : ℝ → ℝ)`, under the negation (all three declarations) | FAITHFUL | same, with `u₂` in place of `u₁` |
| Claim (printed p. 118): *"increasing"*; the Claim's proof (printed p. 118): *"Since `u₁` is increasing, `CE₂(p) ≥ CE₁(p)`."* — that of `≿₁` | `StrictMonoOn u₁ Z →`, under the negation (all three declarations) | FAITHFUL | box 1 (`P-8`): printed in this item's **own** statement sentence (printed p. 118, this row's Book cell), and its printed proof uses it (the same cell); read as **strict**, as `L08-C3`'s `(hmono₁ : StrictMonoOn u₁ Z)` row reads it |
| same, that of `≿₂` | `StrictMonoOn u₂ Z →`, under the negation (all three declarations) | FAITHFUL | same, as `L08-C3`'s `(hmono₂ : StrictMonoOn u₂ Z)` row reads it |
| Claim (printed p. 118): *"continuous"* — that of `≿₁` | `ContinuousOn u₁ Z →`, under the negation (all three declarations) | FAITHFUL | box 1 (`P-8`): printed in this item's **own** statement sentence (printed p. 118, this row's Book cell); continuity of the function read on the prize set `Z`, as `L08-C3`'s `(hcont₁ : ContinuousOn u₁ Z)` row reads it |
| same, that of `≿₂` | `ContinuousOn u₂ Z →`, under the negation (all three declarations) | FAITHFUL | same, as `L08-C3`'s `(hcont₂ : ContinuousOn u₂ Z)` row reads it |
| Claim (printed p. 118): *"represented by"*, its object the function of the `u₁` row | `Represents w₁ (Lottery.expectedUtility u₁) →`, under the negation (all three declarations) | FAITHFUL | box 1: Lecture 2's `Represents` (`L02-D1`) of `Lottery.expectedUtility u₁` (`L08-C1`) — the representation itself is the given datum |
| same, its object the function of the `u₂` row | `Represents w₂ (Lottery.expectedUtility u₂) →`, under the negation (all three declarations) | FAITHFUL | same |
| definition (3) (printed p. 117): *"Assume `Eu₁` and `Eu₂` represent `≿₁` and `≿₂`, respectively. The preference relation `≿₁` is more risk averse than `≿₂` if the function `ϕ = u₁ ∙ u₂⁻¹` defined by `u₁(t) = ϕ(u₂(t))`, is concave."* | `(C : (ℝ → ℝ) → (ℝ → ℝ) → Set ℝ → Prop)` (third declaration only) | FAITHFUL | box 1: the printed definition (3) with its word *"concave"* left unread — the binder ranges over every proposition about `u₁`, `u₂` and `Z`, the principal declaration's `IsConcaveTransformOn` among them |
| — (conclusion, principal) — Claim (printed p. 118): *"then the three definitions are equivalent."* | `∃ Z : Set ℝ, Z.Infinite ∧ ¬ ∀ (w₁ w₂ : WeakPreference (Lottery Z)) (u₁ u₂ : ℝ → ℝ), StrictMonoOn u₁ Z → StrictMonoOn u₂ Z → ContinuousOn u₁ Z → ContinuousOn u₂ Z → Represents w₁ (Lottery.expectedUtility u₁) → Represents w₂ (Lottery.expectedUtility u₂) → [w₁.MoreRiskAverse w₂, w₁.MoreRiskAverseCE w₂, IsConcaveTransformOn u₁ u₂ Z].TFAE` | FAITHFUL | the Claim as `L08-C3` registers it, with `hCE` deleted, false on an infinite prize space: `Z.Infinite` is asserted of the prize space at which it fails, not assumed, and nothing is imported into the statement under the negation (`P-8`, *Not carried* bullets below); the printed equivalence stands under the negation, not as a premise; inherited elections (1) and (2) disclosed above. **`P-7` disclosure** (the row carrying the notion): list entry (2) is read through `IsCertaintyEquivalent`, whose prize-availability is **asserted inside the definiens** (`∃ hc : c ∈ Z, [c] ∼ p`) — never guarded, never hypothesized on `Z`; a definiens component, not a hypothesis, so **no four-box row** |
| — (conclusion, second) — definition (1) (printed p. 117): *"The preference relation `≿₁` is more risk averse than `≿₂` if, for any lottery `p` and degenerate lottery `c`, `p ≿₁ c` implies that `p ≿₂ c`."*; definition (2) (printed p. 117): *"The preference relation `≿₁` is more risk averse than `≿₂` if `CE₂(p) ≥ CE₁(p)` for all `p`"*; their equivalence, as the `— (conclusion, principal) —` row's Book cell prints it | `∃ Z : Set ℝ, Z.Infinite ∧ ¬ ∀ (w₁ w₂ : WeakPreference (Lottery Z)) (u₁ u₂ : ℝ → ℝ), StrictMonoOn u₁ Z → StrictMonoOn u₂ Z → ContinuousOn u₁ Z → ContinuousOn u₂ Z → Represents w₁ (Lottery.expectedUtility u₁) → Represents w₂ (Lottery.expectedUtility u₂) → (w₁.MoreRiskAverse w₂ ↔ w₁.MoreRiskAverseCE w₂)` | FAITHFUL | the separation, on an infinite prize space, of list entries (1) and (2) of the Claim as `L08-C3` registers it with `hCE` deleted: `Z.Infinite` is asserted of the prize space at which the two list entries separate, not assumed, and nothing is imported into the statement under the negation (`P-8`, *Not carried* bullets below); list entry (1) against list entry (2), `IsConcaveTransformOn` on neither side, the equivalence standing under the negation, not as a premise; inherited election (1) disclosed above. **`P-7` disclosure** (the row carrying the notion): list entry (2) is read through `IsCertaintyEquivalent`, whose prize-availability is **asserted inside the definiens** (`∃ hc : c ∈ Z, [c] ∼ p`) — never guarded, never hypothesized on `Z`; a definiens component, not a hypothesis, so **no four-box row** |
| — (conclusion, third) — the equivalence the `— (conclusion, principal) —` row's Book cell prints, with definition (3) as the `(C : …)` row's Book cell transcribes it | `∃ Z : Set ℝ, Z.Infinite ∧ ¬ ∀ (w₁ w₂ : WeakPreference (Lottery Z)) (u₁ u₂ : ℝ → ℝ), StrictMonoOn u₁ Z → StrictMonoOn u₂ Z → ContinuousOn u₁ Z → ContinuousOn u₂ Z → Represents w₁ (Lottery.expectedUtility u₁) → Represents w₂ (Lottery.expectedUtility u₂) → [w₁.MoreRiskAverse w₂, w₁.MoreRiskAverseCE w₂, C u₁ u₂ Z].TFAE` | FAITHFUL | the Claim as `L08-C3` registers it, with `hCE` deleted and its list entry (3) replaced by `C u₁ u₂ Z`, false on an infinite prize space, at the scope the `(C : …)` row records: `Z.Infinite` is asserted of the prize space at which it fails, not assumed, and nothing is imported into the statement under the negation (`P-8`, *Not carried* bullets below); the equivalence stands under the negation, not as a premise; inherited election (1) disclosed above. **`P-7` disclosure** (the row carrying the notion): list entry (2) is read through `IsCertaintyEquivalent`, whose prize-availability is **asserted inside the definiens** (`∃ hc : c ∈ Z, [c] ∼ p`) — never guarded, never hypothesized on `Z`; a definiens component, not a hypothesis, so **no four-box row** |

- **Not carried — a p. 113 framing sentence** (`P-8`, *not-carried* branch). `P-8` — **a framing
  sentence is not a hypothesis.** *"While in Lecture 7 we assumed that the set `Z` is finite, we
  now apply the expected utility approach to an infinite set."* (printed p. 113). Its rhetorical
  reach is lecture-global, but this item's hypotheses are exactly what its **own** printed
  sentence carries, and that sentence does not carry this condition. **No artifact is owed** —
  the burden falls on an *import*, never on the default.
- **Not carried — a p. 113 framing sentence** (`P-8`, *not-carried* branch). `P-8` — **a framing
  sentence is not a hypothesis.** *"We will assume that `≿` satisfies monotonicity: if `a > b` then
  `[a] ≻ [b]`."* (printed p. 113). Its rhetorical reach is lecture-global, but this item's
  hypotheses are exactly what its **own** printed sentence carries, and that sentence does not
  carry this condition. **No artifact is owed** — the burden falls on an *import*, never on the
  default.
- **Not carried — `L08-C3`'s `hCE`** (`OWNER RULING 2026-12-12b`, `ledger/STATUS.md`, its
  rule 2): the certainty-equivalent condition printed in the Claim's own printed proof,
  transcribed at `L08-C3`'s `hCE` row; no declaration here carries it.

- **Instances:** none — no typeclass constraint on any free type.
- **Laundering:** none — only the third declaration takes a hypothesis, the free datum `C`; every condition of each refuted statement stands under its negation.
- **Verdict:** every row **FAITHFUL**; no LEAN-ONLY, no OUR-ANSWER, no BOOK-ISSUE row, **no DRIFT**.

---

### `L08-C4` — `Rubinstein.Lecture01.WeakPreference.utility_exponential_or_linear`

- **Lean names:** `Rubinstein.Lecture01.WeakPreference.utility_exponential_or_linear`
  (principal; declared in `book/lean/Rubinstein/Lecture08/InvarianceToWealth.lean`, placed
  in the `WeakPreference` namespace for dot-notation as L08-C2/C3 were), plus the
  section's vocabulary defined with it in the same file:
  `Rubinstein.Lecture08.Lottery.shift` (the wealth-shifted lottery `w + p`,
  printed p. 121), `Rubinstein.Lecture01.WeakPreference.InvariantToWealth`
  (invariance to wealth / constant absolute risk aversion, printed p. 121), and
  `Rubinstein.Lecture01.WeakPreference.MonotonicInMoney` (monotonicity in money,
  `a > b ⟹ [a] ≻ [b]`, printed p. 113).
- **Book:** Lecture 8 "Risk Aversion", sections *The Doctrine of Consequentialism*
  and *Invariance to Wealth*, stated printed p. 122 (PDF p. 132) — the lecture's
  fourth **"Claim"** (unnumbered); the wealth-shift `w + p`, the induced `≽_w`,
  and invariance to wealth introduced printed p. 121; monotonicity in money
  recalled printed p. 113. · **Type:** Claim — registered for the prize space
  `Z = ℝ` (carrier row). ·
  **Statement:** if `Eu` represents
  a preference `≽` on `L(ℝ)` that is monotonic, risk averse, and exhibits
  invariance to wealth (CARA), then the representing utility `u` is exponential
  (`u(x) = a − b·e^{−αx}`, `α > 0`) or linear (`u(x) = a + b·x`) — a one-way
  implication (not an iff).
- **Modeling:** prize space `Z = ℝ` — box 1, the rendering of the `Δ`-grid condition of the
  Claim's printed proof (carrier row below) — rendered as the carrier
  `Lottery (Set.univ : Set ℝ)`; `w + p` = `Lottery.shift`;
  invariance to wealth = `InvariantToWealth`; "monotonic" = `MonotonicInMoney` on
  `≽` (strict, = `u` strictly increasing under `hrep`, encoding the "increasing"
  content once); risk aversion the reused `RiskAverse`; the p. 113 framing
  sentence **not** imported, so neither "increasing" nor "continuous" is carried on
  `u` (`P-8`); conclusion = the disjunction of the two functional forms with
  `α > 0` book-stated — full rationale, book quotations and compiling evidence in
  the docstrings of `book/lean/Rubinstein/Lecture08/InvarianceToWealth.lean`.

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| the Claim's printed proof (printed p. 122): *"Let `Δ` be an arbitrary positive number. Verify that it is sufficient to prove the claim when we confine ourselves to a `Δ − grid` prize space `Z = {x \| x = nΔ for some integer n}`."* | carrier `Lottery (Set.univ : Set ℝ)` (structural, in the types; not a Prop binder or instance) | FAITHFUL | box 1: printed in the result's own printed proof (`CLAUDE.md` §2.8, the printed context), and not in its own statement; imported (`P-8`) on a counterexample — the statement is false without it: `L08-C4-refute`'s principal declaration `Rubinstein.Lecture08.utility_exponential_or_linear_on_prize_space_is_false`, on the prize space `Z = {0, 1, 2, …} ∪ {−1/3}`, which contains the `Δ`-grid for no `Δ > 0` (the grid contains the two negative reals `−Δ` and `−2Δ`, and `−1/3` is the only negative element of `Z`), the witness being risk averse under the guarded `RiskAverse` this entry's `hra` row discloses. The carrier renders the printed condition: a set of reals containing the `Δ`-grid for every `Δ > 0` contains each real `x` — in the grid of step `\|x\|` when `x ≠ 0`, and in every grid when `x = 0` — so it is `ℝ` |
| Claim sentence: "the preferences `≿`" — the book's standing notion of preference (Lecture 1) | `(w : WeakPreference (Lottery (Set.univ : Set ℝ)))` | FAITHFUL | Lecture 1's Definition-2 bundle (reflexivity + completeness-on-distinct-pairs + transitivity), the standing meaning of "preference"; the lotteries' well-formedness (p. 113) is borne by the *type* `Lottery`, not by premises |
| the vNM utility function `u` (a real function on prizes) | `(u : ℝ → ℝ)` | FAITHFUL | box 1 (`P-10`): the book's `u` is a real function on the prizes; it is **totalized to `ℝ → ℝ` but constrained and read only on `Z`** — every occurrence of `u` in the statement is under `Eu` (which reads `u` only on a lottery's finite support ⊆ `Z`), under a `…On … Z` predicate or under a quantifier whose range is contained in `Z`, so the values off `Z` are unconstrained and change nothing. |
| Claim sentence: "`Eu` represents the preferences `≿`", i.e. `Eu(p) = Σ p(z)u(z)` represents `≽` | `(hrep : Represents w (Lottery.expectedUtility u))` | FAITHFUL | Lecture 2's `Represents`: `∀ p q, p ≽ q ↔ Eu(p) ≥ Eu(q)` — the *representation itself* is the given datum, not the vNM axioms plus the representation theorem (the book declines that extension to infinite `Z`, p. 113; as L08-C2/C3) |
| Claim sentence: "`≿` … monotonic" (`a > b ⟹ [a] ≻ [b]`, p. 113) | `(hmono : w.MonotonicInMoney)` | FAITHFUL | the Claim's explicit monotonicity hypothesis, stated on `≽` as the book phrases it (strict `≻`); equals `StrictMono u` under `hrep`, so it carries the strict-increasing content **once** (not doubled with a separate `StrictMono u` — flag 2). `MonotonicInMoney` = `∀ a b, b < a → [a] ≻ [b]` on the degenerate lotteries |
| Claim sentence: "`≿` … exhibit risk aversion" | `(hra : w.RiskAverse)` | FAITHFUL | the reused `RiskAverse` (`[E(p)] ≽ p` for all `p`), the **weak** notion (flag 6 — admits risk neutrality, which is exactly why the *linear* case is permitted); `RiskAverse` **guards** the mean prize's availability (`∀ p (hE : E(p) ∈ Z), [E(p)] ≽ p`), and on `Z = ℝ` the guarded and the asserted readings are the **same proposition** — the membership `E(p) ∈ ℝ` holds of every lottery, so guarding the comparison by it and asserting it alongside the comparison come to the same thing — so the hypothesis carries the book's unrestricted "for any lottery `p`, `[E(p)] ≿ p`" and nothing beyond it, and this row is untouched by which of the two `RiskAverse` renders. `P-7`, `RiskAverse` provision: `WeakPreference.RiskAverse`'s presupposed membership `E(p) ∈ Z` is **guarded** — a binder inside the universal (`∀ p (hE : E(p) ∈ Z), …`) — on `OWNER RULING 2026-08-05b` (`ledger/STATUS.md`), never hypothesized on `Z` (that is `P-2`). A **definiens component, not a hypothesis: no four-box row**, disclosed in the `def` docstring and in the entry row that carries the notion (its `— (conclusion) —` row, or its hypothesis row where the notion is a hypothesis). |
| Claim sentence: "`≿` … invariance to wealth" (CARA); via the doctrine of consequentialism, `≽_w` independent of `w` (p. 121) | `(hciw : w.InvariantToWealth)` | FAITHFUL |  |
| — (conclusion) — "`u` must be exponential or linear" | `(∃ a b, ∀ x, u x = a + b * x) ∨ (∃ a b α, 0 < α ∧ ∀ x, u x = a - b * Real.exp (-(α * x)))` | FAITHFUL | the whole conclusion (to be proven), not a premise. The sign of `b` (implicitly forced by monotonicity, flag 5) is left unstated to match the book's loose "exponential or linear"; the grid form `a − b·((1−q)/q)^{x/Δ}` is the same family under `(1−q)/q = e^{−αΔ}` |

- **Instances:** none — no typeclass constraint on any free type. The carrier is
  `Lottery (Set.univ : Set ℝ)` (a concrete type, no free carrier); `Real.exp` and
  the finite-support sum `∑ᶠ` instantiate only `ℝ`'s own fixed structure.
  `Lottery.shift` is a total operation on `L(ℝ)` (no premise).
- **Not carried — *"increasing and continuous"* on `u`, from the p. 113 framing sentence**
  (`P-8`, *not-carried* branch): `P-8` — **a framing sentence is not a hypothesis.**
  *"We will assume that `≿` satisfies **monotonicity**: if `a > b` then `[a] ≻ [b]`.
  **From hereon**, the discussion focuses on preference relations over the space of
  lotteries for which there is an **increasing and continuous** function `u`, such
  that the preference relation over lotteries is represented by the function
  `Eu(p) = Σ_{z∈Z} p(z)u(z)`."* (printed p. 113). Its rhetorical reach is
  lecture-global, but this item's **own** printed sentence does not carry this
  condition. **No artifact is owed** — the burden falls on an *import*, never on the
  default. Monotonicity **is** carried, because p. 122 prints it in this item's own
  sentence (`hmono` row).
- **Not carried — differentiability, assumed by the Claim's second printed proof** (`CLAUDE.md`
  §2.8; `P-8`'s standard): the printed p. 122 opening of that proof, quoted in the section
  comment *The Claim (Lecture 8, printed p. 122)* of
  `book/lean/Rubinstein/Lecture08/InvarianceToWealth.lean`; a condition printed only in the
  result's own proof enters a registered statement only on a compiling counterexample, never
  on that proof's own steps.
- **Laundering:** none — both functional forms sit in the conclusion; the shift
  `w + p` is a total operation (well-formedness discharged inside the `def`) and
  the degenerate lotteries carry their domain fact `a ∈ ℝ` (`Set.mem_univ`), not a
  hypothesis; the three behavioural conditions are free data about *which*
  preference the Claim speaks of, and the carrier is the condition its row imports.
- **Verdict:** every row **FAITHFUL**; no LEAN-ONLY, no BOOK-ISSUE row, **no DRIFT**.
- **Precedent keys** (`_precedents.md`): `P-8` — its import clause at the carrier row, its
  *not-carried* branch at the first *Not carried* bullet and its standard at the second;
  `P-10` at the `u` row; `P-7`, its `RiskAverse` provision, at the `hra` row.

---

### `L08-C4-refute` — `Rubinstein.Lecture08.utility_exponential_or_linear_on_prize_space_is_false`

- **Lean names:** `Rubinstein.Lecture08.utility_exponential_or_linear_on_prize_space_is_false`
  (principal), `Rubinstein.Lecture08.utility_exponential_or_linear_or_rpow_is_false`
  (second), `Rubinstein.Lecture08.utility_exponential_or_linear_on_prize_space_is_false_wealth_level_prize`
  (third), `Rubinstein.Lecture08.utility_exponential_or_linear_on_prize_space_is_false_translation_closed`
  (fourth), `Rubinstein.Lecture08.utility_exponential_or_linear_on_prize_space_is_false_change_lotteries`
  (fifth) and `Rubinstein.Lecture08.exists_infinite_prize_space_utility_not_exponential_or_linear`
  (sixth), all declared in `book/lean/Rubinstein/Lecture08/InvarianceToWealthRefutation.lean`;
  plus the vocabulary over a general prize space their statements use, declared in
  `book/lean/Rubinstein/Lecture08/InvarianceToWealth.lean`:
  `Rubinstein.Lecture08.Lottery.ShiftAdmissible` (the wealth level `w` is admissible for `p`
  when the translation carries `p`'s prizes into `Z` — exactly when the book's `w + p`,
  printed p. 121, denotes a lottery over `Z`) and `Rubinstein.Lecture08.Lottery.shiftAt` (the
  wealth-shifted lottery `w + p` over a general prize space, printed p. 121).
- **Book:** Lecture 8 "Risk Aversion", section *Invariance to Wealth*, the Claim stated printed
  p. 122 (PDF p. 132), invariance to wealth defined printed p. 121 (PDF p. 131). · **Type:**
  Theorem — a **self-set target**: the counterexample showing the Claim as `L08-C4` registers
  it false without its condition that the prize space is `ℝ`, registered as a library theorem
  (owner instruction 2026-10-11; scope fixed by the
  `2026-10-12 — PANEL RULING on L08-C4-refute OPEN-2` entry of `ledger/panel-rulings.md`, its
  `L08-C4` clause; described as the statement failing without that condition under
  `OWNER RULING 2026-12-12b`, `ledger/STATUS.md`, its rule 2). · **Statement:** the Claim as
  `L08-C4` registers it, stated over a prize space `Z` in place of `ℝ`, fails on some infinite
  prize space — with its conclusion widened by `a + b·cˣ`, and with invariance to wealth at
  each of three further renderings, too — and on one infinite prize space it fails at a
  strictly increasing, continuous `u` while a second preference there fails invariance to
  wealth and a third fails risk aversion.
- **Inherited election, disclosed.** **(1)** Risk aversion → `WeakPreference.RiskAverse`,
  **guarded**, in all six declarations. Electing entry `L08-C2`, its `— (conclusion) —` row,
  election (1); gate artifact finding **F1** of the `2026-08-02 — AUDIT-VERDICT of L08-C2
  (Rubinstein.Lecture01.WeakPreference.riskAverse_iff_concaveOn)` entry whose Verdict line
  reads **PASS** (`ledger/audit-log/Lecture08.md`).

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| standing (printed p. 113): *"the space of prizes `Z` is a set of real numbers"* | `(Z : Set ℝ)` — existentially quantified (all six declarations) | FAITHFUL | box 1: the book's prize space, in place of `L08-C4`'s carrier `ℝ`; no typeclass instance lands on it |
| Claim (printed p. 122): *"the preferences `≿`"* | `∀ (w : WeakPreference (Lottery Z))`, under the negation (principal to fifth declarations) | FAITHFUL | box 1: Lecture 1's preference (`L01-D2`); the lotteries' well-formedness is borne by the type `Lottery Z` (`L08-C1`) |
| the function `u` inside `Eu`, as the p. 113 sentence transcribed in the second *Not carried* bullet below defines `Eu` | `∀ (u : ℝ → ℝ)`, under the negation (principal to fifth declarations) | FAITHFUL | box 1 (`P-10`): the book's `u` is a real function on the prizes; it is **totalized to `ℝ → ℝ` but constrained and read only on `Z`** — every occurrence of `u` in the statement is under `Eu` (which reads `u` only on a lottery's finite support ⊆ `Z`), under a `…On … Z` predicate or under a quantifier whose range is contained in `Z`, so the values off `Z` are unconstrained and change nothing. |
| Claim (printed p. 122): *"Assume that `Eu` represents"* | `Represents w (Lottery.expectedUtility u) →`, under the negation (principal to fifth declarations) | FAITHFUL | box 1: Lecture 2's `Represents` (`L02-D1`) of `Lottery.expectedUtility u` (`L08-C1`) — the representation itself is the given datum |
| Claim (printed p. 122): *"which are monotonic"*; its definiens (printed p. 113): *"We will assume that `≿` satisfies monotonicity: if `a > b` then `[a] ≻ [b]`."* | `(∀ (a b : ℝ) (ha : a ∈ Z) (hb : b ∈ Z), b < a → w.Strict (Lottery.degenerate a ha) (Lottery.degenerate b hb)) →`, under the negation (principal to fifth declarations) | FAITHFUL | box 1: printed in the Claim's own sentence (this row's Book cell), with the strict `≻` (`WeakPreference.Strict`); `ha`/`hb` are the domain facts placing the two degenerate lotteries (`Lottery.degenerate`, `L08-C2`) in `L(Z)`, not conditions on `Z` |
| Claim (printed p. 122): *"and exhibit risk aversion"*; its definiens (printed p. 115): *"We say that `≿` is risk averse if for any lottery `p`, `[E(p)] ≿ p`."* | `w.RiskAverse →`, under the negation (principal to fifth declarations) | FAITHFUL | box 1: the reused `WeakPreference.RiskAverse` (`L08-C2`), the **weak** notion, the mean prize's availability **guarded** — inherited election (1), disclosed above. `P-7`, `RiskAverse` provision: `WeakPreference.RiskAverse`'s presupposed membership `E(p) ∈ Z` is **guarded** — a binder inside the universal (`∀ p (hE : E(p) ∈ Z), …`) — on `OWNER RULING 2026-08-05b` (`ledger/STATUS.md`), never hypothesized on `Z` (that is `P-2`). A **definiens component, not a hypothesis: no four-box row**, disclosed in the `def` docstring and in the entry row that carries the notion (its `— (conclusion) —` row, or its hypothesis row where the notion is a hypothesis). |
| Claim (printed p. 122): *"and invariance to wealth"*; its definiens (printed p. 121): *"We say that the preference relation `≿` exhibits invariance to wealth (often called constant absolute risk aversion) if the induced preference relation `≿_w` is independent of `w`, that is, `(w + p) ≿ (w + q)` is true or false independent of `w`."*, with (printed p. 121) *"(where `w + p` is the lottery that awards a prize `w + x` with probability `p(x)`)"* | `(∀ (p q : Lottery Z) (v v' : ℝ) (hvp : p.ShiftAdmissible v) (hvq : q.ShiftAdmissible v) (hv'p : p.ShiftAdmissible v') (hv'q : q.ShiftAdmissible v'), w.rel (p.shiftAt hvp) (q.shiftAt hvq) ↔ w.rel (p.shiftAt hv'p) (q.shiftAt hv'q)) →`, under the negation (principal and second declarations) | FAITHFUL | box 1: the printed condition with `w + p` = `Lottery.shiftAt` (this entry's vocabulary) and the induced `≿_w` folded in, over the widest range of the wealth level, every `w` admissible for both lotteries (`Lottery.ShiftAdmissible`); the third, fourth and fifth declarations' invariance rows carry the other renderings, each in its own declaration, so no rendering is elected |
| the condition the principal-and-second-declaration invariance row's Book cell transcribes, with the wealth level a prize | `(∀ (p q : Lottery Z) (v v' : ℝ), v ∈ Z → v' ∈ Z → ∀ (hvp : p.ShiftAdmissible v) (hvq : q.ShiftAdmissible v) (hv'p : p.ShiftAdmissible v') (hv'q : q.ShiftAdmissible v'), w.rel (p.shiftAt hvp) (q.shiftAt hvq) ↔ w.rel (p.shiftAt hv'p) (q.shiftAt hv'q)) →`, under the negation (third declaration) | FAITHFUL | box 1: the printed condition at that narrowing — the range of the principal-and-second-declaration invariance row with `v ∈ Z` and `v' ∈ Z` added — registered as its own declaration beside the other renderings of this entry's invariance rows, so no rendering is elected |
| the same condition, with the translation by the wealth level carrying the whole prize space into itself | `(∀ (p q : Lottery Z) (v v' : ℝ), (∀ z ∈ Z, v + z ∈ Z) → (∀ z ∈ Z, v' + z ∈ Z) → ∀ (hvp : p.ShiftAdmissible v) (hvq : q.ShiftAdmissible v) (hv'p : p.ShiftAdmissible v') (hv'q : q.ShiftAdmissible v'), w.rel (p.shiftAt hvp) (q.shiftAt hvq) ↔ w.rel (p.shiftAt hv'p) (q.shiftAt hv'q)) →`, under the negation (fourth declaration) | FAITHFUL | box 1: the printed condition at that narrowing — the range of the principal-and-second-declaration invariance row with `∀ z ∈ Z, v + z ∈ Z` and `∀ z ∈ Z, v' + z ∈ Z` added — registered as its own declaration beside the other renderings of this entry's invariance rows, so no rendering is elected |
| the doctrine of consequentialism (printed p. 121): *"Formally, when starting with wealth `w`, denote by `≿_w` the agent's preferences over lotteries in which the prizes are interpreted as “changes” in wealth."* and *"`p ≿_w q` iff `w + p ≿ w + q`"*; the condition as the principal-and-second-declaration invariance row's Book cell transcribes it | `(∀ (p q : Lottery (Set.univ : Set ℝ)) (v v' : ℝ) (P Q P' Q' : Lottery Z), P.prob = (p.shift v).prob → Q.prob = (q.shift v).prob → P'.prob = (p.shift v').prob → Q'.prob = (q.shift v').prob → (w.rel P Q ↔ w.rel P' Q')) →`, under the negation (fifth declaration) | FAITHFUL | box 1: the printed condition on the book's own change-lottery object: `p`, `q` lotteries over arbitrary real changes (`Lottery (Set.univ : Set ℝ)`, `L08-C1`), `w + p` = `Lottery.shift` (`L08-C4`), and `P`, `Q`, `P'`, `Q'` the lotteries over `Z` that `v + p`, `v + q`, `v' + p`, `v' + q` are; registered as its own declaration beside the other renderings, so no rendering is elected |
| — (conclusion, principal) — Claim (printed p. 122): *"Then `u` must be exponential or linear."* | `∃ Z : Set ℝ, Z.Infinite ∧ ¬ ∀ (w : WeakPreference (Lottery Z)) (u : ℝ → ℝ), Represents w (Lottery.expectedUtility u) → (∀ (a b : ℝ) (ha : a ∈ Z) (hb : b ∈ Z), b < a → w.Strict (Lottery.degenerate a ha) (Lottery.degenerate b hb)) → w.RiskAverse → (∀ (p q : Lottery Z) (v v' : ℝ) (hvp : p.ShiftAdmissible v) (hvq : q.ShiftAdmissible v) (hv'p : p.ShiftAdmissible v') (hv'q : q.ShiftAdmissible v'), w.rel (p.shiftAt hvp) (q.shiftAt hvq) ↔ w.rel (p.shiftAt hv'p) (q.shiftAt hv'q)) → (∃ a b : ℝ, ∀ x ∈ Z, u x = a + b * x) ∨ (∃ a b α : ℝ, 0 < α ∧ ∀ x ∈ Z, u x = a - b * Real.exp (-(α * x)))` | FAITHFUL | the Claim as `L08-C4` registers it, stated over a prize space `Z` in place of `ℝ`, false on an infinite prize space: `Z.Infinite` is asserted of the prize space at which it fails, not assumed, and nothing is imported into the statement under the negation (`P-8`, *Not carried* bullets below); the printed implication standing under the negation, not as a premise; inherited election (1) disclosed above |
| — (conclusion, second) — the Claim's conclusion, as the `— (conclusion, principal) —` row's Book cell prints it | `∃ Z : Set ℝ, Z.Infinite ∧ ¬ ∀ (w : WeakPreference (Lottery Z)) (u : ℝ → ℝ), Represents w (Lottery.expectedUtility u) → (∀ (a b : ℝ) (ha : a ∈ Z) (hb : b ∈ Z), b < a → w.Strict (Lottery.degenerate a ha) (Lottery.degenerate b hb)) → w.RiskAverse → (∀ (p q : Lottery Z) (v v' : ℝ) (hvp : p.ShiftAdmissible v) (hvq : q.ShiftAdmissible v) (hv'p : p.ShiftAdmissible v') (hv'q : q.ShiftAdmissible v'), w.rel (p.shiftAt hvp) (q.shiftAt hvq) ↔ w.rel (p.shiftAt hv'p) (q.shiftAt hv'q)) → ((∃ a b : ℝ, ∀ x ∈ Z, u x = a + b * x) ∨ (∃ a b α : ℝ, 0 < α ∧ ∀ x ∈ Z, u x = a - b * Real.exp (-(α * x)))) ∨ (∃ a b c : ℝ, 0 < c ∧ ∀ x ∈ Z, u x = a + b * c ^ x)` | FAITHFUL | the principal declaration's statement, false on an infinite prize space with the conclusion's forms widened by `a + b·cˣ` for every base `c > 0`: `Z.Infinite` is asserted of the prize space at which it fails, not assumed, and nothing is imported into the statement under the negation (`P-8`, *Not carried* bullets below); the conclusion kept whole, the third disjunct written with the real power `c ^ x` (`Real.rpow`); the implication standing under the negation, not as a premise; inherited election (1) disclosed above |
| — (conclusion, third) — the Claim's conclusion, as the `— (conclusion, principal) —` row's Book cell prints it | `∃ Z : Set ℝ, Z.Infinite ∧ ¬ ∀ (w : WeakPreference (Lottery Z)) (u : ℝ → ℝ), Represents w (Lottery.expectedUtility u) → (∀ (a b : ℝ) (ha : a ∈ Z) (hb : b ∈ Z), b < a → w.Strict (Lottery.degenerate a ha) (Lottery.degenerate b hb)) → w.RiskAverse → (∀ (p q : Lottery Z) (v v' : ℝ), v ∈ Z → v' ∈ Z → ∀ (hvp : p.ShiftAdmissible v) (hvq : q.ShiftAdmissible v) (hv'p : p.ShiftAdmissible v') (hv'q : q.ShiftAdmissible v'), w.rel (p.shiftAt hvp) (q.shiftAt hvq) ↔ w.rel (p.shiftAt hv'p) (q.shiftAt hv'q)) → (∃ a b : ℝ, ∀ x ∈ Z, u x = a + b * x) ∨ (∃ a b α : ℝ, 0 < α ∧ ∀ x ∈ Z, u x = a - b * Real.exp (-(α * x)))` | FAITHFUL | the principal declaration's statement, false on an infinite prize space with invariance to wealth at the wealth-level-a-prize narrowing (the third declaration's invariance row): `Z.Infinite` is asserted of the prize space at which it fails, not assumed, and nothing is imported into the statement under the negation (`P-8`, *Not carried* bullets below); the implication standing under the negation, not as a premise; inherited election (1) disclosed above |
| — (conclusion, fourth) — the Claim's conclusion, as the `— (conclusion, principal) —` row's Book cell prints it | `∃ Z : Set ℝ, Z.Infinite ∧ ¬ ∀ (w : WeakPreference (Lottery Z)) (u : ℝ → ℝ), Represents w (Lottery.expectedUtility u) → (∀ (a b : ℝ) (ha : a ∈ Z) (hb : b ∈ Z), b < a → w.Strict (Lottery.degenerate a ha) (Lottery.degenerate b hb)) → w.RiskAverse → (∀ (p q : Lottery Z) (v v' : ℝ), (∀ z ∈ Z, v + z ∈ Z) → (∀ z ∈ Z, v' + z ∈ Z) → ∀ (hvp : p.ShiftAdmissible v) (hvq : q.ShiftAdmissible v) (hv'p : p.ShiftAdmissible v') (hv'q : q.ShiftAdmissible v'), w.rel (p.shiftAt hvp) (q.shiftAt hvq) ↔ w.rel (p.shiftAt hv'p) (q.shiftAt hv'q)) → (∃ a b : ℝ, ∀ x ∈ Z, u x = a + b * x) ∨ (∃ a b α : ℝ, 0 < α ∧ ∀ x ∈ Z, u x = a - b * Real.exp (-(α * x)))` | FAITHFUL | the principal declaration's statement, false on an infinite prize space with invariance to wealth at the translation-closed narrowing (the fourth declaration's invariance row): `Z.Infinite` is asserted of the prize space at which it fails, not assumed, and nothing is imported into the statement under the negation (`P-8`, *Not carried* bullets below); the implication standing under the negation, not as a premise; inherited election (1) disclosed above |
| — (conclusion, fifth) — the Claim's conclusion, as the `— (conclusion, principal) —` row's Book cell prints it | `∃ Z : Set ℝ, Z.Infinite ∧ ¬ ∀ (w : WeakPreference (Lottery Z)) (u : ℝ → ℝ), Represents w (Lottery.expectedUtility u) → (∀ (a b : ℝ) (ha : a ∈ Z) (hb : b ∈ Z), b < a → w.Strict (Lottery.degenerate a ha) (Lottery.degenerate b hb)) → w.RiskAverse → (∀ (p q : Lottery (Set.univ : Set ℝ)) (v v' : ℝ) (P Q P' Q' : Lottery Z), P.prob = (p.shift v).prob → Q.prob = (q.shift v).prob → P'.prob = (p.shift v').prob → Q'.prob = (q.shift v').prob → (w.rel P Q ↔ w.rel P' Q')) → (∃ a b : ℝ, ∀ x ∈ Z, u x = a + b * x) ∨ (∃ a b α : ℝ, 0 < α ∧ ∀ x ∈ Z, u x = a - b * Real.exp (-(α * x)))` | FAITHFUL | the principal declaration's statement, false on an infinite prize space with invariance to wealth on the book's own change-lottery object (the fifth declaration's invariance row): `Z.Infinite` is asserted of the prize space at which it fails, not assumed, and nothing is imported into the statement under the negation (`P-8`, *Not carried* bullets below); the implication standing under the negation, not as a premise; inherited election (1) disclosed above |
| — (conclusion, sixth) — the p. 113 sentence transcribed in the second *Not carried* bullet below, at the condition it places on `u`; the Claim's sentence, as the rows above transcribe it | `∃ Z : Set ℝ, Z.Infinite ∧ (∃ (w : WeakPreference (Lottery Z)) (u : ℝ → ℝ), StrictMono u ∧ Continuous u ∧ Represents w (Lottery.expectedUtility u) ∧ (∀ (a b : ℝ) (ha : a ∈ Z) (hb : b ∈ Z), b < a → w.Strict (Lottery.degenerate a ha) (Lottery.degenerate b hb)) ∧ w.RiskAverse ∧ (∀ (p q : Lottery Z) (v v' : ℝ) (hvp : p.ShiftAdmissible v) (hvq : q.ShiftAdmissible v) (hv'p : p.ShiftAdmissible v') (hv'q : q.ShiftAdmissible v'), w.rel (p.shiftAt hvp) (q.shiftAt hvq) ↔ w.rel (p.shiftAt hv'p) (q.shiftAt hv'q)) ∧ ¬ ((∃ a b : ℝ, ∀ x ∈ Z, u x = a + b * x) ∨ (∃ a b α : ℝ, 0 < α ∧ ∀ x ∈ Z, u x = a - b * Real.exp (-(α * x))))) ∧ (∃ (w : WeakPreference (Lottery Z)) (u : ℝ → ℝ), Represents w (Lottery.expectedUtility u) ∧ (∀ (a b : ℝ) (ha : a ∈ Z) (hb : b ∈ Z), b < a → w.Strict (Lottery.degenerate a ha) (Lottery.degenerate b hb)) ∧ w.RiskAverse ∧ ¬ (∀ (p q : Lottery Z) (v v' : ℝ) (hvp : p.ShiftAdmissible v) (hvq : q.ShiftAdmissible v) (hv'p : p.ShiftAdmissible v') (hv'q : q.ShiftAdmissible v'), w.rel (p.shiftAt hvp) (q.shiftAt hvq) ↔ w.rel (p.shiftAt hv'p) (q.shiftAt hv'q))) ∧ (∃ (w : WeakPreference (Lottery Z)) (u : ℝ → ℝ), Represents w (Lottery.expectedUtility u) ∧ (∀ (a b : ℝ) (ha : a ∈ Z) (hb : b ∈ Z), b < a → w.Strict (Lottery.degenerate a ha) (Lottery.degenerate b hb)) ∧ ¬ w.RiskAverse)` | FAITHFUL | on one infinite prize space: the principal declaration's hypotheses, in the vocabulary of the rows above, holding at a `u` that is strictly increasing and continuous on all of `ℝ` (`StrictMono u`, `Continuous u` — the condition this row's Book cell names) while its conclusion fails; and two further preferences on the same `L(Z)` — a second, `Eu`-represented, monotone and risk averse, failing the invariance hypothesis of the principal-and-second-declaration invariance row, and a third, `Eu`-represented and monotone, failing risk aversion. Each condition is asserted of the witness, none granted; inherited election (1) disclosed above. `P-7`, `RiskAverse` provision: `WeakPreference.RiskAverse`'s presupposed membership `E(p) ∈ Z` is **guarded** — a binder inside the universal (`∀ p (hE : E(p) ∈ Z), …`) — on `OWNER RULING 2026-08-05b` (`ledger/STATUS.md`), never hypothesized on `Z` (that is `P-2`). A **definiens component, not a hypothesis: no four-box row**, disclosed in the `def` docstring and in the entry row that carries the notion (its `— (conclusion) —` row, or its hypothesis row where the notion is a hypothesis). |

- **Not carried — a p. 113 framing sentence** (`P-8`, *not-carried* branch). `P-8` — **a framing
  sentence is not a hypothesis.** *"While in Lecture 7 we assumed that the set `Z` is finite, we
  now apply the expected utility approach to an infinite set."* (printed p. 113). Its rhetorical
  reach is lecture-global, but this item's hypotheses are exactly what its **own** printed
  sentence carries, and that sentence does not carry this condition. **No artifact is owed** —
  the burden falls on an *import*, never on the default.
- **Not carried — a p. 113 framing sentence** (`P-8`, *not-carried* branch). `P-8` — **a framing
  sentence is not a hypothesis.** *"From hereon, the discussion focuses on preference relations over
  the space of lotteries for which there is an increasing and continuous function `u`, such that the
  preference relation over lotteries is represented by the function `Eu(p) = Σ_{z∈Z} p(z)u(z)`."*
  (printed p. 113). Its rhetorical reach is lecture-global, but this item's hypotheses are exactly
  what its **own** printed sentence carries, and that sentence does not carry this condition. **No
  artifact is owed** — the burden falls on an *import*, never on the default.
- **Not carried — `L08-C4`'s prize space `ℝ`** (`OWNER RULING 2026-12-12b`, `ledger/STATUS.md`,
  its rule 2): the condition printed in the Claim's own printed proof, transcribed at
  `L08-C4`'s carrier row; no declaration here carries it.

- **Instances:** none — no typeclass constraint on any free type.
- **Laundering:** none — no declaration has a hypothesis; every condition of each refuted statement stands under its negation, and the sixth declaration asserts each condition it states.
- **Verdict:** every row **FAITHFUL**; no LEAN-ONLY, no OUR-ANSWER, no BOOK-ISSUE row, **no DRIFT**.
