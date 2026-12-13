# book-reference — Lecture 02 (Utility)

Faithfulness ledger for Lecture 02. **Format spec + example entry live in
[`_format.md`](_format.md).** Every entry keeps its per-hypothesis
FAITHFUL / LEAN-ONLY / OUR-ANSWER / BOOK-ISSUE / DRIFT table (`OUR-ANSWER` only on an
authored deliverable, per `_format.md`). When working an item, read `_format.md` + `_precedents.md` +
this file only.

---
### `L02-D1` — `Rubinstein.Lecture02.Represents`

- **Lean names** (one Definition, rendered as three `def`s from one core predicate):
  `Represents` (the core predicate "`U` represents `≿`"); `IsUtilityFunction` (the book's
  *name* "utility function", a definitional alias for `Represents`);
  `HasUtilityRepresentation` (the existential "`≿` has a utility representation").
- **Book:** Lecture 2, printed p. 12 (PDF p. 22), *"The Concept of Utility
  Representation"*; unnumbered, italicized **Definition**. · **Type:** Definition. ·
  **Statement:** a real-valued function `U : X → ℝ` *represents* a preference `≿` iff
  `∀ x y, (x ≿ y ⟺ U(x) ≥ U(y))`; such a `U` is a *utility function*, and `≿` *has a
  utility representation* iff some `U` represents it.
- **Modeling:** `Represents` is a first-class predicate (Mathlib's `RelHom` is only
  one-directional, `RelEmbedding` bundles injectivity `U` need not have, `OrderEmbedding`/
  `OrderIso` demand a `Preorder`/`LE` typeclass on `X` the book does not impose); `≿` reuses
  Lecture 1's `WeakPreference` (`x ≿ y = w.rel x y`); the three book notions are one core
  predicate with two thin aliases. Full rationale in the file docstring (§ "Modeling
  decisions").

| Book hypothesis / datum | Lean rendering | Status | Reason |
|---|---|---|---|
| `X` a set, no structure | `{X : Type*}`, no typeclass | FAITHFUL | book imposes nothing on `X` for this definition (finiteness enters only the later existence Theorem); no `Fintype`/`LinearOrder`/`DecidableEq`/nonemptiness added |
| `≿` a preference relation on `X` (reflexive, complete, transitive — Lecture 1) | `(w : WeakPreference X)` (dependency `L01-D2`) | FAITHFUL | the preference `≿` the function represents; reuses Definition 2, bundling the standing Lecture-1 laws, caller-supplied. `x ≿ y = w.rel x y` |
| `U : X → ℝ` a real-valued function on `X` | `(U : X → ℝ)` | FAITHFUL | the candidate utility function; given datum, no injectivity/monotonicity/continuity condition imposed |
| codomain order `≥` on `ℝ` (the standard total order) | `≥` on `ℝ` (via `Mathlib.Data.Real.Basic`) | FAITHFUL | the standard order on the reals, exactly as the book compares `U(x) ≥ U(y)`; orientation "higher = better" is the book's |
| `∀ x, y ∈ X` unrestricted (diagonal `x = y` included) | `∀ x y : X` (no `x ≠ y` guard) | FAITHFUL | the book writes "for all `x, y ∈ X`" with no distinctness restriction — deliberately *unlike* `WeakPreference.complete`'s distinct-pairs field; none added |
| — (defined predicate) — `U` **represents** `≿`: `∀ x y, (x ≿ y ⟺ U(x) ≥ U(y))` | `def Represents w U := ∀ x y, w.rel x y ↔ U x ≥ U y` | FAITHFUL | the definition's content — the nested biconditional in both directions; the notion being defined, not a premise |
| — (defined name) — `U` is a **utility function** for `≿` | `def IsUtilityFunction w U := Represents w U` | FAITHFUL | the book's *name* for a representing `U`; definitional alias, no added content |
| — (defined property) — `≿` **has a utility representation** | `def HasUtilityRepresentation w := ∃ U : X → ℝ, Represents w U` | FAITHFUL | the book's existential property; direct transcription of "there exists a `U` representing `≿`" |

- **Instances:** none. (No typeclass on `X`; `ℝ`'s order comes from its own Mathlib
  instances, carried by the codomain, not imposed on the carrier `X`.)
- **Laundering:** Definition, no conclusion to launder. `Represents` is the notion *being
  defined*; the reflexivity/completeness/transitivity of `≿` are the standing meaning of
  "preference relation" (bundled in the reused `WeakPreference`), not conditions invented
  here. No injectivity/strictness/monotonicity on `U` and no finiteness/cardinality on `X`
  are added — the existence Theorem's finiteness is deliberately kept out of this definition.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. **Packaging note (statement-smith's
  delegated, owner-authorized call, for gate (a) review):** rendering the one italicized
  sentence as *three* `def`s (`Represents` core + `IsUtilityFunction` alias +
  `HasUtilityRepresentation` existential) — the extractor's recommended packaging — is a
  presentation choice, not a faithfulness one; the mathematical content is identical to a
  single combined definition. Recorded here and in the file docstring for the auditor/owner
  to confirm.

---

### `L02-C1` — `Rubinstein.Lecture02.represents_comp_strictMono`

- **Book:** Lecture 2, p. 13 (PDF p. 23), *"The Concept of Utility Representation"*;
  unnumbered **Claim**. · **Type:** Claim (one obligation). · **Statement:** if `U`
  represents a preference `≿` and `f : ℝ → ℝ` is strictly increasing, then the composite
  `V = f ∘ U` also represents `≿` (so a representable preference has infinitely many
  representations).
- **Modeling:** "strictly increasing `f : ℝ → ℝ`" = Mathlib `StrictMono f`
  (`∀ ⦃a b⦄, a < b → f a < f b`, the book's standard reading verbatim; bundles nothing
  extra, and on `ℝ` gives the two-directional order-reflection `StrictMono.le_iff_le` the
  proof needs); `f` strictly increasing on **all** of `ℝ` (not narrowed to `range U`);
  `V = f ∘ U`; conclusion in the book's orientation `a ≿ b ⟺ V(a) ≥ V(b)`. Full rationale
  in the file docstring (§ "Claim — strictly increasing transforms preserve representation").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `X` a set, no structure | `{X : Type*}`, no typeclass | FAITHFUL | book imposes nothing on `X`; no `Fintype`/`LinearOrder`/`DecidableEq`/nonemptiness added |
| `≿` a preference relation on `X` (reflexive, complete, transitive — Lecture 1; standing) | `(w : WeakPreference X)` (dependency `L01-D2`) | FAITHFUL | the preference the Claim is about; reuses Definition 2, bundling the standing Lecture-1 laws (the proof invokes none of them — extractor Flag C — but the conclusion "`V` represents `≿`" is stated in its terms, so the preference is the standing context, not an added premise) |
| `U : X → ℝ` a real-valued function on `X` | `(U : X → ℝ)` | FAITHFUL | the given utility function; no injectivity/monotonicity/continuity imposed |
| `f : ℝ → ℝ`, the transforming function | `(f : ℝ → ℝ)` | FAITHFUL | the given transform, on all of `ℝ` (domain not narrowed to `range U` — extractor Flag B) |
| `U` **represents** `≿` (hypothesis (i)) | `(hU : Represents w U)` (dependency `L02-D1`) | FAITHFUL | antecedent (i); the book's "`U` represents `≿`" verbatim |
| `f` **strictly increasing** (hypothesis (ii)) | `(hf : StrictMono f)` | FAITHFUL | antecedent (ii); `StrictMono` = `∀ ⦃a b⦄, a < b → f a < f b`, the standard reading (extractor Flag A), reusing Mathlib and bundling nothing extra — no continuity/surjectivity/differentiability smuggled in |
| — (conclusion) — `V = f ∘ U` represents `≿` (`a ≿ b ⟺ V(a) ≥ V(b)`) | `Represents w (f ∘ U)` | FAITHFUL | the conclusion (to be proven), not a premise; same orientation as `U` (extractor Flag D) |

- **Instances:** none. (No typeclass on `X`; `ℝ`'s `LinearOrder` — the source of
  `StrictMono.le_iff_le` — is carried by the codomain `ℝ`, not imposed on the carrier `X`.)
- **Laundering:** none — the conclusion "`f ∘ U` represents `≿`" sits in the conclusion,
  not among the hypotheses; all rows are external inputs (carrier, preference, `U`, `f`, the
  two antecedents `U` represents `≿` and `f` strictly increasing). The reflexivity/
  completeness/transitivity of `≿` are the standing meaning of "preference" (bundled in the
  reused `WeakPreference`), not extra premises — and are in fact unused by the proof
  (extractor Flag C, an observation, not a defect). `f`'s domain is kept as all of `ℝ`, not
  narrowed to `range U`, faithful to the book's `f : ℝ → ℝ` (extractor Flag B).
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT.

---

### `L02-L1` — `Rubinstein.Lecture01.WeakPreference.exists_isMinimalIn_and_isMaximalIn`

- **Lean names** (one Lemma, with two supporting `def`s):
  `Rubinstein.Lecture01.WeakPreference.IsMinimalIn` (minimal element of a set, `def`
  predicate); `Rubinstein.Lecture01.WeakPreference.IsMaximalIn` (maximal element, `def`
  predicate); and the principal statement
  `Rubinstein.Lecture01.WeakPreference.exists_isMinimalIn_and_isMaximalIn`. (All three
  are placed under the `Rubinstein.Lecture01.WeakPreference` namespace, from the
  `Rubinstein.Lecture02` module, so `w.IsMinimalIn` dot notation resolves; they are
  Lecture-2 content on the Lecture-1 structure.)
- **Book:** Lecture 2, pp. 13–14 (PDF pp. 23–24), *"Existence of a Utility
  Representation"*; unnumbered inline **Definition** of "minimal" + unnumbered
  **Lemma**. · **Type:** Lemma (one obligation; with an inline auxiliary Definition). ·
  **Statement:** every nonempty finite subset `A ⊆ X` has a `≿`-minimal element (an
  `a ∈ A` with `x ≿ a` for all `x ∈ A`) and, similarly, a `≿`-maximal element (an
  `a ∈ A` with `a ≿ x` for all `x ∈ A`).
- **Modeling:** minimality/maximality stated **relative to the set `A`** (quantifier
  over `x ∈ A`, `a ∈ A` required), the reusable notion the Lemma proves and the next
  Claim cites — the book's inline bare-`X` phrasing is its special case (extractor flag
  [F2]); via the **weak** `≿` (`a ≾ x` ⟺ `x ≿ a`), not strict `≻`. First-class `def`s
  on `WeakPreference`, **not** Mathlib `Minimal`/`IsLeast`/`IsMin` (which need an
  `LE`/`Preorder` typeclass on `X` the book does not impose). Finite subset = `Finset X`
  (no typeclass on `X`); nonemptiness explicit (extractor flag [F1]). Full rationale in
  the file docstring (§ "Minimal / maximal element of a finite set …").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `X` a set, no structure | `{X : Type*}`, no typeclass | FAITHFUL | book imposes nothing on `X`; no `Fintype`/`DecidableEq`/`LinearOrder`/nonemptiness on `X` added |
| `≿` a preference relation on `X` (reflexive, complete, transitive — Lecture 1; standing) | `(w : WeakPreference X)` (dependency `L01-D2`) | FAITHFUL | the preference the Lemma is about; reuses Definition 2, bundling the standing Lecture-1 laws. The proof uses reflexivity + transitivity, with completeness making the two induction cases exhaustive (extractor flag [F4]); the Lemma is *stated* for a preference relation, so all three stay — not dropped, not added-to |
| `A ⊆ X`, `A` **finite** | `(A : Finset X)` | FAITHFUL | "finite subset of `X`" rendered as `Finset X` — literally a finite set of elements of `X`, carrying no typeclass on `X` (no `DecidableEq`/`Fintype` smuggled); the `⊆ X` is automatic (elements are of `X`) |
| `A` **nonempty** (inferred; book's induction bottoms out at a singleton) | `(hA : A.Nonempty)` | FAITHFUL | extractor flag [F1]: a minimal element cannot exist in `∅`; the book silently assumes `A ≠ ∅`. A genuine external input (caller supplies a nonempty set), not laundering — the empty set is a real counterexample to the bare wording |
| `a ∈ A` is *minimal* if `a ≾ x` for all `x ∈ A`, i.e. `x ≿ a` for all `x ∈ A` | `def WeakPreference.IsMinimalIn w A a := a ∈ A ∧ ∀ x ∈ A, w.rel x a` | FAITHFUL | direct transcription of the inline definition, relativized to `A` (flag [F2]); weak `≿`, not strict `≻`; `a ∈ A` because a minimal element *of `A`* lies in `A` |
| `a ∈ A` is *maximal* if `a ≿ x` for all `x ∈ A` ("similarly") | `def WeakPreference.IsMaximalIn w A a := a ∈ A ∧ ∀ x ∈ A, w.rel a x` | FAITHFUL | the symmetric mirror (flag [F3]); the faithful reading of the book's "(similarly, there is a maximal element)", which it states but does not spell out |
| — (conclusion) — `A` has a minimal element **and** a maximal element | `(∃ a, w.IsMinimalIn A a) ∧ (∃ a, w.IsMaximalIn A a)` | FAITHFUL | the conjunction of two existentials (to be proven), not premises; the book states both together, the maximal one "similarly" |

- **Instances:** none. (In particular no `[Fintype X]`/`[DecidableEq X]`/order/nonemptiness
  typeclass on the carrier `X`; `Finset X` itself imposes nothing on `X`, and any
  decidability the induction proof needs is a proof-internal matter, not a signature
  instance.)
- **Laundering:** none — the existence of the minimal and maximal elements is the
  **conclusion** (a conjunction of two `∃`), not a premise; all rows are external inputs
  (carrier, preference `w`, the finite set `A`, its nonemptiness). The two `def`s are the
  book's inline notions, not laundered hypotheses; completeness of `≿` is the standing
  meaning of "preference" (bundled in `WeakPreference`), used inside the proof to make the
  two cases exhaustive, not an added premise (extractor flag [F4]).
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. Four extractor flags [F1]–[F4] all
  resolved FAITHFUL (nonemptiness added as a genuine input; minimal/maximal relativized to
  `A`; maximal is the faithful mirror of "similarly"; all three preference laws kept).

---

### `L02-C2` — `Rubinstein.Lecture01.WeakPreference.exists_natValued_representation`

- **Book:** Lecture 2, p. 14 (PDF p. 24), *"Existence of a Utility Representation"*;
  unnumbered **Claim** (the second Claim of the lecture, following the minimal-element
  Lemma `L02-L1`). · **Type:** Claim (one obligation; an existence result). ·
  **Statement:** if `≿` is a preference relation on a **finite** set `X`, then `≿` has a
  utility representation whose values are **natural numbers**.
- **Modeling:** the ℕ-valued range is rendered by **reusing** `Represents` (`L02-D1`) on
  the `ℕ → ℝ` cast of an `N : X → ℕ` — `∃ N : X → ℕ, Represents w (fun x => (N x : ℝ))`
  (extractor flag [2], resolved: the `X → ℝ`-range reading whose values lie in ℕ, equal
  in strength to a fresh `X → ℕ` predicate via `Nat.cast_le`, so the ℕ-strengthening is
  kept, not dropped). "Finite set `X`" = `[Finite X]` (project convention, as `PS1-P4`/
  `PS1-P5`), not `[Fintype X]`. No `Nonempty X` (flag [1]); one-directional existential,
  not an iff (flag [4]). Full rationale in the file docstring (§ "Claim — existence of a
  natural-number-valued representation …").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `X` a **finite** set | `[Finite X]` | FAITHFUL | the book's own "finite set `X`" (the item's explicit added hypothesis, on the whole carrier); a genuine premise, not a smuggled instance. `[Finite X]` (pure `Prop` finiteness) adds exactly finiteness — no computable enumeration (`[Fintype X]`) / `DecidableEq` / order. Sole instance on `X` |
| `≿` a preference relation on `X` (reflexive, complete, transitive — Lecture 1; standing) | `(w : WeakPreference X)` (dependency `L01-D2`) | FAITHFUL | the preference the Claim is about; reuses Definition 2, bundling the standing Lecture-1 laws — not extra conditions added here |
| `X` **nonempty**? | *(no `Nonempty X` hypothesis)* | FAITHFUL | the book assumes only "finite"; the Claim holds trivially for `X = ∅` (empty function represents the empty preference), so nonemptiness is **not** added (adding it would strengthen the Claim) — extractor flag [1] |
| "represents `≿`" via `≥` (the L02-D1 notion) | conclusion uses `Represents w (fun x => (N x : ℝ))`, i.e. `∀ x y, x ≿ y ↔ (N x : ℝ) ≥ (N y : ℝ)` | FAITHFUL | reuses `L02-D1`'s representation predicate verbatim (`≥` on ℝ); by `Nat.cast_le` equivalent to `x ≿ y ↔ N x ≥ N y` (`≥` on ℕ) |
| — (conclusion) — an ℕ-valued utility representation **exists** | `∃ N : X → ℕ, Represents w (fun x => (N x : ℝ))` | FAITHFUL | the existential is the conclusion (to be proven), not a premise (CLAUDE.md §2.5); `N : X → ℕ` carries the "values are natural numbers" strengthening |

- **Instances:** `[Finite X]` only. (No `[Fintype X]`/`[DecidableEq X]`/`Nonempty`/order
  typeclass on `X`; the representing function is built inside the proof, not supplied as
  decidable structure.)
- **Laundering:** none — the existence of the ℕ-valued representation is the **conclusion**
  (an `∃`), not a premise; all rows are external inputs (finite `X`, the preference `w`).
  In particular the representing function `N` is produced by the proof, never assumed among
  the hypotheses (the core §2.5 point for an existence result), and neither `Nonempty X`
  nor any richer typeclass is smuggled in.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. Extractor flags [1] (no nonemptiness),
  [2] (ℕ-range rendered by reusing `Represents` on the `ℕ → ℝ` cast, strengthening kept),
  and [4] (one-directional) all resolved FAITHFUL.

---

### `L02-C3` — `Rubinstein.Lecture01.WeakPreference.exists_representation_range_Ioo`

- **Book:** Lecture 2, pp. 14–15 (PDF pp. 24–25), *"Existence of a Utility
  Representation"*; unnumbered **Claim** (the third Claim of the lecture, following the
  finite ℕ-valued Claim `L02-C2`). · **Type:** Claim (one obligation; an existence
  result). · **Statement:** if `X` is countable, then any preference relation `≿` on `X`
  has a utility representation whose range lies in the open interval `(0,1)`.
- **Modeling:** "`X` countable" = `[Countable X]` (Mathlib `Countable X` := `∃` injective
  `X → ℕ`), taken in the standard *finite-or-countably-infinite* sense — the Claim's own
  wording "If `X` is countable" (no "infinite" qualifier), reading (a) of extractor flag 1;
  it subsumes the finite case (`Finite.to_countable`) and `X = ∅`. Range `(0,1)` =
  `Set.Ioo (0:ℝ) 1` (strict open interval `0 < U x < 1`, extractor flag 3), not `[0,1]`.
  No `Nonempty X` (flag 2); one-directional existential, not an iff. Existence of `U` and
  its range bound are both in the conclusion, not laundered (§2.5). Full rationale in the
  file docstring (§ "Claim — a utility representation with range `(0,1)` …").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `X` **countable** (finite or countably infinite) | `[Countable X]` | FAITHFUL | the book's own "countable" — Claim wording "If `X` is countable", standard sense (reading (a), extractor flag 1); `Countable X` := `∃ f : X → ℕ, Injective f`, pure `Prop`-level, adds exactly countability (no `Fintype`/`DecidableEq`/order/`Nonempty`). Subsumes the finite case (`Finite.to_countable`) and `X = ∅`. Sole instance on `X` |
| `≿` a preference relation on `X` (reflexive, complete, transitive — Lecture 1; standing) | `(w : WeakPreference X)` (dependency `L01-D2`) | FAITHFUL | the preference the Claim is about; reuses Definition 2, bundling the standing Lecture-1 laws — not extra conditions added here |
| `X` **nonempty**? | *(no `Nonempty X` hypothesis)* | FAITHFUL | the book assumes only "countable"; the Claim holds trivially for `X = ∅` (empty function, range vacuously in `(0,1)`), so nonemptiness is **not** added (the enumeration's `x₁` is a proof convenience, not a premise) — extractor flag 2 |
| "represents `≿`" via `≥` (the L02-D1 notion) | first conjunct `Represents w U`, i.e. `∀ x y, x ≿ y ↔ U x ≥ U y` | FAITHFUL | reuses `L02-D1`'s representation predicate verbatim (`≥` on ℝ) |
| range `(0,1)`, the **open** interval | second conjunct `∀ x, U x ∈ Set.Ioo (0:ℝ) 1` | FAITHFUL | `Set.Ioo (0:ℝ) 1` unfolds to `0 < U x ∧ U x < 1` — strict on both ends, faithful to the book's range `(0,1)`; not `Set.Icc`/half-open (extractor flag 3) |
| — (conclusion) — a representation with range in `(0,1)` **exists** | `∃ U : X → ℝ, Represents w U ∧ ∀ x, U x ∈ Set.Ioo (0:ℝ) 1` | FAITHFUL | the existential is the conclusion (to be proven), not a premise (CLAUDE.md §2.5); both `U` and its range bound are produced, not assumed |

- **Instances:** `[Countable X]` only. (No `[Finite X]`/`[Fintype X]`/`[DecidableEq X]`/
  `Nonempty`/order typeclass on `X`; the representing function is built inside the proof,
  not supplied as decidable structure.)
- **Laundering:** none — the existence of the `(0,1)`-ranged representation is the
  **conclusion** (an `∃`), not a premise; all rows are external inputs (countable `X`, the
  preference `w`). In particular the representing function `U` and the range bound
  `∀ x, U x ∈ (0,1)` are produced by the proof, never assumed among the hypotheses (the
  core §2.5 point for an existence result), and neither `Nonempty X` nor any richer
  typeclass (`Finite`/`Fintype`/`DecidableEq`) is smuggled in.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. Extractor flag 1 (countable rendered
  as the standard finite-or-infinite `Countable`, reading (a)), flag 2 (no nonemptiness),
  and flag 3 (strict open interval `Set.Ioo`) all resolved FAITHFUL.

---

### `L02-D2` — `Rubinstein.Lecture02.lexicographicRel`

- **Lean names:** `Rubinstein.Lecture02.lexicographicRel` (the principal `def`, in
  `book/lean/Rubinstein/Lecture02/InducedLexicographic.lean`).
- **Book:** Lecture 2, printed p. 15 (PDF p. 25), section *Lexicographic Preferences*. ·
  **Type:** Definition.
- **Modeling:** a bare relation `X → X → Prop` on the carrier of the tuple; its rows
  below. The `lexicographicRel` docstring points here.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| *"over the set `X`"* (printed p. 15) | `{X : Type*}`, no typeclass | FAITHFUL | box 1: the printed set; no structure, finiteness, nonemptiness or decidability is added |
| *"a `K`-tuple"* (printed p. 15) | `{K : ℕ}` | FAITHFUL | box 1: the printed length of the tuple; no lower bound on `K` is added |
| *"let `(≿_k)_{k=1,...,K}` be"* … *"of preferences"* (printed p. 15) | `(P : Fin K → WeakPreference X)` (dependency `L01-D2`) | FAITHFUL | box 1: the printed tuple, the book's index `k` at the `Fin K` value `k − 1`, under which `<` on `Fin K` is the book's order on `1, …, K` (`Fin.lt_def`); each member a `WeakPreference X` (`L01-D2`, Definition 2), with no condition beyond its three fields |
| — (definiens) — *"The lexicographic preferences induced by those preferences are defined by `x ≿_L y` if (1) there is `k*` such that for all `k < k*` we have `x ∼_k y` and `x ≻_{k*} y` or (2) `x ∼_k y` for all `k`."* (printed p. 15 / PDF p. 25, the glyphs `≿_L`, `∼_k`, `≻_{k*}` read off the rendered page), with the convention *"Denote `x ≻ y` when both `x ≿ y` and not `y ≿ x`, and `x ∼ y` when `x ≿ y` and `y ≿ x`"* (printed p. 9 / PDF p. 19) | `def lexicographicRel P x y := (∃ kstar : Fin K, (∀ k : Fin K, k < kstar → (P k).Indiff x y) ∧ (P kstar).Strict x y) ∨ ∀ k : Fin K, (P k).Indiff x y` | FAITHFUL | box 1 (`P-66`, **set by this entry**): the printed clauses (1) and (2) joined by `∨`; `∼_k` and `≻_k` are `(P k).Indiff` (registered at `ProblemSet1.md` `PS1-P1`) and `(P k).Strict` (rowed at `ProblemSet1.md` `PS1-P2`), the printed p. 9 convention applied to `≿_k`; `k*` and `k` range over `Fin K`; no minimality of `k*` is added. **Election, disclosed — the scope of *"for all `k < k*`"*** (`P-66`). The printed words do not bracket whether *"`x ≻_{k*} y`"* sits inside *"for all `k < k*`"* or outside it, and it is rendered outside. **Gate artifact:** finding **F2** of the 2026-10-18 `AUDIT-FINDINGS` entry of `L02-D2` at commit `8d3d6bfd`, and finding **F2** of the 2026-10-18 `AUDIT-VERDICT` entry of `L02-D2` at commit `df64ab25`, both in `ledger/audit-log/Lecture02.md`. The reading with the conjunct inside, `∃ kstar, ∀ k, k < kstar → ((P k).Indiff x y ∧ (P kstar).Strict x y)` in clause (1), is not equivalent to this one: at `X = Fin 2`, `K = 1`, `≿_1` the order `≥` on `Fin 2` and the pair `(0, 1)`, it relates `0` to `1` (at `kstar = 0`, where no `k < kstar` exists) and `lexicographicRel` does not |

- **Instances:** none — `#check @Rubinstein.Lecture02.lexicographicRel` prints
  `{X : Type u_1} → {K : ℕ} → (Fin K → WeakPreference X) → X → X → Prop`, with no `[…]`
  binder.
- **Laundering:** none — a Definition; `lexicographicRel` carries no reflexivity,
  completeness or transitivity of `≿_L`.
- **Verdict:** every row FAITHFUL; no LEAN-ONLY, no BOOK-ISSUE, no OUR-ANSWER, no DRIFT.
  One election, disclosed on the `— (definiens) —` row under `P-66`.

---

### `L02-L2` — `Rubinstein.Lecture02.lexicographicPref`

- **Lean names:** `Rubinstein.Lecture02.lexicographicRel_refl`,
  `Rubinstein.Lecture02.lexicographicRel_complete` and
  `Rubinstein.Lecture02.lexicographicRel_trans` (the three laws), and the principal `def`
  `Rubinstein.Lecture02.lexicographicPref` assembling them, in
  `book/lean/Rubinstein/Lecture02/InducedLexicographic.lean`.
- **Book:** Lecture 2, printed p. 15 (PDF p. 25), section *Lexicographic Preferences*. ·
  **Type:** Lemma. · **Statement:** for every `K`-tuple of preferences over a set `X`, the
  lexicographic preferences `≿_L` it induces are a preference relation (Definition 2).
- **Modeling:** the three laws are separate named theorems, assembled into
  `lexicographicPref P : WeakPreference X` with `rel := lexicographicRel P`.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| *"over the set `X`"* (printed p. 15) | `{X : Type*}`, no typeclass, in all four declarations | FAITHFUL | box 1: the printed set; no structure, finiteness, nonemptiness or decidability is added |
| *"a `K`-tuple"* (printed p. 15) | `{K : ℕ}`, in all four declarations | FAITHFUL | box 1: the printed length of the tuple; no lower bound on `K` is added |
| *"let `(≿_k)_{k=1,...,K}` be"* … *"of preferences"* (printed p. 15) | `(P : Fin K → WeakPreference X)` (dependency `L01-D2`), in all four declarations | FAITHFUL | box 1: the printed tuple, rendered as at entry `L02-D2` of this file; each member a `WeakPreference X` (`L01-D2`, Definition 2), with no condition beyond its three fields |
| — (definiens) — `≿_L`, the printed subject of the sentence transcribed in the `— (bundled result) —` row; its printed definition is transcribed at entry `L02-D2` of this file, its `— (definiens) —` row | `lexicographicRel P` — reused unchanged; this entry registers no definiens of its own | FAITHFUL | box 1: the printed subject is rendered by `lexicographicRel`, registered at entry `L02-D2` of this file and reused unchanged here; that entry's `— (definiens) —` row records its election of the scope of *"for all `k < k*`"*, the conjunct `x ≻_{k*} y` rendered outside it, and this entry re-cuts nothing. That election is adjudicated by finding **F2** of the 2026-10-18 `AUDIT-FINDINGS` entry of `L02-D2` at commit `8d3d6bfd` and finding **F2** of the 2026-10-18 `AUDIT-VERDICT` entry of `L02-D2` at commit `df64ab25`, both in `ledger/audit-log/Lecture02.md`. The election does not bite on this entry's conclusion: on the reading with the conjunct inside, clause (2) holds vacuously at `K = 0`, and at `K ≥ 1` clause (1) holds at `kstar = 0`, below which no `k` lies (recorded as `readII_total` in finding **F2** of that `AUDIT-FINDINGS` entry), so that relation relates every pair of `X` and is reflexive, complete on distinct pairs and transitive too |
| *"Reflexivity: For any `x ∈X`,"* (printed p. 6 / PDF p. 16, Definition 2) | `(x : X)` of `lexicographicRel_refl` | FAITHFUL | box 1: the printed universal of reflexivity |
| — (conclusion, reflexivity) — *"`x ≿ x`."* (printed p. 6, Definition 2), at `≿ = ≿_L` | `lexicographicRel P x x` | FAITHFUL | box 1: Definition 2's reflexivity of `≿_L`; a conclusion, not a premise |
| *"Completeness: For any distinct `x, y ∈X`,"* (printed p. 6, Definition 2) | `(x y : X) (hxy : x ≠ y)` of `lexicographicRel_complete` | FAITHFUL | box 1: the printed universal over **distinct** pairs, the shape of `L01-D2`'s `complete` field; not broadened to all pairs |
| — (conclusion, completeness) — *"`x ≿ y`, or `y ≿ x`."* (printed p. 6, Definition 2), at `≿ = ≿_L` | `lexicographicRel P x y ∨ lexicographicRel P y x` | FAITHFUL | box 1: the printed inclusive *"or"*; a conclusion, not a premise |
| *"Transitivity: For any `x, y, z ∈X`, if `x ≿ y` and `y ≿ z`,"* (printed p. 6, Definition 2), at `≿ = ≿_L` | `(x y z : X) (hxy : lexicographicRel P x y) (hyz : lexicographicRel P y z)` of `lexicographicRel_trans` | FAITHFUL | box 1: the printed universal and the printed antecedent of transitivity, at `≿ = ≿_L` |
| — (conclusion, transitivity) — *"then `x ≿ z`."* (printed p. 6, Definition 2), at `≿ = ≿_L` | `lexicographicRel P x z` | FAITHFUL | box 1: Definition 2's transitivity of `≿_L`; a conclusion, not a premise |
| — (bundled result) — *"Verify that `≿_L` is a preference relation."* (printed p. 15 / PDF p. 25), with *"Preferences on a set `X` are a binary relation `≿` on `X` satisfying:"* (printed p. 6 / PDF p. 16, Definition 2) and *"we verify that `Translation(f)` is indeed a preference relation (by the second definition)"* (printed p. 8 / PDF p. 18) | `def lexicographicPref (P : Fin K → WeakPreference X) : WeakPreference X`, with `rel := lexicographicRel P` and fields `refl`, `complete`, `trans` the three theorems above | FAITHFUL | box 1: `≿_L` exhibited as a `WeakPreference X` (`L01-D2`), the Definition 2 that the printed p. 8 sentence names *"the second definition"* |

- **Instances:** none — the `#check @…` type of each of the four declarations prints no `[…]` binder.
- **Laundering:** none — reflexivity, completeness on distinct pairs and transitivity of `≿_L` are conclusions of three named theorems, never premises.
- **Verdict:** every row FAITHFUL; no LEAN-ONLY, no BOOK-ISSUE, no OUR-ANSWER, no DRIFT. One election inherited from `L02-D2`, disclosed on the `— (definiens) —` row.

---

### `L02-EX1` — `Rubinstein.Lecture02.lexPref`

- **Lean names** (one Definition, with the carrier rendered as two `abbrev`s):
  `Rubinstein.Lecture02.UnitInterval` (the closed unit interval `[0,1] ⊆ ℝ` as a
  subtype, `abbrev`); `Rubinstein.Lecture02.UnitSquare` (`[0,1] × [0,1]`, `abbrev`);
  `Rubinstein.Lecture02.lexPref` (the lexicographic relation `≿_L` on the square, the
  principal `def`).
- **Book:** Lecture 2, printed p. 15 (PDF p. 25), *"Lexicographic Preferences"*, the
  Example (`X = [0,1] × [0,1]`, `x ≿_k y` iff `xₖ ≥ yₖ`) and its computed closed form.
  · **Type:** Definition. · **Statement:** the lexicographic preference `≿_L` on the
  unit square induced from the two coordinate relations `≿₁, ≿₂` is, in closed form,
  `(a₁,a₂) ≿_L (b₁,b₂)` iff `a₁ > b₁`, or both `a₁ = b₁` and `a₂ ≥ b₂`.
- **Modeling:** `[0,1] = ↥(Set.Icc (0:ℝ) 1)` (closed interval, extractor flag [D]);
  `[0,1]² = UnitInterval × UnitInterval`; `≿_L` = the book's **closed form** on the
  coordinate `.val`s (extractor flag [B] — the two equivalent presentations denote the
  same relation for this instance; the closed form is the one the book displays and the
  proof uses). **No** Mathlib `Prod.Lex` order typeclass on the carrier — `≿_L` is a
  first-class relation so its "is a preference relation" verification stays a genuine
  obligation (`L02-EX1-pref`), not an inherited instance. Full rationale in the file
  docstrings (§§ "The unit square …", "The lexicographic preference `≿_L` …").

| Book hypothesis / datum | Lean rendering | Status | Reason |
|---|---|---|---|
| `X = [0,1] × [0,1]`, the unit square (fixed datum) | `abbrev UnitSquare := UnitInterval × UnitInterval`, `abbrev UnitInterval := ↥(Set.Icc (0:ℝ) 1)` | FAITHFUL | the closed unit interval in each coordinate (endpoints included, flag [D]); a subtype of `ℝ`, no order typeclass imposed on it |
| coordinate relations `x ≿_k y` iff `xₖ ≥ yₖ` (fixed datum) | comparisons `x.1.val > y.1.val`, `x.1.val = y.1.val`, `x.2.val ≥ y.2.val` on the underlying reals | FAITHFUL | `ℝ`'s own `>`/`=`/`≥` on the coordinate values, exactly the book's `xₖ ≥ yₖ` criterion (its strict/eq/weak parts) |
| `≿_L` = lexicographic relation induced from `≿₁, ≿₂`, computed closed form `(a₁,a₂) ≿_L (b₁,b₂)` iff `a₁ > b₁ ∨ (a₁ = b₁ ∧ a₂ ≥ b₂)` | `def lexPref x y := x.1.val > y.1.val ∨ (x.1.val = y.1.val ∧ x.2.val ≥ y.2.val)` | FAITHFUL | direct transcription of the book's displayed closed form (flag [B]); primary criterion strict `>`, tie-breaker weak `≥`; the general two-clause form denotes the same relation for this `[0,1]²` instance (book's own assertion) |

- **Instances:** none. (No order/`Fintype`/`Countable`/`DecidableEq`/nonemptiness
  typeclass on `UnitSquare`; `ℝ`'s order is carried by the coordinate `.val`s, not
  imposed on the carrier. In particular **not** `Prod.Lex`'s `LE`/`Preorder`.)
- **Laundering:** Definition, no conclusion to launder. `lexPref` is the notion *being
  defined*; its reflexivity/completeness/transitivity are **not** built in — they are the
  separate verification obligation `L02-EX1-pref`.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. Extractor flags [B] (closed form
  chosen, equivalence with the general form noted) and [D] (closed interval `Set.Icc`)
  resolved FAITHFUL.

---

### `L02-EX1-pref` — `Rubinstein.Lecture02.lexUnitSquarePref`

- **Lean names** (one
  bundle assembled from three named field lemmas): `lexPref_refl` (reflexivity),
  `lexPref_complete` (completeness on distinct pairs), `lexPref_trans` (transitivity);
  and the principal `def lexUnitSquarePref : WeakPreference UnitSquare` bundling them.
- **Book:** Lecture 2, printed p. 15 (PDF p. 25) · **Type:** Lemma (the reader's verification
  obligation; the prerequisite that makes the non-representation Claim `L02-C4` statable
  — "has a utility representation" is defined only for a `WeakPreference`). ·
  **Statement:** the lexicographic relation `≿_L` (`lexPref`) on the unit square is a
  preference relation — reflexive, complete on distinct pairs, transitive — hence a
  Lecture-1 `WeakPreference`.
- **Modeling:** the three defining laws of `WeakPreference` (`L01-D2`) are lifted to
  their own named top-level lemmas (CLAUDE.md §2.7 — visible proof debt, not buried in
  the bundle), then assembled into `lexUnitSquarePref`; reflexivity/completeness/
  transitivity of `≿_L` are **conclusions derived from `lexPref`'s closed form**, not
  premises (extractor flag [A]; §2.5). Reuses `WeakPreference` (§2.1).

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `≿_L` the lexicographic relation on `[0,1]²` (fixed datum) | `rel := lexPref` (dependency `L02-EX1`) | FAITHFUL | the relation being verified; the fixed object of the assignment, no free hypothesis |
| — (conclusion, reflexivity) — `∀ x, x ≿_L x` | `lexPref_refl (x : UnitSquare) : lexPref x x` | FAITHFUL | Definition-2 reflexivity of `≿_L`, derived from the closed form (`a₁ = a₁ ∧ a₂ ≥ a₂`); a conclusion, not a premise |
| — (conclusion, completeness on distinct pairs) — `∀ x y, x ≠ y → x ≿_L y ∨ y ≿_L x` | `lexPref_complete (x y) (h : x ≠ y) : lexPref x y ∨ lexPref y x` | FAITHFUL | Definition-2 completeness (on **distinct** pairs, matching `L01-D2`'s field shape — not broadened), derived from `ℝ`-totality; a conclusion |
| — (conclusion, transitivity) — `∀ x y z, x ≿_L y → y ≿_L z → x ≿_L z` | `lexPref_trans (x y z) (hxy hyz) : lexPref x z` | FAITHFUL | Definition-2 transitivity, derived from the closed form; a conclusion, not a premise |
| — (bundled result) — `≿_L` is a preference relation | `def lexUnitSquarePref : WeakPreference UnitSquare` (fields `rel`/`refl`/`complete`/`trans`) | FAITHFUL | the assignment's conclusion: `≿_L` exhibited as a `WeakPreference` (`L01-D2`); the object `L02-C4` is stated about |

- **Instances:** none. (No typeclass on `UnitSquare`; the three field proofs use only
  `ℝ`'s order on the coordinate `.val`s, proof-internal, not signature instances.)
- **Laundering:** none — reflexivity, completeness, and transitivity of `≿_L` are the
  **conclusions** of three named top-level lemmas, derived from `lexPref`'s closed-form
  definition, never assumed (the core §2.5 point for the "verify" obligation, extractor
  flag [A]). They are deliberately **not** folded silently into the `lexPref` `def` (which
  is a bare relation, `L02-EX1`) — the verification is genuinely discharged, not laundered
  through the definition.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT.

---

### `L02-C4` — `Rubinstein.Lecture02.lexUnitSquare_not_hasUtilityRepresentation`

- **Book:** Lecture 2, printed pp. 15–16 (PDF pp. 25–26), *"Lexicographic
  Preferences"*; unnumbered **Claim** (proof on p. 16). · **Type:** Claim (one
  obligation; a non-existence result). · **Statement:** the lexicographic preference
  `≿_L` on `[0,1] × [0,1]`, induced from `{≿_k}_{k=1,2}` (`x ≿_k y` iff `xₖ ≥ yₖ`), does
  **not** have a utility representation.
- **Modeling:** the conclusion is `¬ HasUtilityRepresentation lexUnitSquarePref` — a
  closed non-existence statement with **no** hypotheses (`≿_L`, its domain, and the
  coordinate relations are all fixed data, `L02-EX1`/`L02-EX1-pref`); reuses `L02-D1`'s
  `HasUtilityRepresentation` (§2.1). **No** finiteness/countability/continuity/
  monotonicity hypothesis (extractor flag [E] — those belong to the neighbouring
  results; this Claim is the counterexample witnessing representation can fail without
  them). Full rationale in the file docstring (§ "Claim — `≿_L` has no utility
  representation").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `≿_L` on `[0,1]²` induced from `{≿_k}_{k=1,2}` (fixed datum, the object) | `lexUnitSquarePref` (dependencies `L02-EX1`, `L02-EX1-pref`) | FAITHFUL | the specific preference relation the Claim is about; a fixed constant, not a free input |
| finiteness / countability of the domain? | *(no `[Finite _]`/`[Countable _]`/`[Fintype _]` instance)* | FAITHFUL | the book imposes none here (extractor flag [E]); the Claim is precisely the *uncountable* counterexample — adding any would strengthen it to triviality (DRIFT). Their absence is the faithful rendering |
| continuity / monotonicity of `≿_L`? | *(no such hypothesis)* | FAITHFUL | the book imposes none (extractor flag [E]); continuity enters only the neighbouring representability results, not this one |
| — (conclusion) — `≿_L` has **no** utility representation | `¬ HasUtilityRepresentation lexUnitSquarePref` | FAITHFUL | the non-existence is the conclusion (to be proven): no `u : [0,1]² → ℝ` with `x ≿_L y ⟺ u(x) ≥ u(y)`. Reuses `L02-D1`; one-directional (no converse claimed) |

- **Instances:** none. (No `[Fintype _]`/`[Countable _]`/`[Finite _]`/`[DecidableEq _]`/
  order/nonemptiness typeclass anywhere — the whole point is that `≿_L` on the
  *uncountable* square resists representation with no such structure.)
- **Laundering:** none — the statement is a closed `¬ HasUtilityRepresentation …` with
  **no** hypotheses; the relation, domain, and coordinate relations are fixed data, and
  the non-existence is the conclusion. Nothing meant to be proven is smuggled into a
  premise, and no finiteness/countability/continuity instance is added (the critical §2.5
  / red-line-6 point for this counterexample, extractor flag [E]).
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. Extractor flag [E] (no
  finiteness/countability/continuity/monotonicity hypothesis added) resolved FAITHFUL.

---

### `L02-D3` — `Rubinstein.Lecture01.WeakPreference.Continuous`

- **Book:** Lecture 2, printed p. 16 (PDF p. 26), *"Continuity of Preferences"*;
  **Definition C1** (ε-ball form, Figure 2.1 left panel). · **Type:** Definition. ·
  **Statement:** a preference relation `≿` on `X` is *continuous* if whenever `a ≻ b`
  (i.e. `¬ (b ≿ a)`) there are balls `Bₐ`, `B_b` around `a`, `b` with `x ≻ y` for all
  `x ∈ Bₐ`, `y ∈ B_b`.
- **Modeling:** `Ball(a, r)` is rendered by Mathlib's `Metric.ball` under `[MetricSpace X]`
  — the book's Euclidean-subset setting, the faithful and minimal carrier for
  "ball around `a` with radius `r > 0`" (extractor flag B); strict `≻` is rendered by
  the book's own in-line `¬ (b ≿ a)`, not `WeakPreference.Strict` (extractor flag A);
  the two balls' radii are independently existentially quantified (flag C). Full
  rationale in the file docstring (§ "Definition C1 — continuous preference relation").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `X` carries `Ball(a, r)` = a ball around `a` with radius `r > 0` (the book's "`X` an infinite subset of a Euclidean space") | `[MetricSpace X]` | FAITHFUL | the book's `Ball(a, r)` notion, supplied literally by Mathlib's `Metric.ball` (`= { z \| dist z a < r }`) under `MetricSpace`; a genuine book-required structure (the definition needs balls of positive radius around points), not a smuggled instance. Nothing beyond `Ball`/`mem_ball_self` is used — no `ℝⁿ`/convexity/completeness/convergence added (flag B). Sole instance on `X` |
| `≿` a preference relation on `X` (reflexive, complete-on-distinct, transitive) | `(w : WeakPreference X)` (dependency `L01-D2`) | FAITHFUL | the object being classified as continuous-or-not; bundles the standing Definition-2 laws, caller-supplied. C1 imposes **no** further condition on `≿` — continuity is the property *defined*, not assumed |
| `a, b` range over `X`; `a ≻ b`, i.e. `¬ (b ≿ a)` (book's in-line strict) | `∀ a b : X, ¬ w.rel b a → …` | FAITHFUL | strict `≻` transcribed as the book's own parenthetical `¬ (b ≿ a)` (flag A); no distinctness of `a, b` added — `¬ (b ≿ a)` already forces `a ≠ b` via reflexivity (flag D) |
| "there are balls `Bₐ`, `B_b` around `a`, `b`" (radii unspecified, positive, independent) | `∃ rₐ > 0, ∃ r_b > 0, …` with `Metric.ball a rₐ`, `Metric.ball b r_b` | FAITHFUL | balls existentially quantified with two independent positive radii (flag C); `a ∈ Bₐ`, `b ∈ B_b` automatic from `rₐ, r_b > 0` (`Metric.mem_ball_self`), so not separately imposed |
| — (definiens) — `∀ x ∈ Bₐ, ∀ y ∈ B_b, x ≻ y`, i.e. `¬ (y ≿ x)` | `∀ x ∈ Metric.ball a rₐ, ∀ y ∈ Metric.ball b r_b, ¬ w.rel y x` | FAITHFUL | the defining condition (a Definition, so this is the definiens, not a laundered conclusion); conclusion strict `≻` also transcribed as `¬ (y ≿ x)`, matching the hypothesis's rendering |

- **Instances:** `[MetricSpace X]` only. (No `[Fintype _]`/`[Finite _]`/`[Countable _]`/
  `[DecidableEq _]`/order/nonemptiness/convexity typeclass; no completeness of the metric
  — `MetricSpace` supplies exactly `Ball(a, r)`, the book's stated structure, and no more.)
- **Laundering:** Definition — no conclusion to launder; the whole `∀ a b, …` body is the
  *definiens* of "continuous", a predicate on `w`. Continuity imposes no extra condition on
  `≿` (it is the property being defined). Definition C2 (closed-graph form) and the C1⇔C2
  equivalence are *later* items (`L02-D4` / `L02-C5`), deliberately not part of this
  Definition.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. Extractor flags A (strict = `¬(b ≿ a)`),
  B (metric-space ball structure), C (independent existential radii), D (no `a, b`
  distinctness) all resolved FAITHFUL.

---

### `L02-D4` — `Rubinstein.Lecture01.WeakPreference.ContinuousGraph`

- **Book:** Lecture 2, printed p. 17 (PDF p. 27), *"Continuity of Preferences"*;
  **Definition C2** (closed-graph form). · **Type:** Definition. · **Statement:** a
  preference relation `≿` on `X` is *continuous* if its graph `{(x, y) | x ≿ y}` is a
  closed subset of `X × X` (equivalently, the book's "in other words": limits of pairs
  `(aₙ, bₙ)` with `aₙ ≿ bₙ` for all `n`, `aₙ → a`, `bₙ → b` satisfy `a ≿ b`).
- **Modeling:** rendered as the book's **primary** closed-graph phrasing
  `IsClosed { p : X × X | w.rel p.1 p.2 }` in the product topology (reusing Mathlib
  `IsClosed` + `instTopologicalSpaceProd`), not the equivalent sequential implication;
  on `[MetricSpace X]` (first-countable ⇒ `SequentialSpace`) the two coincide via
  `isSeqClosed_iff_isClosed`, so no content is lost and the sequential form is
  recoverable in-proof. `[MetricSpace X]` is the same carrier as C1 (`L02-D3`), the
  book's Euclidean setting, required for the coming C1⇔C2 Claim (`L02-C5`) to be
  statable. The graph and conclusion use the **weak** `≿` (not strict `≻`). Full
  rationale in the file docstring (§ "Definition C2 — continuous preference relation").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `X` carries a product topology on `X × X` and sequential convergence `aₙ → a` (the book's "`X` an infinite subset of a Euclidean space") | `[MetricSpace X]` | FAITHFUL | supplies the `TopologicalSpace X` (hence product topology on `X × X` and `𝓝`/`Tendsto`) the closed-graph and sequential phrasings both need; the book's Euclidean ambient setting, matching C1's carrier (`L02-D3`) so `L02-C5` is statable. Structure on the *domain* `X`, imposing nothing on `≿` — a carrier choice, not a strengthening. Sole instance on `X` |
| `≿` a preference relation on `X` (reflexive, complete-on-distinct, transitive) | `(w : WeakPreference X)` (dependency `L01-D2`) | FAITHFUL | the object being classified as continuous-or-not; bundles the standing Definition-2 laws, caller-supplied. C2 imposes **no** further condition on `≿` — continuity is the property *defined*, not assumed |
| — (definiens) — the graph `{(x, y) \| x ≿ y}` is a closed subset of `X × X` | `IsClosed { p : X × X \| w.rel p.1 p.2 }` | FAITHFUL | the defining condition (a Definition, so this is the definiens, not a laundered conclusion); the graph is over the **weak** `w.rel` (`≿`), matching the book — the strict `≻` appears only in C1, not C2 |

- **Instances:** `[MetricSpace X]` only. (No `[Fintype _]`/`[Finite _]`/`[Countable _]`/
  `[DecidableEq _]`/`[CompleteSpace _]`/convexity/connectedness typeclass; `MetricSpace`
  supplies exactly the topology the closed graph and sequences need, and no more —
  metric completeness / `ℝⁿ` / convexity enter only in later results, not here.)
- **Laundering:** Definition — no conclusion to launder; the `IsClosed { … }` body is the
  *definiens* of "continuous", a predicate on `w`. Continuity imposes no extra condition on
  `≿` (it is the property being defined). The C1⇔C2 equivalence is a *later* item (`L02-C5`),
  deliberately not part of this Definition.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. Statement-smith rendering call (both
  the book's phrasings are faithful; closed-graph chosen as the book's primary, sequential
  recoverable in-proof) and the delegated `[MetricSpace X]` carrier call recorded above for
  gate (a); the weak-`≿` (not strict) reading is the extractor's glyph-verified resolution.

---

### `L02-C5` — `Rubinstein.Lecture02.WeakPreference.continuous_iff_continuousGraph`

- **Book:** Lecture 2, printed p. 17 (PDF p. 27), *"Continuity of Preferences"*;
  unnumbered **Claim** (stated immediately after Definitions C1 and C2). · **Type:**
  Claim (one biconditional). · **Statement:** a preference relation `≿` on `X`
  satisfies C1 (ε-ball form) if and only if it satisfies C2 (closed-graph form) — the
  two continuity definitions define the same class of continuous preferences.
- **Modeling:** rendered as `∀ w : WeakPreference X, w.Continuous ↔ w.ContinuousGraph`,
  reusing the already-formalized C1 (`L02-D3`) and C2 (`L02-D4`) `def`s verbatim
  (CLAUDE.md §2.1) rather than forking bare-relation copies. Stated about a preference
  relation `≿` (the book's own surface phrasing); the standing preference laws bundled by
  `WeakPreference X` are carried but **not used** by either proof direction — the
  equivalence rests only on the topology of `X` and the *definitional* strict reading
  `a ≻ b ⟺ ¬ (b ≿ a)` (extractor CRUX). Full rationale in the file docstring
  (§ "Claim — the two continuity definitions coincide").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `X` carries the topology / balls `Ball(a, r)` and sequential convergence both C1 and C2 use (the book's "`X` an infinite subset of a Euclidean space") | `[MetricSpace X]` | FAITHFUL | inherited unchanged from C1 / C2 (`L02-D3` / `L02-D4`): already required to *state* either side (balls, closed graph in the product topology, sequences), and must be the *same* instance both sides carry or the biconditional could not be typed. A genuine book-required datum (the Euclidean / metric setting), not a smuggled instance. Sole instance on `X` |
| a preference relation `≿` on `X` (reflexive, complete-on-distinct, transitive) | `(w : WeakPreference X)` (dependency `L01-D2`) | FAITHFUL | the object the Claim is about; the book states the Claim *about a preference relation*, so bundling the Definition-2 laws matches the book's surface, caller-supplied. The laws are carried but **not used** by either proof direction (extractor CRUX — the equivalence needs only topology + `≻ ≡ ¬(flip ≿)`); carrying them is faithful to the book's phrasing, **not** a strengthening beyond it, and no completeness / transitivity is added as an *extra* premise on top of `WeakPreference X` |
| C1 holds of `≿` (ε-ball continuity) | `w.Continuous` (dependency `L02-D3`) | FAITHFUL | the left side of the book's biconditional, the ε-ball definition verbatim (`L02-D3`); one of the two equated properties, not an assumption |
| C2 holds of `≿` (closed-graph continuity) | `w.ContinuousGraph` (dependency `L02-D4`) | FAITHFUL | the right side of the book's biconditional, the closed-graph definition verbatim (`L02-D4`); one of the two equated properties, not an assumption |
| — (conclusion) — C1 `⟺` C2 | `w.Continuous ↔ w.ContinuousGraph` | FAITHFUL | the biconditional is the conclusion (to be proven), not a premise; both sides are the two continuity `def`s, so neither is laundered into a hypothesis |

- **Instances:** `[MetricSpace X]` only. (No `[CompleteSpace X]`/`[Fintype _]`/`[Finite _]`/
  `[Countable _]`/`[DecidableEq _]`/order/convexity/nonemptiness typeclass — the equivalence
  uses only the topology `MetricSpace` already supplies for C1 / C2; nothing beyond what both
  sides already carry is added, per the extractor CRUX.)
- **Laundering:** none — the equivalence is the **conclusion** (an `↔` on the named
  top-level theorem), and both its sides (`w.Continuous`, `w.ContinuousGraph`) are the
  reused C1 / C2 definitions, so neither continuity property is disguised as a premise.
  No completeness / transitivity is smuggled in beyond the standing `WeakPreference X` laws,
  which are the book's own standing object and go unused by both proof directions.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. Statement-smith scope call (delegated,
  owner-authorized, for gate (a)): stated on `WeakPreference X` (the book's surface, reusing
  C1 / C2 verbatim) rather than forking a bare-relation formulation, adding **no** extra
  hypothesis beyond the `[MetricSpace X]` and `w : WeakPreference X` both sides already
  carry — the extractor's CRUX (do not add completeness / transitivity / `[CompleteSpace X]`)
  is honored: the preference laws are carried-but-unused, not a strengthening.

---

### `L02-P1a` — `Rubinstein.Lecture02.exists_continuous_representation_of_continuous_of_convex`

- **Book:** Lecture 2, printed p. 18 (PDF p. 28), *"Debreu's Theorem"*;
  **Proposition (Debreu)** — the **boldface statement** (proof pp. 18–20). · **Type:**
  Proposition (Theorem; an existence result). · **Statement:** a continuous preference
  relation `≿` on `X`, a **convex** subset of `ℝⁿ`, has a continuous utility representation —
  there exists `U : X → ℝ` that represents `≿` and is continuous.
- **Relation to `L02-P1b`:** the book establishes the *same conclusion* under two different
  hypotheses — convex (this item, the boldface statement) and connected (`L02-P1b`, the
  book's highlighted "weaker assumption"). Both are registered as first-class items (owner's
  gate-(a) ruling). Since `Convex ℝ X → IsPreconnected X`, `L02-P1b` is strictly stronger;
  **neither item carries the other's geometric hypothesis** (this one states only `Convex ℝ X`,
  not also `IsPreconnected X` — that would be redundant).
- **Modeling (two calls, both in the file docstring):** (1) **carrier** — `X ⊆ ℝⁿ` is
  `X : Set (EuclideanSpace ℝ (Fin n))`, with `≿ : WeakPreference ↥X` on the subtype
  (which inherits the Euclidean `MetricSpace`, so C1-continuity and `Continuous (U : ↥X → ℝ)`
  apply, exactly the C1/C2 setup `L02-D3`/`L02-D4` instantiated at the subtype), and
  convexity on the *ambient* set `X`. (2) **convex here / connected in `L02-P1b`** — this
  item transcribes the boldface `convex` literally; the weaker `connected` version is the
  companion `L02-P1b`. Full rationale in the file docstring (§§ "carrier", "the
  connected-vs-convex fork").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `X ⊆ ℝⁿ` (a subset of `n`-dimensional Euclidean space) | `{n : ℕ}`, `{X : Set (EuclideanSpace ℝ (Fin n))}` | FAITHFUL | the book's `X ⊆ ℝⁿ` rendered literally: `ℝⁿ = EuclideanSpace ℝ (Fin n)` (the standard `n`-dim real space), `X` a set inside it; supplies the ambient geometry (for convexity) and, on the subtype `↥X`, the Euclidean metric (for continuity). No structure beyond "subset of `ℝⁿ`" imposed |
| `≿` a preference relation on `X` (reflexive, complete-on-distinct, transitive — Lecture 1; standing) | `(w : WeakPreference ↥X)` (dependency `L01-D2`) | FAITHFUL | the preference the Proposition is about; on the subtype `↥X`, bundling the standing Definition-2 laws (the book's global standing assumption on `≿`), caller-supplied. The subtype carrier is the `[MetricSpace X]` of C1/C2 (`L02-D3`/`L02-D4`) at `↥X` |
| `X` **convex** (the boldface Proposition's hypothesis) | `(hconv : Convex ℝ X)` | FAITHFUL | the book's boldface statement transcribed literally: `Convex ℝ X` is Mathlib's convexity (over `ℝ`) on the ambient set. The weaker *connected* is a **separate** item (`L02-P1b`); this item does **not** also carry `IsPreconnected X` — since `Convex ℝ X → IsPreconnected X`, that would be a redundant second premise |
| `≿` **continuous** (C1 ⟺ C2) | `(hcont : w.Continuous)` (dependency `L02-D3`) | FAITHFUL | the book's continuity hypothesis, rendered as C1 (`w.Continuous`, the ε-ball form); C2 (`w.ContinuousGraph`, `L02-D4`) is the same hypothesis via `continuous_iff_continuousGraph` (`L02-C5`), so both forms the proof uses are available. One continuity premise, not two |
| existence of a countable dense `Y` in `X − E` (used to build `U`) | *(no hypothesis; derived in-proof)* | FAITHFUL | the book supplies `Y` from "any `X ⊆ ℝⁿ` has a countable dense subset" (separability of `ℝⁿ`, `TopologicalSpace.exists_countable_dense`), applied to `X − E` — "Let `Y` be a countable dense set in `X − E`" (pp. 19–20, Lemma 3 and "Completing the Proof"); a background fact about `ℝⁿ`, derived inside the proof, **not** a premise of the Proposition |
| `≿` not total indifference (the proof's trivial-case split) | *(no hypothesis; case-split in-proof)* | FAITHFUL | the proof disposes of total indifference with a constant `U` and otherwise proceeds; a proof-internal case analysis, **not** an added hypothesis to the Proposition |
| — (conclusion) — a **continuous** utility representation of `≿` **exists** | `∃ U : ↥X → ℝ, Represents w U ∧ Continuous U` | FAITHFUL | the existential is the conclusion (to be proven): both the existence of `U` and its continuity are the content proven, never laundered into a premise (§2.5). `Represents w U` reuses `L02-D1`; `Continuous U` is continuity of the real-valued function `U : ↥X → ℝ` (extractor flag D) |

- **Instances:** `[MetricSpace ↥X]` (inherited automatically from `↥X` being a subtype of
  the metric space `EuclideanSpace ℝ (Fin n)` — `Subtype.metricSpace`; not written, not an
  added premise) is the only structure on the preference's carrier, exactly the C1/C2
  setting (`L02-D3`/`L02-D4`) at `↥X`. No `[Fintype _]`/`[Finite _]`/`[Countable _]`/
  `[DecidableEq _]`/`[CompleteSpace _]`/nonemptiness typeclass; `IsPreconnected X` is **not**
  present (this convex item does not also carry the connected hypothesis — that is the
  separate `L02-P1b`).
- **Laundering:** none — the existence of the continuous representation is the
  **conclusion** (an `∃`), not a premise; all rows are external inputs (the ambient `ℝⁿ`,
  the subset `X`, its convexity, the preference `w`, its continuity). Both the representing
  function `U` and its continuity are produced by the proof, never assumed (the core §2.5
  point for this existence result). The countable dense `Y`, the maxima/minima set `E`, and
  the total-indifference trivial case are all proof machinery, kept out of the signature.
  The internal Lemmas 1–3 and the "Completing the Proof" step
  (`debreu_lemma1_exists_strict_between`, `debreu_lemma2_exists_strict_between_dense`,
  `debreu_lemma3_exists_dense_representation`, `debreu_extend_representation`) are auxiliary
  (CLAUDE.md §2.8), not registered here; they are stated under `IsPreconnected X` (the general
  case shared with `L02-P1b`), which the convex proof reaches via `Convex.isPreconnected`,
  and are traced by the auditor regardless.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. **Faithfulness call (statement-smith's
  delegated, owner-authorized, for gate (a) review):** the **connected-vs-convex** fork was
  resolved (owner's ruling) to register **both** versions; this item is the **convex** one,
  transcribing the boldface Proposition literally (`Convex ℝ X`, not also carrying connected);
  and `X ⊆ ℝⁿ` was modeled as `Set (EuclideanSpace ℝ (Fin n))` with `≿` on the subtype `↥X`.
  Both are recorded above and in the file docstring for the auditor/owner to confirm.

---

### `L02-P1b` — `Rubinstein.Lecture02.exists_continuous_representation_of_continuous`

- **Book:** Lecture 2, printed p. 18 (PDF p. 28), *"Debreu's Theorem"*;
  **Proposition (Debreu)** — the result under the book's explicitly **weaker assumption**
  (`X` connected), proved pp. 18–20 immediately after Lemma 1. · **Type:** Proposition
  (Theorem; an existence result). · **Statement:** a continuous preference relation `≿` on
  `X`, a **connected** subset of `ℝⁿ`, has a continuous utility representation — there exists
  `U : X → ℝ` that represents `≿` and is continuous.
- **Relation to `L02-P1a`:** same conclusion as the boldface convex item `L02-P1a`, but under
  the strictly weaker `IsPreconnected X` (`Convex ℝ X → IsPreconnected X`), so this item is
  **strictly stronger**. Both are registered as first-class items (owner's gate-(a) ruling).
  **This item carries only `IsPreconnected X`, not also `Convex ℝ X`** — adding convex would
  silently strengthen it back to the convex statement and erase the weaker result the book
  highlights.
- **Modeling (two calls, both in the file docstring):** (1) **carrier** — `X ⊆ ℝⁿ` is
  `X : Set (EuclideanSpace ℝ (Fin n))`, with `≿ : WeakPreference ↥X` on the subtype
  (which inherits the Euclidean `MetricSpace`, so C1-continuity and `Continuous (U : ↥X → ℝ)`
  apply, exactly the C1/C2 setup `L02-D3`/`L02-D4` instantiated at the subtype), and
  connectedness on the *ambient* set `X`. (2) **connected, not convex** — the book proves and
  highlights the result under the strictly weaker *connected*; this item renders that weaker
  hypothesis and does **not** also carry convex (that would be a silent strengthening, §2.5
  red line 4; §6.1). Full rationale in the file docstring (§§ "carrier", "the
  connected-vs-convex fork").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `X ⊆ ℝⁿ` (a subset of `n`-dimensional Euclidean space) | `{n : ℕ}`, `{X : Set (EuclideanSpace ℝ (Fin n))}` | FAITHFUL | the book's `X ⊆ ℝⁿ` rendered literally: `ℝⁿ = EuclideanSpace ℝ (Fin n)` (the standard `n`-dim real space), `X` a set inside it; supplies the ambient geometry (for connectedness) and, on the subtype `↥X`, the Euclidean metric (for continuity). No structure beyond "subset of `ℝⁿ`" imposed |
| `≿` a preference relation on `X` (reflexive, complete-on-distinct, transitive — Lecture 1; standing) | `(w : WeakPreference ↥X)` (dependency `L01-D2`) | FAITHFUL | the preference the Proposition is about; on the subtype `↥X`, bundling the standing Definition-2 laws (the book's global standing assumption on `≿`), caller-supplied. The subtype carrier is the `[MetricSpace X]` of C1/C2 (`L02-D3`/`L02-D4`) at `↥X` |
| `X` **connected** (the book's weaker, highlighted hypothesis, replacing the boldface *convex*) | `(hconn : IsPreconnected X)` | FAITHFUL | the book explicitly proves the Proposition under "`X` a connected subset of `ℝⁿ`", calling it "the weaker assumption"; `IsPreconnected X` is Mathlib's connectedness on the ambient set. The stronger *convex* is deliberately **not** used and **not** also carried — since `Convex ℝ X → IsPreconnected X`, carrying convex would strengthen the hypothesis beyond what this weaker item states (that is the separate `L02-P1a`) |
| `≿` **continuous** (C1 ⟺ C2) | `(hcont : w.Continuous)` (dependency `L02-D3`) | FAITHFUL | the book's continuity hypothesis, rendered as C1 (`w.Continuous`, the ε-ball form); C2 (`w.ContinuousGraph`, `L02-D4`) is the same hypothesis via `continuous_iff_continuousGraph` (`L02-C5`), so both forms the proof uses are available. One continuity premise, not two |
| existence of a countable dense `Y` in `X − E` (used to build `U`) | *(no hypothesis; derived in-proof)* | FAITHFUL | the book supplies `Y` from "any `X ⊆ ℝⁿ` has a countable dense subset" (separability of `ℝⁿ`, `TopologicalSpace.exists_countable_dense`), applied to `X − E` — "Let `Y` be a countable dense set in `X − E`" (pp. 19–20, Lemma 3 and "Completing the Proof"); a background fact about `ℝⁿ`, derived inside the proof, **not** a premise of the Proposition |
| `≿` not total indifference (the proof's trivial-case split) | *(no hypothesis; case-split in-proof)* | FAITHFUL | the proof disposes of total indifference with a constant `U` and otherwise proceeds; a proof-internal case analysis, **not** an added hypothesis to the Proposition |
| — (conclusion) — a **continuous** utility representation of `≿` **exists** | `∃ U : ↥X → ℝ, Represents w U ∧ Continuous U` | FAITHFUL | the existential is the conclusion (to be proven): both the existence of `U` and its continuity are the content proven, never laundered into a premise (§2.5). `Represents w U` reuses `L02-D1`; `Continuous U` is continuity of the real-valued function `U : ↥X → ℝ` (extractor flag D) |

- **Instances:** `[MetricSpace ↥X]` (inherited automatically from `↥X` being a subtype of
  the metric space `EuclideanSpace ℝ (Fin n)` — `Subtype.metricSpace`; not written, not an
  added premise) is the only structure on the preference's carrier, exactly the C1/C2
  setting (`L02-D3`/`L02-D4`) at `↥X`. No `[Fintype _]`/`[Finite _]`/`[Countable _]`/
  `[DecidableEq _]`/`[CompleteSpace _]`/nonemptiness typeclass; convexity is **not**
  present (the weaker `IsPreconnected X` is a hypothesis, not an instance, and convex is
  deliberately absent — it is the separate `L02-P1a`).
- **Laundering:** none — the existence of the continuous representation is the
  **conclusion** (an `∃`), not a premise; all rows are external inputs (the ambient `ℝⁿ`,
  the subset `X`, its connectedness, the preference `w`, its continuity). Both the
  representing function `U` and its continuity are produced by the proof, never assumed (the
  core §2.5 point for this existence result). The countable dense `Y`, the maxima/minima set
  `E`, and the total-indifference trivial case are all proof machinery, kept out of the
  signature. The internal Lemmas 1–3 and the "Completing the Proof" step
  (`debreu_lemma1_exists_strict_between`, `debreu_lemma2_exists_strict_between_dense`,
  `debreu_lemma3_exists_dense_representation`, `debreu_extend_representation`) are auxiliary
  (CLAUDE.md §2.8), not registered here; their hypotheses still match the book (connectedness
  in Lemma 1; density **in `X − E`** in Lemmas 2–3 and the extension step, rendered
  `Eᶜ ⊆ closure Y` — the book *states* Lemma 2 with "`Y` dense in `X`" but *applies* it,
  pp. 19–20, to a `Y` dense in `X − E`, so the lemmas take the applied form, see Lemma 2's
  design note in the code; countable-dense in Lemma 3, whose conclusion is stated in
  the dense-range form the book's proof uses, see that lemma's design note) and are traced by
  the auditor regardless.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. **Faithfulness call (statement-smith's
  delegated, owner-authorized, for gate (a) review):** the **connected-vs-convex** fork was
  resolved (owner's ruling) to register **both** versions; this item is the **connected** one,
  the strictly stronger result under the book's highlighted "weaker assumption"
  (`IsPreconnected X`, convex deliberately not carried); and `X ⊆ ℝⁿ` was modeled as
  `Set (EuclideanSpace ℝ (Fin n))` with `≿` on the subtype `↥X`. Both are recorded above and
  in the file docstring for the auditor/owner to confirm.

---

