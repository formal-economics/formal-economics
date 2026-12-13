# book-reference — Lecture 03 (Choice)

Faithfulness ledger for Lecture 03. **Format spec + example entry live in
[`_format.md`](_format.md).** Every entry keeps its per-hypothesis
FAITHFUL / LEAN-ONLY / OUR-ANSWER / BOOK-ISSUE / DRIFT table (`OUR-ANSWER` only on an
authored deliverable, per `_format.md`). When working an item, read `_format.md` + `_precedents.md` +
this file only.

---

### `L03-D1` — `Rubinstein.Lecture03.Context`

- **Lean names:** `Rubinstein.Lecture03.Context` (principal),
  `Rubinstein.Lecture03.IsChoiceProblem`.
- **Book:** Lecture 3, p. 23 (PDF p. 33), § "Choice Functions"; introduced in prose,
  no book numbering. · **Type:** Definition. · **Statement:** a *context* `(X, D)`
  fixes a grand set `X` and an admissible domain `D` — a set of subsets of `X`, each a
  *choice problem* (nonempty subset of `X`) — on which the agent's behaviour is defined.
- **Modeling:** grand set `X` = the type parameter of `Context X`; domain `D` =
  `Set (Set X)` ("a set of subsets of `X`", literal); choice problem = native predicate
  `IsChoiceProblem A := A.Nonempty` (not the `Lecture01.Menus.Menu` subtype, so `D`
  stays a set of subsets and Lecture 3 needs no Lecture-1 dependency). Full rationale in
  the file docstring (§ "Modeling decisions").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| grand set `X`, no structure | `(X : Type*)` (parameter of `Context`; implicit of `IsChoiceProblem`), no typeclass | FAITHFUL | book imposes nothing on `X` — not finiteness, not nonemptiness; none added |
| "a choice problem is a nonempty subset of `X`" | `def IsChoiceProblem {X} (A : Set X) : Prop := A.Nonempty` | FAITHFUL | direct transcription of the book's named notion; `A : Set X` is the subset argument |
| `D`, "a set of subsets of `X`" (the admissible domain) | field `domain : Set (Set X)` | FAITHFUL | literal "set of subsets of `X`" |
| each `A ∈ D` is a choice problem, i.e. nonempty | field `domain_isChoiceProblem : ∀ A ∈ domain, IsChoiceProblem A` | FAITHFUL | encodes the resolved nonemptiness reading (R1): `D` restricts the *choice problems*, which are nonempty; see docstring + gate-(a) flag below |

- **Instances:** none. (No typeclass on `X`; `Context`/`IsChoiceProblem` carry no `deriving`.)
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md §2.5):
  no closure/coverage condition on `D` (not union-/intersection-closed, need not contain
  all small subsets); `D` itself need not be nonempty; `X` need not be nonempty. All are
  absent from both the book and the Lean signature.
- **Laundering:** none to launder — a Definition has no conclusion. All fields are the
  book's defining data (the domain `D` and its members-are-nonempty condition), not
  results disguised as premises.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. One resolved reading (nonemptiness
  of each `A ∈ D`, R1) is flagged for gate (a) below.

---

### `L03-D2` — `Rubinstein.Lecture03.ChoiceFunction`

- **Book:** Lecture 3, p. 24 (PDF p. 34), § "Choice Functions"; introduced in prose,
  no book numbering. · **Type:** Definition. · **Statement:** a *choice function* `C`
  for a context `(X, D)` assigns to each admissible choice problem `A ∈ D` a single
  element `C(A) ∈ A` — the element chosen from `A`.
- **Modeling:** `structure ChoiceFunction (ctx : Context X)` over L03-D1; map
  `choose : (A : Set X) → A ∈ ctx.domain → X` (total on `D`, single-valued); the one
  defining condition `C(A) ∈ A` is the field `choose_mem`. "unique element" read as
  **single-valued** (one definite member), *not* "the unique optimum" — that stronger
  reading is the later rational `C≽`. Full rationale in the file docstring
  (§ "The choice function `C`" → Modeling decisions).

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| grand set `X`, no structure (H1) | `{X : Type*}` (implicit param of `ChoiceFunction`), no typeclass | FAITHFUL | inherited from `Context`; book imposes nothing on `X`, none added |
| "given a context `(X, D)`" (carries `D ⊆ 𝒫(X)` H2, each `A ∈ D` nonempty H3) | `(ctx : Context X)` | FAITHFUL | reuses L03-D1; the domain `D = ctx.domain` and its nonemptiness come with it |
| "`C` assigns to each set `A ∈ D` a[n] … element" — total, single-valued (D1) | field `choose : (A : Set X) → A ∈ ctx.domain → X` | FAITHFUL | the map `C`: an element for *every* `A ∈ D` (total on `D`), one definite element of `X` (single-valued) |
| "a unique element **of `A`**" — `C(A) ∈ A` (C1) | field `choose_mem : ∀ A (hA : A ∈ ctx.domain), choose A hA ∈ A` | FAITHFUL | the one defining condition; constitutive of *being* a choice function, not a result disguised as a premise |

- **Instances:** none. (No typeclass on `X` or `ctx`; `ChoiceFunction` carries no `deriving`.)
- **Inherited from `ctx`, not re-imposed:** each `A ∈ D` nonempty
  (`ctx.domain_isChoiceProblem`, H3 — exactly what makes `C(A) ∈ A` satisfiable),
  `D` a set of subsets of `X` (H2), no structure on `X` (H1). Standing assumptions
  H1–H3 are carried by L03-D1; none is duplicated or strengthened here.
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md §2.5):
  no preference relation (`C` is preference-free — the *rational* reading `C≽` is a later
  item); `C` is **not** total on all of `Set X` (defined only on `D`, per the book), so
  no total `Set X → X` map; no finiteness / decidability / nonemptiness of `X`.
- **Laundering:** none to launder — a Definition has no conclusion. `choose_mem` is a
  defining field (constitutive of being a choice function, the book's "element of `A`"),
  not a result disguised as a premise.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. One resolved reading ("unique
  element" = single-valued, R2) is flagged for gate (a).

---

### `L03-D3` — `Rubinstein.Lecture03.inducedChoiceFunction`

- **Lean names:** `Rubinstein.Lecture03.inducedChoiceFunction` (principal),
  `Rubinstein.Lecture01.WeakPreference.IsBestIn` (supporting: the `≽`-best element
  predicate).
- **Book:** Lecture 3, p. 25 (PDF p. 35), § "Rational Choice Functions"; introduced in
  prose, no book numbering. · **Type:** Definition. · **Statement:** given a context
  `(X, D)` and a fixed preference relation `≽`, and *assuming it is well-defined* (every
  `A ∈ D` has a unique `≽`-best element), the *induced (rational) choice function* `C≽`
  is the choice function assigning to each `A ∈ D` the `≽`-best element of `A` (the
  `a ∈ A` with `a ≽ x` for all `x ∈ A`).
- **Modeling:** `≽` = Lecture-1 Definition-2 `WeakPreference` (**not** an "ordering" —
  the stricter asymmetric notion appears only in the separate p. 27 example). `≽`-best
  element = new `WeakPreference.IsBestIn` (`a ∈ A ∧ ∀ x ∈ A, w.rel a x`) over
  `A : Set X` — the `Set`-carrier analogue of the `Finset`-based `WeakPreference.IsMaximalIn`
  (`Lecture02/Utility.lean`), since L03 problems are arbitrary subsets with no finiteness.
  Well-definedness = existence + uniqueness of the `≽`-best element, carried by the
  hypothesis `hwd` (**not** by antisymmetry on `≽`); `noncomputable` (Classical.choice).
  Full rationale in the file docstring (§ "The rational (induced) choice function `C≽`").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| grand set `X`, no structure | `{X : Type*}` (implicit param), no typeclass | FAITHFUL | book imposes nothing on `X` — no finiteness / order / decidability / nonemptiness; none added |
| "given a context `(X, D)`" — grand set + admissible domain `D` of nonempty problems | `(ctx : Context X)` | FAITHFUL | reuses L03-D1; `D = ctx.domain` and each `A ∈ D` nonempty come with it |
| "a preference relation `≽` on `X`" (L1 Def 2: reflexive, complete-on-distinct, transitive) | `(w : WeakPreference X)` | FAITHFUL | the book's plain "preference relation `≽`"; matches ledger `L01-D2`; **not** strengthened to an ordering (no asymmetry) |
| "Assuming that it is well-defined" — every `A ∈ D` has **the** (unique) `≽`-best element (existence + uniqueness) | `(hwd : ∀ A ∈ ctx.domain, ∃! a, w.IsBestIn A a)` | FAITHFUL | the book's explicit well-definedness side condition; a genuine external input on `(≽, D)`, **not** determined by `≽` being a preference (existence fails for `ℕ`/`≥`; uniqueness fails under total indifference), so not laundering. Uniqueness carried here, not by antisymmetry on `≽` (which would be a DRIFT) |
| — (definiendum) — | `: ChoiceFunction ctx`, `choose A hA := the ≽-best element of A` (`= (hwd A hA).exists.choose`), with `choose_mem : C≽(A) ∈ A` | FAITHFUL | the constructed object; a Definition has no conclusion to launder. `≽`-optimality of the value is witnessed by `hwd` |

- **Supporting def `WeakPreference.IsBestIn`:** `(w : WeakPreference X) (A : Set X) (a : X) : Prop`
  `:= a ∈ A ∧ ∀ x ∈ A, w.rel a x`. Carrier `X : Type*`, **no** typeclass. FAITHFUL —
  direct transcription of the book's "`≽`-best / `≽`-optimal element" (`C(B) ≽ x` for
  all `x ∈ B`, p. 27).
- **Instances:** none. (No typeclass on `X`, `ctx`, or `w`. The `noncomputable` marker
  uses `Classical.choice` internally — a proof-internal axiom (`#print axioms` shows
  `[Classical.choice]`), **not** a typeclass on the carrier `X`.)
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md §2.5):
  no finiteness of `X` or of any `A ∈ D` (`≽`-best over `Set X`, not `Finset X`); no
  ordering/asymmetry/antisymmetry on `≽` (uniqueness comes from `hwd`, not from `≽`);
  no `DecidableEq`/`Fintype`/order typeclass on `X`.
- **Laundering:** none to launder — a Definition has no conclusion. `hwd` is the book's
  own "Assuming that it is well-defined" side condition on `(≽, D)`, a genuine external
  input (not determined by the setup), **not** a result disguised as a premise;
  `choose`/`choose_mem` construct the defined object.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. Two readings flagged for gate (a):
  (R3) "well-defined" = existence + uniqueness of the `≽`-best element (inferred
  decomposition); (R4) "preference relation `≽`" is the L1-Def-2 weak preference, **not**
  an ordering (resolved from the book's p. 25 wording).

---

### `L03-D4` — `Rubinstein.Lecture03.ChoiceFunction.IsRationalizable`

- **Book:** Lecture 3, p. 27 (PDF p. 37), § "Rationalizing"; first displayed definition,
  no book numbering. · **Type:** Definition (a named property of a choice function). ·
  **Statement:** a choice function `C` for a context `(X, D)` *can be rationalized* iff
  there is a preference relation `≽` on `X` with `C = C≽` — i.e. `C(A) = C≽(A)` for every
  `A` in the domain of `C`, where `C≽` is the induced (rational) choice function of `≽`.
- **Modeling:** property `ChoiceFunction.IsRationalizable C` over L03-D2/L03-D3. The
  existential witness bundles `(w, hwd)` — a preference `≽` *together with* the proof that
  its induced `C≽` (L03-D3, `inducedChoiceFunction ctx w hwd`) is well-defined on all of
  `D` — because `C≽` is defined only given that proof; this is the book's own proviso
  ("`C≽` defined on subsets with a single most preferred element", p. 27), not a
  strengthening. `C = C≽` rendered as pointwise agreement `∀ A ∈ D, C(A) = C≽(A)`, exactly
  the book's parenthetical. Full rationale in the file docstring (§ "Rationalizable choice
  functions" → Modeling decisions).

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| grand set `X`, no structure | `{X : Type*}` (implicit param), no typeclass | FAITHFUL | book imposes nothing on `X`; none added (inherited from `Context`/`ChoiceFunction`) |
| "given a context `(X, D)`" — grand set + admissible domain `D` of nonempty problems | `{ctx : Context X}` (implicit) | FAITHFUL | reuses L03-D1; `dom(C) = D = ctx.domain` comes with it |
| "a choice function `C`" — the object the property is predicated of | `(C : ChoiceFunction ctx)` | FAITHFUL | reuses L03-D2; the subject of the property, not a hypothesis to launder |
| — (definiens) — "there is a preference relation `≽` on `X`" | `∃ w : WeakPreference X` | FAITHFUL | the book's plain "preference relation `≽`" (L01-D2 weak preference); **not** an ordering (no asymmetry) — the p. 27 second-best "ordering" is a separate item |
| — (definiens) — the book's proviso: "`C≽` defined on … subsets that have a single most preferred element" (so `C≽` is defined on all of `dom(C) = D`) | `∃ hwd : ∀ A ∈ ctx.domain, ∃! a, w.IsBestIn A a` (bundled into the same `∃` as `w`) | FAITHFUL | the well-definedness data L03-D3's `C≽` requires; existentially quantified (asserted to exist as part of the definiens), so **not** laundered in as a caller premise; carried by `hwd`, not by antisymmetry on `≽`; ranges over `ctx.domain = dom(C)`, matching "for any `A` in the domain of `C`" |
| — (definiens) — `C = C≽`, i.e. "`C(A) = C≽(A)` for any `A` in the domain of `C`" | `∀ (A) (hA : A ∈ ctx.domain), C.choose A hA = (inducedChoiceFunction ctx w hwd).choose A hA` | FAITHFUL | pointwise agreement on all of `D`, the book's explicit gloss; `C≽` reused literally as `inducedChoiceFunction` (L03-D3) |

- **Instances:** none. (No typeclass on `X`, `ctx`, `C`, or the witness `w`. `C≽`
  internally uses `Classical.choice` via L03-D3, but `IsRationalizable` is a `Prop` — no
  `noncomputable` marker and no typeclass on the carrier `X`.)
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md §2.5):
  no finiteness / decidability / order typeclass on `X` or on any `A ∈ D`; no ordering /
  asymmetry / antisymmetry on the witness `≽` (uniqueness comes from `hwd`); `D` need not
  be union-closed or contain all small subsets (those are extra hypotheses of the *later*
  Propositions on p. 27–29, a separate item, not of this definition).
- **Laundering:** none to launder — a Definition has no conclusion. The well-definedness
  data `hwd` is **existentially quantified inside the definiens** (asserted to exist,
  bundled with the witness `≽`), exactly as L03-D3's `C≽` requires it; it is the book's own
  proviso, **not** a result disguised as a caller premise. `C` is the subject of the
  property, not a laundered hypothesis.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. One resolved reading flagged for
  gate (a): (R5) the existential bundles `(≽, hwd)` — the witness `≽` together with the
  proof that `C≽` is well-defined throughout `D` — reflecting the book's proviso that
  `C≽` is "defined on … subsets with a single most preferred element" (encoding call made
  here; textually supported, per the extractor's INFERRED flag).

---

### `L03-D5` — `Rubinstein.Lecture03.ChoiceFunction.SatisfiesConditionAlpha`

- **Book:** Lecture 3, p. 27 (PDF p. 37), § "Rationalizing"; the boxed definition headed
  "Condition α", no book numbering. · **Type:** Definition (a named property of a choice
  function). · **Statement:** a choice function `C` for a context `(X, D)` *satisfies
  condition α* iff for any two problems `A, B ∈ D`, if `A ⊂ B` and `C(B) ∈ A`, then
  `C(A) = C(B)` (contraction consistency).
- **Modeling:** `Prop`-valued predicate `ChoiceFunction.SatisfiesConditionAlpha C` over
  L03-D2, parallel to `IsRationalizable` (L03-D4). Preference-free — no `≽` appears. The
  book's `A ⊂ B` is rendered by the **literal proper-subset `⊂`** (`HasSSubset.SSubset`);
  the strict and non-strict (`⊆`) readings are **logically equivalent** (the extra
  `A = B` case is vacuous — `C(B) ∈ A` automatic via `choose_mem`, `C(A) = C(B)` trivial),
  so the glyph is immaterial. Full rationale in the file docstring (§ "Condition α" →
  Modeling decisions).

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| grand set `X`, no structure | `{X : Type*}` (implicit param), no typeclass | FAITHFUL | book imposes nothing on `X`; none added (inherited from `Context`/`ChoiceFunction`) |
| "given a context `(X, D)`" — grand set + admissible domain `D` of nonempty problems | `{ctx : Context X}` (implicit) | FAITHFUL | reuses L03-D1; `D = ctx.domain` (each `A ∈ D` nonempty) comes with it |
| "a choice function `C`" — the object the property is predicated of | `(C : ChoiceFunction ctx)` | FAITHFUL | reuses L03-D2; the subject of the property, not a hypothesis to launder |
| — (definiens) — "for any two problems `A, B ∈ D`" | `∀ (A B : Set X) (hA : A ∈ ctx.domain) (hB : B ∈ ctx.domain)` | FAITHFUL | both `A` and `B` range over admissible problems (`A, B ∈ D`), carried by `hA`, `hB`; `∀`-quantifier ranges only over nonempty members of `D` |
| — (definiens) — "if `A ⊂ B`" | `A ⊂ B` (`HasSSubset.SSubset` on `Set X`) | FAITHFUL | literal transcription of the book's `⊂` glyph; strict/non-strict readings are logically equivalent (extra `A = B` case vacuous), so the choice changes no mathematics |
| — (definiens) — "and `C(B) ∈ A`" | `C.choose B hB ∈ A` | FAITHFUL | the explicit membership side condition of the inner implication, exactly as stated; not a standing property |
| — (definiens) — "then `C(A) = C(B)`" | `C.choose A hA = C.choose B hB` | FAITHFUL | the consequent of the defining implication (definitional content, not a laundered result) |

- **Instances:** none. (No typeclass on `X`, `ctx`, or `C`; no preference relation; the
  definition is a plain `Prop`, no `noncomputable`.)
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md §2.5):
  no finiteness / decidability / order typeclass on `X` or on `A`, `B`; no preference
  relation (condition α is preference-free); no closure/coverage condition on `D`; no
  requirement that `A`, `B` be distinct beyond `A ⊂ B` itself.
- **Laundering:** none to launder — a Definition has no conclusion. The universally
  quantified body (`A ⊂ B → C(B) ∈ A → C(A) = C(B)`) is the definitional content of the
  property, not premises disguising a result; `C` is the subject of the property.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. One resolved reading flagged for
  gate (a): (R6) `A ⊂ B` rendered as the literal proper-subset `⊂`, equivalent to the
  `⊆` reading (the `A = B` case is vacuous), per the extractor's AMBIGUITY flag marked
  immaterial.

---

### `L03-C1` — `Rubinstein.Lecture03.inducedChoiceFunction_satisfiesConditionAlpha`

- **Book:** Lecture 3, p. 27 (PDF p. 37), § "Rationalizing"; the "Note that …" Claim in
  running text immediately after the Condition α definition, no book numbering. ·
  **Type:** Claim. · **Statement:** if `≽` is a preference relation on `X`, then its
  induced (rational) choice function `C≽` — defined on a set of subsets of `X` that each
  have a single most preferred element — satisfies Condition α.
- **Modeling:** the claim is a one-way "if `≽` is a preference relation, then `C≽`
  satisfies Condition α". Its hypotheses are exactly the three definitional inputs of
  L03-D3 (`inducedChoiceFunction`): the context `ctx`, the preference relation
  `w : WeakPreference X` (L01-D2, **not** an "ordering"), and the well-definedness proviso
  `hwd`. Conclusion = `SatisfiesConditionAlpha` (L03-D5) of `C≽`. Full rationale in the
  file docstring (§ "The rational choice function satisfies Condition α").

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| grand set `X`, no structure | `{X : Type*}` (implicit param), no typeclass | FAITHFUL | book imposes nothing on `X` — no finiteness / order / decidability / nonemptiness; none added |
| "given a context `(X, D)`" — grand set + admissible domain `D` of nonempty problems | `(ctx : Context X)` | FAITHFUL | reuses L03-D1; `D = ctx.domain`, each `A ∈ D` nonempty, come with it |
| "if `≽` is a preference relation on `X`" (L1 Def 2: reflexive, complete-on-distinct, transitive) | `(w : WeakPreference X)` | FAITHFUL | the book's plain "preference relation `≽`" (matches L01-D2, L03-D3); **not** strengthened to the "ordering" (complete/asymmetric/transitive) of the neighbouring second-best example |
| "`C≽` defined on a set of subsets of `X` that have a single most preferred element" — every `A ∈ D` has **the** (unique) `≽`-best element | `(hwd : ∀ A ∈ ctx.domain, ∃! a, w.IsBestIn A a)` | FAITHFUL | the book's own well-definedness proviso, verbatim; the input L03-D3's `C≽` already requires, a genuine external datum on `(≽, D)` (existence fails for `ℕ`/`≥`; uniqueness fails under total indifference), **not** determined by `≽` being a preference — not laundering. Uniqueness carried by `hwd`, not by antisymmetry on `≽` (which would be a DRIFT) |
| — (conclusion) — `C≽` satisfies Condition α | `(inducedChoiceFunction ctx w hwd).SatisfiesConditionAlpha` | FAITHFUL | the claim's conclusion (to be proven), not a premise; `C≽` reused literally as L03-D3, Condition α as L03-D5 |

- **Instances:** none. (No typeclass on `X`, `ctx`, or `w`. `C≽` internally uses
  `Classical.choice` via L03-D3, but that is a proof-internal axiom, **not** a typeclass on
  the carrier `X`.)
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md §2.5): no
  finiteness / decidability / order typeclass on `X` or on any `A ∈ D`; no
  ordering/asymmetry/antisymmetry on `≽` (uniqueness comes from `hwd`); no closure/coverage
  condition on `D` (the claim only compares `A, B` that both already lie in `D` — unlike the
  *later* Propositions, it needs no domain closure).
- **Laundering:** conclusion (`C≽` satisfies Condition α) sits in the conclusion, not among
  the hypotheses. `hwd` is the book's own "single most preferred element" proviso — a
  genuine external input on `(≽, D)`, exactly the datum L03-D3's `C≽` requires — not a result
  disguised as a premise.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT.

---

### `L03-P1` — `Rubinstein.Lecture03.rationalizable_of_conditionAlpha_of_small_subsets`

- **Book:** Lecture 3, p. 28 (PDF p. 38), § "Rationalizing"; the first Proposition of the
  section, no book numbering. · **Type:** Proposition. · **Statement:** if the domain `D`
  contains (at least) every nonempty subset of `X` of size ≤ 3, and the choice function `C`
  satisfies Condition α, then `C` is rationalizable — some preference relation `≽` on `X`
  has `C = C≽` on all of `D`.
- **Modeling:** the one-way "if … then …" of the book's first Proposition; hypotheses =
  domain-richness (`hdom`) + Condition α (`hα`, L03-D5); conclusion = `IsRationalizable`
  (L03-D4). Domain-richness "contains all nonempty subsets of size ≤ 3" is encoded with the
  **extended** cardinality `Set.encard A : ℕ∞` (`⊤` on infinite sets), so `A.encard ≤ 3`
  means exactly "finite with ≤ 3 elements" and imposes **no** finiteness / `Fintype` /
  `DecidableEq` on `X`; `A.Nonempty` is load-bearing (excludes `∅`, keeping `hdom`
  satisfiable against `Context.domain_isChoiceProblem` — otherwise vacuous). `Set.ncard`
  would be unfaithful (`0` on infinite sets ⇒ would admit infinite `A`). Full rationale in
  the file docstring (§ "Condition α + small subsets ⇒ rationalizable").

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| grand set `X`, no structure | `{X : Type*}` (implicit param), no typeclass | FAITHFUL | book imposes nothing on `X` — no finiteness / order / decidability; none added |
| standing context `(X, D)` — grand set + admissible domain `D` of nonempty problems | `{ctx : Context X}` (implicit) | FAITHFUL | reuses L03-D1; `D = ctx.domain`, each `A ∈ D` nonempty, come with it |
| a choice function `C` on `(X, D)` | `(C : ChoiceFunction ctx)` | FAITHFUL | reuses L03-D2; the subject of the Proposition |
| "`D` contains all [nonempty] subsets of `X` of size at most 3" | `(hdom : ∀ A : Set X, A.Nonempty → A.encard ≤ 3 → A ∈ ctx.domain)` | FAITHFUL | domain-richness premise, a genuine external input on `D`; `encard ≤ 3` = "finite, ≤ 3 elements" (no finiteness of `X`); `A.Nonempty` = the resolved nonempty-subsets reading (excludes `∅`, non-vacuity) |
| "`C` satisfies Condition α" | `(hα : C.SatisfiesConditionAlpha)` | FAITHFUL | reuses L03-D5; the Proposition's contraction-consistency hypothesis, verbatim |
| — (conclusion) — `C` is rationalizable | `C.IsRationalizable` | FAITHFUL | the conclusion (to be proven), not a premise; `IsRationalizable` = L03-D4. The witness `≽`, its well-definedness on `D`, and its completeness/transitivity are all produced inside the existential, never assumed |

- **Instances:** none. (No typeclass on `X`, `ctx`, or `C`. `Set.encard` needs no
  `DecidableEq`/`Fintype`; the conclusion's `C≽` internally uses `Classical.choice` via
  L03-D3, a proof-internal axiom, **not** a typeclass on the carrier `X`.)
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md §2.5): no
  finiteness of `X` (only the small problems `A` are size-constrained, via `encard`, not `X`);
  no `DecidableEq`/`Fintype`/order typeclass on `X`; no ordering/asymmetry on the witness `≽`
  (the constructed relation is complete/reflexive/transitive without antisymmetry); no closure
  on `D` beyond the stated size-≤-3 richness (no union-closure — that is the *separate* second
  Proposition on p. 28); the domain may contain problems larger than size 3.
- **Laundering:** none. Every hypothesis (`hdom`, `hα`, and the reused `C`/`ctx`) is a genuine
  external input; the entire content — existence of a rationalizing `≽` with `C = C≽` — sits in
  the conclusion `C.IsRationalizable`, with `≽` and its well-definedness quantified inside the
  existential, not disguised as premises.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. One resolved reading flagged for gate (a):
  (R7) the domain-richness family is the **nonempty** subsets of size ≤ 3 (sizes 1–3), encoded
  `A.Nonempty ∧ A.encard ≤ 3` — the extractor's INFERRED flag (`∅` excluded), load-bearing for
  non-vacuity.

---

### `L03-P2` — `Rubinstein.Lecture03.rationalizable_of_conditionAlpha_of_union_closed`

- **Book:** Lecture 3, pp. 28–29 (PDF pp. 38–39), § "Rationalizing"; the second Proposition of
  the section (the "different version" of the first), no book numbering. · **Type:** Proposition.
  · **Statement:** if the domain `D` is closed under binary union (`A, B ∈ D ⇒ A ∪ B ∈ D`) and
  the choice function `C` satisfies Condition α, then `C` is rationalizable — some preference
  relation `≽` on `X` has `C = C≽` on all of `D`.
- **Modeling:** the one-way "if … then …" of the book's second Proposition; hypotheses =
  union-closure (`hunion`) + Condition α (`hα`, L03-D5); conclusion = `IsRationalizable` (L03-D4).
  Union-closure rendered as the **binary** `∀ A B ∈ D, A ∪ B ∈ D`, exactly the book's form (not
  strengthened to arbitrary finite unions). **No finiteness on `X`:** the book's proof uses the
  *general* (arbitrary-set) order-extension theorem — it explicitly notes Problem 4 (PS1-P4)
  covered only the finite case — so `[Finite X]`/`[Fintype X]` would be an unfaithful
  strengthening and is **not** imposed. Full rationale in the file docstring (§ "Condition α +
  union-closed domain ⇒ rationalizable").

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| grand set `X`, no structure | `{X : Type*}` (implicit param), no typeclass | FAITHFUL | book imposes nothing on `X` — no finiteness / order / decidability; none added (the book's proof uses the general, not finite, order-extension theorem) |
| standing context `(X, D)` — grand set + admissible domain `D` of nonempty problems | `{ctx : Context X}` (implicit) | FAITHFUL | reuses L03-D1; `D = ctx.domain`, each `A ∈ D` nonempty, come with it |
| "let `C` be a choice function with a domain `D`" | `(C : ChoiceFunction ctx)` | FAITHFUL | reuses L03-D2; the subject of the Proposition |
| "a domain `D` satisfying that if `A, B ∈ D`, then `A ∪ B ∈ D`" | `(hunion : ∀ A B : Set X, A ∈ ctx.domain → B ∈ ctx.domain → A ∪ B ∈ ctx.domain)` | FAITHFUL | domain-closure premise, a genuine external input on `D`; the **binary** union form verbatim (not strengthened to arbitrary finite unions) |
| "if `C` satisfies Condition α" | `(hα : C.SatisfiesConditionAlpha)` | FAITHFUL | reuses L03-D5; the Proposition's contraction-consistency hypothesis, verbatim |
| — (conclusion) — `C` is rationalizable | `C.IsRationalizable` | FAITHFUL | the conclusion (to be proven), not a premise; `IsRationalizable` = L03-D4. The witness `≽`, its well-definedness on `D`, and its order properties are all produced inside the existential, never assumed |

- **Instances:** none. (No typeclass on `X`, `ctx`, or `C`. In particular **no** `[Finite X]`/
  `[Fintype X]`: the book's proof uses the general order-extension theorem, so finiteness is not
  a hypothesis; the conclusion's `C≽` internally uses `Classical.choice` via L03-D3, a
  proof-internal axiom, **not** a typeclass on the carrier `X`.)
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md §2.5): **no
  finiteness of `X`** (`[Finite X]`/`[Fintype X]`) — the book's own argument invokes the *general*
  order-extension theorem, noting Problem 4 (PS1-P4) proved only the finite case, so finiteness is
  not licensed; no `DecidableEq`/order typeclass on `X`; no ordering/asymmetry on the witness `≽`;
  no domain-richness (all-small-subsets) condition — that is the *separate* first Proposition
  (L03-P1); union-closure is the only closure condition on `D`.
- **Laundering:** none. Every hypothesis (`hunion`, `hα`, and the reused `C`/`ctx`) is a genuine
  external input; the entire content — existence of a rationalizing `≽` with `C = C≽` — sits in
  the conclusion `C.IsRationalizable`, with `≽` and its well-definedness quantified inside the
  existential, not disguised as premises.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. Faithfulness note for gate (a): `[Finite X]`
  is **deliberately absent** — the book's proof uses the general (arbitrary-set) order-extension
  theorem (it notes PS1-P4 proved only the finite case), so imposing finiteness would be a DRIFT;
  the finiteness-free statement is the faithful one.

---

### `L03-D6` — `Rubinstein.Lecture03.satisficingChoiceFunction`

- **Lean names:** `Rubinstein.Lecture03.satisficingChoiceFunction` (principal), plus the
  supporting definitions `Rubinstein.Lecture03.IsFirstUnder`, `Rubinstein.Lecture03.IsLastUnder`
  (`O`-first / `O`-last element of a set under an ordering), `Rubinstein.Lecture03.satisficingSet`
  (the satisfactory elements of `A`), `Rubinstein.Lecture03.IsSatisficingChoice` (the book's
  two-case selection rule). (`mem_of_isSatisficingChoice` is an internal helper for the
  `choose_mem` field — not a book item, not registered, CLAUDE.md §2.8.)
- **Book:** Lecture 3, pp. 29–30 (PDF pp. 39–40), § "The Satisficing Procedure"; introduced in
  prose (Herbert Simon's *satisficing*), no book numbering. · **Type:** Definition. ·
  **Statement:** given a context `(X, D)`, a valuation `v : X → ℝ`, a threshold `v* ∈ ℝ`, and an
  ordering `O` of `X`, the *satisficing choice function* `C_{v,v*,O}` assigns to each `A ∈ D` the
  `O`-first satisfactory element of `A` (`v(x) ≥ v*`) if any exists, and otherwise the `O`-last
  element of `A`.
- **Modeling:** `O` = Lecture 1's `IsCompleteOrdering` (the book's "ordering (i.e., a complete,
  asymmetric and transitive binary relation)", extractor flag [A]) — **not** a `WeakPreference`;
  carried unbundled as `O : X → X → Prop` + `_hO : IsCompleteOrdering O`. "First"/"last" in the
  list `L(A,O)` = native predicates `IsFirstUnder`/`IsLastUnder` over the bare relation `O` (no
  `LE`/order typeclass forced on `X`); direction convention "first = `O`-greatest, last =
  `O`-least" fixed (mirror-immaterial, extractor flag [C]). The two-case rule =
  `IsSatisficingChoice` (complementary cases `S(A) ≠ ∅` / `S(A) = ∅`). Well-definedness (each `A`
  has an `O`-first satisfactory / `O`-last element) carried by `hwd` **without** finiteness
  (extractor flag [B]); phrased `∃!` to mirror L03-D3, with uniqueness automatic from `_hO`
  (asymmetry) so it equals `∃`. `noncomputable` (Classical.choice). Full rationale in the file
  docstrings (`book/lean/Rubinstein/Lecture03/Satisficing.lean`).

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| grand set `X`, no structure | `{X : Type*}` (implicit param, via `variable`), no typeclass | FAITHFUL | book imposes nothing on `X` — no finiteness / order / decidability; none added |
| "given a context `(X, D)`" — grand set + admissible domain `D` of nonempty problems | `(ctx : Context X)` | FAITHFUL | reuses L03-D1; `D = ctx.domain`, each `A ∈ D` nonempty, come with it |
| "a valuation `v : X → ℝ` of the elements in `X`" | `(v : X → ℝ)` | FAITHFUL | the valuation, a genuine datum; ℝ-valued exactly as the book states |
| "a threshold of satisfaction `v* ∈ ℝ`" | `(vStar : ℝ)` | FAITHFUL | the threshold `v*`; "satisfactory" is `vStar ≤ v x` (`v(x) ≥ v*`) |
| "`O` an ordering of the alternatives in `X`" — the underlying relation | `(O : X → X → Prop)` | FAITHFUL | the ordering `O` as a bare binary relation (data); no typeclass on `X` |
| "`O` an ordering (i.e., complete, asymmetric, transitive)" — the ordering axioms | `(_hO : IsCompleteOrdering O)` | FAITHFUL | the book's explicit "Let `O` be an ordering" datum (L01 `IsCompleteOrdering`: complete-on-distinct, asymmetric, transitive), extractor [A]; carried in the signature but not referenced in the constructor body (which reads only `hwd`), exactly as `inducedChoiceFunction` (L03-D3) carries `w`'s preference axioms unused in its body — hence the leading `_`. **Not** a `WeakPreference` and not strengthened beyond the book's three named conditions |
| implicit "arranged … in a list `L(A,O)`" — each `A ∈ D` has an `O`-first satisfactory element / an `O`-last element (well-definedness) | `(hwd : ∀ A ∈ ctx.domain, ∃! a, IsSatisficingChoice O v vStar A a)` | FAITHFUL | the book's implicit list-well-definedness proviso (extractor [B]), a genuine external side condition on `(v, v*, O, D)` — existence fails for `O`-unbounded infinite `A`; rendered **without** imposing finiteness on `X` or on any `A` (that would be a DRIFT, §7 red line 6). The `∃!` uniqueness part is **automatic** from `_hO` (asymmetry ⟹ at most one `O`-extreme), so it equals `∃` and demands nothing extra; mirrors L03-D3's `hwd` |
| — (definiendum) — `C_{v,v*,O}` | `: ChoiceFunction ctx`, `choose A hA := the satisficing choice of A` (`= (hwd A hA).exists.choose`), with `choose_mem : C_{v,v*,O}(A) ∈ A` | FAITHFUL | the constructed object; a Definition has no conclusion to launder. Membership witnessed by `mem_of_isSatisficingChoice`; the value is the (unique) `IsSatisficingChoice` element |

- **Supporting defs (carriers, no typeclass on `X`; FAITHFUL transcriptions):**
  - `IsFirstUnder (O : X → X → Prop) (S : Set X) (a : X) : Prop := a ∈ S ∧ ∀ x ∈ S, x ≠ a → O a x`
    — the `O`-greatest ("first") element of `S`. `x ≠ a` guard because an ordering is irreflexive.
  - `IsLastUnder (O : X → X → Prop) (S : Set X) (a : X) : Prop := a ∈ S ∧ ∀ x ∈ S, x ≠ a → O x a`
    — the `O`-least ("last") element of `S`. Native predicates over the bare `O` (Mathlib's
    `IsGreatest`/`Maximal` would force an `LE X` carrier instance — a silent hypothesis, §2.5).
  - `satisficingSet (v : X → ℝ) (vStar : ℝ) (A : Set X) : Set X := {x | x ∈ A ∧ vStar ≤ v x}` —
    the book's `{x | v(x) ≥ v*}` intersected with `A` (the satisfactory elements available in `A`).
  - `IsSatisficingChoice O v vStar A a` — `(S(A).Nonempty ∧ IsFirstUnder O S(A) a) ∨
    (S(A) = ∅ ∧ IsLastUnder O A a)`: the book's two complementary cases, verbatim.
- **Instances:** none. (No typeclass on `X`, `ctx`, `O`, or `v`. `noncomputable` uses
  `Classical.choice` internally — a proof-internal axiom, **not** a typeclass on the carrier `X`.
  In particular **no** `[Finite X]` / `[Fintype X]` / `[LinearOrder X]` / `[DecidableEq X]`.)
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md §2.5, §7 red
  lines 4–6): no finiteness of `X` or of any `A ∈ D` (the finiteness-free well-definedness `hwd`
  replaces "each problem finite"); no order/decidability typeclass on `X` (`O`-first/last are
  native predicates over the bare relation, not Mathlib `IsGreatest`/`Maximal`); `O` is the book's
  ordering, **not** a `WeakPreference`, and is not strengthened beyond complete/asymmetric/
  transitive; no closure/coverage/richness condition on `D`.
- **Laundering:** none to launder — a Definition has no conclusion. `_hO` is the book's stated
  ordering datum; `hwd` is the book's implicit list-well-definedness side condition on
  `(v, v*, O, D)`, a genuine external input (existence is not determined by the setup for infinite
  `A`), **not** a result disguised as a premise. `choose`/`choose_mem` construct the defined object.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. Three resolved readings flagged for gate (a):
  (R8) `O` = strict ordering `IsCompleteOrdering` (complete/asymmetric/transitive), **not**
  `WeakPreference` — extractor flag [A], resolved from the book's p. 27 gloss; (R9) well-definedness
  (`O`-first satisfactory / `O`-last element exists per problem) carried by `hwd` **without**
  finiteness — extractor flag [B]; (R10) "first" = `O`-greatest, "last" = `O`-least (mirror choice
  immaterial) — extractor flag [C].

---

### `L03-C2` — `Rubinstein.Lecture03.satisficingChoiceFunction_satisfiesConditionAlpha`

- **Book:** Lecture 3, p. 29 (PDF p. 39), § "The Satisficing Procedure"; the "We now show that
  any such choice function satisfies condition α" Claim in running text immediately after the
  satisficing choice function, no book numbering. · **Type:** Claim. · **Statement:** every
  satisficing choice function `C_{v,v*,O}` (built from a valuation `v`, threshold `v*`, and
  ordering `O`) satisfies Condition α.
- **Modeling:** the claim is a one-way "any such choice function satisfies condition α". Its
  hypotheses are exactly the definitional inputs of L03-D6 (`satisficingChoiceFunction`): the
  context `ctx`, the valuation `v`, the threshold `vStar`, the ordering `O`, its ordering axioms
  `hO : IsCompleteOrdering O` (L01, complete-on-distinct / asymmetric / transitive), and the
  well-definedness proviso `hwd`. Conclusion = `SatisfiesConditionAlpha` (L03-D5) of `C_{v,v*,O}`.
  **No domain assumption** (no closure/richness on `D`; the book argues directly per pair `A ⊂ B`)
  — the direct analogue of L03-C1 for the induced `C≽`. Full rationale in the file docstring
  (§ "Satisficing choice function satisfies Condition α").

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| grand set `X`, no structure | `{X : Type*}` (implicit param, via `variable`), no typeclass | FAITHFUL | book imposes nothing on `X` — no finiteness / order / decidability; none added |
| "given a context `(X, D)`" — grand set + admissible domain `D` of nonempty problems | `(ctx : Context X)` | FAITHFUL | reuses L03-D1; `D = ctx.domain`, each `A ∈ D` nonempty, come with it |
| "a valuation `v : X → ℝ` of the elements in `X`" | `(v : X → ℝ)` | FAITHFUL | the valuation datum, ℝ-valued exactly as the book states (input of L03-D6) |
| "a threshold of satisfaction `v* ∈ ℝ`" | `(vStar : ℝ)` | FAITHFUL | the threshold `v*` (input of L03-D6); "satisfactory" is `vStar ≤ v x` |
| "`O` an ordering of the alternatives in `X`" — the underlying relation | `(O : X → X → Prop)` | FAITHFUL | the ordering `O` as a bare binary relation (data); no typeclass on `X` |
| "`O` an ordering (i.e., complete, asymmetric, transitive)" — the ordering axioms | `(hO : IsCompleteOrdering O)` | FAITHFUL | the book's "Let `O` be an ordering" datum (L01 `IsCompleteOrdering`: complete-on-distinct, asymmetric, transitive), the input L03-D6 already requires; **not** a `WeakPreference`, not strengthened beyond the book's three named conditions |
| implicit "arranged … in a list `L(A,O)`" — every `A ∈ D` has **the** (unique) satisficing choice (`O`-first satisfactory / `O`-last element) | `(hwd : ∀ A ∈ ctx.domain, ∃! a, IsSatisficingChoice O v vStar A a)` | FAITHFUL | the book's implicit list-well-definedness proviso, the input L03-D6's `C_{v,v*,O}` already requires; a genuine external datum on `(v, v*, O, D)` (existence fails for an `O`-unbounded infinite `A`), **not** determined by the setup — not laundering. `∃!` uniqueness is automatic from `hO` (asymmetry ⟹ at most one `O`-extreme), so it demands nothing extra; rendered **without** imposing finiteness (that would be a DRIFT, §7 red line 6) |
| — (conclusion) — `C_{v,v*,O}` satisfies Condition α | `(satisficingChoiceFunction ctx v vStar O hO hwd).SatisfiesConditionAlpha` | FAITHFUL | the claim's conclusion (to be proven), not a premise; `C_{v,v*,O}` reused literally as L03-D6, Condition α as L03-D5 |

- **Instances:** none. (No typeclass on `X`, `ctx`, `O`, or `v`. `C_{v,v*,O}` internally uses
  `Classical.choice` via L03-D6, a proof-internal axiom, **not** a typeclass on the carrier `X`.
  In particular **no** `[Finite X]` / `[Fintype X]` / `[LinearOrder X]` / `[DecidableEq X]`.)
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md §2.5, §7 red
  lines 4–6): **no domain assumption** on `D` (no union-closure, no all-small-subsets richness —
  the book says "any such choice function" and argues directly per pair `A ⊂ B`, unlike the
  Propositions L03-P1 / L03-P2); no finiteness of `X` or of any `A ∈ D` (`hwd` replaces "each
  problem finite"); no order/decidability typeclass on `X`; `O` not strengthened beyond
  complete/asymmetric/transitive, and **not** a `WeakPreference`.
- **Laundering:** conclusion (`C_{v,v*,O}` satisfies Condition α) sits in the conclusion, not
  among the hypotheses. `hwd` is the book's own implicit "arranged in a list" well-definedness
  proviso — a genuine external input on `(v, v*, O, D)`, exactly the datum L03-D6's `C_{v,v*,O}`
  requires — not a result disguised as a premise.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. Faithfulness note for gate (a): the **absence
  of any domain assumption** is deliberate and confirmed by the extractor (the p. 29 proof uses no
  closure/richness on `D`); the `O` / `hwd` / no-finiteness readings are inherited unchanged from
  L03-D6 (readings R8–R10).

---

### `L03-C3` — `Rubinstein.Lecture03.satisficingChoiceFunction_isRationalizable`

- **Book:** Lecture 3, p. 30 (PDF p. 40), § "The Satisficing Procedure"; the "Without making any
  assumptions about the domain … we now show that it can be rationalized" Claim in running text
  immediately after the Condition-α claim, no book numbering. · **Type:** Claim. · **Statement:**
  every satisficing choice function `C_{v,v*,O}` (built from a valuation `v`, threshold `v*`, and
  ordering `O`) is rationalizable — some preference relation `≽` on `X` induces it (`C_{v,v*,O} = C≽`).
- **Modeling:** the one-way "any such choice function can be rationalized". Its hypotheses are
  exactly the definitional inputs of L03-D6 (`satisficingChoiceFunction`): the context `ctx`, the
  valuation `v`, the threshold `vStar`, the ordering `O`, its ordering axioms `hO : IsCompleteOrdering O`
  (L01, complete-on-distinct / asymmetric / transitive), and the well-definedness proviso `hwd`.
  Conclusion = `IsRationalizable` (L03-D4) of `C_{v,v*,O}`. **No domain assumption** — the book's own
  opening emphasis ("without making any assumptions about the domain"); the direct rationalizability
  analogue of L03-C2 (Condition α), and the sibling of L03-C1 for the satisficing scheme. The book
  builds the witness `≽` explicitly (satisficers `{x | v(x) ≥ v*}` on top ordered by `O`, the rest at
  the bottom ordered by the reversed `O`), but that witness lives inside the conclusion's existential.
  Full rationale in the file docstring (§ "The satisficing choice function is rationalizable").

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| grand set `X`, no structure | `{X : Type*}` (implicit param, via `variable`), no typeclass | FAITHFUL | book imposes nothing on `X` — no finiteness / order / decidability; none added |
| "given a context `(X, D)`" — grand set + admissible domain `D` of nonempty problems | `(ctx : Context X)` | FAITHFUL | reuses L03-D1; `D = ctx.domain`, each `A ∈ D` nonempty, come with it |
| "a valuation `v : X → ℝ` of the elements in `X`" | `(v : X → ℝ)` | FAITHFUL | the valuation datum, ℝ-valued exactly as the book states (input of L03-D6) |
| "a threshold of satisfaction `v* ∈ ℝ`" | `(vStar : ℝ)` | FAITHFUL | the threshold `v*` (input of L03-D6); "satisfactory" is `vStar ≤ v x` |
| "`O` an ordering of the alternatives in `X`" — the underlying relation | `(O : X → X → Prop)` | FAITHFUL | the ordering `O` as a bare binary relation (data); no typeclass on `X` |
| "`O` an ordering (i.e., complete, asymmetric, transitive)" — the ordering axioms | `(hO : IsCompleteOrdering O)` | FAITHFUL | the book's "Let `O` be an ordering" datum (L01 `IsCompleteOrdering`: complete-on-distinct, asymmetric, transitive), the input L03-D6 already requires; **not** a `WeakPreference`, not strengthened beyond the book's three named conditions |
| implicit "arranged … in a list `L(A,O)`" — every `A ∈ D` has **the** (unique) satisficing choice (`O`-first satisfactory / `O`-last element) | `(hwd : ∀ A ∈ ctx.domain, ∃! a, IsSatisficingChoice O v vStar A a)` | FAITHFUL | the book's implicit list-well-definedness proviso, the input L03-D6's `C_{v,v*,O}` already requires; a genuine external datum on `(v, v*, O, D)` (existence fails for an `O`-unbounded infinite `A`), **not** determined by the setup — not laundering. `∃!` uniqueness is automatic from `hO` (asymmetry ⟹ at most one `O`-extreme); rendered **without** imposing finiteness (that would be a DRIFT, §7 red line 6) |
| — (conclusion) — `C_{v,v*,O}` is rationalizable | `(satisficingChoiceFunction ctx v vStar O hO hwd).IsRationalizable` | FAITHFUL | the claim's conclusion (to be proven), not a premise; `C_{v,v*,O}` reused literally as L03-D6, rationalizability as L03-D4. The witness `≽`, its well-definedness on `D`, and the agreement `C_{v,v*,O} = C≽` are all produced inside the existential, never assumed |

- **Instances:** none. (No typeclass on `X`, `ctx`, `O`, or `v`. `C_{v,v*,O}` internally uses
  `Classical.choice` via L03-D6, and `IsRationalizable`'s witness `C≽` (L03-D3) does too — a
  proof-internal axiom, **not** a typeclass on the carrier `X`. In particular **no** `[Finite X]` /
  `[Fintype X]` / `[LinearOrder X]` / `[DecidableEq X]`.)
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md §2.5, §7 red
  lines 4–6): **no domain assumption** on `D` (no union-closure, no all-small-subsets richness —
  the book explicitly says "without making any assumptions about the domain", unlike the
  Propositions L03-P1 / L03-P2); no finiteness of `X` or of any `A ∈ D` (`hwd` replaces "each
  problem finite"); no order/decidability typeclass on `X`; `O` not strengthened beyond
  complete/asymmetric/transitive, and **not** a `WeakPreference`; no ordering/asymmetry on the
  witness `≽` (the book's constructed `≽` is a preference relation produced inside the existential).
- **Laundering:** conclusion (`C_{v,v*,O}` is rationalizable) sits in the conclusion, not among
  the hypotheses. The witness `≽`, the proof that its `C≽` is well-defined on `D`, and the equation
  `C_{v,v*,O} = C≽` are all **existentially quantified inside** `IsRationalizable` (L03-D4), never
  a caller premise — so nothing is laundered. `hwd` is the book's own implicit "arranged in a list"
  well-definedness proviso — a genuine external input on `(v, v*, O, D)`, exactly the datum L03-D6's
  `C_{v,v*,O}` requires — not a result disguised as a premise.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. Faithfulness note for gate (a): the **absence
  of any domain assumption** is the book's own opening emphasis (confirmed against p. 30: "Without
  making any assumptions about the domain"); the witness `≽` construction lands **inside** the
  conclusion's existential, not laundered into a premise; the `O` / `hwd` / no-finiteness readings
  are inherited unchanged from L03-D6 (readings R8–R10).

---

### `L03-D7` — `Rubinstein.Lecture03.ChoiceCorrespondence`

- **Book:** Lecture 3, p. 31 (PDF p. 41), § "Choice Correspondences"; introduced in prose,
  no book numbering. · **Type:** Definition. · **Statement:** a *choice correspondence* `C`
  for a context `(X, D)` assigns to each admissible choice problem `A ∈ D` a nonempty subset
  `C(A) ⊆ A` — `∅ ≠ C(A) ⊆ A` — the set-valued generalization of the choice function.
- **Modeling:** `structure ChoiceCorrespondence (ctx : Context X)` over L03-D1, mirroring
  `ChoiceFunction` (L03-D2) with the **codomain changed** from `X` to `Set X`; map
  `choose : (A : Set X) → A ∈ ctx.domain → Set X` (total on `D`); the compact `∅ ≠ C(A) ⊆ A`
  split into the two defining fields `choose_subset` (`C(A) ⊆ A`) and `choose_nonempty`
  (`∅ ≠ C(A)`, rendered `(C(A)).Nonempty`). Nonemptiness of the *problem* `A` is inherited
  from `ctx.domain_isChoiceProblem` (not re-imposed); nonemptiness of the *value* `C(A)` is
  the field `choose_nonempty`. Full rationale in the file docstring
  (`Lecture03/Correspondences.lean`, § "The choice correspondence `C`").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| grand set `X`, no structure (H1) | `{X : Type*}` (implicit param of `ChoiceCorrespondence`), no typeclass | FAITHFUL | inherited from `Context`; book imposes nothing on `X` — no finiteness / order / decidability / nonemptiness; none added |
| "given a context `(X, D)`" (carries `D ⊆ 𝒫(X)` H2, each `A ∈ D` nonempty H3) | `(ctx : Context X)` | FAITHFUL | reuses L03-D1; the domain `D = ctx.domain` and its members' nonemptiness come with it |
| "assign to every nonempty `A ∈ D` a … subset of `A`" — total, **set-valued** map (D1) | field `choose : (A : Set X) → A ∈ ctx.domain → Set X` | FAITHFUL | the map `C`: a subset for *every* `A ∈ D` (total on `D`); codomain `Set X` (a subset) is the only change from `ChoiceFunction`'s `X`, i.e. the set-valued generalization |
| "`C(A) ⊆ A`" (defining condition i) | field `choose_subset : ∀ A (hA : A ∈ ctx.domain), choose A hA ⊆ A` | FAITHFUL | first defining condition; constitutive of *being* a choice correspondence, not a result disguised as a premise |
| "`∅ ≠ C(A)`" — nonemptiness of the **value** `C(A)` (defining condition ii) | field `choose_nonempty : ∀ A (hA : A ∈ ctx.domain), (choose A hA).Nonempty` | FAITHFUL | second defining condition; `(C(A)).Nonempty` is equivalent to the book's `C(A) ≠ ∅` (`Set.nonempty_iff_ne_empty`), so the glyph is immaterial. Distinct from the problem's own nonemptiness (H3, inherited from `ctx`) |

- **Instances:** none. (No typeclass on `X` or `ctx`; `ChoiceCorrespondence` carries no `deriving`,
  no `noncomputable`.)
- **Inherited from `ctx`, not re-imposed:** each **problem** `A ∈ D` nonempty
  (`ctx.domain_isChoiceProblem`, H3 — the book's "every **nonempty** `A ∈ D`", carried by
  L03-D1, *not* the value-nonemptiness `choose_nonempty`), `D` a set of subsets of `X` (H2),
  no structure on `X` (H1). Standing assumptions H1–H3 come from L03-D1; none duplicated or
  strengthened here.
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md §2.5, §7 red
  lines 4–6): no preference relation (`C` is preference-free — an *induced* correspondence `C≽`
  is a later item); no finiteness / decidability / order typeclass on `X`; no closure/coverage
  condition on `D` (inherited from `Context` unchanged); `C(A)` **not** required to be a
  strict/proper subset of `A` (the book allows `C(A) = A`); no single-valuedness (the whole
  point is the set-valued relaxation of `ChoiceFunction`).
- **Laundering:** none to launder — a Definition has no conclusion. `choose_subset` /
  `choose_nonempty` are defining fields (constitutive of being a choice correspondence, the
  book's `∅ ≠ C(A) ⊆ A`), not results disguised as premises.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. One resolved encoding reading flagged for
  gate (a): (R11) the two nonemptiness notions are kept **distinct** — the problem `A`'s
  nonemptiness ("every nonempty `A ∈ D`") is inherited from `ctx`, while the value `C(A)`'s
  nonemptiness (`∅ ≠ C(A)`) is the field `choose_nonempty`, rendered `.Nonempty` (≡ `≠ ∅`) — the
  extractor's INFERRED "where nonemptiness lives" flag, resolved to match the existing
  `ChoiceFunction` modeling.

---

### `L03-D8` — `Rubinstein.Lecture03.inducedChoiceCorrespondence`

- **Book:** Lecture 3, p. 32 (PDF p. 42), § "Choice Correspondences"; the defining sentence
  just below Figure 3.2 ("Given a preference relation `≽`, we define the induced choice
  correspondence (assuming it is never empty) as `C≽(A) = {x ∈ A | x ≽ y for all y ∈ A}`"),
  no book numbering. · **Type:** Definition. · **Statement:** given a context `(X, D)` and a
  fixed preference relation `≽` — and *assuming the value is never empty* — the *induced
  choice correspondence* `C≽` is the choice correspondence assigning to each `A ∈ D` the set
  of its `≽`-best elements, `C≽(A) = {x ∈ A | x ≽ y for all y ∈ A}`.
- **Modeling:** `def inducedChoiceCorrespondence (ctx) (w : WeakPreference X) (hne)` building a
  `ChoiceCorrespondence ctx` (L03-D7). Value `choose A _ := {a | w.IsBestIn A a}` = the book's
  literal greatest-element set `{x ∈ A | ∀ y ∈ A, x ≽ y}` (reusing `WeakPreference.IsBestIn`,
  L03-D3's `≽`-best predicate — **not** a "no strictly-better element" form). The **set-valued**
  relaxation of the induced choice *function* `C≽` (L03-D3): D3 needs `hwd : ∃!` (existence +
  uniqueness) to return *the* best element; the correspondence returns the *whole* best-set, so
  **no uniqueness** is required (ties allowed). `choose_subset` (`C≽(A) ⊆ A`) is **derived** in
  the field body from `IsBestIn`'s `a ∈ A` conjunct, not assumed; only the value-nonemptiness is
  the assumed hypothesis `hne`. Plain `def` (no `Classical.choice`, so **not** `noncomputable`).
  Full rationale in the file docstring (`Lecture03/Correspondences.lean`, § "The induced choice
  correspondence `C≽`").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| grand set `X`, no structure | `{X : Type*}` (implicit param), no typeclass | FAITHFUL | book imposes nothing on `X` — no finiteness / order / decidability / nonemptiness; none added |
| "given a context `(X, D)`" — grand set + admissible domain `D` of nonempty problems | `(ctx : Context X)` | FAITHFUL | reuses L03-D1; `D = ctx.domain` and each `A ∈ D` nonempty come with it |
| "a preference relation `≽`" (L1 Def 2: reflexive, complete-on-distinct, transitive) | `(w : WeakPreference X)` | FAITHFUL | the book's plain "preference relation `≽`"; matches ledger `L01-D2`; **not** strengthened to an ordering (no asymmetry/antisymmetry) |
| "(assuming it is never empty)" — `C≽(A) ≠ ∅` for every `A ∈ D` | `(hne : ∀ A ∈ ctx.domain, {a \| w.IsBestIn A a}.Nonempty)` | FAITHFUL | the book's explicit "never empty" side condition; a genuine external input on `(≽, D)`, **not** determined by `≽` being a preference (fails for an infinite `A` with no `≽`-greatest element, e.g. `ℕ`/`≥`), so **not** derivable and **not** laundering. Rendered as a hypothesis on the *value* `{a \| w.IsBestIn A a}` (≡ `C≽(A)`, discharging L03-D7's `choose_nonempty` field), **never** as a `[Finite X]`/`[Fintype X]` instance; mirrors L03-D3's `hwd` |
| — (definiendum) — `C≽` | `: ChoiceCorrespondence ctx`; `choose A _ := {a \| w.IsBestIn A a}`, `choose_subset` (**derived** from `IsBestIn.1`), `choose_nonempty := hne` | FAITHFUL | the constructed object; a Definition has no conclusion to launder. Value = the book's greatest-element set; the subset condition is derived, not assumed; nonemptiness supplied by `hne` |

- **Supporting def:** reuses `Rubinstein.Lecture01.WeakPreference.IsBestIn` (`a ∈ A ∧ ∀ x ∈ A,
  w.rel a x`), already registered under L03-D3 — the `Set`-carrier `≽`-best predicate, no typeclass
  on `X`. Not re-registered here.
- **Instances:** none. (No typeclass on `X`, `ctx`, or `w`; **no** `[Finite X]` / `[Fintype X]` /
  `[LinearOrder X]` / `[DecidableEq X]`. **No** `noncomputable` marker and **no** `Classical.choice`:
  the value is the set `{a | w.IsBestIn A a}` itself, a predicate on `X` — unlike L03-D3's
  single-valued `C≽`, no choice principle is invoked.)
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md §2.5, §7 red
  lines 4–6): no finiteness of `X` or of any `A ∈ D` (nonemptiness is the assumed `hne`, **not**
  a finiteness instance); no `DecidableEq`/`Fintype`/order typeclass on `X`; **no uniqueness** of
  the `≽`-best element (the whole point of the set-valued relaxation — ties allowed, so L03-D3's
  `∃!` becomes a bare nonemptiness); no ordering/asymmetry/antisymmetry on `≽`; `C≽(A)` **not**
  required to be a strict/proper subset of `A`.
- **Laundering:** none to launder — a Definition has no conclusion. `hne` is the book's own
  "(assuming it is never empty)" side condition on `(≽, D)`, a genuine external input (existence
  of a `≽`-best element is not determined by the setup for infinite `A`), **not** a result
  disguised as a premise. `choose_subset` is **derived** in the field body (from `IsBestIn`), not
  assumed, and `choose`/`choose_nonempty` construct the defined object.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. Two resolved readings flagged for gate (a):
  (R12) "(assuming it is never empty)" read as a **global side condition** on `(≽, D)` [the
  extractor's reading (a)] and carried explicitly as `hne` on the value `C≽(A)`, **not** as a
  finiteness instance and **not** as an implicit domain restriction — the extractor's NONEMPTINESS
  + AMBIGUITY flags; (R13) the value is the book's **greatest-element** set
  `{x ∈ A | x ≽ y ∀ y ∈ A}` (= `{a | w.IsBestIn A a}`), **not** a "no strictly-better element"
  (`¬∃ y, y ≻ x`) maximality form — the extractor's MINOR flag.

---

### `L03-D9` — `Rubinstein.Lecture03.ChoiceCorrespondence.SatisfiesWA`

- **Book:** Lecture 3, p. 32 (PDF p. 42), § "Choice Correspondences"; the boxed
  "The Weak Axiom of Revealed Preference (WA)" paragraph, whose operative sentence is
  "We say that `C` satisfies WA if whenever `x, y ∈ A ∩ B`, `x ∈ C(A)`, and `y ∈ C(B)`,
  it is also true that `x ∈ C(B)` (fig. 3.2)", no book numbering. · **Type:** Definition
  (a named property a choice correspondence may satisfy). · **Statement:** a choice
  correspondence `C` for a context `(X, D)` *satisfies WA* iff for all `A, B ∈ D` and all
  `x, y`, if `x, y ∈ A ∩ B`, `x ∈ C(A)`, and `y ∈ C(B)`, then `x ∈ C(B)`.
- **Modeling:** `Prop`-valued predicate `ChoiceCorrespondence.SatisfiesWA C` over L03-D7,
  parallel to `ChoiceFunction.SatisfiesConditionAlpha` (L03-D5) but on a correspondence.
  Preference-free — no `≽` appears. The book presents WA twice — via the
  revealed-preference relations (motivation) and as the crisp "whenever" clause; the crisp
  clause is the operative form transcribed, the revealed-preference wording being its
  interpretation ("`x` revealed ≥ `y` ⟹ `y` not revealed strictly > `x`" unfolds to
  exactly this clause). `x, y ∈ A ∩ B` rendered by the literal set-intersection membership
  `x ∈ A ∩ B` / `y ∈ A ∩ B` (defeq `x ∈ A ∧ x ∈ B`). Full rationale in the file docstring
  (`Lecture03/Correspondences.lean`, § "The Weak Axiom of Revealed Preference (WA)").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| grand set `X`, no structure | `{X : Type*}` (implicit param), no typeclass | FAITHFUL | book imposes nothing on `X` — no finiteness / order / decidability; none added (inherited from `Context`/`ChoiceCorrespondence`) |
| "given a context `(X, D)`" — grand set + admissible domain `D` of nonempty problems | `{ctx : Context X}` (implicit) | FAITHFUL | reuses L03-D1; `D = ctx.domain` (each `A ∈ D` nonempty) comes with it |
| "a choice correspondence `C`" — the object the property is predicated of | `(C : ChoiceCorrespondence ctx)` | FAITHFUL | reuses L03-D7; the subject of the property, not a hypothesis to launder. The standing `∅ ≠ C(A) ⊆ A` invariant is carried by `C`'s fields (`choose_nonempty`, `choose_subset`), not restated as a WA hypothesis |
| — (definiens) — "for all problems `A, B ∈ D`" | `∀ (A B : Set X) (hA : A ∈ ctx.domain) (hB : B ∈ ctx.domain)` | FAITHFUL | both `A` and `B` range over *all* admissible problems (full domain `D`), carried by `hA`, `hB`; no distinctness imposed, so `A = B` is allowed (extractor flag 4). **No** requirement `A ∩ B ∈ D` (extractor flag 1) |
| — (definiens) — "for all alternatives `x, y`" | `(x y : X)` | FAITHFUL | the two alternatives, ranging over all of `X` |
| — (definiens) — "`x ∈ A ∩ B`" | `x ∈ A ∩ B` (`Set.inter`, defeq `x ∈ A ∧ x ∈ B`) | FAITHFUL | glyph-exact transcription of the book's `∩`; a condition on the *element* `x`, not on the set `A ∩ B` (no domain witness for `A ∩ B` needed or imposed) |
| — (definiens) — "`y ∈ A ∩ B`" | `y ∈ A ∩ B` | FAITHFUL | as above, for `y`; the book's `x, y ∈ A ∩ B` split into the two element-memberships |
| — (definiens) — "`x ∈ C(A)`" | `x ∈ C.choose A hA` | FAITHFUL | `C(A) = C.choose A hA` (value depends only on `A` by proof irrelevance on `hA`) |
| — (definiens) — "`y ∈ C(B)`" | `y ∈ C.choose B hB` | FAITHFUL | `C(B) = C.choose B hB` |
| — (definiens) — "then `x ∈ C(B)`" | `x ∈ C.choose B hB` (consequent) | FAITHFUL | the consequent of the defining implication (definitional content, not a laundered result) |

- **Instances:** none. (No typeclass on `X`, `ctx`, or `C`; no preference relation; WA is a
  plain `Prop`, no `noncomputable`. No `[Finite X]` / `[Fintype X]` / `[LinearOrder X]` /
  `[DecidableEq X]`.)
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md §2.5, §7 red
  lines 4–6): **no intersection-closure** condition `A ∩ B ∈ D` (that condition belongs only to
  the *later* proposition equating α ∧ β with WA — extractor flag 1); **no** weakened pair
  version (restricted to `A ⊂ B` with `A` two-element — that weaker form is *not* WA, extractor
  flag 2); no preference relation (WA is preference-free); no distinctness of `A`, `B` beyond
  what the clause needs (`A = B` allowed, extractor flag 4); no finiteness / decidability / order
  typeclass on `X`; the correspondence's `∅ ≠ C(A) ⊆ A` invariant is inherited from `C`, not
  re-imposed (extractor flag 3).
- **Laundering:** none to launder — a Definition has no conclusion. The universally quantified
  body (`x ∈ A ∩ B → y ∈ A ∩ B → x ∈ C(A) → y ∈ C(B) → x ∈ C(B)`) is the definitional content
  of the property, not premises disguising a result; `C` is the subject of the property.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. Faithfulness notes for gate (a): the
  operative "whenever" clause is transcribed **exactly** (revealed-preference wording is the
  interpretation, unfolding to the same clause); the four extractor flags are all honoured as
  *deliberate absences* — (1) no `A ∩ B ∈ D` intersection-closure, (2) full quantifier range,
  not the weakened two-element pair version, (3) `∅ ≠ C(A) ⊆ A` left to the `ChoiceCorrespondence`
  dependency, (4) `A = B` permitted; (5) no glyph ambiguity (only `∈`, `∩`).

---

### `L03-D10` — `Rubinstein.Lecture03.ChoiceCorrespondence.SatisfiesConditionAlpha`

- **Book:** Lecture 3, p. 33 (PDF p. 43), § "Choice Correspondences"; the first of the "two
  properties of choice correspondences" (headed *Condition α*: "If `a ∈ A ⊂ B` and `a ∈ C(B)`,
  then `a ∈ C(A)`"), no book numbering. · **Type:** Definition (a named property a choice
  correspondence may satisfy). · **Statement:** a choice correspondence `C` for a context
  `(X, D)` *satisfies Condition α* iff for all `A, B ∈ D` and every alternative `a`, if `A ⊂ B`,
  `a ∈ A`, and `a ∈ C(B)`, then `a ∈ C(A)`.
- **Modeling:** `Prop`-valued predicate `ChoiceCorrespondence.SatisfiesConditionAlpha C` over
  L03-D7, parallel to the choice-function `ChoiceFunction.SatisfiesConditionAlpha` (L03-D5) but on
  a correspondence — the **set-valued analogue**: the function version equates the two single
  choices (`A ⊂ B ∧ C(B) ∈ A ⇒ C(A) = C(B)`), the correspondence version is the **membership**
  condition `a ∈ C(A)`. Preference-free — no `≽` appears. `A ⊂ B` rendered by the literal
  proper-subset `⊂` (`HasSSubset.SSubset`), matching L03-D5; strict/non-strict equivalent (`A = B`
  vacuous). The premise `a ∈ A` is kept explicit and load-bearing. Full rationale in the file
  docstring (`Lecture03/Correspondences.lean`, § "Condition α for choice correspondences").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| grand set `X`, no structure | `{X : Type*}` (implicit param), no typeclass | FAITHFUL | book imposes nothing on `X` — no finiteness / order / decidability; none added (inherited from `Context`/`ChoiceCorrespondence`) |
| "given a context `(X, D)`" — grand set + admissible domain `D` of nonempty problems | `{ctx : Context X}` (implicit) | FAITHFUL | reuses L03-D1; `D = ctx.domain` (each `A ∈ D` nonempty) comes with it |
| "a choice correspondence `C`" — the object the property is predicated of | `(C : ChoiceCorrespondence ctx)` | FAITHFUL | reuses L03-D7; the subject of the property, not a hypothesis to launder. The standing `∅ ≠ C(A) ⊆ A` invariant is carried by `C`'s fields (`choose_nonempty`, `choose_subset`), not restated as a Condition-α hypothesis |
| — (definiens) — "for all problems `A, B ∈ D`" | `∀ (A B : Set X) (hA : A ∈ ctx.domain) (hB : B ∈ ctx.domain)` | FAITHFUL | both `A` and `B` range over *all* admissible problems (full domain `D`), carried by `hA`, `hB` |
| — (definiens) — "for all alternatives `a`" | `(a : X)` | FAITHFUL | the alternative, ranging over all of `X` |
| — (definiens) — "`A ⊂ B`" | `A ⊂ B` (`HasSSubset.SSubset` on `Set X`) | FAITHFUL | literal transcription of the book's `⊂` glyph; strict/non-strict (`⊆`) readings logically equivalent (the extra `A = B` case is vacuous — clause becomes `a ∈ A → a ∈ C(A) → a ∈ C(A)`), so the choice changes no mathematics. `⊂` taken for parallelism with L03-D5 |
| — (definiens) — "`a ∈ A`" | `a ∈ A` | FAITHFUL | genuine, **non-redundant** premise: `a ∈ C(B)` gives only `a ∈ B` (via `choose_subset`), **not** `a ∈ A`. Dropping it would *strengthen* the property (would claim `a ∈ C(A)` for `a ∉ A`, impossible since `C(A) ⊆ A`), so it is kept explicit — the extractor's INFERRED "load-bearing `a ∈ A`" flag |
| — (definiens) — "`a ∈ C(B)`" | `a ∈ C.choose B hB` | FAITHFUL | `C(B) = C.choose B hB` (value depends only on `B` by proof irrelevance on `hB`); the membership antecedent |
| — (definiens) — "then `a ∈ C(A)`" | `a ∈ C.choose A hA` (consequent) | FAITHFUL | the consequent of the defining implication (definitional content, not a laundered result); `C(A) = C.choose A hA` |

- **Instances:** none. (No typeclass on `X`, `ctx`, or `C`; no preference relation; Condition α is
  a plain `Prop`, no `noncomputable`. No `[Finite X]` / `[Fintype X]` / `[LinearOrder X]` /
  `[DecidableEq X]`.)
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md §2.5, §7 red
  lines 4–6): the book's Claim that **WA implies α** is a *separate* result, **not** folded into
  this definition; **Condition β** (the other correspondence property) is a *separate* later item,
  kept distinct; no preference relation (Condition α is preference-free); no finiteness /
  decidability / order typeclass on `X` or on `A`, `B`; the correspondence's `∅ ≠ C(A) ⊆ A`
  invariant is inherited from `C`, not re-imposed; the load-bearing `a ∈ A` premise is **not**
  dropped (dropping it would strengthen the property).
- **Laundering:** none to launder — a Definition has no conclusion. The universally quantified
  body (`A ⊂ B → a ∈ A → a ∈ C(B) → a ∈ C(A)`) is the definitional content of the property, not
  premises disguising a result; `C` is the subject of the property.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. Faithfulness notes for gate (a): (R14) `A ⊂ B`
  rendered as the literal proper-subset `⊂`, equivalent to the `⊆` reading (`A = B` vacuous), per
  the extractor's AMBIGUITY flag marked immaterial and matched to L03-D5 for parallelism; (R15) the
  `a ∈ A` premise is kept **explicit and non-redundant** (the extractor's INFERRED flag) — it does
  not follow from `a ∈ C(B)`, and omitting it would strengthen the statement.

---

### `L03-D11` — `Rubinstein.Lecture03.ChoiceCorrespondence.SatisfiesConditionBeta`

- **Book:** Lecture 3, p. 33 (PDF p. 43), § "Choice Correspondences"; the second of the "two
  properties of choice correspondences" (headed *Condition β*: "If `a, b ∈ A ⊂ B`, `a, b ∈ C(A)`,
  and `b ∈ C(B)`, then `a ∈ C(B)`"), no book numbering. · **Type:** Definition (a named property a
  choice correspondence may satisfy). · **Statement:** a choice correspondence `C` for a context
  `(X, D)` *satisfies Condition β* iff for all `A, B ∈ D` and all alternatives `a, b`, if `A ⊂ B`,
  `a ∈ A`, `b ∈ A`, `a ∈ C(A)`, `b ∈ C(A)`, and `b ∈ C(B)`, then `a ∈ C(B)`.
- **Modeling:** `Prop`-valued predicate `ChoiceCorrespondence.SatisfiesConditionBeta C` over L03-D7,
  parallel in shape to the correspondence-level Condition α (L03-D10) but a **separate, independent**
  property — the book states "the two properties are independent" and exhibits a correspondence
  satisfying α-not-β and one satisfying β-not-α, so β is **not** folded into α or WA. Preference-free
  — no `≽` appears. `A ⊂ B` rendered by the literal proper-subset `⊂` (`HasSSubset.SSubset`), matching
  L03-D10 / L03-D5; strict/non-strict equivalent (`A = B` trivial). The premises `a ∈ A`, `b ∈ A` are
  kept **explicit** as a verbatim book transcription; here (unlike α) they are **logically redundant**
  (implied by `a, b ∈ C(A)` + `choose_subset`), so keeping them changes no mathematics. Full rationale
  in the file docstring (`Lecture03/Correspondences.lean`, § "Condition β for choice correspondences").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| grand set `X`, no structure | `{X : Type*}` (implicit param), no typeclass | FAITHFUL | book imposes nothing on `X` — no finiteness / order / decidability; none added (inherited from `Context`/`ChoiceCorrespondence`) |
| "given a context `(X, D)`" — grand set + admissible domain `D` of nonempty problems | `{ctx : Context X}` (implicit) | FAITHFUL | reuses L03-D1; `D = ctx.domain` (each `A ∈ D` nonempty) comes with it |
| "a choice correspondence `C`" — the object the property is predicated of | `(C : ChoiceCorrespondence ctx)` | FAITHFUL | reuses L03-D7; the subject of the property, not a hypothesis to launder. The standing `∅ ≠ C(A) ⊆ A` invariant is carried by `C`'s fields (`choose_nonempty`, `choose_subset`), not restated as a Condition-β hypothesis |
| — (definiens) — "for all problems `A, B ∈ D`" | `∀ (A B : Set X) (hA : A ∈ ctx.domain) (hB : B ∈ ctx.domain)` | FAITHFUL | both `A` and `B` range over *all* admissible problems (full domain `D`), carried by `hA`, `hB` |
| — (definiens) — "for all alternatives `a, b`" | `(a b : X)` | FAITHFUL | the two alternatives, ranging over all of `X` |
| — (definiens) — "`A ⊂ B`" | `A ⊂ B` (`HasSSubset.SSubset` on `Set X`) | FAITHFUL | literal transcription of the book's `⊂` glyph; strict/non-strict (`⊆`) readings logically equivalent (extra `A = B` case trivial — clause reduces to `… → a ∈ C(A) → … → a ∈ C(A)`), so the choice changes no mathematics. `⊂` taken for parallelism with L03-D10 |
| — (definiens) — "`a ∈ A`" (from `a, b ∈ A ⊂ B`) | `a ∈ A` | FAITHFUL | book premise, transcribed verbatim; **logically redundant** here (follows from `a ∈ C(A)` + `choose_subset`), so it neither strengthens nor weakens β — kept explicit for a faithful, book-parallel rendering (contrast L03-D10, where `a ∈ A` is load-bearing) |
| — (definiens) — "`b ∈ A`" (from `a, b ∈ A ⊂ B`) | `b ∈ A` | FAITHFUL | book premise, transcribed verbatim; **logically redundant** here (follows from `b ∈ C(A)` + `choose_subset`) — kept explicit for the same faithfulness reason as `a ∈ A` |
| — (definiens) — "`a ∈ C(A)`" (from `a, b ∈ C(A)`) | `a ∈ C.choose A hA` | FAITHFUL | membership antecedent; `C(A) = C.choose A hA` (value depends only on `A` by proof irrelevance on `hA`) |
| — (definiens) — "`b ∈ C(A)`" (from `a, b ∈ C(A)`) | `b ∈ C.choose A hA` | FAITHFUL | membership antecedent, exactly as stated |
| — (definiens) — "`b ∈ C(B)`" | `b ∈ C.choose B hB` | FAITHFUL | membership antecedent; `C(B) = C.choose B hB` |
| — (definiens) — "then `a ∈ C(B)`" | `a ∈ C.choose B hB` (consequent) | FAITHFUL | the consequent of the defining implication (definitional content, not a laundered result); `C(B) = C.choose B hB` |

- **Instances:** none. (No typeclass on `X`, `ctx`, or `C`; no preference relation; Condition β is a
  plain `Prop`, no `noncomputable`. No `[Finite X]` / `[Fintype X]` / `[LinearOrder X]` /
  `[DecidableEq X]`.)
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md §2.5, §7 red
  lines 4–6): Condition β is kept a **separate, independent** property — **not** folded into
  Condition α (L03-D10) or WA (L03-D9), and the book's exercise that **α ∧ β ≡ WA** (for an
  intersection-closed domain) is a *distinct* result, not part of this definition; no preference
  relation (β is preference-free); no finiteness / decidability / order typeclass on `X` or on `A`,
  `B`; the correspondence's `∅ ≠ C(A) ⊆ A` invariant is inherited from `C`, not re-imposed.
- **Laundering:** none to launder — a Definition has no conclusion. The universally quantified body
  (`A ⊂ B → a ∈ A → b ∈ A → a ∈ C(A) → b ∈ C(A) → b ∈ C(B) → a ∈ C(B)`) is the definitional
  content of the property, not premises disguising a result; `C` is the subject of the property.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. Faithfulness notes for gate (a): (R16) `A ⊂ B`
  rendered as the literal proper-subset `⊂`, equivalent to the `⊆` reading (`A = B` trivial), per the
  extractor's AMBIGUITY flag marked immaterial and matched to L03-D10 for parallelism; (R17) the
  book's redundant premises `a ∈ A`, `b ∈ A` (the extractor's INFERRED-redundancy flag) are kept
  **explicit** as a verbatim transcription — logically redundant given `a, b ∈ C(A)` + `choose_subset`,
  so they leave β logically equivalent to the version without them and change no mathematics (contrast
  L03-D10's `a ∈ A`, which is load-bearing).

---

### `L03-P3` — `Rubinstein.Lecture03.rationalizable_of_conditionAlpha_conditionBeta_of_small_subsets`

- **Lean names:** `Rubinstein.Lecture03.rationalizable_of_conditionAlpha_conditionBeta_of_small_subsets`
  (principal, the Proposition), plus the supporting definition
  `Rubinstein.Lecture03.ChoiceCorrespondence.IsRationalizable` (the correspondence-level
  "rationalizable" property, introduced here to state the Proposition's conclusion).
- **Book:** Lecture 3, pp. 33–34 (PDF pp. 43–44), § "Choice Correspondences"; the Proposition of
  the subsection ("Assume that `C` is a choice correspondence with a domain that includes at least
  all subsets of size at most 3. Assume that `C` satisfies properties α and β. Then, there is a
  preference `≽` such that `C = C≽`"), no book numbering. · **Type:** Proposition. · **Statement:**
  if the domain `D` includes at least all nonempty subsets of `X` of size ≤ 3, and the choice
  correspondence `C` satisfies both Condition α and Condition β, then `C` is rationalizable — some
  preference relation `≽` on `X` has `C = C≽` on all of `D`.
- **Modeling:** the one-way "if … then …" of the Proposition; hypotheses = domain-richness (`hdom`)
  + Condition α (`hα`, L03-D10) + Condition β (`hβ`, L03-D11); conclusion = `C.IsRationalizable`
  (the supporting def below). Domain-richness "includes at least all [nonempty] subsets of size ≤ 3"
  is encoded exactly as L03-P1, with the **extended** cardinality `Set.encard A : ℕ∞` (`⊤` on
  infinite sets): `A.encard ≤ 3` means "finite with ≤ 3 elements" and imposes **no** finiteness /
  `Fintype` / `DecidableEq` on `X`; `A.Nonempty` is load-bearing (excludes `∅`, keeping `hdom`
  satisfiable against `Context.domain_isChoiceProblem`). The set-valued counterpart of L03-P1:
  where the single-valued Proposition needs only Condition α, the correspondence version needs
  Condition β as well (for transitivity of the constructed `≽` and for the `C≽(B) ⊆ C(B)`
  inclusion). Full rationale in the file docstring (`Lecture03/Correspondences.lean`, § "α ∧ β +
  small subsets ⇒ rationalizable").

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| grand set `X`, no structure | `{X : Type*}` (implicit param), no typeclass | FAITHFUL | book imposes nothing on `X` — no finiteness / order / decidability; none added |
| standing context `(X, D)` — grand set + admissible domain `D` of nonempty problems | `{ctx : Context X}` (implicit) | FAITHFUL | reuses L03-D1; `D = ctx.domain`, each `A ∈ D` nonempty, come with it |
| "`C` is a choice correspondence" (with domain `D`) | `(C : ChoiceCorrespondence ctx)` | FAITHFUL | reuses L03-D7; the subject of the Proposition. The standing `∅ ≠ C(A) ⊆ A` invariant is carried by `C`'s fields |
| "a domain that includes at least all [nonempty] subsets of size at most 3" | `(hdom : ∀ A : Set X, A.Nonempty → A.encard ≤ 3 → A ∈ ctx.domain)` | FAITHFUL | domain-richness premise, a genuine external input on `D`; `encard ≤ 3` = "finite, ≤ 3 elements" (no finiteness of `X`); `A.Nonempty` = the resolved nonempty-subsets reading (excludes `∅`, non-vacuity) — identical to L03-P1's `hdom` |
| "`C` satisfies propert[y] α" | `(hα : C.SatisfiesConditionAlpha)` | FAITHFUL | reuses L03-D10 (correspondence Condition α); a genuine external hypothesis, verbatim |
| "`C` satisfies propert[y] β" | `(hβ : C.SatisfiesConditionBeta)` | FAITHFUL | reuses L03-D11 (correspondence Condition β); a **separate, independent** hypothesis (α and β do not imply one another), used genuinely in the proof — not derivable from `hα` |
| — (conclusion) — "there is a preference `≽` such that `C = C≽`" | `C.IsRationalizable` | FAITHFUL | the conclusion (to be proven), not a premise; `IsRationalizable` = the supporting def below. The witness `≽`, the never-empty proof for its `C≽`, and its completeness/transitivity are all produced **inside** the existential, never assumed |

**Supporting def — `ChoiceCorrespondence.IsRationalizable`** (a named property of a choice
correspondence, introduced here so the Proposition can conclude `C.IsRationalizable`; the
correspondence analogue of the book's p. 27 choice-function "can be rationalized", `ChoiceFunction.IsRationalizable`, L03-D4). Definition:
`∃ (w : WeakPreference X) (hne : ∀ A ∈ ctx.domain, {a | w.IsBestIn A a}.Nonempty), ∀ A (hA : A ∈ ctx.domain), C.choose A hA = (inducedChoiceCorrespondence ctx w hne).choose A hA`.

| Book datum (inline, the Proposition's conclusion) | Lean rendering | Status | Reason |
|---|---|---|---|
| "there is a preference `≽`" | `∃ w : WeakPreference X` | FAITHFUL | the book's plain "preference `≽`" — the complete + transitive relation the book constructs (L01-D2 weak preference); **not** an ordering (no antisymmetry/asymmetry) |
| the induced `C≽` must *be* a choice correspondence — the book's "(assuming it is never empty)" proviso on `C≽` (L03-D8) | `∃ hne : ∀ A ∈ ctx.domain, {a \| w.IsBestIn A a}.Nonempty` (bundled into the same `∃` as `w`) | FAITHFUL | the never-empty data L03-D8's `C≽` requires, **existentially quantified inside the conclusion** (asserted to exist as part of the definiens), so **not** laundered in as a Proposition premise — exactly mirroring how L03-D4 bundles `(≽, hwd)` |
| "`C = C≽`" | `∀ A (hA : A ∈ ctx.domain), C.choose A hA = (inducedChoiceCorrespondence ctx w hne).choose A hA` | FAITHFUL | pointwise agreement on all of `D` (equality of the two chosen *sets*); `C≽` reused literally as `inducedChoiceCorrespondence` (L03-D8) |

- **Instances:** none. (No typeclass on `X`, `ctx`, `C`, or the witness `w`. `Set.encard` needs no
  `DecidableEq`/`Fintype`. Unlike the choice-function side, the correspondence `C≽` (L03-D8) uses
  **no** `Classical.choice` — its value is the best-set itself — so `IsRationalizable` here invokes
  no proof-internal axiom either. In particular **no** `[Finite X]` / `[Fintype X]` /
  `[LinearOrder X]` / `[DecidableEq X]`.)
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md §2.5, §7 red
  lines 4–6): no finiteness of `X` (only the small problems `A` are size-constrained, via `encard`);
  no `DecidableEq`/`Fintype`/order typeclass on `X`; no ordering/asymmetry/antisymmetry on the
  witness `≽`; **no** never-empty (`hne`) hypothesis at the Proposition level (it lives inside the
  conclusion's existential); no closure on `D` beyond the size-≤-3 richness (no intersection-closure
  — that belongs to the *separate* "α ∧ β ⇔ WA" exercise, kept out of this item); the domain may
  contain problems larger than size 3.
- **Laundering:** none. Every Proposition hypothesis (`hdom`, `hα`, `hβ`, and the reused `C`/`ctx`)
  is a genuine external input; the entire content — existence of a rationalizing `≽` with `C = C≽` —
  sits in the conclusion `C.IsRationalizable`, with `≽` **and its never-empty proof `hne`**
  quantified inside the existential, not disguised as premises. The supporting def is a Definition
  (no conclusion to launder); its `hne` is existentially bundled, exactly as L03-D8's `C≽` requires.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. Faithfulness notes for gate (a): (R18) the
  domain-richness family is the **nonempty** subsets of size ≤ 3 (`∅` excluded), encoded
  `A.Nonempty ∧ A.encard ≤ 3`, load-bearing for non-vacuity — inherited from L03-P1 (the extractor's
  domain flag 2); (R19) the never-empty condition on `C≽` is bundled **inside** the conclusion's
  existential as `hne`, **never** a Proposition hypothesis and **never** a finiteness instance — the
  extractor's flag 3, mirroring L03-D4; (R20) "preference" = complete + transitive `WeakPreference`
  (no antisymmetry/ordering) — the extractor's flag 4; (R21) the "α ∧ β ⇔ WA" equivalence (with its
  intersection-closed-domain hypothesis) is a **separate** exercise, deliberately **not** folded in —
  the extractor's scope flag 1.

---

### `L03-C4` — `Rubinstein.Lecture03.conditionAlpha_conditionBeta_iff_satisfiesWA`

- **Book:** Lecture 3, p. 33 (PDF p. 43), § "Choice Correspondences"; the "Verify …" exercise
  in running text immediately after the Condition α / β definitions ("Verify that conditions
  α and β together are equivalent to WA for any choice correspondence with a domain satisfying
  that if `A` and `B` are included in the domain, then so is their intersection"), no book
  numbering. · **Type:** Claim. · **Statement:** for a choice correspondence `C` on a context
  `(X, D)` whose domain is closed under intersection, Conditions α and β hold **together** iff
  `C` satisfies WA.
- **Modeling:** the biconditional `(α ∧ β) ↔ WA`, both directions genuine (`WA ⇒ α ∧ β` needs
  no closure; `α ∧ β ⇒ WA` consumes it). Intersection-closure rendered **nonempty-guarded**
  `hcap : ∀ A B ∈ D, (A ∩ B).Nonempty → A ∩ B ∈ D` — the faithful reading of the book's "if
  `A, B ∈ D` then `A ∩ B ∈ D`" under the standing `Context` convention that `D` holds only
  nonempty problems (L03-D1); without the guard the literal form would spuriously force every
  pairwise intersection nonempty (unintended — fails for the book's own "all subsets" / "all
  size-≤-3 subsets" domains). α/β/WA reused verbatim (L03-D10/D11/D9). Full rationale in the
  file docstring (`Lecture03/Correspondences.lean`, § "α and β together ⇔ WA on an
  intersection-closed domain").

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| grand set `X`, no structure | `{X : Type*}` (implicit param), no typeclass | FAITHFUL | book imposes nothing on `X` — no finiteness / order / decidability; none added |
| standing context `(X, D)` — grand set + admissible domain `D` of nonempty problems | `{ctx : Context X}` (implicit) | FAITHFUL | reuses L03-D1; `D = ctx.domain`, each `A ∈ D` nonempty, come with it |
| "any choice correspondence `C`" (with domain `D`) | `(C : ChoiceCorrespondence ctx)` | FAITHFUL | reuses L03-D7; the subject of the Claim. The standing `∅ ≠ C(A) ⊆ A` invariant is carried by `C`'s fields (`choose_nonempty`, `choose_subset`), not restated |
| "a domain satisfying that if `A` and `B` are included in the domain, then so is their intersection" | `(hcap : ∀ A B : Set X, A ∈ ctx.domain → B ∈ ctx.domain → (A ∩ B).Nonempty → A ∩ B ∈ ctx.domain)` | FAITHFUL | the book's intersection-closure, a genuine external input on `D` (the "if …" datum). The `(A ∩ B).Nonempty` guard is the faithful rendering under the standing convention that `D` holds only nonempty problems (L03-D1): the literal `A ∩ B ∈ D` would *entail* every pairwise intersection nonempty — a strong, unintended restriction the guard removes; it captures exactly the closure the `α ∧ β ⇒ WA` argument uses (where the intersection contains the WA witnesses, so is nonempty). Neither strengthens nor weakens the book's intended content — flagged for gate (a) as a resolved encoding |
| — (conclusion) — "α and β together are equivalent to WA" | `(C.SatisfiesConditionAlpha ∧ C.SatisfiesConditionBeta) ↔ C.SatisfiesWA` | FAITHFUL | the biconditional to be proven, not a premise; a real `↔` (both directions asserted). α = L03-D10, β = L03-D11, WA = L03-D9, reused verbatim |

- **Instances:** none. (No typeclass on `X`, `ctx`, or `C`; no preference relation; the statement
  is a plain `Prop` biconditional, no `noncomputable`. No `[Finite X]` / `[Fintype X]` /
  `[LinearOrder X]` / `[DecidableEq X]`.)
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md §2.5, §7 red
  lines 4–6): no finiteness / decidability / order typeclass on `X`; no preference relation (α, β,
  WA are all preference-free); no domain condition beyond the single intersection-closure `hcap`
  (no union-closure, no all-small-subsets richness — those belong to the *separate* Propositions);
  the guard on `hcap` is a *weakening* of the literal-but-unintended form, not a strengthening.
- **Laundering:** none. `hcap` is a genuine external input on `D` (the caller's "if …" datum,
  exactly like the union-closure of L03-P2); the entire content — the equivalence of (α ∧ β) with
  WA — sits in the conclusion `↔`, not disguised among the hypotheses. α, β, WA are reused
  definitions, not results laundered as premises.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. One resolved encoding flagged for gate (a):
  (R22) intersection-closure rendered **nonempty-guarded** — `(A ∩ B).Nonempty → A ∩ B ∈ D` — the
  faithful reading of "if `A, B ∈ D` then `A ∩ B ∈ D`" under the standing convention that `D` holds
  only nonempty problems (extractor Ambiguity 2, resolved at the human checkpoint), stripping only
  the empty-intersection artifact and matching exactly what the `α ∧ β ⇒ WA` direction consumes.

---

### `L03-D12` — `Rubinstein.Lecture03.ExtendedChoiceFunction`

- **Book:** Lecture 3, p. 38 (PDF p. 48), § "Modeling Choice Procedures"; introduced in prose,
  no book numbering. · **Type:** Definition. · **Statement:** an *extended choice function* `c`
  on the grand set `X` assigns a single element `c(A, a) ∈ A` to **every** pair `(A, a)` with
  `A ⊆ X` and `a ∈ A` — `A` the available alternatives, `a` a distinguished *default* drawn from
  `A` (`c(A, a) = b`: with available set `A` and default `a`, the agent chooses `b`).
- **Modeling:** `structure ExtendedChoiceFunction (X : Type*)`; selector
  `choose : (A : Set X) → (a : X) → a ∈ A → X` **total on every pair** `(A, a)` with `a ∈ A`
  (no restricted `Context`/`domain` `D` — the book defines `c` on *every* such pair, unlike the
  ordinary `ChoiceFunction` of L03-D2), single-valued, with the one defining condition `c(A,a) ∈ A`
  as the field `choose_mem`. "unique element" read as **single-valued** (one definite member of
  `A`), *not* "the unique optimum" (no preference / utility / bias in the bare definition). `a ∈ A`
  forces `A` nonempty (no separate condition, no null-default marker). `A ⊆ X` is automatic for
  `A : Set X`. **Finiteness deliberately not imposed** (see the dedicated row + gate-(a) flag).
  Full rationale in the file docstring (`Lecture03/ExtendedChoice.lean`, § "The extended choice
  function `c`" → Modeling decisions).

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| grand set `X` (section setup states `X` finite) | `(X : Type*)` (parameter of `ExtendedChoiceFunction`), **no** `[Finite X]` / `[Fintype X]` | FAITHFUL | the bare definition uses finiteness nowhere — it is a pure selector on pairs `(A, a)`, and `c(A,a) ∈ A` is satisfiable for any `X` (`a` itself works). Rendering it finiteness-free is a faithful *generalization* of the definitional content (the book's finite-`X` extended choice functions are exactly the `[Finite X]` special case), not a dropped premise (a Definition has no conclusion to weaken); finiteness is honored at the later default-bias characterization (L03-P4) where the mathematics uses it. Deliberate modeling call — see gate-(a) flag below |
| "every pair `(A, a)` where `A ⊆ X` and `a ∈ A`" — the domain, with `a` the default drawn from `A` | field `choose : (A : Set X) → (a : X) → a ∈ A → X` | FAITHFUL | total on **every** pair `(A, a)` with `a ∈ A` (dependent selector); `A : Set X` renders `A ⊆ X` (automatic); `a ∈ A` (the membership witness) is the book's "default drawn from `A`". **No** restricted domain `D` — the book says "every pair", so unlike L03-D2 there is no `Context` |
| "assigns a **unique** element **in `A`**" — single-valued, valued in `A` | field `choose` single-valued (a function) + field `choose_mem : ∀ A a (ha : a ∈ A), choose A a ha ∈ A` | FAITHFUL | "unique" = single-valued (one definite member of `A`), the standard meaning of "function" — **not** an optimality/uniqueness condition; the one defining condition `c(A,a) ∈ A` is constitutive of *being* an extended choice function, not a result disguised as a premise. By proof irrelevance on `ha`, `choose A a ha` depends only on `(A, a)`, matching `c(A, a)` |

- **Instances:** none. (No typeclass on `X`; `ExtendedChoiceFunction` carries no `deriving`. In
  particular **no** `[Finite X]` / `[Fintype X]` / `[LinearOrder X]` / `[DecidableEq X]`.)
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md §2.5, §7 red
  lines 4–6): **no finiteness of `X`** (`[Finite X]` / `[Fintype X]`) — the bare definition does
  not use it; no restricted domain `Context (X, D)` (the book defines `c` on *every* pair `(A, a)`
  with `a ∈ A`, not on an admissible subcollection); no preference relation / utility / bias
  (the specific procedures — default bias `DBPu,β`, Buridan's donkey, "just not the status quo",
  … — are later, separate constructions of *particular* extended choice functions, not part of
  this definition); no null / no-default marker (`a` is always an actual member of `A`); no
  order / decidability typeclass on `X`.
- **Laundering:** none to launder — a Definition has no conclusion. `choose` / `choose_mem` are
  the book's defining data (the selector and its "element of `A`" condition), not results
  disguised as premises.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. One deliberate modeling call flagged for
  gate (a): (R23) **finiteness is deliberately not attached to this definition.** The book's
  section setup states "Let `X` be a finite set of alternatives", but the bare definition uses
  finiteness nowhere; keeping it finiteness-free (a) is faithful to the definitional content
  (a generalization, not a dropped hypothesis), (b) matches the rest of Lecture 3 (finiteness /
  richness / closure conditions attached per item where the book's argument uses them), and
  (c) keeps finiteness *visible per item* downstream (D13–D15, P4 declare it explicitly where
  load-bearing). Finiteness is honored at L03-P4 (the WA + DT ⇔ default-bias characterization),
  where it is genuinely load-bearing. Reviewed and reported for the checkpoint.

---

### `L03-D13` — `Rubinstein.Lecture03.defaultBiasProcedure`

- **Lean names:** `Rubinstein.Lecture03.defaultBiasProcedure` (principal), plus the supporting
  definition `Rubinstein.Lecture03.IsDBPChoice` (the book's two-branch selection rule).
  (`mem_of_isDBPChoice` is an internal helper for the `choose_mem` field — not a book item, not
  registered, CLAUDE.md §2.8.)
- **Book:** Lecture 3, p. 39 (PDF p. 49), § "Modeling Choice Procedures", example 6 "Default
  bias"; introduced in prose, no book numbering. · **Type:** Definition. · **Statement:** the
  *default-bias procedure* `DBP_{u,β}` is the extended choice function built from a utility
  `u : X → ℝ` and a non-negative bias function `β : X → ℝ`; given `(A, a)` it chooses the unique
  non-default `x ∈ A − {a}` that is the strict `u`-maximizer of `A − {a}` **and** satisfies
  `u(x) > u(a) + β(a)`, and otherwise the default `a` (when `u(a) + β(a) ≥ u(x)` for every
  `x ∈ A − {a}`).
- **Modeling:** `noncomputable def defaultBiasProcedure … : ExtendedChoiceFunction X` (L03-D12),
  built exactly on the `satisficingChoiceFunction` (L03-D6) template. The two-branch rule is the
  supporting predicate `IsDBPChoice u β A a c` (the book's `>` non-default / `≥` default glyphs
  preserved literally; `A − {a}` = `A \ {a}`, and `y ∈ A − {a, x}` rendered `y ∈ A \ {a}` with
  `y ≠ c`). Well-definedness (the rule really selects a unique element) is carried by
  `hwd : ∀ A a, a ∈ A → ∃! c, IsDBPChoice u β A a c` — **not** by `u` injective and **not** by
  `[Finite X]` (both rejected as unfaithful strengthenings; see the gate-(a) flags). Full
  rationale in the file docstrings (`Lecture03/ExtendedChoice.lean`, § "The default-bias
  procedure `DBP_{u,β}`" → Modeling decisions).

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| grand set `X` (section setup states `X` finite) | `{X : Type*}` (implicit param, via `variable`), **no** `[Finite X]` / `[Fintype X]` | FAITHFUL | the construction uses finiteness nowhere — the value is read off `hwd`, which supplies existence directly. Rendering it finiteness-free is a faithful generalization of the definitional content (the book's finite-`X` `DBP_{u,β}` is the `[Finite X]` special case), not a dropped premise (a Definition has no conclusion to weaken); matches the finiteness-free parent `ExtendedChoiceFunction` (L03-D12) and the sibling `satisficingChoiceFunction` (L03-D6). Deliberate modeling call — see gate-(a) flag below |
| "a utility function `u`" (interpreted as the "true" preferences) | `(u : X → ℝ)` | FAITHFUL | the utility datum, ℝ-valued exactly as the book's `u(x)`/comparisons require; no injectivity / order structure imposed on `u` or `X` |
| "a 'bias function' `β`, which assigns a non-negative number to each alternative" — the function | `(β : X → ℝ)` | FAITHFUL | `β` is a *function* (each default `a` contributes its own bonus `β(a)`), not a scalar, exactly as the book states |
| "… assigns a **non-negative** number to each alternative" — the bias constraint | `(_hβ : ∀ x, 0 ≤ β x)` | FAITHFUL | the book's defining non-negativity constraint on the bias function (what makes it a *bias* / bonus). A genuine book datum, carried in the signature; the bare selector construction reads only `hwd` and does not reference `_hβ` (leading underscore, mirroring `satisficingChoiceFunction`'s unused-in-body `_hO`) — an unused-but-faithful book hypothesis, not a dropped one |
| implicit "`DBP_{u,β}` is an extended choice function" — every problem `(A, a)` has **the** (unique) DBP-choice (well-definedness) | `(hwd : ∀ (A : Set X) (a : X), a ∈ A → ∃! c, IsDBPChoice u β A a c)` | FAITHFUL | the book's implicit "`DBP_{u,β}` is an extended choice function" presumption made explicit, a genuine external side condition on `(u, β)` — **existence** fails precisely when the `u`-max over `A − {a}` is attained by ≥2 tied alternatives above `u(a)+β(a)` (the book's two branches are mutually exclusive but not jointly exhaustive), and for an infinite `A` on which `u` attains no maximum — so it is **not** determined by the setup, not laundering. Its **uniqueness** part is automatic from the rule's strict inequalities (`∃!` ≡ `∃` here), demanding nothing extra; ranges over **every** `(A, a)` with `a ∈ A` (no restricted domain `D`, matching the extended-choice-function domain). Carried **without** `u` injective / `[Finite X]` (both would strengthen — §7 red lines 4/6) |
| — (definiendum) — `DBP_{u,β}` | `: ExtendedChoiceFunction X`, `choose A a ha := the DBP-choice of (A, a)` (`= (hwd A a ha).exists.choose`), with `choose_mem : DBP_{u,β}(A,a) ∈ A` | FAITHFUL | the constructed object; a Definition has no conclusion to launder. Membership witnessed by `mem_of_isDBPChoice`; the value is the (unique) `IsDBPChoice` element |

- **Supporting def `IsDBPChoice`:** `(u : X → ℝ) (β : X → ℝ) (A : Set X) (a c : X) : Prop`
  `:= (c ∈ A \ {a} ∧ u a + β a < u c ∧ ∀ y ∈ A \ {a}, y ≠ c → u y < u c) ∨ (c = a ∧ ∀ x ∈ A \ {a}, u x ≤ u a + β a)`.
  Carrier `X : Type*`, **no** typeclass (no `[DecidableEq X]` — set difference / membership are
  propositional). FAITHFUL — literal transcription of the book's two-branch rule, `>` non-default
  and `≥` default preserved exactly.
- **Instances:** none. (No typeclass on `X`, `u`, or `β`. `noncomputable` uses `Classical.choice`
  internally — a proof-internal axiom, **not** a typeclass on the carrier `X`. In particular
  **no** `[Finite X]` / `[Fintype X]` / `[LinearOrder X]` / `[DecidableEq X]`, and **no** injectivity
  hypothesis on `u`.)
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md §2.5, §7 red lines
  4–6): **no injectivity of `u`** — it would exclude *every* utility with ties, far more than the
  well-definedness gap needs (a tie *below* the boosted default is harmless), an over-restriction of
  the `(u, β)` class the book states no condition on; **no finiteness of `X`** (`[Finite X]` /
  `[Fintype X]`) — it would secure existence of the maximum but not its uniqueness (ties survive on a
  finite set) and is a carrier typeclass the bare definition does not use (kept out, honored at
  L03-P4 where load-bearing); no restricted domain `Context (X, D)` (`DBP_{u,β}` is total on *every*
  `(A, a)` with `a ∈ A`, per the extended-choice-function domain); no order / decidability typeclass
  on `X`; `β` not required beyond the book's non-negativity.
- **Laundering:** none to launder — a Definition has no conclusion. `_hβ` is the book's own bias
  constraint; `hwd` is the book's implicit "`DBP_{u,β}` is an extended choice function"
  well-definedness side condition on `(u, β)`, a genuine external input (existence fails for tied
  maxima above the boosted default and for `u`-unbounded infinite `A`), **not** a result disguised as
  a premise. `choose` / `choose_mem` construct the defined object; the supporting `IsDBPChoice` is a
  Definition (no conclusion to launder).
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. Two deliberate modeling calls flagged for
  gate (a): (R24) **the well-definedness gap is closed by `hwd`, not by strengthening `u` to injective
  or imposing finiteness.** The book's two branches are mutually exclusive but not jointly exhaustive
  (tied `u`-maxima strictly above `u(a)+β(a)`); the extractor's INFERRED Flag 1. `hwd` is the minimal,
  precise, precedented device (mirroring L03-D3 / L03-D6) — injectivity and `[Finite X]` are both
  strictly stronger than needed and are rejected. (R25) **finiteness is deliberately not attached**
  (mirroring L03-D12's R23): the book's "`X` finite" setup is honored per item where the mathematics
  uses it (L03-P4), and the finiteness-free definition is the faithful generalization; under `hwd`
  finiteness is not load-bearing at this definition. Both reviewed and reported for the checkpoint.

---

### `L03-D14` — `Rubinstein.Lecture03.ExtendedChoiceFunction.SatisfiesWeakAxiom`

- **Book:** Lecture 3, p. 40 (PDF p. 50), § "Modeling Choice Procedures"; the boxed "The Weak
  Axiom (WA)", no book numbering. · **Type:** Definition (a named axiom / property of an extended
  choice function). · **Statement:** an extended choice function `c` satisfies the Weak Axiom iff
  there are no `A, B ⊆ X`, `a, b ∈ A ∩ B` with `a ≠ b`, and `x, y ∉ {a, b}` (not necessarily
  distinct), realizing either `c(A, a) = a ∧ c(B, a) = b` (clause 1) or `c(A, x) = a ∧ c(B, y) = b`
  (clause 2).
- **Modeling:** `def ExtendedChoiceFunction.SatisfiesWeakAxiom (c : ExtendedChoiceFunction X) : Prop`
  over L03-D12, parallel to `SatisfiesConditionAlpha` (L03-D5). The book's single
  `¬∃`-with-a-disjunction is rendered as the **conjunction of two independently quantified
  negations** — clause 1 over `A, B, a, b`; clause 2 over `A, B, a, b, x, y` with `x, y ∉ {a, b}`
  bound **inside** it — so clause 1's prohibition is unconditional (the intended reading fixed by
  the book's English gloss; the single-`∃` alternative would make clause 1 vacuous for `|X| ≤ 2`).
  The `∈`-conditions `a, b ∈ A ∩ B` and the structural `x ∈ A`, `y ∈ B` are threaded through the
  `choose` membership argument. The default-argument analogue of the correspondence-form WA
  (L03-D9), a **distinct** item on a distinct object. Full rationale in the file docstring
  (`Lecture03/ExtendedChoice.lean`, § "The Weak Axiom (WA) for extended choice functions").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| grand set `X` (section setup states `X` finite) | `{X : Type*}` (implicit param via `variable`), **no** `[Finite X]` / `[Fintype X]` / `[DecidableEq X]` | FAITHFUL | WA is a pure quantified statement over subsets/elements and invokes finiteness nowhere (extractor F3); the finiteness-free rendering is faithful, matching the parent `ExtendedChoiceFunction` (L03-D12). No decidability either — `{a, b}` and `∉` are propositional set membership |
| "an extended choice function `c`" — the object WA is predicated of | `(c : ExtendedChoiceFunction X)` | FAITHFUL | reuses L03-D12; the subject of the property, not a hypothesis to launder |
| — (definiens) — "there are no sets `A` and `B`" | `∀ (A B : Set X)` (both clauses) | FAITHFUL | `A, B ⊆ X` rendered `A, B : Set X`; the negated existential becomes a universal negation |
| — (definiens) — alternatives `a, b`; clause 2 also defaults `x, y` | `(a b : X)` (clause 1); `(a b x y : X)` (clause 2) | FAITHFUL | `x, y` bound **inside** clause 2 only — the two-prohibition reading (R26); `x, y` **not** required mutually distinct (book's parenthetical) |
| — (definiens) — "`a, b ∈ A ∩ B`" | `(haA : a ∈ A) (haB : a ∈ B) (_hbA : b ∈ A) (_hbB : b ∈ B)` — all four, in **each** clause | FAITHFUL | the book's `a, b ∈ A ∩ B` quantifier constraint governing both clauses; all four memberships kept even where a clause's terms don't reference one — dropping any would quantify over strictly more tuples and *strengthen* WA (a drift) |
| — (definiens) — "`a ≠ b`" | `a ≠ b` (both clauses) | FAITHFUL | verbatim |
| — (definiens) — clause 2 "`x, y ∉ {a, b}`" (neither is default) | `x ∉ ({a, b} : Set X) → y ∉ ({a, b} : Set X)` (clause 2 only) | FAITHFUL | literal transcription of the "neither-default" condition; bound inside clause 2 per the intended reading (R26), absent from clause 1 |
| — (definiens) — clause 2 well-definedness: `c(A, x)`, `c(B, y)` defined ⇒ `x ∈ A`, `y ∈ B` | `(hxA : x ∈ A) (hyB : y ∈ B)` (clause 2 only) | FAITHFUL | domain side conditions the book's `c(A, x)`, `c(B, y)` notation already presupposes (extractor F1); structurally forced by the `choose` membership argument (R27) — threaded, not added mathematics |
| — (definiens) — clause 1 forbidden pattern "`c(A, a) = a` and `c(B, a) = b`" | `¬ (c.choose A a haA = a ∧ c.choose B a haB = b)` | FAITHFUL | the `a`-is-default conflict, negated (WA forbids it); unconditional — no `x, y` |
| — (definiens) — clause 2 forbidden pattern "`c(A, x) = a` and `c(B, y) = b`" | `¬ (c.choose A x hxA = a ∧ c.choose B y hyB = b)` | FAITHFUL | the neither-default conflict, negated; the two negations are **conjoined** (`∧`) — WA = *both* patterns forbidden |

- **Instances:** none. (No typeclass on `X` or `c`; `SatisfiesWeakAxiom` is a plain `Prop`, no
  `noncomputable`. In particular **no** `[Finite X]` / `[Fintype X]` / `[LinearOrder X]` /
  `[DecidableEq X]`.)
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md §2.5, §7 red
  lines 4–6): **no finiteness of `X`** (`[Finite X]` / `[Fintype X]`) — WA uses finiteness nowhere
  (F3), and the finiteness-free statement is the faithful one (matching L03-D12); no
  `[DecidableEq X]` (set membership `{a, b}` / `∉` is propositional); no requirement that `x, y` be
  distinct from each other (the book's parenthetical); no strengthening or dropping of the
  `a, b ∈ A ∩ B` constraint (all four memberships kept in both clauses).
- **Laundering:** none to launder — a Definition has no conclusion. The universally quantified body
  (the two conjoined negations) is the definitional content of the property, not premises disguising
  a result; `c` is the subject of the property.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. Three resolved readings flagged for gate (a):
  (R26) the `x, y` binding is the **two-prohibition** form (clause 1 unconditional, `x, y` inside
  clause 2; `x, y` not mutually distinct) — the extractor's F2 reading (a), resolved at the human
  checkpoint; (R27) the clause-2 memberships `x ∈ A`, `y ∈ B` are the well-definedness side
  conditions the book's `c(A, x)`, `c(B, y)` presuppose, threaded via the `choose` argument
  (extractor F1); (R28) **finiteness deliberately not attached** — WA needs none (extractor F3),
  mirroring L03-D12.

---

### `L03-D15` — `Rubinstein.Lecture03.ExtendedChoiceFunction.SatisfiesDefaultTendency`

- **Book:** Lecture 3, p. 40 (PDF p. 50), § "Modeling Choice Procedures"; the boxed "Default
  Tendency (DT)", no book numbering. · **Type:** Definition (a named axiom / property of an extended
  choice function). · **Statement:** an extended choice function `c` satisfies Default Tendency iff
  for every set `A`, `c(A, x) = a` implies `c(A, a) = a` — once an alternative is chosen, promoting
  it to the default cannot dislodge it.
- **Modeling:** `def ExtendedChoiceFunction.SatisfiesDefaultTendency (c : ExtendedChoiceFunction X) : Prop`
  over L03-D12, parallel in shape to `SatisfiesWeakAxiom` (L03-D14). Rendered in the **closed form**
  `∀ A, ∀ x ∈ A, c(A, c(A, x)) = c(A, x)`, the substitution `a := c(A, x)` of the book's implication
  line (the antecedent `c(A, x) = a` pins `a` to that single value) — equivalent to it (reverse
  direction by proof irrelevance of the membership witness). **No** `x ≠ a` premise (the formal line
  carries none; `x ≠ a` is the following descriptive sentence). Only the unavoidable witness
  `hx : x ∈ A` is threaded; the second membership `c(A, x) ∈ A` comes structurally from `choose_mem`,
  not as a binder. Full rationale in the file docstring (`Lecture03/ExtendedChoice.lean`, § "Default
  Tendency (DT) for extended choice functions").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| grand set `X` (section setup states `X` finite) | `{X : Type*}` (implicit param via `variable`), **no** `[Finite X]` / `[Fintype X]` / `[DecidableEq X]` | FAITHFUL | DT is a pure quantified statement over subsets/elements and invokes finiteness nowhere (extractor item 1: `X` finite is standing context, consumed only later in the characterization Proposition's proof); the finiteness-free rendering is faithful, matching the parent `ExtendedChoiceFunction` (L03-D12) and WA (L03-D14) |
| "an extended choice function `c`" — the object DT is predicated of | `(c : ExtendedChoiceFunction X)` | FAITHFUL | reuses L03-D12; the subject of the property, not a hypothesis to launder |
| — (definiens) — "for every set `A`" | `∀ (A : Set X)` | FAITHFUL | `A ⊆ X` rendered `A : Set X` |
| — (definiens) — the default `x`, and its well-definedness: `c(A, x)` defined ⇒ `x ∈ A` | `(x : X) (hx : x ∈ A)` | FAITHFUL | the default `x`; `hx : x ∈ A` is the domain side condition the book's `c(A, x)` notation already presupposes, threaded via the `choose` membership argument (R29) — the one unavoidable witness, not added mathematics. **No** `x ≠ a` guard (the formal line has none; the descriptive `x ≠ a` names only the interesting case — R30) |
| — (definiens) — "`c(A, x) = a` implies `c(A, a) = a`" (with `a = c(A, x)`) | `c.choose A (c.choose A x hx) (c.choose_mem A x hx) = c.choose A x hx` | FAITHFUL | the closed form `c(A, c(A, x)) = c(A, x)`, substituting the only value the antecedent allows (R31); the second membership `c(A, x) ∈ A` is supplied by `choose_mem`, so no redundant `a ∈ A` binder |

- **Instances:** none. (No typeclass on `X` or `c`; `SatisfiesDefaultTendency` is a plain `Prop`, no
  `noncomputable`. In particular **no** `[Finite X]` / `[Fintype X]` / `[LinearOrder X]` /
  `[DecidableEq X]`.)
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md §2.5, §7 red
  lines 4–6): **no** `x ≠ a` premise (the book's formal DT line quantifies over all `x` with no such
  restriction; adding it is logically equivalent but is not the faithful rendering of the formal
  line); **no finiteness of `X`** (`[Finite X]` / `[Fintype X]`) — DT uses finiteness nowhere,
  mirroring L03-D12 / L03-D14; **no** `[DecidableEq X]`; **no** redundant `a ∈ A` binder (the second
  membership comes structurally from `choose_mem`).
- **Laundering:** none to launder — a Definition has no conclusion. The universally quantified body
  (the single equation) is the definitional content of the property, not a premise disguising a
  result; `c` is the subject of the property.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. Three resolved readings flagged for gate (a):
  (R29) the membership `x ∈ A` is the well-definedness side condition the book's `c(A, x)`
  presupposes, threaded via the `choose` argument (the one unavoidable witness); (R30) **no `x ≠ a`
  premise** — the book's formal line carries none, and the descriptive `x ≠ a` in the following
  sentence names only the interesting case (extractor flag, resolved at the human checkpoint;
  the `a = x` case is trivially `c(A, x) = c(A, x)`, so quantifying over all `x ∈ A` is faithful);
  (R31) **closed-form encoding** `c(A, c(A, x)) = c(A, x)` — the substitution `a := c(A, x)` of the
  book's implication line, equivalent to it, threading no redundant `a ∈ A` binder.

---

### `L03-P4` — `Rubinstein.Lecture03.weakAxiom_and_defaultTendency_iff_isDefaultBiasProcedure`

- **Lean names:** `Rubinstein.Lecture03.weakAxiom_and_defaultTendency_iff_isDefaultBiasProcedure`
  (principal — the Proposition itself, the biconditional),
  `Rubinstein.Lecture03.defaultBiasProcedure_satisfiesWeakAxiom_and_defaultTendency` (soundness,
  the `⇐` / book-forward direction; finiteness-free),
  `Rubinstein.Lecture03.isDefaultBiasProcedure_of_weakAxiom_and_defaultTendency` (representation,
  the `⇒` / book-reverse direction; finite `X`), and the supporting property
  `Rubinstein.Lecture03.ExtendedChoiceFunction.IsDefaultBiasProcedure` (the RHS of the iff).
- **Book:** Lecture 3, p. 40 (PDF p. 50), § "Modeling Choice Procedures"; the boxed Proposition,
  no book numbering; proof pp. 40–42 (PDF pp. 50–52). · **Type:** Proposition. · **Statement:** an
  extended choice function `c` satisfies WA (L03-D14) and DT (L03-D15) **if and only if** it is a
  default-bias procedure — `c = DBP_{u,β}` (L03-D13) for some utility `u` and non-negative bias `β`.
- **Modeling:** split into three named results (the two directions differ in shape and, crucially,
  in finiteness — extractor Flag 3): a **finiteness-free soundness** lemma (`DBP_{u,β}` satisfies
  WA ∧ DT), a **finite-`X` representation** theorem (WA ∧ DT ⇒ `c` is a DBP), and the **finite-`X`
  biconditional** packaging them. RHS "`c` is a default-bias procedure" = supporting property
  `IsDefaultBiasProcedure c`: `∃ u β (hβ : β ≥ 0) (hwd : DBP well-def), c = DBP_{u,β}` pointwise —
  witness `(u, β)` and well-definedness `hwd` bundled **inside** the existential (mirrors L03-D4
  `IsRationalizable`), so nothing is laundered. `[Finite X]` (minimal finiteness, not `[Fintype X]`)
  on the representation/iff only, **absent** from soundness. `β ≥ 0` (not `> 0`). Full rationale in
  the file docstring (`Lecture03/ExtendedChoice.lean`, § "The default-bias characterization
  Proposition").

**Supporting property — `ExtendedChoiceFunction.IsDefaultBiasProcedure`** (a Definition; the RHS
of the iff, `def … : Prop`). Carrier `X : Type*`, **no** typeclass.

| Book datum | Lean datum | Status | Reason |
|---|---|---|---|
| "a default-bias procedure" characterized by a utility `u : X → ℝ` | `∃ u : X → ℝ` (bundled in the existential) | FAITHFUL | the book's utility datum, asserted to exist — not a caller premise |
| "…and a bias function `β`… a non-negative number to each alternative" | `∃ β : X → ℝ`, `∃ hβ : ∀ x, 0 ≤ β x` | FAITHFUL | the bias `β` and its defining non-negativity, both inside the existential; `≥ 0` **not** `> 0` (not strengthened) |
| `DBP_{u,β}` is a (well-defined) extended choice function | `∃ hwd : ∀ A a, a ∈ A → ∃! d, IsDBPChoice u β A a d` | FAITHFUL | the well-definedness data L03-D13's `defaultBiasProcedure` requires, bundled in the existential (the book's own presumption that `DBP_{u,β}` *is* an extended choice function), **not** laundered as a premise |
| "`c` **is** the default-bias procedure `DBP_{u,β}`" (`c = DBP_{u,β}`) | `∀ A a (ha : a ∈ A), c.choose A a ha = (defaultBiasProcedure u β hβ hwd).choose A a ha` | FAITHFUL | pointwise agreement of the two selectors (extensional equality of extended choice functions), the faithful analogue of L03-D4's `C = C≽` |

*Instances (`IsDefaultBiasProcedure`):* none — no typeclass on `X`; a plain `Prop`. *Laundering:* a
Definition, no conclusion; `u, β, hβ, hwd` are all inside the existential (asserted to exist), the
subject `c` is the object the property is predicated of.

**Direction 1 — soundness `defaultBiasProcedure_satisfiesWeakAxiom_and_defaultTendency`** (Theorem;
the book's `⇐` / forward direction, finiteness-free).

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| grand set `X` (section states `X` finite) | `{X : Type*}` (implicit via `variable`), **no** `[Finite X]` / `[Fintype X]` | FAITHFUL | the book's forward proof (p. 41, direct computation from the DBP rule) uses finiteness **nowhere**; dropping the section's standing "`X` finite" here is a faithful generalization (cf. L03-P2), not a dropped premise — a Theorem may prove more |
| a utility `u : X → ℝ` (of `DBP_{u,β}`) | `(u : X → ℝ)` | FAITHFUL | the utility datum (input of L03-D13) |
| a non-negative bias `β : X → ℝ` | `(β : X → ℝ)`, `(hβ : ∀ x, 0 ≤ β x)` | FAITHFUL | the bias and its non-negativity (input of L03-D13); `≥ 0`, not strengthened |
| `DBP_{u,β}` is a well-defined extended choice function | `(hwd : ∀ A a, a ∈ A → ∃! c, IsDBPChoice u β A a c)` | FAITHFUL | genuine premise of the forward direction (extractor Flag 1) — one cannot form `DBP_{u,β}` as an extended choice function without it; the datum L03-D13's `defaultBiasProcedure` already requires, not laundering |
| — (conclusion) — `DBP_{u,β}` satisfies WA and DT | `(defaultBiasProcedure u β hβ hwd).SatisfiesWeakAxiom ∧ …SatisfiesDefaultTendency` | FAITHFUL | the forward direction's conclusion (to be proven), not a premise; WA/DT reused as L03-D14/L03-D15, `DBP` as L03-D13 |

*Instances (soundness):* none — **no** `[Finite X]` / `[Fintype X]` / `[DecidableEq X]`.

**Direction 2 — representation `isDefaultBiasProcedure_of_weakAxiom_and_defaultTendency`** (Theorem;
the book's `⇒` / reverse direction, finite `X`).

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| grand set `X`, **finite** (section standing assumption, p. 38) | `[Finite X]` | FAITHFUL | the section's standing "`X` finite"; **load-bearing here** — the reverse proof takes a real utility `v` representing a linear order on the finite type `X × {0,1}` (extractor Flag 2). Minimal finiteness (`Finite`, not `Fintype` — no concrete enumeration imposed) |
| "an extended choice function `c`" — the subject | `(c : ExtendedChoiceFunction X)` | FAITHFUL | reuses L03-D12; the object of the theorem |
| "`c` satisfies WA" | `(hWA : c.SatisfiesWeakAxiom)` | FAITHFUL | reuses L03-D14, the Weak Axiom hypothesis verbatim |
| "`c` satisfies DT" | `(hDT : c.SatisfiesDefaultTendency)` | FAITHFUL | reuses L03-D15, the Default Tendency hypothesis verbatim |
| — (conclusion) — `c` is a default-bias procedure | `c.IsDefaultBiasProcedure` | FAITHFUL | the reverse direction's conclusion (to be proven), not a premise; the witnesses `u, β`, `β ≥ 0`, and `DBP` well-definedness are all produced **inside** the existential (`IsDefaultBiasProcedure`), never assumed |

*Instances (representation):* `[Finite X]` (FAITHFUL — the book's standing finite `X`, genuinely used
for the utility-representation step). No `[Fintype X]` / `[DecidableEq X]` / order typeclass.

**The Proposition — `weakAxiom_and_defaultTendency_iff_isDefaultBiasProcedure`** (Theorem; the
biconditional, finite `X`).

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| grand set `X`, **finite** (section standing assumption, p. 38) | `[Finite X]` | FAITHFUL | the book's Proposition is stated for the section's finite `X`; needed by the `⇒` (representation) half |
| "an extended choice function `c`" — the subject | `(c : ExtendedChoiceFunction X)` | FAITHFUL | reuses L03-D12; the object of the Proposition |
| — (conclusion) — `c` satisfies WA and DT **iff** `c` is a default-bias procedure | `(c.SatisfiesWeakAxiom ∧ c.SatisfiesDefaultTendency) ↔ c.IsDefaultBiasProcedure` | FAITHFUL | the book's biconditional (to be proven); LHS = WA ∧ DT (L03-D14/L03-D15), RHS = `IsDefaultBiasProcedure`. Both directions are conclusions, not premises |

*Instances (iff):* `[Finite X]` (FAITHFUL — the book's standing finite `X`).

- **Instances (item):** `[Finite X]` on the representation theorem and the iff (both FAITHFUL — the
  section's standing finite `X`, load-bearing for the utility-representation step); **no** finiteness
  anywhere else (soundness and `IsDefaultBiasProcedure` are finiteness-free). No `[Fintype X]`,
  `[DecidableEq X]`, `[LinearOrder X]`, or order typeclass anywhere.
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md §2.5, §7 red
  lines 4–6): **no `[Finite X]` on the soundness lemma** (the forward proof uses finiteness nowhere —
  imposing it there is a silent strengthening); **no `[Fintype X]`** (the weaker `[Finite X]` suffices,
  imposing no concrete enumeration); **no `β > 0`** (the class is characterized by `β ≥ 0`, though the
  reverse construction yields `> 0`); no `u` injectivity; no `[DecidableEq X]` / order typeclass.
- **Laundering:** none. In the `⇒` (representation) direction the entire content — the witnesses
  `u, β`, `β ≥ 0`, `DBP` well-definedness, and `c = DBP_{u,β}` — sits in the conclusion
  `c.IsDefaultBiasProcedure`, bundled inside its existential, never as caller premises. In the `⇐`
  (soundness) direction `hwd` is a genuine premise (the well-definedness of `DBP_{u,β}` as an extended
  choice function, the datum L03-D13 requires), not a laundered result; WA/DT are the conclusion.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT. Faithfulness notes for gate (a): (i) **finiteness
  placement** — `[Finite X]` on the representation/iff (FAITHFUL: standing finite `X`, load-bearing for
  utility representation), deliberately **absent** from soundness (a faithful generalization; adding it
  would be a DRIFT), per extractor Flag 2; (ii) **split into three** results (soundness + representation
  + iff), the book's Proposition being the conjunction, per extractor Flag 3; (iii) **`β ≥ 0`, not `> 0`**
  (extractor Flag 4); (iv) the RHS existential bundles `(u, β, hβ, hwd)` — mirroring L03-D4 — so DBP
  well-definedness is asserted-to-exist in `⇒`, and a genuine premise in `⇐` (extractor Flag 1).
