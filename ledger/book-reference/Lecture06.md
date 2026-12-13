# book-reference — Lecture 06 (More Economic Agents)

Faithfulness ledger for Lecture 06. **Format spec + example entry live in
[`_format.md`](_format.md).** Every entry keeps its per-hypothesis
FAITHFUL / LEAN-ONLY / OUR-ANSWER / BOOK-ISSUE / DRIFT table (`OUR-ANSWER` only on an
authored deliverable, per `_format.md`). When working an item, read `_format.md` + `_precedents.md` +
this file only.

---

### `L06-D1` — `Rubinstein.Lecture06.indirectPreference`

- **Book:** Lecture 6 "More Economic Agents", Part I, § "An Agent Choosing Between
  Choice Sets", printed p. 82 (PDF p. 92); inline unlabelled definition in running
  text ("This leads to the following definition of `≽*`, a relation which we will
  refer to as the indirect preferences induced from `≽`: `A ≽* B` if
  `C≽(A) ≽ C≽(B)`"). · **Type:** Definition. · **Statement:** given a set `X` of
  alternatives, a set `D` of non-empty subsets of `X` (choice problems), and a
  preference relation `≽` on `X` whose induced choice function `C≽` is well-defined
  on `D`, the *indirect preferences induced from `≽`* is the binary relation `≽*`
  on `D` with `A ≽* B` iff `C≽(A) ≽ C≽(B)`.
- **Modeling:** carrier of `≽*` = the subtype `↥ctx.domain` (a binary relation
  literally *on `D`*; by proof irrelevance it depends only on the sets); setup
  reused verbatim — context `(X, D)` = `Context X` (L03-D1), `≽` =
  `WeakPreference X` (L01-D2), `C≽` = `inducedChoiceFunction ctx w hwd` (L03-D3)
  with the same well-definedness hypothesis `hwd`; the book's definitional "if"
  rendered as a `def`, so the biconditional holds by definitional equality. Full
  rationale in the file docstring (`Lecture06/IndirectPreferences.lean`, § "The
  indirect preferences `≽*` induced from `≽`").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| "Let `X` be a set of alternatives" — no structure whatsoever | `{X : Type*}` (implicit param), no typeclass | FAITHFUL | book imposes nothing on `X` — no finiteness / order / topology / nonemptiness; none added |
| "`D` a set of non-empty subsets of `X` (choice problems)" — no further condition on `D` | `(ctx : Context X)` | FAITHFUL | reuses L03-D1 exactly: `D = ctx.domain : Set (Set X)` with each member nonempty; no closure / coverage / finiteness / nonemptiness of `D` added |
| "the decision maker has a preference relation `≽` defined over `X`" | `(w : WeakPreference X)` | FAITHFUL | the book's plain preference relation (L01-D2: reflexive, complete-on-distinct, transitive); **not** strengthened to an ordering |
| implicit standing assumption (extractor item 4): `C≽` is well-defined at every `A ∈ D` — inherited from L03-D3's "Assuming that it is well-defined", and treated as live by the book's next sentence on p. 82 ("If `u` represents `≽` and **the choice function is well defined** …") | `(hwd : ∀ A ∈ ctx.domain, ∃! a, w.IsBestIn A a)` | FAITHFUL | the well-definedness side condition the dependency `C≽` already carries (the `_format.md` FAITHFUL clause for inherited domain/well-definedness conditions); the exact L03-D3 hypothesis — a genuine external input on `(≽, D)` (existence fails for `ℕ`/`≥`; uniqueness fails under total indifference), **not** carried by antisymmetry on `≽` (that would be a DRIFT). Extractor-inferred and surfaced here, not silent |
| — (definiendum) — "`A ≽* B` if `C≽(A) ≽ C≽(B)`", a binary relation on `D` | `(A B : ctx.domain) : Prop := w.rel (C≽(A.1)) (C≽(B.1))` | FAITHFUL | the constructed relation; carrier `↥ctx.domain` renders "relation on `D`" literally; the left side relates sets in `D`, the right side applies the basic `≽` to the chosen elements of `X`, exactly the book's line; definitional "if" = "iff" via `def`; a Definition has no conclusion to launder |

- **Instances:** none. (No typeclass on `X` or on any `A ∈ D`; `indirectPreference`
  is `Prop`-valued, so no `noncomputable` marker even though `C≽` internally uses
  `Classical.choice` via L03-D3.)
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md
  §2.5): no monotonicity / continuity / convexity (those belong to the budget-set
  specialization on p. 83, a separate item); `D` not required nonempty, closed under
  any operation, or to contain all non-empty subsets; no finiteness anywhere; `≽`
  not strengthened.
- **Laundering:** none to launder — a Definition has no conclusion. `hwd` is the
  genuine premise the dependency `C≽` (L03-D3) already requires, not a result
  disguised as a premise; the adjacent claim "Obviously, `≽*` is a preference
  relation" is a separate item and is not assumed here.
- **Verdict:** every row FAITHFUL; no LEAN-ONLY, no DRIFT (the `hwd` row is
  extractor-inferred and explicitly surfaced above).

---

### `L06-C1` — `Rubinstein.Lecture06.indirectPreference_isPreferenceRelation`

- **Book:** Lecture 6 "More Economic Agents", Part I, § "An Agent Choosing Between
  Choice Sets", printed p. 82 (PDF p. 92); unlabelled running-text Claim, the
  sentence immediately after the displayed definition of `≽*` ("Obviously, `≽*` is
  a preference relation."). · **Type:** Claim. · **Statement:** under the section's
  standing setup — a set `X` of alternatives, a set `D` of non-empty subsets of `X`
  (choice problems), a preference relation `≽` on `X` whose induced choice function
  `C≽` is well-defined on `D` — the indirect preference relation `≽*` induced from
  `≽` (L06-D1) is a preference relation on `D` (a one-way implication; nothing is
  claimed about `≽*` being a preference relation *only* under these conditions).
- **Modeling:** the conclusion "`≽*` is a preference relation" is rendered as the
  explicit conjunction of L01-D2's three defining conditions (reflexivity,
  completeness on distinct pairs, transitivity — each conjunct the verbatim
  `WeakPreference` field shape) instantiated at `indirectPreference ctx w hwd` on
  the carrier `↥ctx.domain`, reading the book's "preference relation" in the
  Definition-2 binary-relation form (extractor flag (ii): the book does not say
  which of Lecture 1's two equivalent definitions is meant; `≽*` is introduced as a
  binary relation, and the L01-T1 equivalence makes the reading mathematically
  neutral — resolved, not silent). Full rationale in the code docstring
  (`Lecture06/IndirectPreferences.lean`, § "Claim — `≽*` is a preference
  relation").

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| "Let `X` be a set of alternatives" — no structure whatsoever | `{X : Type*}` (implicit param), no typeclass | FAITHFUL | book imposes nothing on `X` — no finiteness / order / topology / nonemptiness; none added |
| "`D` a set of non-empty subsets of `X` (choice problems)" — no further condition on `D` | `(ctx : Context X)` | FAITHFUL | reuses L03-D1 exactly: `D = ctx.domain : Set (Set X)` with each member nonempty; no closure / coverage / finiteness / nonemptiness of `D` added |
| "the decision maker has a preference relation `≽` defined over `X`" | `(w : WeakPreference X)` | FAITHFUL | the book's plain preference relation (L01-D2: reflexive, complete-on-distinct, transitive); **not** strengthened to an ordering |
| implicit standing assumption (extractor item 4, flag (i)): `C≽` is well-defined at every `A ∈ D` — inherited from L03-D3's "Assuming that it is well-defined", and live in the book's very next sentence on p. 82 ("…and the choice function is well defined…") | `(hwd : ∀ A ∈ ctx.domain, ∃! a, w.IsBestIn A a)` | FAITHFUL | the well-definedness side condition the dependency `C≽` already carries (the `_format.md` FAITHFUL clause for inherited domain/well-definedness conditions); the exact L03-D3 / L06-D1 hypothesis, without which `A ≽* B` is not even defined; a genuine external input on `(≽, D)` (existence fails for `ℕ`/`≥`; uniqueness fails under total indifference), **not** carried by antisymmetry on `≽` (that would be a DRIFT). Extractor-inferred and surfaced here, not silent |
| — (conclusion) — "`≽*` is a preference relation" on `D`: reflexive; complete for every pair of distinct `A, B ∈ D`; transitive | `(∀ A, ≽* A A) ∧ (∀ A B, A ≠ B → ≽* A B ∨ ≽* B A) ∧ (∀ A B C, ≽* A B → ≽* B C → ≽* A C)`, with `≽* = indirectPreference ctx w hwd` on `↥ctx.domain` | FAITHFUL | the three L01-D2 defining conditions, sitting in the conclusion (to be proven), not among the premises; subtype inequality `A ≠ B` = distinctness of the underlying sets (proof irrelevance), the book's "distinct `A, B ∈ D`" |

- **Instances:** none. (No typeclass on `X` or on the domain subtype; the statement
  is `Prop`-valued, so no `noncomputable` marker either.)
- **Laundering:** the three preference-relation conditions asserted of `≽*` sit
  entirely in the conclusion — none is a premise. `hwd` is the genuine L03-D3
  premise under which `≽*` is even defined (identical to L06-D1's), not a result
  disguised as a premise; the adjacent indirect-utility sentence ("If `u`
  represents `≽` … then `v(A) = u(C≽(A))` represents `≽*`") is a separate item and
  is not assumed here.
- **Verdict:** every row FAITHFUL; no LEAN-ONLY, no DRIFT (the `hwd` row is
  extractor-inferred and explicitly surfaced; the Definition-2 reading of
  "preference relation" is extractor flag (ii), resolved as recorded in the
  Modeling line).

---

### `L06-D2` — `Rubinstein.Lecture06.indirectUtility`

- **Book:** Lecture 6 "More Economic Agents", Part I, § "An Agent Choosing Between
  Choice Sets", printed p. 82 (PDF p. 92); inline unlabelled definition in running
  text ("If `u` represents `≽` and the choice function is well defined, then
  `v(A) = u(C≽(A))` represents `≽*`. We will refer to `v` as the *indirect utility
  function*."). · **Type:** Definition. · **Statement:** given a set `X` of
  alternatives, a set `D` of non-empty subsets of `X` (choice problems), a
  preference relation `≽` on `X` whose induced choice function `C≽` is well-defined
  on `D`, and a utility function `u` representing `≽`, the *indirect utility
  function* is the function `v` on `D` defined by `v(A) = u(C≽(A))` for every
  `A ∈ D`. (Only the definition of `v`: the same sentence's assertion that `v`
  represents `≽*` is the separate item L06-C2 and is not folded in — extractor
  flag (iii).)
- **Modeling:** `v` = a function `↥ctx.domain → ℝ` — domain all of `D` (same
  subtype carrier as `≽*`, L06-D1), codomain `ℝ` (extractor flag (ii), resolved
  from the displayed formula + the Lecture-1/2 utility-function concept); setup
  reused verbatim — `(X, D)` = `Context X` (L03-D1), `≽` = `WeakPreference X`
  (L01-D2), `C≽` = `inducedChoiceFunction ctx w hwd` (L03-D3), "`u` represents `≽`"
  = `Represents w u` (L02-D1), the latter carried as the unused-in-body binder
  `_hu` (the `_hO` pattern of L03-D8). Full rationale in the file docstring
  (`Lecture06/IndirectPreferences.lean`, § "The indirect utility function `v`").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| "Let `X` be a set of alternatives" — no structure whatsoever | `{X : Type*}` (implicit param), no typeclass | FAITHFUL | book imposes nothing on `X` — no finiteness / order / topology / nonemptiness; none added |
| "`D` a set of non-empty subsets of `X` (choice problems)" — no further condition on `D` | `(ctx : Context X)` | FAITHFUL | reuses L03-D1 exactly: `D = ctx.domain : Set (Set X)` with each member nonempty; no closure / coverage / finiteness / nonemptiness of `D` added |
| "the decision maker has a preference relation `≽` defined over `X`" | `(w : WeakPreference X)` | FAITHFUL | the book's plain preference relation (L01-D2: reflexive, complete-on-distinct, transitive); **not** strengthened to an ordering |
| "…and the choice function is well defined" — **explicit in this item's own sentence**; read (extractor flag (i)) as the section's induced `C≽` being well defined at every `A ∈ D` | `(hwd : ∀ A ∈ ctx.domain, ∃! a, w.IsBestIn A a)` | FAITHFUL | the exact L03-D3 / L06-D1 hypothesis — for each `A ∈ D` a unique `≽`-best element exists; a genuine external input on `(≽, D)` (existence fails for `ℕ`/`≥`; uniqueness fails under total indifference), **not** carried by antisymmetry on `≽` (that would be a DRIFT). Here the condition is stated by the book itself, not merely inherited |
| "If `u` represents `≽` …" — the utility function `u` (the Lecture-1/2 concept: real-valued on `X`) | `(u : X → ℝ)` | FAITHFUL | the datum; real-valuedness is the L02-D1 utility-function concept (extractor flag (ii), resolved — the book writes only the formula); no injectivity / monotonicity / continuity imposed on `u` |
| "If `u` represents `≽` …" — the representation property | `(_hu : Represents w u)` | FAITHFUL | the book's explicit premise, the L02-D1 predicate (`∀ x y, x ≽ y ↔ u x ≥ u y`); carried in the signature though the defining formula does not consume it — the book introduces `v` (and confers the name) only under it, so dropping it would be an unfaithful weakening; leading `_` because no part of the body references it, mirroring `_hO` (L03-D8) / `_hβ` (L03-D13) — an unused-but-faithful book hypothesis, not a dropped one |
| — (definiendum) — "`v(A) = u(C≽(A))`" for every `A ∈ D`, real-valued (flag (ii)) | `(A : ctx.domain) : ℝ := u ((inducedChoiceFunction ctx w hwd).choose A.1 A.2)` | FAITHFUL | the constructed function, total on the subtype `↥ctx.domain` ("defined on all of `D`", flag (ii)); the body is literally `u` applied to the chosen element `C≽(A)`; by proof irrelevance it depends only on the set `A.1`; a Definition has no conclusion to launder |

- **Instances:** none. (No typeclass on `X` or on any `A ∈ D`; `indirectUtility` is
  `ℝ`-valued and reads the chosen element through `C≽`, which uses
  `Classical.choice` — hence the `noncomputable` marker, a use of the classical
  axiom, **not** a typeclass on `X`.)
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md
  §2.5): no monotonicity / continuity / convexity (those belong to the budget-set
  specialization on p. 83, separate items); no condition on `D` beyond the
  member-nonemptiness the context carries; no finiteness anywhere; `≽` not
  strengthened; no injectivity of `u`.
- **Laundering:** none to launder — a Definition has no conclusion. The same
  sentence's assertion "`v(A) = u(C≽(A))` represents `≽*`" is the separate item
  L06-C2 (extractor flag (iii)) and is neither assumed nor encoded here; `hwd` and
  `_hu` are the book's own "if …" clauses — genuine external inputs on `(≽, D)` and
  `(u, ≽)` respectively, not results disguised as premises.
- **Verdict:** every row FAITHFUL; no LEAN-ONLY, no DRIFT (extractor flags
  (i)/(ii)/(iii) resolved as recorded above, not silent).

---

### `L06-C2` — `Rubinstein.Lecture06.indirectUtility_represents_indirectPreference`

- **Book:** Lecture 6 "More Economic Agents", Part I, § "An Agent Choosing Between
  Choice Sets", printed p. 82 (PDF p. 92); unlabelled running-text Claim — the
  *representation assertion* of the sentence "If `u` represents `≽` and the choice
  function is well defined, then `v(A) = u(C≽(A))` represents `≽*`." (the same
  sentence's *definitional* content is the separate item L06-D2 — extractor flag 4,
  the scope note). · **Type:** Claim. · **Statement:** under the section's standing
  setup — a set `X` of alternatives, a set `D` of non-empty subsets of `X` (choice
  problems), a preference relation `≽` on `X` — **if** the induced choice function
  `C≽` is well defined on `D` **and** `u` represents `≽`, **then** the indirect
  utility function `v(A) = u(C≽(A))` represents the indirect preference relation
  `≽*` induced from `≽`: for all `A, B ∈ D`, `A ≽* B` iff `v(A) ≥ v(B)` (a one-way
  implication, hypotheses ⇒ representation; the conclusion is the universally
  quantified biconditional — the extraction's logical-structure note).
- **Modeling:** the conclusion "`v` represents `≽*`" is rendered as the verbatim
  L02-D1 `Represents` defining shape (`∀ x y, rel x y ↔ U x ≥ U y`) instantiated
  at the raw relation `≽* = indirectPreference ctx w hwd` (L06-D1) and
  `v = indirectUtility ctx w hwd u hu` (L06-D2) on the carrier `↥ctx.domain` —
  the bundled `Represents` predicate takes a `WeakPreference`, and the book does
  **not** premise this claim on `≽*` being a preference relation (that is the
  separate L06-C1; extractor flag 5, the non-hypothesis check), so bundling would
  smuggle L06-C1's content in as an added premise. Full rationale in the code
  docstring (`Lecture06/IndirectPreferences.lean`, § "Claim — `v` represents
  `≽*`").

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| H1 (standing): "Let `X` be a set of alternatives" — no structure whatsoever | `{X : Type*}` (implicit param), no typeclass | FAITHFUL | book imposes nothing on `X` — no finiteness / order / topology / nonemptiness; none added |
| H2 (standing): "`D` a set of non-empty subsets of `X` (choice problems)" — no further condition on `D` | `(ctx : Context X)` | FAITHFUL | reuses L03-D1 exactly: `D = ctx.domain : Set (Set X)` with each member nonempty; no closure / coverage / finiteness / nonemptiness of `D` added |
| H3 (standing): "the decision maker has a preference relation `≽` defined over `X`" — the section's ambient hypothesis, outside the claim's own if-clause (extractor flag 3) | `(w : WeakPreference X)` | FAITHFUL | the book's plain preference relation (L01-D2: reflexive, complete-on-distinct, transitive); **not** strengthened to an ordering; recorded as the book's standing assumption exactly as the extraction carries it (whether the conclusion needs all of it is the proof's business, not the signature's) |
| H4 — **explicit in this claim's own sentence**: "…and the choice function is well defined"; read (extractor flag 1, the unique-best reading) as: for every `A ∈ D` the `≽`-best element exists and is unique | `(hwd : ∀ A ∈ ctx.domain, ∃! a, w.IsBestIn A a)` | FAITHFUL | the exact L03-D3 / L06-D1 / L06-D2 hypothesis — the extraction's unique-best reading of "well defined" (Lecture 3's "single most preferred element"), under which `A ≽* B` and `v(A)` are even defined; a genuine external input on `(≽, D)` (existence fails for `ℕ`/`≥`; uniqueness fails under total indifference), **not** carried by antisymmetry on `≽` (that would be a DRIFT) |
| H5 — "If `u` represents `≽` …": the utility function `u` (real-valued, the Lecture-2 concept) | `(u : X → ℝ)` | FAITHFUL | the datum; real-valuedness is the L02-D1 utility-function concept (extractor flag 2, resolved — the claim's sentence writes only "u represents ≽"); no injectivity / monotonicity / continuity imposed on `u` |
| H5 — "If `u` represents `≽` …": the representation property | `(hu : Represents w u)` | FAITHFUL | the book's explicit if-clause, the L02-D1 predicate (`∀ x y, x ≽ y ↔ u x ≥ u y`); referenced by the statement itself (it is `indirectUtility`'s argument), hence no leading underscore here |
| — (conclusion) — "`v(A) = u(C≽(A))` represents `≽*`": for all `A, B ∈ D`, `A ≽* B` iff `v(A) ≥ v(B)` | `∀ A B : ctx.domain, indirectPreference ctx w hwd A B ↔ indirectUtility ctx w hwd u hu A ≥ indirectUtility ctx w hwd u hu B` | FAITHFUL | the representation assertion (to be proven), sitting entirely in the conclusion, not among the premises; the verbatim L02-D1 shape at `(≽*, v)` on `↥ctx.domain`, with `≥` on `ℝ` on the utility side |

- **Instances:** none. (No typeclass on `X` or on the domain subtype; the statement
  is `Prop`-valued, so no `noncomputable` marker even though `v` itself carries
  one.)
- **Laundering:** the representation of `≽*` by `v` sits entirely in the
  conclusion — no part of it is a premise. `hwd` and `hu` are the book's own two
  "if …" clauses in this very sentence — genuine external inputs on `(≽, D)` and
  `(u, ≽)` respectively, not results disguised as premises; the neighbouring claim
  "Obviously, `≽*` is a preference relation" (L06-C1) is neither assumed nor used
  in the statement — the book does not condition this claim on it (extractor
  flag 5).
- **Verdict:** every row FAITHFUL; no LEAN-ONLY, no DRIFT (extractor flags 1–5
  all resolved on the record: flag 1 in the `hwd` row, flag 2 in the `u` row,
  flag 3 in the `w` row, flag 4 in the Book line, flag 5 in the Modeling and
  Laundering lines — none silent).

---

### `L06-C3` — `Rubinstein.Lecture06.choose_eq_of_strict_indirectPreference_diff_singleton`

- **Book:** Lecture 6 "More Economic Agents", Part I, § "An Agent Choosing Between
  Choice Sets"; in-text (unnumbered) Claim stated as a "For example" illustration —
  claim sentence at the top of printed p. 83 (PDF p. 93), standing setup on printed
  p. 82 (PDF p. 92) ("Note that in some cases (depending on the domain `D` of the
  choice function) one can reconstruct the choice function `C≽(A)` from the indirect
  preferences `≽*`. For example, [if] `A ∈ D`, `a ∈ A`, `A − {a} ∈ D` and
  `A ≻* A − {a}`, then one can conclude that `C≽(A) = a`."). · **Type:** Claim. ·
  **Statement:** under the section's standing setup — a set `X` of alternatives, a set
  `D` of non-empty subsets of `X` (choice problems), a preference relation `≽` on `X`
  whose induced choice function `C≽` is well-defined on `D` — **if** `A ∈ D`, `a ∈ A`,
  `A − {a} ∈ D`, and `A` is strictly indirectly preferred to `A − {a}`
  (`A ≻* (A − {a})`, the strict part of `≽*`), **then** the element chosen from `A` is
  exactly `a`: `C≽(A) = a` (a one-way implication).
- **Modeling:** `A − {a}` = the set difference `A.1 \ {a}` on the underlying set, its
  `D`-membership carried as `hA'` and the `D`-element as the subtype `⟨A.1 \ {a}, hA'⟩`;
  hypothesis (i) `A ∈ D` carried by `A : ctx.domain` itself (its `.2`); `≻*` rendered as
  the **strict part of the raw relation** `≽* = indirectPreference ctx w hwd` (L06-D1) —
  the explicit conjunction `indirectPreference … A B ∧ ¬ indirectPreference … B A`, **not**
  `WeakPreference.Strict` of a bundled `≽*` (bundling would demand `≽*`'s
  reflexivity/completeness/transitivity — the *separate* Claim L06-C1 — as an added
  premise the book does not state here; same faithful choice as L06-C2). Extractor
  flag B (strict `≻*`, confirmed against the rendered page) and flag C (`A − {a}`
  nonempty ⇒ `A` has ≥ 2 elements — an entailed consequence, not an added condition)
  resolved on the record. Full rationale in the code docstring
  (`Lecture06/IndirectPreferences.lean`, § "Claim — reconstructing `C≽` from a strict
  indirect preference").

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| standing: "Let `X` be a set of alternatives" — no structure whatsoever | `{X : Type*}` (implicit param), no typeclass | FAITHFUL | book imposes nothing on `X` — no finiteness / order / topology / nonemptiness; none added |
| standing: "`D` a set of non-empty subsets of `X` (choice problems)" — no further condition on `D` | `(ctx : Context X)` | FAITHFUL | reuses L03-D1 exactly: `D = ctx.domain : Set (Set X)` with each member nonempty; no closure / coverage / finiteness / nonemptiness of `D` added |
| standing: "the decision maker has a preference relation `≽` defined over `X`" | `(w : WeakPreference X)` | FAITHFUL | the book's plain preference relation (L01-D2: reflexive, complete-on-distinct, transitive); **not** strengthened to an ordering |
| standing (extractor item 4): `C≽` well-defined at every `A ∈ D` — inherited from L03-D3's "Assuming that it is well-defined" and live in the section's own well-definedness clause on p. 82; without it `A ≽* B` and `C≽(A)` are not even defined | `(hwd : ∀ A ∈ ctx.domain, ∃! a, w.IsBestIn A a)` | FAITHFUL | the well-definedness side condition the dependency `C≽` already carries (`_format.md` FAITHFUL clause for inherited domain/well-definedness conditions); the exact L03-D3 / L06-D1 hypothesis — a genuine external input on `(≽, D)` (existence fails for `ℕ`/`≥`; uniqueness fails under total indifference), **not** carried by antisymmetry on `≽` (that would be a DRIFT) |
| (i) `A ∈ D` — the choice problem `A` | `(A : ctx.domain)` | FAITHFUL | the subtype element bundles the set `A.1 : Set X` with its membership witness `A.2 : A.1 ∈ ctx.domain`, i.e. exactly `A ∈ D`; by proof irrelevance it is the set `A.1` alone |
| (ii) `a ∈ A` — the alternative `a`, an element of `A` (hence of `X`) | `(a : X)` (the datum) and `(_ha : a ∈ A.1)` | FAITHFUL | `a` a free alternative in `A`; `_ha` the book's `a ∈ A` on the underlying set (binder underscore-prefixed as the proof consumes it via `best_A.1`, not directly — the hypothesis is kept, not dropped); nothing imposed on `a` beyond membership |
| (iii) `A − {a} ∈ D` — the reduced problem is admissible | `(hA' : (A.1 \ {a}) ∈ ctx.domain)` | FAITHFUL | `A − {a}` = the set difference `A.1 \ {a}` (`a` removed); its `D`-membership is the book's own hypothesis (iii), a genuine external input on `(D, A, a)` — the `D`-element `A − {a}` is `⟨A.1 \ {a}, hA'⟩`. Its nonemptiness (via `ctx.domain_isChoiceProblem`) is *entailed*, not separately assumed (flag C) |
| (iv) `A ≻* (A − {a})` — strict indirect preference of `A` over `A − {a}` (flag B: **strict**) | `(hstrict : indirectPreference ctx w hwd A ⟨A.1 \ {a}, hA'⟩ ∧ ¬ indirectPreference ctx w hwd ⟨A.1 \ {a}, hA'⟩ A)` | FAITHFUL | the strict part of the raw relation `≽* = indirectPreference ctx w hwd` (L06-D1) spelled out — `A ≽* (A − {a})` and `¬ ((A − {a}) ≽* A)`, definitionally `C≽(A) ≻ C≽(A − {a})`; the book's `≻*`, not the weak `≽*` (with weak, the conclusion fails); **not** `WeakPreference.Strict` of a bundled `≽*`, so L06-C1 ("`≽*` is a preference relation") is not smuggled in as a premise (same rendering as L06-C2) |
| — (conclusion) — "one can conclude that `C≽(A) = a`" | `(inducedChoiceFunction ctx w hwd).choose A.1 A.2 = a` | FAITHFUL | the reconstruction assertion (to be proven), sitting in the conclusion, not among the premises; `C≽(A)` = the value of the induced choice function (L03-D3) at `A`, asserted equal to the removed alternative `a` |

- **Instances:** none. (No typeclass on `X` or on the domain subtype; the statement is
  `Prop`-valued, so no `noncomputable` marker even though `C≽` internally uses
  `Classical.choice` via L03-D3.)
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md §2.5):
  no monotonicity / continuity / convexity (those belong to the budget-set
  specialization later on p. 83, separate items); `D` not required nonempty, closed
  under any operation, or to contain all non-empty subsets; no finiteness anywhere; `≽`
  not strengthened; no decidability; no "`A` has ≥ 2 elements" guard (it is entailed by
  (ii)+(iii), flag C).
- **Laundering:** the reconstruction `C≽(A) = a` sits entirely in the conclusion — no
  part of it is a premise. `ha`, `hA'`, `hstrict` are the book's own hypotheses (ii),
  (iii), (iv) — genuine external inputs on `(A, a, D, ≽)`, not results disguised as
  premises; `hwd` is the inherited L03-D3 proviso under which `≽*`/`C≽` are even defined;
  the neighbouring claim "Obviously, `≽*` is a preference relation" (L06-C1) is **not**
  assumed (the strict `≻*` is rendered on the raw relation, so no preference-relation
  property of `≽*` is required as a premise).
- **Verdict:** every row FAITHFUL; no LEAN-ONLY, no DRIFT (extractor flags B and C
  resolved on the record — flag B in the `hstrict` row, flag C in the `hA'` row and the
  "Deliberately NOT imposed" line).

---

### `L06-D3` — `Rubinstein.Lecture06.budgetIndirectPreference`

- **Book:** Lecture 6 "More Economic Agents", Part I, § "Choosing Among Budget
  Sets", printed p. 83 (PDF p. 93); inline unlabelled definition in running text
  ("A budget set is characterized by the `K + 1` parameters `(p, w)`. We assume
  that he has a preference relation `≽` on the set of bundles satisfying the
  classical assumptions (monotonicity, continuity and convexity) and that demand,
  `x(p, w)`, is always well-defined. This leads to the following definition of the
  indirect preferences `≽∗` on the set `ℝ^{K+1}₊₊`: `(p, w) ≽∗ (p′, w′)` if
  `x(p, w) ≽ x(p′, w′)`."). · **Type:** Definition. · **Statement:** given a
  preference relation `≽` on the commodity space `X = ℝ^K₊` and the demand function
  `x` on the parameter space `ℝ^{K+1}₊₊`, the *indirect preferences* `≽*` over
  budget-set parameters is the binary relation with `(p, w) ≽* (p′, w′)` iff
  `x(p, w) ≽ x(p′, w′)` — the pullback of `≽` along `x`.
- **Modeling:** budget-set specialization of L06-D1's general `≽*` — choice
  problems = budget sets `B(p, w)` (parametrized by `(p, w) ∈ ℝ^{K+1}₊₊`), choice
  function = Lecture 5's demand `x(p, w)`. **Structural call** (the extractor's
  delegated flag): the *defining clause* references **only** `≽` and `x`, so the
  definition carries only `pref` (`≽`, `WeakPreference`, L01-D2) and `demand` (`x`,
  Lecture 5's witness-datum) — **not** the subsection's other standing assumptions
  (monotonicity / continuity / convexity of `≽`; well-definedness of `x`), which
  are the book's "We assume … *This leads to* the following definition" setup for
  the later property-claims (separate items), not the "following definition"
  itself. `demand` reused as Lecture 5's witness-datum (single-valued by type);
  relation totalized over all `(p, w)` (the `budgetSet` / `demand` precedent,
  playbook A5), positivity `ℝ^{K+1}₊₊` carried by the later claims; placed in its
  own concept file `Lecture06/BudgetSetPreferences.lean` (distinct apparatus +
  `IndirectPreferences.lean` already past the split threshold). Full rationale in
  the file docstring (`Lecture06/BudgetSetPreferences.lean`, § "The indirect
  preferences `≽*` over budget sets").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` commodities (extractor's inferred `K ≥ 1`) — the ambient dimension of the bundle space `X = ℝ^K₊` | `{K : ℕ}` (implicit param), no typeclass | FAITHFUL | number of commodities; left **free** (no `K ≥ 1`), matching L04-D1 / L05-C1–C8 — at `K = 0` the carrier is a single point and `≽*` is trivially total, a faithful degenerate case that *contains* the book's intended `K ≥ 1` content; nothing added |
| "a preference relation `≽` on the set of bundles" — the basic preference on `X = ℝ^K₊` | `(pref : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the book's plain preference relation (L01-D2: reflexive, complete-on-distinct, transitive) on the commodity space `X = ℝ^K₊` (`nonnegOrthant K`, L04-D1); **not** strengthened to an order / antisymmetric; the `≽` the defining clause references |
| "demand, `x(p, w)`" — the demand function on `ℝ^{K+1}₊₊` (Lecture 5) | `(demand : (Fin K → ℝ) → ℝ → ↥(nonnegOrthant K))` | FAITHFUL | the book's `x`, reused as Lecture 5's witness-datum (`DemandFunction.lean`): a single-valued total function *by its type*, mapping a price–wealth pair to a bundle; the `x` the defining clause references |
| — (definiendum) — "`(p, w) ≽∗ (p′, w′)` if `x(p, w) ≽ x(p′, w′)`", a binary relation on `ℝ^{K+1}₊₊` | `(p : Fin K → ℝ) (w : ℝ) (p' : Fin K → ℝ) (w' : ℝ) : Prop := pref.rel (demand p w) (demand p' w')` | FAITHFUL | the constructed relation — the pullback of `≽` along `x`; the left side relates the parameter pairs, the right applies the basic `≽` (`pref.rel`) to the two demanded bundles, exactly the book's line; prices+wealth as two args each (the `demand p w` / `budgetSet p w` shape), totalized over all pairs — the standing positivity `ℝ^{K+1}₊₊` is carried by the later claims about `≽*`, not this definition (the `budgetSet` precedent); definitional "if" = "iff" via `def` (`Iff.rfl`); a Definition has no conclusion to launder |

- **Instances:** none. (No typeclass on `K`, on the commodity-space carrier
  `↥(nonnegOrthant K)`, or on the parameters; `budgetIndirectPreference` is
  `Prop`-valued and takes `demand` as a datum — no choice extraction — so no
  `noncomputable` marker.)
- **Deliberately NOT imposed in the definition** (they are the subsection's
  standing setup for the *later* property-claims — the book's numbered list:
  invariance to presentation, monotonicity, continuity of `≽*` — separate items;
  the defining clause references none of them, so their absence from the
  *definition* is faithful, not a drop; adding any to the def would violate CLAUDE.md
  §2.5 and the extractor's structural flag): the classical assumptions on `≽` —
  **monotonicity** / **continuity** / **convexity** (Lecture 4) — and the
  **well-definedness of `x`** (`hdemand`/`huniq`, Lecture 5: `x(p, w)` is *the
  unique* `≽`-best bundle of `B(p, w)`). Contrast L06-D1, whose `indirectPreference`
  *does* carry `hwd`: there `C≽` is *constructed* by choice from `hwd` (a denotation
  necessity); here `demand` is a *given* witness-datum, so no well-definedness
  hypothesis is definitionally required, and adding it would be an unused binder plus
  a gratuitous Lecture-5 import. Also not imposed: `K ≥ 1`, nonemptiness, finiteness,
  decidability, homogeneity of `x`.
- **Laundering:** none to launder — a Definition has no conclusion. The classical
  assumptions and the demand's well-definedness are genuine standing inputs of the
  subsection that will be carried by the *later claims* about `≽*` (the numbered
  properties on p. 83) — neither disguised as premises here nor dropped from the
  project; the adjacent property list ("Following are some properties of indirect
  preferences: 1. Invariance … 2. Monotonicity … 3. Continuity …") comprises
  separate items and is not folded in.
- **Verdict:** every row FAITHFUL; no LEAN-ONLY, no DRIFT. The extractor's
  structural flag (which standing assumptions attach to the *definition* of the
  relation) is resolved on the record — the definition carries only `≽` and `x`;
  monotonicity / continuity / convexity and the well-definedness of `x` are the
  standing setup of the later property-claims, not the defining clause — surfaced in
  the Modeling and "Deliberately NOT imposed" lines, not silent.

---

### `L06-C4` — `Rubinstein.Lecture06.budgetIndirectPreference_scale_indiff` (+ 4 more)

- **Lean names** (the book's four numbered properties of `≽*`, rendered as five
  top-level theorems — property 2 split into its two clauses):
  - **(1)** `budgetIndirectPreference_scale_indiff` — invariance to presentation.
  - **(2a)** `budgetIndirectPreference_of_price_le` — weakly decreasing in prices.
  - **(2b)** `strict_budgetIndirectPreference_of_wealth_lt` — strictly increasing in wealth.
  - **(3)** `strict_budgetIndirectPreference_locallyPreserved` — continuity (`≻*` preserved on neighborhoods).
  - **(4)** `budgetIndirectPreference_quasiconvex` — quasi-convexity of the indirect utility (Fig 6.1).
- **Book:** Lecture 6 "More Economic Agents", Part I, § "Choosing Among Budget
  Sets", printed pp. 83–84 (PDF pp. 93–94); an inline **numbered list of four
  properties** of `≽*`, each argued in running text (properties 1, 3, 4 with an
  explicit derivation, property 2 in prose). · **Type:** Claim(s) (unlabelled). ·
  **Statement:** the budget-set indirect preferences `≽*` (`budgetIndirectPreference`,
  L06-D3) satisfy: (1) `(λp, λw) ∼* (p, w)` for `λ > 0`; (2) weakly decreasing in each
  price (`p ≤ p′` ⇒ `(p,w) ≽* (p′,w)`) and strictly increasing in wealth (`w < w′` ⇒
  `(p,w′) ≻* (p,w)`); (3) `≻*` is preserved on neighborhoods (an open relation); (4)
  if `(p¹,w¹) ≽* (p²,w²)` then `(p¹,w¹) ≽* (λp¹+(1−λ)p², λw¹+(1−λ)w²)` for `λ ∈ [0,1]`.
- **Modeling:** four (five) **separate** theorems, not one conjunction — the
  extractor's scope ruling — so each property's distinct hypothesis footprint is
  visible. Four delegated calls, resolved and recorded (full rationale in the code
  section docstring, `Lecture06/BudgetSetPreferences.lean`, § "Properties of the
  indirect preferences `≽*`"):
  1. **Load-bearing subset, not the full classical bundle (the extractor's live
     §2.5 question).** Each property carries only the classical assumptions on `≽`
     and the demand-datum clauses its *book argument* actually invokes — monotonicity
     on (2b), continuity on (3), and none of monotonicity/continuity/convexity on
     (1)/(2a)/(4); **convexity of `≽` is load-bearing for none** (in the book it, with
     continuity, makes demand single-valued, a role played here by `huniq`). Bolting
     the full bundle onto every property would be silent strengthening (§2.5, §7 red
     line 4). This is exactly Lecture 5's per-item practice (L05-C1 continuity only,
     L05-C6 monotone only, L05-C7 `hdemand`+`huniq`), and the `≽*` definition (L06-D3)
     deliberately does not bundle the standing setup, so its clauses attach to the
     claims that use them.
  2. **Property 2 is two theorems (2a/2b), strict/weak asymmetry preserved.** Weak
     `≽*` for price, strict `≻*` for wealth — deliberate and load-bearing (strict-in-
     price would be false; merely-weak-in-wealth would drop the book's claim). Price
     monotonicity uses the **componentwise (full-vector) order** `∀ k, p k ≤ p′ k`
     (the direct budget-inclusion rendering; captures "weakly decreasing in each `pₖ`").
  3. **Property 4 named after the formula.** The displayed inequality is quasi-convexity
     of the indirect utility (Fig 6.1's caption), so `budgetIndirectPreference_quasiconvex`;
     the book's scare-quoted section title "Concavity" is recorded, not chosen.
  4. **`≻*` / `∼*` rendered as the explicit strict / indifferent parts of the raw
     `≽*`** (`budgetIndirectPreference`), spelled out inline — not `WeakPreference.Strict`
     of a bundled `≽*` (which is a plain `Prop`-relation, not a `WeakPreference`) —
     the L06-C3 precedent, so no "`≽*` is a preference relation" fact is smuggled in.

**(1) `budgetIndirectPreference_scale_indiff` — invariance to presentation.**

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` commodities (inferred `K ≥ 1`) | `{K : ℕ}`, no typeclass | FAITHFUL | left free (no `K ≥ 1`), matching L04/L05; `K = 0` a faithful degenerate case |
| "preference relation `≽` on bundles" | `(pref : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | plain L01-D2 preference on `ℝ^K₊`; only its reflexivity is used here |
| "demand `x(p, w)`" | `(demand : (Fin K → ℝ) → ℝ → ↥(nonnegOrthant K))` | FAITHFUL | Lecture-5 witness-datum, single-valued by its type |
| "This follows from `x(λp, λw) = x(p, w)`" — homogeneity of degree zero | `(hhomog : ∀ p, (∀ k, 0 < p k) → ∀ w, 0 < w → ∀ lam, 0 < lam → demand (fun k => lam*p k) (lam*w) = demand p w)` | FAITHFUL | the exact L05 homogeneity clause — the only demand fact the book's property-1 proof cites |
| price `p ∈ ℝ^K₊₊` | `(p : Fin K → ℝ) (hp : ∀ k, 0 < p k)` | FAITHFUL | standing `ℝ^{K+1}₊₊` domain of `≽*` |
| wealth `w > 0` | `(w : ℝ) (hw : 0 < w)` | FAITHFUL | standing domain |
| "for all `λ > 0`" | `(lam : ℝ) (hlam : 0 < lam)` | FAITHFUL | the book's `λ > 0` |
| — (conclusion) — `(λp, λw) ∼* (p, w)` | `budgetIndirectPreference … (λp) (λw) p w ∧ budgetIndirectPreference … p w (λp) (λw)` | FAITHFUL | indifferent part of `≽*` spelled out; the scaled point's positivity is entailed, not premised |

*Deliberately NOT imposed:* monotonicity / continuity / convexity of `≽`; `hdemand` /
`huniq` — property 1's argument uses only homogeneity + reflexivity.

**(2a) `budgetIndirectPreference_of_price_le` — weakly decreasing in prices.**

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`, `≽`, `x` (as above) | `{K}`, `(pref …)`, `(demand …)` | FAITHFUL | as (1); only `x`'s `≽`-best property is used |
| "shrinking the choice set is never beneficial" — `x(p,w)` is the `≽`-best bundle of `B(p,w)` | `(hdemand : ∀ p, (∀ k, 0 < p k) → ∀ w, 0 < w → pref.IsBestIn (budgetSet p w) (demand p w))` | FAITHFUL | the L05 optimality+feasibility clause (`IsBestIn`, L03); the only demand fact used — `p ≤ p′` gives `B(p′,w) ⊆ B(p,w)` (via bundle nonnegativity) |
| prices `p, p′ ∈ ℝ^K₊₊`, wealth `w > 0` | `(p p' : Fin K → ℝ) (hp) (hp') (w) (hw)` | FAITHFUL | standing domain (both price vectors) |
| "weakly decreasing in `pₖ`" — componentwise price rise, same `w` | `(hle : ∀ k, p k ≤ p' k)` | FAITHFUL | componentwise (full-vector) order — the direct budget-inclusion rendering, captures "weakly decreasing in each `pₖ`" |
| — (conclusion) — `(p, w) ≽* (p′, w)` (weak) | `budgetIndirectPreference … p w p' w` | FAITHFUL | **weak** `≽*` — the deliberate asymmetry (a strict-in-price claim would be false) |

*Deliberately NOT imposed:* monotonicity / continuity / convexity of `≽`; `huniq` / `hhomog`.

**(2b) `strict_budgetIndirectPreference_of_wealth_lt` — strictly increasing in wealth.**

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`, `≽`, `x` (as above) | `{K}`, `(pref …)`, `(demand …)` | FAITHFUL | as (1) |
| "monotonicity" (the classical assumption) — its **strict** clause | `(hmono : pref.IsMonotone)` | FAITHFUL | **plain** monotonicity (L04-D1), not strong; genuinely load-bearing — under total indifference `≽*` is not strict |
| `x(p,w)` is the `≽`-best bundle of `B(p,w)` | `(hdemand : ∀ p, (∀ k, 0 < p k) → ∀ w, 0 < w → pref.IsBestIn (budgetSet p w) (demand p w))` | FAITHFUL | feasibility at `(p,w)`, optimality at `(p,w′)` — the affordable-strict-improvement argument |
| price `p ∈ ℝ^K₊₊`, wealths `w, w′ > 0` | `(p) (hp) (w w') (hw) (hw')` | FAITHFUL | standing domain |
| "strictly increasing in `w`" — `w < w′` | `(hlt : w < w')` | FAITHFUL | the book's wealth increase |
| — (conclusion) — `(p, w′) ≻* (p, w)` (strict) | `budgetIndirectPreference … p w' p w ∧ ¬ budgetIndirectPreference … p w p w'` | FAITHFUL | **strict** `≻*` spelled out — the deliberate strict-in-wealth |

*Deliberately NOT imposed:* continuity / convexity of `≽`; `huniq` / `hhomog`.

**(3) `strict_budgetIndirectPreference_locallyPreserved` — continuity of `≽*`.**

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`, `≽`, `x` (as above) | `{K}`, `(pref …)`, `(demand …)` | FAITHFUL | as (1) |
| "continuity" (the classical assumption) | `(hcont : pref.IsContinuous)` | FAITHFUL | L04-D4 continuity; load-bearing — supplies the bundle-neighborhoods where `≻` is preserved, and (with the next two) the continuity of the demand function `x` (L05-C7) |
| `x(p,w)` `≽`-best; and unique | `(hdemand : … pref.IsBestIn (budgetSet p w) (demand p w))`, `(huniq : … ∀ z, pref.IsBestIn (budgetSet p w) z → z = demand p w)` | FAITHFUL | exactly L05-C7's hypotheses — needed to invoke the continuity of the demand *function*; `huniq` = the "demand well-defined / single-valued" standing clause, load-bearing only here |
| both points `∈ ℝ^{K+1}₊₊` | `(p) (hp) (w) (hw) (p') (hp') (w') (hw')` | FAITHFUL | standing domain |
| "If `(p,w) ≻* (p′,w′)`" | `(hstrict : budgetIndirectPreference … p w p' w' ∧ ¬ budgetIndirectPreference … p' w' p w)` | FAITHFUL | the book's strict-`≻*` antecedent, spelled out |
| — (conclusion) — `∃` neighborhoods on which `≻*` holds | `∃ δ>0 ∃ δ'>0, ∀ (q,m)∈ℝ^{K+1}₊₊ within δ of (p,w), ∀ (q',m')∈ℝ^{K+1}₊₊ within δ' of (p',w'), (q,m) ≻* (q',m')` | FAITHFUL | openness of `≻*`; explicit Euclidean δ-balls (the L05-C7 `demand_continuous_of_isContinuous` idiom), restricted to the strictly-positive parameter domain |

*Deliberately NOT imposed:* monotonicity / convexity of `≽`; `hhomog`.

**(4) `budgetIndirectPreference_quasiconvex` — quasi-convexity of the indirect utility.**

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`, `≽`, `x` (as above) | `{K}`, `(pref …)`, `(demand …)` | FAITHFUL | as (1); transitivity of `≽` (a `WeakPreference` field) is used, not a separate premise |
| `x` is the `≽`-best bundle of its budget set | `(hdemand : ∀ p, (∀ k, 0 < p k) → ∀ w, 0 < w → pref.IsBestIn (budgetSet p w) (demand p w))` | FAITHFUL | feasibility at the combined point + optimality at the two endpoints — the whole budget-set argument |
| both endpoints `∈ ℝ^{K+1}₊₊` | `(p1) (hp1) (w1) (hw1) (p2) (hp2) (w2) (hw2)` | FAITHFUL | standing domain |
| "for all `1 ≥ λ ≥ 0`" | `(lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)` | FAITHFUL | the book's `λ ∈ [0,1]` |
| "If `(p¹,w¹) ≽* (p²,w²)`" | `(hpref : budgetIndirectPreference … p1 w1 p2 w2)` | FAITHFUL | the book's weak-`≽*` antecedent |
| — (conclusion) — `(p¹,w¹) ≽* (λp¹+(1−λ)p², λw¹+(1−λ)w²)` | `budgetIndirectPreference … p1 w1 (fun k => lam*p1 k+(1-lam)*p2 k) (lam*w1+(1-lam)*w2)` | FAITHFUL | the quasi-convexity formula (Fig 6.1); the combined point's positivity is entailed from the endpoints' positivity + `λ ∈ [0,1]`, not premised |

*Deliberately NOT imposed:* monotonicity / continuity / convexity of `≽`; `huniq` / `hhomog`.

- **Instances:** none, on all five — no typeclass on `K`, on the commodity-space
  carrier `↥(nonnegOrthant K)`, or on the parameters; every datum (`pref`, `demand`)
  and every clause is an explicit parameter, and each statement is `Prop`-valued.
- **Laundering:** none. Each property's conclusion (the `∼*` / `≽*` / `≻*` /
  neighborhood assertion) sits entirely in the conclusion. The demand-datum clauses
  (`hhomog`, `hdemand`, `huniq`) are genuine external inputs on the given witness-datum
  `x` — the book's own "demand `x(p,w)`" clauses (p. 66), each carried only where its
  property's argument uses it (playbook A6/D2), not results disguised as premises;
  `huniq` is the standing "well-defined" clause, load-bearing only for (3). The
  classical assumptions on `≽` are carried only where load-bearing (monotonicity on
  2b, continuity on 3), never as a laundered strengthening.
- **Verdict:** every row FAITHFUL; no LEAN-ONLY, no DRIFT. The four delegated calls —
  load-bearing subset (not the full classical bundle), the 2a/2b split with the
  strict/weak asymmetry preserved, property 4's `quasiconvex` naming, and the raw-`≽*`
  rendering of `≻*`/`∼*` — are resolved and surfaced on the record (Modeling line +
  the per-property "Deliberately NOT imposed" notes + the code section docstring), not
  silent. The sniff test (a concrete `K = 1` "more is better" model with a genuine
  spend-everything demand) exhibits all five hypothesis clauses jointly satisfiable
  and every property's conclusion holding on it — neither vacuous nor false.

---

### `L06-CL1` — `Rubinstein.Lecture06.roy_identity` (+ Part 1)

- **Lean names** (the book's single two-part Claim, rendered as two top-level
  theorems; Part 2's argument uses Part 1, so Part 1 is declared first — the DAG
  discipline within a file, CLAUDE.md §3.3):
  - **Part 1** `roy_hyperplane_supporting` — the hyperplane `H` supports the
    `≽*`-indifference curve at `(p*, w*)`.
  - **Part 2** `roy_identity` — Roy's identity (the principal declaration).
  - *Internal statement-vocabulary (unregistered, CLAUDE.md §2.8):*
    `HasIndirectGradientField` — the elementary gradient field of the indirect
    utility `v` on the parameter space (the L04-C12 `HasGradientField` counterpart).
- **Book:** Lecture 6 "More Economic Agents", Part I, § "Roy's Identity", printed
  p. 85 (PDF p. 95); motivation p. 84, standing budget-set setup p. 83. · **Type:**
  Claim (book's own label), two parts, with proof. · **Statement:** under demand
  derived from maximizing a monotone `≽` — (1) `H = {(p,w) | p·x(p*,w*) = w}` is
  tangent to the `≽*`-indifference curve at `(p*,w*)`; (2) **Roy's identity**: if
  `≽*` is represented by a differentiable indirect utility `v`, then for every `k`,
  `−[∂v/∂pₖ(p*,w*)] / [∂v/∂w(p*,w*)] = xₖ(p*,w*)`.
- **Modeling** (delegated calls resolved and surfaced for gate (a); full rationale
  in the code section docstrings, `Lecture06/RoysIdentity.lean`):
  1. **"Tangent" = the supporting-hyperplane property (extractor flag 2, reading A).**
     Part 1's book proof uses no differentiability, so "tangent" is (1a) `(p*,w*) ∈ H`
     (budget exhaustion, Walras' law) ∧ (1b) `H ⊆` weak upper-contour of `≽*` at
     `(p*,w*)`. The calculus reading is impossible in Part 1 (no smoothness) and enters
     only in Part 2. (1b) restricted to `ℝ^{K+1}₊₊`, the domain of `≽*` (flag 3).
  2. **"`v` differentiable" = an elementary gradient field, paralleling L04-C12's
     `HasGradientField` — not Mathlib `fderiv`.** Rubinstein's differentiability is the
     elementary directional-derivative notion (printed p. 63/85); rendered by
     `HasIndirectGradientField v gp gw` (an ε-δ difference quotient on the parameter
     space), so `∂v/∂pₖ(p*,w*) = gp p* w* k` and `∂v/∂w(p*,w*) = gw p* w*`.
  3. **Conclusion = the book's displayed ratio; `∂v/∂w(p*,w*) ≠ 0` its own implicit
     presupposition (flag 4).** Carried as `hvw` (the one LEAN-ONLY row): without it the
     Lean ratio (`a/0 = 0`) is *false* wherever `∂v/∂w = 0`, and it is not determined by
     the setup (a representing differentiable `v` can have `∇v(p*,w*) = 0`). The
     division-free equivalent `∂v/∂pₖ = −xₖ·∂v/∂w` (the exact `∇v ∝ (x,−1)` the book
     derives) needs no such condition; the ratio transcribes the book's displayed
     formula (§6.1, book-faithful when unsure).
  4. **"`≽*` represented by `v`" = the raw-relation `Represents` shape (L06-C2/C3
     precedent).** `hrep`: `(p,w) ≽* (p',w') ↔ v(p,w) ≥ v(p',w')` on `ℝ^{K+1}₊₊`, not a
     bundled `WeakPreference` (which would smuggle in "`≽*` is a preference relation", a
     neighbouring separate fact, as an added premise the Claim does not state).
  5. **Load-bearing footprint only.** `hmono` + `hdemand` (Part 2 uses Part 1, whose
     (1a) needs monotonicity) — the Claim's named "demand derived from maximizing a
     monotone `≽`". No continuity / convexity / uniqueness (`huniq`) of demand: unused
     by either argument (adding any would be silent strengthening, §2.5 / §7 red line 4).
     Reference `(p*,w*)` universally quantified over `ℝ^{K+1}₊₊` (flag 5).

**Part 1 — `roy_hyperplane_supporting`.**

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` commodities (inferred `K ≥ 1`) | `{K : ℕ}`, no typeclass | FAITHFUL | left free (no `K ≥ 1`), matching L04/L05/L06; `K = 0` a faithful degenerate case |
| "a preference relation `≽`" (on bundles) | `(pref : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | plain L01-D2 preference on `ℝ^K₊` |
| "`≽` … satisfies monotonicity" | `(hmono : pref.IsMonotone)` | FAITHFUL | the weak L04-D2 monotonicity (**not** strong); load-bearing for (1a) via Walras' law (L05-C6) |
| "demand `x(p,w)`" | `(demand : (Fin K → ℝ) → ℝ → ↥(nonnegOrthant K))` | FAITHFUL | Lecture-5 witness-datum, single-valued by its type |
| "demand … derived from maximizing `≽`" — `x(p,w)` is the `≽`-best bundle of `B(p,w)` | `(hdemand : ∀ p, (∀ k, 0 < p k) → ∀ w, 0 < w → pref.IsBestIn (budgetSet p w) (demand p w))` | FAITHFUL | the L05 optimality+feasibility clause (`IsBestIn`, L03); used by both (1a) and (1b) |
| reference `(p*,w*) ∈ ℝ^{K+1}₊₊` | `(pstar : Fin K → ℝ) (hpstar : ∀ k, 0 < pstar k) (wstar : ℝ) (hwstar : 0 < wstar)` | FAITHFUL | the point of interest, universally quantified over the domain of `≽*` (flag 5) |
| — (conclusion 1a) — `(p*,w*) ∈ H`, i.e. `p*·x(p*,w*) = w*` | `∑ k, pstar k * (demand pstar wstar).val k = wstar` | FAITHFUL | budget exhaustion; inner product `p·x = ∑ₖ pₖxₖ` on `ℝ` |
| — (conclusion 1b) — every `(p,w) ∈ H ∩ ℝ^{K+1}₊₊` has `(p,w) ≽* (p*,w*)` | `∀ p, (∀ k, 0 < p k) → ∀ w, 0 < w → (∑ k, p k * (demand pstar wstar).val k = w) → budgetIndirectPreference pref demand p w pstar wstar` | FAITHFUL | the supporting-hyperplane property; `H`-membership as `∑ₖ pₖ·xₖ(p*,w*) = w`; `≽*` = L06-D3; domain-restricted (flag 3) |

*Deliberately NOT imposed:* continuity / convexity of `≽`; uniqueness of demand (`huniq`) — Part 1's argument uses only monotonicity (for 1a) and `hdemand`.

**Part 2 — `roy_identity`.**

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`, `≽`, monotone, demand `x`, `hdemand` (as Part 1) | `{K}`, `(pref …)`, `(hmono …)`, `(demand …)`, `(hdemand …)` | FAITHFUL | as Part 1; load-bearing because Part 2's argument uses Part 1 (whose (1a) needs monotonicity) |
| "a differentiable (indirect) utility function `v`" — the function | `(v : (Fin K → ℝ) → ℝ → ℝ)` | FAITHFUL | the indirect utility on the parameter space, codomain `ℝ` (Lecture-2 utility concept) |
| "… differentiable …" — the gradient (its price/wealth partials) | `(gp : (Fin K → ℝ) → ℝ → (Fin K → ℝ)) (gw : (Fin K → ℝ) → ℝ → ℝ)` | FAITHFUL | `∇v = (∂v/∂p₁,…,∂v/∂p_K, ∂v/∂w)` carried as data, raw (no nonnegativity), pinned by `hgrad`; the L04-C12 `HasGradientField g` pattern (unique gradient ⇒ "for any" = "the") |
| "… differentiable …" — the elementary directional-derivative property | `(hgrad : HasIndirectGradientField v gp gw)` | FAITHFUL | Rubinstein's elementary differentiability written out (ε-δ), the L04-C12 counterpart; no Mathlib `fderiv` |
| "`≽*` are represented by … `v`" | `(hrep : ∀ p, (∀ k,0<p k) → ∀ w, 0<w → ∀ p', (∀ k,0<p' k) → ∀ w', 0<w' → (budgetIndirectPreference pref demand p w p' w' ↔ v p w ≥ v p' w'))` | FAITHFUL | the L02-D1 `Represents` shape at the raw relation `≽*` (L06-D3) and `v`, on `ℝ^{K+1}₊₊`; not bundled (would smuggle L06-C1's content) — L06-C2/C3 precedent |
| reference `(p*,w*) ∈ ℝ^{K+1}₊₊` | `(pstar …) (hpstar …) (wstar …) (hwstar …)` | FAITHFUL | the point of interest, universally quantified (flag 5) |
| *(implicit presupposition of the ratio)* `∂v/∂w(p*,w*) ≠ 0` | `(hvw : gw pstar wstar ≠ 0)` | **LEAN-ONLY** | the book's own implicit condition for writing the ratio (flag 4); changes no mathematics — the displayed equation is only well-formed when the denominator ≠ 0, and in Lean `a/0 = 0` would make it *false* wherever `∂v/∂w = 0`. **Not** determined by the setup (a representing differentiable `v` can have `∇v(p*,w*) = 0`), so a genuine side-condition, **not** laundering; the division-free `∂v/∂pₖ = −xₖ·∂v/∂w` needs it not. **Surfaced for gate (a).** |
| "for every `k`" | `(k : Fin K)` | FAITHFUL | the Claim's universal over commodities |
| — (conclusion) — `−[∂v/∂pₖ(p*,w*)]/[∂v/∂w(p*,w*)] = xₖ(p*,w*)` | `(- (gp pstar wstar k)) / (gw pstar wstar) = (demand pstar wstar).val k` | FAITHFUL | the book's displayed Roy's identity verbatim; `∂v/∂pₖ = gp p* w* k`, `∂v/∂w = gw p* w*`, `xₖ = (demand p* w*).val k` |

*Deliberately NOT imposed:* continuity / convexity of `≽`; uniqueness of demand (`huniq`) — neither is used by Part 2's argument.

- **Instances:** none, on both theorems and on `HasIndirectGradientField` — no typeclass
  on `K`, on the commodity-space carrier `↥(nonnegOrthant K)`, on the parameter space, or
  on any datum; differentiability is the elementary ε-δ gradient field, so no normed /
  inner-product structure is placed on any carrier (playbook A2, the L04/L05 convention).
  Every datum and clause is an explicit parameter; all statements are `Prop`-valued.
- **Laundering:** none. Part 1's (1a)/(1b) and Part 2's ratio all sit entirely in the
  conclusion. `hmono`/`hdemand` are the book's own "demand derived from maximizing a
  monotone `≽`"; `gp`/`gw`/`hgrad`/`hrep` are the book's "differentiable `v` representing
  `≽*`" (the gradient pinned by `hgrad`, unique, so not an extra free input — the audited
  L04-C12 pattern). `hvw` is a genuine presupposition (LEAN-ONLY, above), not a
  result-in-disguise: the book does not prove `∂v/∂w ≠ 0`, and it is not determined by the
  setup.
- **Verdict:** every row FAITHFUL except one **LEAN-ONLY** — `hvw : ∂v/∂w(p*,w*) ≠ 0`, the
  book's own implicit presupposition of the ratio (reason above; **surfaced for gate (a)**).
  **No DRIFT.** The delegated calls — "tangent" as supporting hyperplane, the elementary
  gradient field (not Mathlib `fderiv`), the ratio-with-presupposition form, the raw-`≽*`
  representation, and the monotonicity-only footprint — are resolved and surfaced (Modeling
  bullets + per-part "Deliberately NOT imposed" + code docstrings), not silent. The sniff
  test (a concrete `K = 1` model: `≽` from `u(x)=x₀`, demand `w/p₀`, `v(p,w)=w/p₀`,
  `gp=−w/p₀²`, `gw=1/p₀`) exhibits every hypothesis of both theorems jointly satisfiable,
  with `∂v/∂w = 1/p₀ ≠ 0`, and both conclusions holding on it (Part 2's ratio
  `−(−w/p₀²)/(1/p₀) = w/p₀ = x₁`) — neither vacuous nor false; the ratio's sign/form and the
  necessity of `hvw` mechanically confirmed in a scratch file.

---

### `L06-C5` — `Rubinstein.Lecture06.maxDistance_eq_iff_isLeast_time`

- **Book:** Lecture 6 "More Economic Agents", Part II, § "A Dual Consumer",
  subsection *A "Prime and Dual" Turtle*, printed p. 86 (PDF p. 96); unlabelled but
  fully-proven running-text proposition — the book gives it no
  Definition/Claim/Lemma/Theorem header ("Let `M(t)` be the maximal distance the
  turtle can travel in time `t` and assume that `M` is strictly increasing and
  continuous. Then, the statement '… max distance … in `t*` … is `x*`' is
  equivalent to the statement 'the minimal time … to travel … `x*` is `t*`'"). ·
  **Type:** Theorem (unlabelled, proven in full in the text). · **Statement:** for a
  strictly increasing, continuous distance-versus-time function `M`, "the maximal
  distance travellable in time `t` is `x`" is equivalent to "the minimal time to
  travel distance `x` is `t`".
- **Modeling:** domain of `M` taken to be `ℝ` (not the physical `[0, ∞)`) — the
  resolution of the boundary subtlety that makes the naive universal equivalence
  *false* on `[0, ∞)`; on `ℝ` it holds for all `(t, x)` under exactly the book's two
  hypotheses, no added range/interiority condition. "Minimal time to travel `x`" =
  `IsLeast {s | x ≤ M s} t` (the book's gloss "cover `x` in time `s`" ⟺ `M s ≥ x`).
  Full rationale in the file docstring (`Lecture06/PrimeDualTurtle.lean`, § "The
  'Prime and Dual' Turtle" → "Modeling decisions").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| "Let `M(t)` be the maximal distance the turtle can travel in time `t`" — a real-valued function of a real time argument, no further structure | `(M : ℝ → ℝ)` | FAITHFUL | the object studied; domain `ℝ` is the ambient type (see Domain decision below), not a premise on the caller |
| "`M` is strictly increasing" | `(hmono : StrictMono M)` | FAITHFUL | the book's first explicit hypothesis (its "hidden assumption (a)"); powers the (1) ⟹ (2) direction |
| "`M` is … continuous" | `(hcont : Continuous M)` | FAITHFUL | the book's second explicit hypothesis (its "hidden assumption (b)"); powers the (2) ⟹ (1) direction |
| the time `t*` and distance `x*` the two statements speak of ("in `t*` units of time is `x*`") | `(t x : ℝ)` | FAITHFUL | the universally-quantified variables of the equivalence; the book asserts it for generic `t*, x*` |
| — (conclusion) — equivalence of statement (1) "max distance in `t` is `x`" and statement (2) "min time to travel `x` is `t`" | `M t = x ↔ IsLeast {s : ℝ \| x ≤ M s} t` | FAITHFUL | the biconditional to be proven; **both** book statements sit in the conclusion — `M t = x` on the left, `IsLeast {s \| x ≤ M s} t` (= `x ≤ M t ∧ ∀ s, x ≤ M s → t ≤ s`) on the right; neither is a premise |

- **Instances:** none. (`M` lives on the concrete type `ℝ`; no typeclass instance
  constraint is imposed on an abstract carrier — no `[Fintype]` / `[LinearOrder]` /
  `[DecidableEq]` / … added.)
- **Domain decision (surfaced for gate (a)):** modeling `M : ℝ → ℝ` rather than the
  physical `[0, ∞)` resolves the extractor's flag **F2** — the naive universal
  biconditional is *false* on `[0, ∞)` (e.g. `M t = t + 5`, `x = 3`: the least
  *nonnegative* sufficient time is the boundary `0`, where `M 0 = 5 ≠ 3`), because
  the book's continuity argument tacitly needs a time to the left of `t*`. `ℝ`
  supplies that room, so the book's proof holds verbatim and the equivalence needs
  **no** extra `x ∈ range M` / interiority premise. This is the ambient type, not a
  hypothesis; it adds nothing to the book's stated assumptions (and, versus the
  `[0,∞) + x ∈ range M` alternative, *removes* a premise). Extractor flags **F1**
  (domain unstated → `ℝ`), **F3** (`M 0 = 0` unstated → not needed, never assumed),
  **F4** ("minimal time" → `IsLeast`, presupposing no prior existence) resolved on
  record.
- **Deliberately NOT imposed** (adding any would strengthen — CLAUDE.md §2.5): no
  `x ∈ Set.range M` / achievability premise; no `M 0 = 0`; no interiority of `t`; no
  strengthening of `StrictMono` (e.g. to an order iso) or of `Continuous`; no
  differentiability; no bound on `M`. Only the book's two hypotheses.
- **Laundering:** none. Both book statements are in the conclusion (the two sides of
  the `↔`); in particular "the turtle covers `x` in time `t`" (`x ≤ M t`) is *not* a
  premise — it lives inside the RHS `IsLeast`. No result is disguised as a
  hypothesis.
- **Verdict:** every row FAITHFUL; no LEAN-ONLY, no DRIFT. The one non-trivial call
  — domain `= ℝ` — is a faithful modeling choice (the ambient type, not a premise)
  that realizes the book's *true* intended equivalence, surfaced above for gate (a).

---

### `L06-D4` — `Rubinstein.Lecture06.demand`

- **Book:** Lecture 6 "More Economic Agents", Part II "A Dual Consumer", §
  "The Prime Consumer", printed p. 87 (PDF p. 97); inline unlabelled definition in
  running text ("We refer to the problem of choosing a `≽`-best bundle from the set
  `{x | p·x ≤ w}` as the consumer's prime problem and denote it by `P(p, w)`. The
  problem has a solution and when the solution is unique, we denote it by
  `x(p, w)`."). · **Type:** Definition. · **Statement:** given a preference relation
  `≽` on the commodity space `X = ℝ^K₊`, a price vector `p` and wealth `w` for which
  the *prime problem* `P(p, w)` — choosing a `≽`-best bundle from the budget set
  `B(p, w) = {x | p·x ≤ w}` — has a **unique** solution, the *demand* `x(p, w)` is
  that unique `≽`-best bundle.
- **Modeling:** the prime problem `P(p, w)` reuses Lecture 5's consumer problem —
  budget set = `budgetSet p w` (`L05-C1`), "solution to `P(p, w)`" = `≽`-best bundle
  of `B(p, w)` = `pref.IsBestIn (budgetSet p w)` (Lecture 3, reused; no new
  predicate, as in `ConsumerProblem.lean`). The demand `x(p, w)` = `demand`, the
  unique `≽`-best bundle **choice-extracted** from an `∃!` well-definedness datum
  `hwd` (playbook A6; structurally the `L06-D2` `indirectUtility` / `L06-D1`
  `indirectPreference` pattern). Two unregistered basic properties (§2.8) —
  `demand_isBestIn` (solves `P(p, w)`), `demand_unique` (uniqueness) — pin the
  definiendum. New concept file `Lecture06/PrimeDualConsumer.lean` (the Part-II
  prime/dual *consumer* cluster; the pure-analysis `PrimeDualTurtle.lean` keeps its
  project-import-free profile). Full rationale in the file docstring
  (`Lecture06/PrimeDualConsumer.lean`, § "The Prime Consumer").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` commodities — the ambient dimension of the bundle space `X = ℝ^K₊` | `{K : ℕ}` (implicit param), no typeclass | FAITHFUL | number of commodities; left **free** (no `K ≥ 1`), matching L04-D1 / L05-C1 / L06-D3 — at `K = 0` the one-point carrier still admits a unique best, a faithful degenerate case that *contains* the book's `K ≥ 1` content; nothing added |
| "a consumer who possesses a preference relation `≽`" on the bundle space `X = ℝ^K₊` | `(pref : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the book's plain preference relation (L01-D2: reflexive, complete-on-distinct, transitive) on the commodity space `X = ℝ^K₊` (`nonnegOrthant K`, L04-D1 — the standing carrier, extractor Flag 4); **not** strengthened to an order / antisymmetric; the consumer's *classical assumptions* on `≽` are **not** bundled here (see "Deliberately NOT imposed") |
| "Given the price vector `p`" | `(p : Fin K → ℝ)` | FAITHFUL | the price vector; totalized over all `p` — the standing `p ≫ 0` is left implicit (extractor Flag 3) and **not** filled in, carried by whoever discharges `hwd` (the `budgetSet` precedent, playbook A5) |
| "initial wealth `w`" | `(w : ℝ)` | FAITHFUL | the wealth; totalized over all `w` — the standing `w > 0` is left implicit (Flag 3) and **not** filled in |
| "The problem has a solution and when the solution is unique" — the prime problem `P(p, w)` = choosing a `≽`-best bundle of `B(p, w)` has a solution (existence, *asserted*) that is unique (the condition under which `x(p, w)` is denoted) | `(hwd : ∃! x, pref.IsBestIn (budgetSet p w) x)` | FAITHFUL | the well-definedness datum under which the notation `x(p, w)` is defined — existence (the book's asserted "has a solution"; under continuity provable as `L05-C1`, `exists_isBestIn_budgetSet_of_isContinuous` — **not** a new proof obligation folded in, extractor Flags 1/2) **together with** uniqueness (the book's "when the solution is unique"); a genuine denotation premise for a choice-extracted definition (playbook A6; the exact `∃!` shape of L06-D1/L06-D2's `hwd`), **not** determined by the def's own setup (an arbitrary `≽` need have no unique best in `B(p, w)`), so not laundering; `IsBestIn (budgetSet p w)` reuses Lecture 5's consumer-problem solution notion verbatim |
| — (definiendum) — "when the solution is unique, we denote it by `x(p, w)`" — that unique solution of `P(p, w)` | `... : ↥(nonnegOrthant K) := hwd.exists.choose` | FAITHFUL | the constructed bundle — the unique `≽`-best bundle of `B(p, w)`, extracted from `hwd` by `Classical.choice`; a Definition has no conclusion to launder; its basic properties `demand_isBestIn` / `demand_unique` (unregistered, §2.8) witness `x(p, w)`'s two defining clauses (it solves `P(p, w)`; every solution equals it) |

- **Instances:** none. (No typeclass on `K` or on the commodity-space carrier
  `↥(nonnegOrthant K)`; `demand` is bundle-valued and reads the solution through
  `hwd.exists.choose`, which uses `Classical.choice` — hence the `noncomputable`
  marker, a use of the classical axiom, **not** a typeclass on the carrier, exactly
  as `L06-D2` `indirectUtility`.)
- **Deliberately NOT imposed in the definition** (adding any would silently
  strengthen — CLAUDE.md §2.5, §7 red line 4; the `L06-D2` / `L06-D3` treatment): the
  consumer's **classical assumptions** on `≽` — *monotonicity* (the **weak**
  `IsMonotone`, L04-D2, extractor Flag 5), *continuity* (`IsContinuous`, L04-D4),
  *strict convexity* (`IsStrictlyConvex`, L04-D8). The construction references only
  `hwd`; the classical assumptions are the standing description that *discharges*
  `hwd` (continuity ⇒ existence, `L05-C1`; strict convexity ⇒ uniqueness, `L05-C2`
  part 2, `eq_of_isBestIn_budgetSet_of_isStrictlyConvex`), so their absence from the
  *definition of `x(p, w)`* is a faithful generalization that *contains* the book's
  case, not a dropped requirement — imposing them would over-restrict where the
  demand is defined and make `hwd` redundant. Also not imposed: `p ≫ 0` / `w > 0`
  (Flag 3, carried by whoever supplies `hwd`), `K ≥ 1`, nonemptiness, finiteness,
  decidability.
- **Laundering:** none to launder — a Definition has no conclusion. `hwd` is the
  book's own "has a solution and when the solution is unique" — a genuine external
  well-definedness input (the caller must exhibit it; it is what makes `x(p, w)` a
  well-defined bundle), not a result disguised as a premise. Existence — the
  existence half of `hwd` — is *asserted* by the book and separately provable as
  `L05-C1`; it is neither re-proven nor smuggled in here. The prime problem's
  solution notion is the reused `IsBestIn (budgetSet p w)`, carrying no new content.
- **Verdict:** every row FAITHFUL; no LEAN-ONLY, no DRIFT. Extractor flags resolved
  on record: F1 (existence asserted / uniqueness the condition) and F2 (existence
  asserted, = `L05-C1`, not an obligation of this Definition) in the `hwd` row and
  the Laundering line; F3 (`p ≫ 0` / `w ≥ 0` implicit) in the `p` / `w` rows and
  "Deliberately NOT imposed"; F4 (carrier `= ℝ^K₊`) in the `pref` row; F5
  ("monotonicity" = weak) in "Deliberately NOT imposed".

---

### `L06-D5` — `Rubinstein.Lecture06.hicksianDemand`

- **Lean names** (the book's inline three-object bundle — the dual problem `D(p, z)`,
  the Hicksian demand `h(p, z)`, the expenditure function `e(p, z)` — rendered as three
  top-level declarations; the principal one is the Hicksian demand):
  - `IsDualSolution` — "`x` solves the dual problem `D(p, z)`" (the cost-minimizer
    predicate; the rendering of the *problem* `D(p, z)`, the cost-minimizing dual of
    the prime problem's reused `pref.IsBestIn (budgetSet p w)`).
  - `hicksianDemand` — `h(p, z)`, the unique dual solution (the principal declaration).
  - `expenditure` — `e(p, z) = p·h(p, z)`, the value of the dual problem.
  - *Basic properties (unregistered, §2.8):* `hicksianDemand_isDualSolution` (it solves
    `D(p, z)`), `hicksianDemand_unique` (every dual solution equals it).
- **Book:** Lecture 6 "More Economic Agents", Part II "A Dual Consumer", § "The Dual
  Consumer", printed p. 87 (PDF p. 97); inline unlabelled definition in running text
  ("We refer to the problem of `min_x {p·x | x ≽ z}` as the dual problem and denote it
  by `D(p, z)`. Assuming that a solution exists and is unique (which occurs, for
  example, when preferences are strictly convex and continuous), we denote the solution
  as `h(p, z)` and refer to it as the Hicksian demand function. The function
  `e(p, z) = p·h(p, z)` is called the expenditure function."). · **Type:** Definition
  (bundle of three defined objects). · **Statement:** given a preference relation `≽` on
  the commodity space `X = ℝ^K₊`, a price vector `p`, and a target bundle `z`, the *dual
  problem* `D(p, z)` is to minimize cost `p·x` over the bundles `x ≽ z`; its solution,
  when it exists and is unique, is the *Hicksian demand* `h(p, z)`, and the value of that
  minimal cost is the *expenditure function* `e(p, z) = p·h(p, z)`.
- **Modeling:** dual companion of the prime consumer `L06-D4`. The dual problem's
  feasible set `{x | x ≽ z}` = the reused **upper contour set** `pref.upperContour z`
  (PS2 Def C3); `p·x = ∑ₖ pₖxₖ` written out (the `budgetSet` idiom, `L05-C1`). "`x` solves
  `D(p, z)`" = `IsDualSolution pref p z x` (`x` feasible ∧ cost-minimal), the
  cost-minimizing dual of `pref.IsBestIn (budgetSet p w)` — a first-class explicit
  cost-minimizer predicate (order on the cost `ℝ`, not the carrier — so **not** Mathlib's
  carrier-typeclass `IsLeast` / `Minimal`; playbook A2/A3, the `IsMinimalIn` precedent).
  `h(p, z)` = `hicksianDemand`, the unique dual solution choice-extracted from an `∃!`
  well-definedness datum `hwd` (the exact `L06-D4` `demand` pattern, playbook A6);
  `e(p, z)` = `expenditure` = `∑ₖ pₖ·hₖ(p, z)`. Full rationale in the code section
  docstring (`Lecture06/PrimeDualConsumer.lean`, § "The Dual Consumer").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` commodities — the ambient dimension of the bundle space `X = ℝ^K₊` | `{K : ℕ}` (implicit param), no typeclass | FAITHFUL | number of commodities; left **free** (no `K ≥ 1`), matching L04-D1 / L05-C1 / L06-D4 — at `K = 0` the one-point carrier still admits a unique cost-minimizer, a faithful degenerate case that *contains* the book's `K ≥ 1` content; nothing added |
| "a consumer who possesses a preference relation `≽`" on the bundle space `X = ℝ^K₊` | `(pref : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the book's plain preference relation (L01-D2: reflexive, complete-on-distinct, transitive) on `X = ℝ^K₊` (`nonnegOrthant K`, L04-D1); **not** strengthened to an order / antisymmetric; the classical assumptions on `≽` are **not** bundled here (see "Deliberately NOT imposed") |
| "given a price vector `p`" | `(p : Fin K → ℝ)` | FAITHFUL | the price vector; totalized over all `p` — the standing `p ≫ 0` is left implicit (extractor Flag 2) and **not** filled in, carried by whoever discharges `hwd` (the `budgetSet` precedent, playbook A5) |
| "has in mind a bundle `z`" — the target bundle | `(z : ↥(nonnegOrthant K))` | FAITHFUL | the reference bundle in `X = ℝ^K₊`; the feasible set of `D(p, z)` is the upper contour set `{x \| x ≽ z}` = `pref.upperContour z` |
| the candidate bundle `x` a dual solution is asserted of (`IsDualSolution` only) | `(x : ↥(nonnegOrthant K))` | FAITHFUL | the argument of the solution predicate — the bundle claimed to solve `D(p, z)`; a bundle in `X = ℝ^K₊` |
| "Assuming that a solution exists and is unique" — the dual problem `D(p, z)` = minimize `p·x` over `{x \| x ≽ z}` has a solution (existence, asserted) that is unique (`hicksianDemand` / `expenditure` only) | `(hwd : ∃! x, IsDualSolution pref p z x)` | FAITHFUL | the well-definedness datum under which the notation `h(p, z)` (hence `e(p, z)`) is defined — existence (the book's "a solution exists"; genuine, not vacuous — the feasible set contains `z` itself, `z ≽ z` by reflexivity, extractor Flag 5) **together with** uniqueness (the book's "and is unique"); a genuine denotation premise for a choice-extracted definition (playbook A6; the exact `∃!` shape of L06-D4's `hwd`), **not** determined by the def's own setup (an arbitrary `≽` need have no unique cheapest `≽`-`z` bundle), so **not** laundering |
| — (definiendum 1: `D(p, z)`) — "the problem of `min_x {p·x \| x ≽ z}`" | `IsDualSolution pref p z x : Prop := x ∈ pref.upperContour z ∧ ∀ y ∈ pref.upperContour z, (∑ k, p k * x.val k) ≤ (∑ k, p k * y.val k)` | FAITHFUL | the solution notion for `D(p, z)`: `x` feasible (`x ≽ z`, via the reused upper contour set) and cost-minimal among feasible bundles; `p·x = ∑ₖ pₖxₖ` written out; the cost order on `ℝ`, no carrier typeclass; a Definition has no conclusion to launder |
| — (definiendum 2: `h(p, z)`) — "we denote the solution as `h(p, z)` … the Hicksian demand function" | `hicksianDemand pref p z hwd : ↥(nonnegOrthant K) := hwd.exists.choose` | FAITHFUL | the constructed bundle — the unique dual solution extracted from `hwd` by `Classical.choice`; basic properties `hicksianDemand_isDualSolution` / `hicksianDemand_unique` (unregistered, §2.8) witness its two defining clauses (it solves `D(p, z)`; every solution equals it) |
| — (definiendum 3: `e(p, z)`) — "`e(p, z) = p·h(p, z)` … the expenditure function" | `expenditure pref p z hwd : ℝ := ∑ k, p k * (hicksianDemand pref p z hwd).val k` | FAITHFUL | the value of the dual problem — the cost `p·h(p, z) = ∑ₖ pₖ·hₖ(p, z)` of the Hicksian bundle; defined wherever `h(p, z)` is (same `hwd`); a Definition has no conclusion to launder |

- **Instances:** none. (No typeclass on `K` or on the commodity-space carrier
  `↥(nonnegOrthant K)`; `IsDualSolution` is `Prop`-valued — no marker; `hicksianDemand` and
  `expenditure` read the solution through `hwd.exists.choose`, which uses
  `Classical.choice` — hence the `noncomputable` marker, a use of the classical axiom,
  **not** a typeclass on the carrier, exactly as `L06-D4` `demand`.)
- **Deliberately NOT imposed in the definitions** (adding any would silently strengthen —
  CLAUDE.md §2.5, §7 red line 4; the `L06-D4` / `L06-D2` / `L06-D3` treatment): the
  consumer's **classical assumptions** on `≽` — *monotonicity* (the **weak** `IsMonotone`,
  L04-D2, extractor Flag 5), *continuity* (`IsContinuous`, L04-D4), *strict convexity*
  (`IsStrictlyConvex`, L04-D8). The construction references only `hwd`; the classical
  assumptions are the standing description that *discharges* it (strict convexity +
  continuity ⇒ `∃!` — the book's own "which occurs, for example, when preferences are
  strictly convex and continuous"), so their absence from the *definitions* is a faithful
  generalization that *contains* the book's case, not a dropped requirement — imposing them
  would over-restrict where `h`/`e` are defined and make `hwd` redundant. In particular
  **monotonicity is a standing assumption not consumed by the definitional content**
  (extractor Flag 3): only `∃!` is what defining `h`/`e` relies on. Also not imposed:
  `p ≫ 0` (Flag 2, carried by whoever supplies `hwd`), `K ≥ 1`, nonemptiness, finiteness,
  decidability.
- **Laundering:** none to launder — a Definition has no conclusion. `hwd` is the book's own
  "a solution exists and is unique" — a genuine external well-definedness input (the caller
  must exhibit it; it is what makes `h(p, z)` a well-defined bundle), not a result disguised
  as a premise. Existence — the existence half of `hwd` — is *asserted* by the book (and is
  genuine: the feasible set `{x | x ≽ z}` contains `z`, `z ≽ z` by reflexivity, Flag 5);
  it is neither re-proven nor smuggled in here. The later Claim's (p. 88) scalar-valued
  "solution to `D(p, x*)`" (the minimal-expenditure value) is a *separate* item and is not
  conflated with the argmin bundle `h(p, z)` here (Flag 4).
- **Verdict:** every row FAITHFUL; no LEAN-ONLY, no DRIFT. Extractor flags resolved on
  record: F1 (existence asserted, genuine via `z ≽ z`; uniqueness the condition) in the
  `hwd` row and the Laundering line; F2 (`p ≫ 0` implicit → totalized) in the `p` row and
  "Deliberately NOT imposed"; F3 (monotonicity not consumed by the definition) in
  "Deliberately NOT imposed"; F4 ("solution" = argmin bundle here, not the later Claim's
  scalar) in the Laundering line; F5 (feasible set never empty, `z ≽ z`) in the `hwd` row.
  The sniff test (a concrete `K = 1` "more is better" model, `p = (1)`, `z = (1)`) exhibits
  `hwd : ∃! x, IsDualSolution pref p z x` genuinely holding — so `hicksianDemand` /
  `expenditure` are instantiable, not vacuous — and `IsDualSolution` discriminating (a
  strictly-costlier feasible bundle `(2)` is *not* a dual solution): neither vacuous nor
  degenerate.

---

### `L06-C6` — `Rubinstein.Lecture06.hicksianDemand_scale_invariant` (+ 10 more)

- **Lean names** (the book's six numbered properties of `h(p, z)` and `e(p, z)`,
  rendered as eleven top-level theorems — property 1 split into its two equations,
  property 2 into the four assertions its proof establishes, property 4 into its
  `h`- and `e`-parts):
  - **(1h)** `hicksianDemand_scale_invariant` — `h(p, z) = h(λp, z)`.
  - **(1e)** `expenditure_scale_linear` — `e(λp, z) = λe(p, z)`.
  - **(2a)** `expenditure_le_cost_hicksianDemand` — `p·h(p′, z) ≥ p·h(p, z)` for every `p, p′`.
  - **(2b)** `hicksianDemand_law_of_demand` — `(p′ − p)·(h(p′, z) − h(p, z)) ≤ 0` (the weak law of demand for the compensated demand function; the fact the book's p. 92 cites).
  - **(2c)** `hicksianDemand_coord_le_of_price_increase` — a single-price rise `ε > 0` at coordinate `k` weakly lowers `hₖ`.
  - **(2d)** `expenditure_le_of_price_le` — `p′ ≥ p` componentwise ⇒ `e(p′, z) ≥ e(p, z)`.
  - **(3)** `hicksianDemand_indiff` — `h(p, z) ∼ z`.
  - **(4h)** `hicksianDemand_continuous_of_isContinuous` — `h` is (jointly) continuous.
  - **(4e)** `expenditure_continuous_of_isContinuous` — `e` is (jointly) continuous.
  - **(5)** `expenditure_concave` — `e(·, z)` is concave in `p`.
  - **(6)** `expenditure_hyperplane_supporting` — the Dual of Roy's Identity.
- **Book:** Lecture 6 "More Economic Agents", Part II "A Dual Consumer", § "The Dual
  Consumer", printed pp. 87–88 (PDF pp. 97–98); an inline **numbered list of six
  properties** ("Following are some properties of the Hicksian demand function and
  the expenditure function"), properties 1, 2, 3, 5, 6 argued in running text,
  property 4 asserted with "(verify!)" and no proof. · **Type:** Claim(s)
  (unlabelled). · **Statement:** under the section's standing setup — `≽` a
  preference relation on `X = ℝ^K₊` satisfying the classical assumptions
  (monotonicity, continuity, strict convexity), and the dual problem `D(p, z)`
  assumed to have a unique solution `h(p, z)` with `e(p, z) = p·h(p, z)` (L06-D5) —
  the six properties above hold, with prices ranging over the standing `ℝ^K₊₊`.
- **Modeling** (delegated/flagged calls resolved and surfaced for gate (a); full
  rationale in the code section docstring, `Lecture06/HicksianProperties.lean`,
  § "Properties of the Hicksian demand function and the expenditure function"):
  1. **The properties are stated about the registered `hicksianDemand` /
     `expenditure` (L06-D5)** — the objects the book defines the sentence before the
     list — with the book's standing well-definedness (H6, "Assuming that a solution
     exists and is unique", applying to every `(p, z)` under consideration) carried
     as an `∃!` `hwd` per dual problem each statement mentions: per-point `hwd`s for
     the finitely many prices of properties 1/2/3/5, a `hwd` universally quantified
     over the positive-price (and, for 4, bundle) domain where the property itself
     ranges over all prices (4, 6). The playbook-A6 `∃!` shape of L06-D4/D5.
  2. **Load-bearing subset of the classical assumptions per property (extractor
     ambiguity A1), the gate-approved L06-C4 treatment:** none on 1/2a–2d/5/6 (their
     book arguments use only the definition of `h`: feasibility + minimality +
     uniqueness, all supplied by `hwd`); monotonicity + continuity on 3 and on 4.
     **Strict convexity is carried nowhere** — its role (uniqueness of the dual
     solution) is exactly `hwd`'s uniqueness half, the book's own parenthetical
     marking it a *sufficient condition* for the standing assumption (the same
     resolution as L06-C4's `huniq`). Because strict convexity is never carried,
     no carried `hwd` is derivable from the carried assumptions — each is a genuine
     external input.
  3. **Property 2 = the four assertions of its book proof, all weak (extractor
     A3):** the headline "decreasing in `pₖ` / increasing in `pₖ`" is delivered by
     the proof as the weak (2c)/(2d) with the intermediate universal facts (2a)/(2b)
     — each its own theorem so each hypothesis footprint stays visible; (2a)/(2d)
     write `p·h(p, z)` as `expenditure` (its L06-D5 defining equation, the book's
     own `e(p, z) = p·h(p, z)`).
  4. **Property 3 carries monotonicity in addition to the proof's cited continuity
     (extractor A6):** the book's one-line proof asserts a cheaper
     still-at-least-as-good bundle near `h(p, z)`; that construction needs
     `p·h(p, z) > 0`, and monotonicity (standing H3) rules out the `h = 0` corner.
     Without it the property is **false** (K = 1, continuous decreasing `u(x) = −x`,
     `z = 1`, `p = 1`: upper contour `[0, 1]`, unique cheapest point `h = 0 ≻ z`).
     Both assumptions are the book's standing setup; nothing beyond the book added.
  5. **Property 4 (extractor A4, risk R5):** stated here (it is part of the book's
     list) as **joint** continuity in `(p, z)` — the L05-C7 reading of the
     unspecified variables — in the explicit Euclidean ε–δ idiom; the book itself
     gives no proof ("verify!")
     (monotonicity is genuinely load-bearing — a continuous weakly-monotone
     preference with an indifference plateau makes `h` jump).
  6. **Property 6 "tangent" = through-point + global weak domination (extractor
     A7):** exactly the book's (i) `(p*, e(p*, z)) ∈ H` and (ii)
     `p·h(p*, z) ≥ p·h(p, z)` for all `p`, with `H`'s membership condition unfolded
     — the L06-CL1 `roy_hyperplane_supporting` rendering; no differentiability.
     Conjunct (i) holds by `e`'s defining equation (the book's "immediate" fact);
     conjunct (ii)'s right side is `expenditure pref p z …` (= `p·h(p, z)`).
  7. **Standing price domain (H4) carried explicitly:** every quantified price
     vector has `∀ k, 0 < p k` (the L06-C4 claims convention, vs. L06-D5's
     totalized definitions); entailed positivity (`λp`, the bumped `p′` of 2c, the
     combination of 5) is never premised. Inferred scalar ranges: `λ > 0` in
     property 1 (extractor A2) and `λ ∈ [0, 1]` in property 5 (extractor A5),
     carried explicitly and flagged.

**(1h) `hicksianDemand_scale_invariant` — `h(p, z) = h(λp, z)`.**

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` commodities (standing H1: `X = ℝ^K₊`) | `{K : ℕ}`, no typeclass | FAITHFUL | left free (no `K ≥ 1`), matching L04/L05/L06 siblings; `K = 0` a faithful degenerate case |
| standing H2: "a preference relation `≽`" on `X = ℝ^K₊` | `(pref : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | plain L01-D2 preference on the standing carrier (`nonnegOrthant`, L04-D1); not strengthened |
| standing H5: the reference bundle `z` (no restriction) | `(z : ↥(nonnegOrthant K))` | FAITHFUL | a bundle in `X`; nothing imposed |
| standing H4: `p` a (strictly positive) price vector | `(p : Fin K → ℝ) (hp : ∀ k, 0 < p k)` | FAITHFUL | the standing `ℝ^K₊₊` domain, carried explicitly (Modeling 7) |
| "λ" — unquantified in the book; inferred `λ > 0` (extractor A2) | `(lam : ℝ) (hlam : 0 < lam)` | FAITHFUL | **[FLAGGED — inferred range, gate (a)]** required for the book's own justification ("minimizes `λpx` iff minimizes `px`") and for `λp` to remain a price vector; the exactly-parallel Part-I property 1 (p. 83) writes `λ > 0` explicitly |
| standing H6 at `(p, z)`: "Assuming that a solution exists and is unique" | `(hwd : ∃! x, IsDualSolution pref p z x)` | FAITHFUL | the book's standing well-definedness at the dual problem the equation mentions — the exact L06-D5 shape; a genuine external input (uniqueness is not derivable from anything carried) |
| standing H6 at `(λp, z)` | `(hwdlam : ∃! x, IsDualSolution pref (fun k => lam * p k) z x)` | FAITHFUL | H6 at the scaled problem, needed for the statement to *name* `h(λp, z)`; equivalent to `hwd` (the book's own inline argument), so it adds no strength — carried, not derived, and surfaced here |
| — (conclusion) — `h(p, z) = h(λp, z)` | `hicksianDemand pref p z hwd = hicksianDemand pref (fun k => lam * p k) z hwdlam` | FAITHFUL | the book's first equation in its printed orientation; `λp`'s positivity entailed, not premised |

**(1e) `expenditure_scale_linear` — `e(λp, z) = λe(p, z)`.**

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`, `≽`, `z`, `p`, `λ`, H6 at `(p, z)` and `(λp, z)` | as (1h) | FAITHFUL | identical hypothesis set (the book states both equations as one property) |
| — (conclusion) — `e(λp, z) = λ·e(p, z)` | `expenditure pref (fun k => lam * p k) z hwdlam = lam * expenditure pref p z hwd` | FAITHFUL | the book's second equation verbatim |

**(2a) `expenditure_le_cost_hicksianDemand` — `p·h(p′, z) ≥ p·h(p, z)`.**

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`, `≽`, `z` | as (1h) | FAITHFUL | — |
| standing H4: the two price vectors `p, p′` ("for every `p′`") | `(p : Fin K → ℝ) (hp : ∀ k, 0 < p k) (p' : Fin K → ℝ) (hp' : ∀ k, 0 < p' k)` | FAITHFUL | both universally quantified over the standing `ℝ^K₊₊` |
| standing H6 at `(p, z)` and `(p′, z)` | `(hwd : ∃! x, IsDualSolution pref p z x)` `(hwd' : ∃! x, IsDualSolution pref p' z x)` | FAITHFUL | the standing well-definedness at the two dual problems mentioned |
| — (conclusion) — `p·h(p′, z) ≥ p·h(p, z)` | `expenditure pref p z hwd ≤ ∑ k, p k * (hicksianDemand pref p' z hwd').val k` | FAITHFUL | the book's inequality; the small side written as `expenditure` = its defining sum `∑ₖ pₖ·hₖ(p, z)` (the book's own `e(p, z) = p·h(p, z)`, a definitional identity — Modeling 3) |

**(2b) `hicksianDemand_law_of_demand` — `(p′ − p)·(h(p′, z) − h(p, z)) ≤ 0`.**

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`, `≽`, `z`, `p`/`p′` positive, H6 at both | as (2a) | FAITHFUL | identical hypothesis set |
| — (conclusion) — `(p′ − p)·(h(p′, z) − h(p, z)) ≤ 0` | `∑ k, (p' k - p k) * ((hicksianDemand pref p' z hwd').val k - (hicksianDemand pref p z hwd).val k) ≤ 0` | FAITHFUL | **weak** `≤ 0`, no distinctness — the assertion the book proves (extractor A3); distinct from the strict L05-C10 `compensated_law_of_demand` (different hypotheses, different inequality) |

**(2c) `hicksianDemand_coord_le_of_price_increase` — a single-price rise weakly lowers `hₖ`.**

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`, `≽`, `z`, `p` positive | as (1h) | FAITHFUL | — |
| the perturbed price vector `p′` | `(p' : Fin K → ℝ)` | FAITHFUL | the book's `p′`; its positivity is **entailed** (from `hp`, `hε`, and the two pinning equations), not premised |
| "Letting `(p′ − p) = (0, …, ε, …, 0)` (with `ε > 0`)" | `(k : Fin K) (ε : ℝ) (hε : 0 < ε) (hpk : p' k = p k + ε) (hpj : ∀ j, j ≠ k → p' j = p j)` | FAITHFUL | the book's single-coordinate difference vector, spelled coordinatewise (`k` the bumped commodity, all other prices equal) |
| standing H6 at `(p, z)` and `(p′, z)` | `(hwd …) (hwd' …)` | FAITHFUL | as (2a) |
| — (conclusion) — `hₖ(p′, z) − hₖ(p, z) ≤ 0` | `(hicksianDemand pref p' z hwd').val k ≤ (hicksianDemand pref p z hwd).val k` | FAITHFUL | **weak** — the proof-borne reading of the headline "decreasing in `pₖ`" (extractor A3) |

**(2d) `expenditure_le_of_price_le` — componentwise price rise weakly raises `e`.**

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`, `≽`, `z`, `p`/`p′` positive, H6 at both | as (2a) | FAITHFUL | — |
| "if `p′ₖ ≥ pₖ` for all `k`" | `(hle : ∀ k, p k ≤ p' k)` | FAITHFUL | the componentwise order, spelled `∀ k` (the L06-C4 (2a) idiom) |
| — (conclusion) — `e(p′, z) ≥ e(p, z)` | `expenditure pref p z hwd ≤ expenditure pref p' z hwd'` | FAITHFUL | **weak** — the proof-borne reading of "increasing in `pₖ`" (extractor A3; the single-coordinate rise is the special case) |

**(3) `hicksianDemand_indiff` — `h(p, z) ∼ z`.**

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`, `≽` | as (1h) | FAITHFUL | — |
| standing H3: "monotonicity" | `(hmono : pref.IsMonotone)` | FAITHFUL | **[FLAGGED for gate (a) — extractor A6]** the book's one-line proof names only continuity, but its "cheaper bundle … near `h(p, z)`" step needs `p·h(p, z) > 0`; monotonicity (standing H3, the weak L04-D2 sense) rules out the `h = 0` corner. Load-bearing: without it the property is **false** (K = 1, continuous decreasing `u(x) = −x`, `z = 1`: `h = 0 ≻ z`). A standing book assumption, not an addition |
| standing H3: "continuity" (the proof's cited tool) | `(hcont : pref.IsContinuous)` | FAITHFUL | the book's explicit "by continuity" (L04-D4); load-bearing (a monotone discontinuous preference has `h ≻ z`: `u = x₁ + x₂ + 10·[x₁ ≥ 1]`, `z = (0,3)`, `p = (1,1)` gives `h = (1,0) ≻ z`) |
| `z`, `p` positive, standing H6 at `(p, z)` | as (1h) | FAITHFUL | — |
| — (conclusion) — `h(p, z) ∼ z` | `pref.Indiff (hicksianDemand pref p z hwd) z` | FAITHFUL | the book's `∼` — the L01 indifference (`h ≽ z ∧ z ≽ h`); glyph verified by the extractor on the rendered page |

**(4h) `hicksianDemand_continuous_of_isContinuous` and (4e) `expenditure_continuous_of_isContinuous`.**

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`, `≽` | as (1h) | FAITHFUL | — |
| standing H3: "monotonicity" | `(hmono : pref.IsMonotone)` | FAITHFUL | standing classical assumption; load-bearing (an indifference plateau in a continuous weakly-monotone preference makes `h` jump — Modeling 5) |
| standing H3: "continuity" | `(hcont : pref.IsContinuous)` | FAITHFUL | standing classical assumption |
| standing H6 on the whole domain — "the Hicksian demand *function*" (extractor A8) | `(hwd : ∀ p, (∀ k, 0 < p k) → ∀ z, ∃! x, IsDualSolution pref p z x)` | FAITHFUL | H6's "for every `(p, z)` under consideration", quantified over the domain the continuity statement ranges over; **not** derivable from `hmono` + `hcont` (uniqueness genuinely fails for, e.g., linear preferences), so a genuine external input — strict convexity, whose role this is, deliberately not carried (Modeling 2, **[FLAGGED for gate (a)]**) |
| — (conclusion) — "`h(p, z)` and `e(p, z)` are continuous" | (4h) ε–δ: parameter distance `√(∑(p′−p)² + ∑(z′−z)²) < δ` ⇒ `√(∑(h(p′,z′) − h(p,z))²) < ε`; (4e) same antecedent ⇒ `\|e(p′,z′) − e(p,z)\| < ε` | FAITHFUL | **[FLAGGED — extractor A4 resolved toward joint]** joint continuity in `(p, z)` on `ℝ^K₊₊ × ℝ^K₊`, the L05-C7 reading of unspecified variables; explicit Euclidean distances; the book gives no proof ("verify!") (risk R5 — surfaced, stated here because the property is part of this list) |

**(5) `expenditure_concave` — concavity of `e(·, z)` in `p`.**

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`, `≽`, `z` | as (1h) | FAITHFUL | — |
| standing H4: the two price vectors `p¹, p²` | `(p1 …) (hp1 …) (p2 …) (hp2 …)` | FAITHFUL | standing `ℝ^K₊₊` domain |
| "λ" — unquantified; inferred `λ ∈ [0, 1]` (extractor A5) | `(lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)` | FAITHFUL | **[FLAGGED — inferred range, gate (a)]** the standard meaning of "concave" and what keeps the combination a price vector; the L06-C4 (4) precedent |
| standing H6 at `(p¹, z)`, `(p², z)`, and the combination | `(hwd1 …) (hwd2 …) (hwdc : ∃! x, IsDualSolution pref (fun k => lam * p1 k + (1 - lam) * p2 k) z x)` | FAITHFUL | the standing well-definedness at the three dual problems the inequality mentions; the combination's positivity entailed, not premised |
| — (conclusion) — `e(λp¹ + (1−λ)p², z) ≥ λe(p¹, z) + (1−λ)e(p², z)` | `expenditure pref (fun k => lam * p1 k + (1 - lam) * p2 k) z hwdc ≥ lam * expenditure pref p1 z hwd1 + (1 - lam) * expenditure pref p2 z hwd2` | FAITHFUL | the explicit inequality at the combined point (the L06-C4 (4) idiom) — **not** Mathlib `ConcaveOn`, whose extra first conjunct (`Convex ℝ s` of the domain) the book does not assert |

**(6) `expenditure_hyperplane_supporting` — the Dual of Roy's Identity.**

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`, `≽`, `z` | as (1h) | FAITHFUL | — |
| the reference price vector `p*` (standing H4) | `(pstar : Fin K → ℝ) (hpstar : ∀ k, 0 < pstar k)` | FAITHFUL | the point of tangency, universally quantified over the standing domain |
| standing H6 over the price domain (which (ii)'s "for all `p`" ranges over) | `(hwd : ∀ p, (∀ k, 0 < p k) → ∃! x, IsDualSolution pref p z x)` | FAITHFUL | H6's "for every `(p, z)` under consideration" at fixed `z`; supplies `h(p*, z)` (as `hwd pstar hpstar`) and every `e(p, z)` of conjunct (ii); a genuine external input (nothing carried implies uniqueness) |
| — (conclusion i) — "(p*, e(p*, z)) is in H" | `expenditure pref pstar z (hwd pstar hpstar) = ∑ k, pstar k * (hicksianDemand pref pstar z (hwd pstar hpstar)).val k` | FAITHFUL | `H`-membership unfolded (`e = p·h(p*, z)` at `p = p*`); the book's "immediate" fact — holds by `e`'s defining equation, kept as the book's asserted through-point content (extractor A7) |
| — (conclusion ii) — "p·h(p*, z) ≥ p·h(p, z) for all p" | `∀ p, ∀ (hp : ∀ k, 0 < p k), ∑ k, p k * (hicksianDemand pref pstar z (hwd pstar hpstar)).val k ≥ expenditure pref p z (hwd p hp)` | FAITHFUL | the hyperplane's height at `p` weakly dominates the graph of `e(·, z)` (right side = `p·h(p, z)` via the defining equation); together (i) + (ii) are the book's *entire* asserted content of "tangent" — no differentiability (extractor A7, the L06-CL1 rendering) |

- **Instances:** none, on all eleven — no typeclass on `K`, on the commodity-space
  carrier `↥(nonnegOrthant K)`, or on any parameter; every datum and clause is an
  explicit parameter; all statements are `Prop`-valued (the `noncomputable` markers
  live on the reused L06-D5 definitions, not here).
- **Laundering:** none. Every property's conclusion (the equalities, inequalities,
  indifference, ε–δ continuity, and the (i) ∧ (ii) tangency pair) sits entirely in
  the conclusion. The `hwd` data are the book's own standing H6 ("Assuming that a
  solution exists and is unique", applying to every `(p, z)` under consideration) —
  genuine external inputs, never results disguised as premises: strict convexity
  (the book's sufficient condition for H6) is deliberately not carried, so no `hwd`
  is derivable from the carried hypotheses; the one equivalence that does exist
  (property 1's `hwdlam` ⟷ `hwd`) is the book's own inline argument, surfaced in
  its row. The classical assumptions are carried only where load-bearing
  (monotonicity + continuity on 3 and 4), never as laundered strengthening.
- **Verdict:** every row FAITHFUL; no LEAN-ONLY, no DRIFT. Flagged for gate (a):
  the inferred scalar ranges `λ > 0` (property 1, extractor A2) and `λ ∈ [0, 1]`
  (property 5, A5); property 3's monotonicity (A6 — the book's one-liner cites only
  continuity; false without it, counterexample in its row); property 4's joint-
  `(p, z)` reading (A4) and its statement here despite "(verify!)" (R5); the weak readings of property 2 (A3, proof-borne); property 6's
  supporting-hyperplane reading of "tangent" (A7); and the per-property
  load-bearing-subset resolution of A1 with strict convexity carried nowhere
  (Modeling 2). The sniff test (a concrete `K = 1` "more is better" model with
  `h(p, z) = z`, `e(p, z) = p₀z₀`) exhibits every theorem's hypothesis clauses
  jointly satisfiable — monotonicity, continuity, and the `∃!` well-definedness all
  proven on the model — and every conclusion holding on it (the `e`-part of
  property 4 by the model's polynomial form) — neither vacuous nor false.

---

### `L06-D6` — `Rubinstein.Lecture06.NoFreeLunch`

- **Lean names:** `Rubinstein.Lecture06.NoFreeLunch` (assumption 2),
  `Rubinstein.Lecture06.FreeDisposal` (assumption 3),
  `Rubinstein.Lecture06.nonIncreasingReturnsToScale` (the embedded returns-to-scale
  Claim). The technology object and assumptions 1/4/5 reuse primitive / Mathlib
  notions with no new `def` (see Modeling).
- **Book:** Lecture 6 "More Economic Agents", Part III "A Producer", § "Technology",
  printed pp. 88–89 (PDF pp. 98–99); inline definitional setup + a numbered menu of
  five assumptions "often placed on the technology space `Z`" (fig. 6.2), with one
  embedded Claim in the parenthetical to assumption 5. · **Type:** Definition
  (technology + a menu of five *separately-imposable* assumptions) with one embedded
  Claim (non-increasing returns to scale). · **Statement:** the producer's
  *technology* is a set `Z ⊆ ℝ^K` of production combinations (positive components
  outputs, negative inputs); five conditions may be imposed — (1) `0 ∈ Z`, (2) no
  nonzero nonnegative plan is feasible, (3) free disposal, (4) `Z` closed, (5) `Z`
  convex — and convexity together with `0 ∈ Z` implies that scaling a feasible plan
  *down* (by `λ ∈ [0,1)`) keeps it feasible.
- **Modeling:** ℝ^K = the *full* space `Fin K → ℝ` (producer plans carry negative
  input components, unlike the consumer orthant `ℝ^K₊`), with its componentwise
  product order, its Euclidean = product topology (assumption 4 = `IsClosed`), and its
  ℝ-module structure (carrying `λ • z`). Technology = a bare `Set (Fin K → ℝ)`; the
  five assumptions are a **menu, never bundled** (bundling would silently strengthen
  every downstream result). Assumptions 1/4/5 reuse `(0:Fin K→ℝ)∈Z` / `IsClosed` /
  `Convex ℝ` directly; assumption 2 (`NoFreeLunch`) is a bespoke `def` reusing L04-D1's
  `nonnegOrthant`; assumption 3 (`FreeDisposal`) reuses Mathlib's `IsLowerSet`
  (downward-closed set = free disposal) definitionally under the economic name. λ-range
  rendered `0 ≤ λ < 1` (flagged row below). Full
  rationale in the file docstring (`Lecture06/Technology.lean`, § "Modeling" and the
  two definition + theorem docstrings).

**Definitional content — the technology and the five assumptions (menu):**

| Book condition | Lean rendering | Status | Reason |
|---|---|---|---|
| `K` commodities `1,…,K` | `{K : ℕ}` (implicit param), no typeclass | FAITHFUL | number of commodities; left free (no `K ≥ 1`), matching L04-D1 / L05 / L06-D4 — the degenerate `K = 0` is a faithful vacuous case; nothing added |
| technology `Z` = a producer's choice set, a subset `Z ⊆ ℝ^K` | `(Z : Set (Fin K → ℝ))` | FAITHFUL | the book's base definition — an arbitrary subset of the *full* space `Fin K → ℝ`; no structure bundled onto it (the five conditions are separate, not a package) |
| production combination `z ∈ ℝ^K` (positive = output, negative = input) | any `z : Fin K → ℝ` (no def) | FAITHFUL | the sign convention is purely interpretive and imposes no constraint (`z` ranges over all of `Fin K → ℝ`), so nothing is defined or restricted |
| assumption 1 — `0 ∈ Z` (the producer can remain idle) | `(0 : Fin K → ℝ) ∈ Z` (inline; no def) | FAITHFUL | literal membership; reused directly, not re-wrapped |
| assumption 2 — "there is no `z ∈ Z ∩ ℝ^K₊` besides `0`" (no production with no resources) | `NoFreeLunch Z := Z ∩ nonnegOrthant K ⊆ {0}` | FAITHFUL | `ℝ^K₊` = L04-D1 `nonnegOrthant`, reused; `⊆ {0}` **not** `= {0}` — stated alone it does not assert `0 ∈ Z`, kept separate from assumption 1 |
| assumption 3 — free disposal: `z ∈ Z ∧ z′ ≤ z ⇒ z′ ∈ Z` | `FreeDisposal Z := IsLowerSet Z` | FAITHFUL | reuses Mathlib's `IsLowerSet` (a downward-closed set is exactly free disposal) under the economic name, definitionally equal; `IsLowerSet Z = ∀ ⦃a b⦄, b ≤ a → a ∈ Z → b ∈ Z` on the componentwise product order of `Fin K → ℝ` — the book's condition verbatim |
| assumption 4 — `Z` is closed | `IsClosed Z` (inline; no def) | FAITHFUL | Euclidean topology = product topology on `Fin K → ℝ` (finite-dimensional: all norms equivalent), so `IsClosed` renders it exactly; reused directly |
| assumption 5 — `Z` is convex | `Convex ℝ Z` (inline; no def) | FAITHFUL | Mathlib convexity over the ℝ-module `Fin K → ℝ`; reused directly |

**Embedded Claim — `nonIncreasingReturnsToScale` (convexity + `0 ∈ Z` ⇒ scale-down feasible):**

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| the technology `Z ⊆ ℝ^K` | `(Z : Set (Fin K → ℝ))` | FAITHFUL | the object studied |
| assumption 5 — `Z` convex | `(hconv : Convex ℝ Z)` | FAITHFUL | genuine hypothesis (the "if" part) |
| assumption 1 — `0 ∈ Z` | `(h0 : (0 : Fin K → ℝ) ∈ Z)` | FAITHFUL | genuine hypothesis (the "if" part) |
| "if `z ∈ Z`" — conclusion's `∀ z ∈ Z` | `{z : Fin K → ℝ} (hz : z ∈ Z)` | FAITHFUL | the conclusion's quantifier domain, not a premise |
| "for all `λ < 1`" — lower bound `0 ≤ λ` left implicit by the book | `{t : ℝ} (ht0 : 0 ≤ t)` | FAITHFUL | **[FLAGGED — inferred bound, gate (a)]** the book's literal "`λ < 1`" (admitting `λ < 0`) is FALSE under convexity + `0∈Z` (counterexample `Z={x∈ℝ²∣x₁≤0}`, `z=(−1,5)`, `λ=−1` gives `(1,−5)∉Z`); the intended non-increasing-returns reading (scale an activity *down*) is `λ∈[0,1)`. A conclusion-domain restriction restoring the book's evident intent, **not** laundering and **not** an over-strengthening (it is required for truth) |
| "for all `λ < 1`" — upper bound | `(ht1 : t < 1)` | FAITHFUL | the book's strict `< 1` kept verbatim (at `λ = 1` the conclusion is the trivial `z ∈ Z`) |
| — (conclusion) — `λz ∈ Z` | `t • z ∈ Z` | FAITHFUL | the scalar multiple in the ℝ-module `Fin K → ℝ`; the property to be proven, in the conclusion — not a premise |

- **Instances:** none. No typeclass on `K` or on the carrier `Fin K → ℝ` beyond its
  standard ambient Pi structure (product order / product topology / ℝ-module) — which
  the book's own `ℝ^K` carries; no `[Fintype]`, `[DecidableEq]`, `[LinearOrder]`, and
  no `K ≥ 1`.
- **Laundering:** none. The definitional content has no conclusion to launder
  (technology is an arbitrary set; each assumption is a free condition on it). In the
  Claim only `hconv` and `h0` are hypotheses (assumptions 5 and 1); `hz`/`ht0`/`ht1`
  are the conclusion's quantifier domain (`∀ z ∈ Z`, `∀ λ ∈ [0,1)`), and the property
  `λz ∈ Z` sits in the conclusion — not disguised as a premise.
- **Verdict:** every row FAITHFUL; no LEAN-ONLY, no DRIFT. One inference flagged for
  gate (a): the Claim's `ht0 : 0 ≤ t` restores the book's implicit lower bound on `λ`
  (its literal "`λ < 1`" is false without it), rendered faithful to the book's
  non-increasing-returns intent and kept separate from the verbatim `t < 1`. Sniff
  test (real-valued ⇒ no `decide`): (1) not-False — the Claim rests on the
  convex-combination identity `λz = λ•z + (1−λ)•0` of `z ∈ Z` and `0 ∈ Z`; (2)
  non-vacuous — hypotheses jointly satisfiable (`K=1`, `Z = univ`, `z = (1)`,
  `t = 1/2`); (3) the `0 ≤ t` is load-bearing — on the convex `Z = {x∈ℝ¹∣x₀≤0} ∋ 0`,
  `z = (−1)`, `λ = −1` yields `λz = (1) ∉ Z`, so the literal `λ < 1` reading is
  genuinely false.

---

### `L06-CL2` — `Rubinstein.Lecture06.isBestIn_budgetSet_iff_isDualSolution_self`

- **Book:** Lecture 6 "More Economic Agents", Part II "A Dual Consumer", printed
  p. 88 (PDF p. 98); the book's own labelled "Claim:", with proof ("Consider a
  consumer who has preferences satisfying monotonicity and continuity. Then, the
  bundle `x*` is a solution to `P(p, w*)` if and only if `w*` is a solution to
  `D(p, x*)`."). · **Type:** Claim (book's own label, with proof). · **Statement:**
  for a preference relation `≽` on `X = ℝ^K₊` satisfying monotonicity and
  continuity, and for every (strictly positive) price vector `p`, bundle `x*`, and
  (positive) wealth `w*`: `x*` solves the prime problem `P(p, w*)` iff `w*` solves
  the dual problem `D(p, x*)`.
- **Modeling** (the delegated calls, resolved and surfaced; full rationale in the
  code section docstring, `Lecture06/PrimeDualConsumer.lean`, § "The prime–dual
  equivalence Claim"):
  1. **Extractor Ambiguity (1) — the scalar "`w*` is a solution to `D(p, x*)`" —
     resolved to reading (C)** (attained-at-`x*`): `x*` itself solves `D(p, x*)`
     and `w* = p·x*`, rendered in registered vocabulary as
     `IsDualSolution pref p x* x* ∧ ∑ₖ pₖ·x*ₖ = w*` (`L06-D5`'s solution predicate
     at the bundle `x*`, plus the value equation in the `L06-CL1`
     budget-exhaustion orientation). Grounds: (i) the book's proof, in **both**
     directions, negates "`w*` solves `D(p, x*)`" by exhibiting a bundle `≽ x*`
     strictly cheaper *than `x*`* (benchmark `p·x*`: "`p(x + ε) < p·x*`",
     "`p·(x − ε) < p·x* ≤ w*`"), and its second direction's `p·x* ≤ w*` is
     supplied by (C) but by neither alternative; (ii) the value reading (A) and
     the lower-bound reading (B) make the Claim **false** under exactly its
     stated hypotheses (against (A): `u = max(x₁, x₂)`, `x* = (1,1)`,
     `p = (1,1)` — dual minimum `1`, attained at `(1,0)`, yet `x*` is not even
     affordable in `P(p, 1)`; against (B): any `w*` below the dual minimum is a
     lower bound); (iii) (C) *contains* (A)'s plain-wording content (the minimal
     expenditure exists and equals `w*`), adding the attainment at `x*` the proof
     visibly uses. The feasibility conjunct `x* ≽ x*` inside `IsDualSolution`
     holds by reflexivity — a fact, not an added assumption. No first-class
     "scalar dual value" predicate introduced (§2.2 — this Claim is its only
     consumer; the explicit conjunction keeps every condition visible).
  2. **LHS = the registered `L06-D4` reading of "solution to `P(p, w*)`":**
     `pref.IsBestIn (budgetSet p w*) x*` (Lecture 3 + `L05-C1`) — no new
     predicate; unfolds to exactly the book's "`p·x* ≤ w*` and `x* ≽ x` for every
     affordable `x`".
  3. **No `∃!`/`hwd`, no `hicksianDemand`/`expenditure` (extractor Note (5)):**
     the Claim assumes nothing about existence or uniqueness of solutions to
     either problem — it is about a given pair `(x*, w*)` — so the `∃!`-carrying
     `h`/`e` notations are deliberately not used in the statement.
  4. **Standing positivity carried explicitly (extractor Inferred (2)):** `hp` /
     `hwstar`, the `L06-C4`/`L06-C6`/`L06-CL1` claims convention over the
     totalized definitions.

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` commodities (standing: `X = ℝ^K₊`) | `{K : ℕ}` (implicit param), no typeclass | FAITHFUL | left free (no `K ≥ 1`), matching L04/L05/L06 siblings; at `K = 0` the strict clause of monotonicity is unsatisfiable on the one-point carrier, so no degenerate instance arises — nothing added |
| standing (extractor hyp. 1, Lectures 1/4): "a consumer who has preferences" — a preference relation `≽` (complete, transitive) on `X = ℝ^K₊` | `(pref : WeakPreference ↥(nonnegOrthant K))` | FAITHFUL | the book's plain preference relation (L01-D2: reflexive, complete-on-distinct, transitive) on the commodity space (`nonnegOrthant`, L04-D1); **not** strengthened to an order |
| **explicit in the Claim** (extractor hyp. 2): "preferences satisfying monotonicity" — the weak Lecture-4 sense | `(hmono : pref.IsMonotone)` | FAITHFUL | the **plain** L04-D1 monotonicity (both clauses: `≥`-dominance ⇒ `≽`; strict dominance ⇒ `≻`), **not** `IsStronglyMonotone` (L04-D2) — the extractor's "*not* strong monotonicity"; load-bearing for the only-if direction (budget exhaustion + the `x + ε` improvement) |
| **explicit in the Claim** (extractor hyp. 3): "and continuity" — the Lecture-4 single-`ε` sense | `(hcont : pref.IsContinuous)` | FAITHFUL | the L04-D4 continuity (single `ε`, explicit Euclidean distance, strict relation) — not Lecture 2's `[MetricSpace]`-carrying variant; load-bearing for the if direction (the `x − ε` cheapening) |
| standing (extractor hyp. 4, **inferred**): `p` a vector of `K` strictly positive prices | `(p : Fin K → ℝ) (hp : ∀ k, 0 < p k)` | FAITHFUL | **[FLAGGED — inferred standing domain, gate (a)]** the Lecture-5 standing convention under which `B(p, w)` and `P(p, w)` were defined, carried explicitly (the L06-C4/C6/CL1 claims convention); load-bearing — with a zero price the if direction is false (`u = x₁ + x₂`, `p = (1, 0)`: `x* = (0,1)` solves the dual at value `0`, yet not `P(p, 0)`) |
| standing (extractor hyp. 4, **inferred**): `w*` a positive wealth | `(wstar : ℝ) (hwstar : 0 < wstar)` | FAITHFUL | **[FLAGGED — inferred standing domain, gate (a)]** the same Lecture-5 standing convention for wealth, carried explicitly; restricts the claim to the book's standing domain (the equivalence is not sensitive to it, but the book states its consumer claims there) |
| implicit (extractor hyp. 5): `x* ∈ X` — a bundle | `(xstar : ↥(nonnegOrthant K))` | FAITHFUL | membership in `X = ℝ^K₊` carried by the carrier type itself — the uniform project idiom |
| — (conclusion) — "`x*` is a solution to `P(p, w*)` if and only if `w*` is a solution to `D(p, x*)`" | `pref.IsBestIn (budgetSet p wstar) xstar ↔ IsDualSolution pref p xstar xstar ∧ ∑ k, p k * xstar.val k = wstar` | FAITHFUL | the biconditional (both directions to be proven), sitting entirely in the conclusion; LHS = the registered prime-solution notion (Modeling 2), RHS = reading (C) of the scalar dual-solution phrase (Modeling 1) |

- **Instances:** none. (No typeclass on `K`, on the commodity-space carrier
  `↥(nonnegOrthant K)`, or on any parameter; the statement is `Prop`-valued, so no
  `noncomputable` marker either.)
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md
  §2.5, §7 red line 4): **strict convexity** (extractor Note (4) — the section's
  framing posits it, but the Claim's own sentence redeclares monotonicity +
  continuity only and its proof uses only those); any **existence / uniqueness of
  solutions** to `P` or `D` (extractor Note (5) — no `∃!`, no `hwd`, no
  representability, no differentiability); `K ≥ 1`; decidability; finiteness.
- **Laundering:** none. Both sides of the biconditional — including the whole of
  "`w*` is a solution to `D(p, x*)`" — sit in the conclusion; no part of either
  solution property is a premise. `hmono`/`hcont` are the Claim's own two explicit
  hypotheses; `hp`/`hwstar` are the standing Lecture-5 domain (genuine external
  inputs, surfaced as inferred); nothing mathematically determined by the setup
  sits among the hypotheses.
- **Verdict:** every row FAITHFUL; no LEAN-ONLY, no DRIFT. Extractor flags resolved
  on the record: Ambiguity (1) → reading (C) (Modeling 1 — the readings are not
  interchangeable; (A)/(B) are false under the Claim's hypotheses); Inferred (2)
  (standing `p ≫ 0`, `w* > 0`) → carried explicitly, **flagged** in its two rows;
  Inferred (3) (quantifier scope) → universal binders over `p`, `x*`, `w*` (and
  `pref`); Note (4) (no strict convexity) and Note (5) (no existence/uniqueness) →
  "Deliberately NOT imposed". The sniff test (a concrete `K = 1` "more is better"
  model, `p = (1)`, `x* = (1)`, `w* = 1`) exhibits every hypothesis jointly
  satisfiable (monotonicity and continuity proven on the model) with **both** sides
  of the biconditional holding, and at `w* = 2` both sides failing together —
  neither vacuous nor false, and discriminating.

---

### `L06-D7` — `Rubinstein.Lecture06.productionFunction`

- **Lean names:** `Rubinstein.Lecture06.SingleOutput` (the passage's framing
  single-output condition), `Rubinstein.Lecture06.producibleOutputs` (the section
  set `{x | (−v, x) ∈ Z}` of the defining formula),
  `Rubinstein.Lecture06.productionFunction` (direction (a)),
  `Rubinstein.Lecture06.derivedTechnology` (direction (b)).
- **Book:** Lecture 6 "More Economic Agents", Part III "A Producer",
  § "Technology", printed p. 89 (PDF p. 99), final two paragraphs; a paired pair
  of inline definitions in running text. · **Type:** Definition (two
  constructions; no theorem content — no round-trip claim is made, and the
  follow-on sentence "If the function `f` is increasing, continuous and concave
  and satisfies the assumption of `f(0) = 0`, then `Z(f)` satisfies the above
  assumptions" is the separate item `L06-C7`). · **Statement:** in the
  single-output case (for all `z ∈ Z`: `z_K ≥ 0`, and `z_k ≤ 0` for all
  `k ≠ K`), (a) a technology `Z` derives a *production function*
  `f(v) = max {x | (−v, x) ∈ Z}` on the input vectors `v ∈ ℝ^{K−1}₊`; (b) a
  production function `f` derives a *"technology"* (the book's own scare quotes)
  `Z(f) = {(−w, x) | x ≤ y and w ≥ v for some y = f(v)}`.
- **Modeling:** dimension `{n : ℕ}` with ambient `Fin (n+1) → ℝ` (book
  `K = n+1`; output at `Fin.last n`; the book's undefined pair notation
  `(−v, x)` = `Fin.snoc (-v) x`, extractor Inferred 3); extractor **Ambiguity 1**
  ("any *positive* vector of inputs `v ∈ ℝ^{K−1}₊`") resolved to the
  **nonnegative** reading, `nonnegOrthant n` (L04-D1, reused) — three grounds in
  the code docstring, decisively that `L06-C7`'s `f(0) = 0` evaluates `f` at `0`;
  the book's `max` = `IsGreatest` (attained maximum — membership + upper bound,
  `[LE]` only), its existence the explicit premise `hwd` (`sSup` rejected: a
  possibly-unattained sup with junk `0` that would silently dissolve the
  presupposition), the definiendum pinned by the unregistered basic-property
  lemmas `productionFunction_isGreatest` / `productionFunction_unique` (§2.8,
  the L06-D4/L06-D5 pattern); `Z(f)` transcribed literally, looseness included (the
  extractor's faithful-transcription note — no lower bound on `x`, no sector
  condition on `Z(f)`). Full rationale in the file docstring
  (`Lecture06/Technology.lean`, § "The production function", "Modeling").

**(a) `productionFunction` — the production function derived from `Z`:**

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| commodities `1, …, K`, with "commodity `K` produced from commodities `1, 2, …, K−1`" — a distinguished last (output) commodity | `{n : ℕ}` (implicit param), ambient space `Fin (n+1) → ℝ`, no typeclass | LEAN-ONLY | `Fin.snoc`'s typing lives on `Fin (n+1)`, so the item is parameterized by the number of inputs `n` with book `K = n+1`; this encodes exactly the passage's own presupposition that the distinguished output commodity `K` exists, and imposes no further bound — `K = 1` (`n = 0`, extractor Inferred 7's degenerate case, `ℝ^0` a single point) remains representable; only `K = 0`, where "commodity `K`" is ill-formed, is excluded. Changes no mathematics on the passage's own domain |
| (standing) the technology `Z ⊆ ℝ^K` — a set of production combinations under the output/input sign convention | `(Z : Set (Fin (n+1) → ℝ))` | FAITHFUL | L06-D6's vocabulary reused exactly — a bare set of the full space, nothing bundled; the sign convention is interpretive (L06-D6) |
| (standing, this passage) the single-output condition: "for all `z ∈ Z`, `z_K ≥ 0` and for all `k ≠ K`, `z_k ≤ 0`" | `(_hsector : SingleOutput Z)` | FAITHFUL | the passage's own "that is …" clause, rendered verbatim (`∀ z ∈ Z, 0 ≤ z (Fin.last n) ∧ ∀ k, k ≠ Fin.last n → z k ≤ 0`); not consumed by the defining formula, so carried as an unused binder (leading `_`) — the L06-D2 `_hu` unused-but-faithful pattern (playbook D2: an unused book-hypothesis STAYS), since the book introduces the production function only inside this case |
| — (implicit; extractor inferred hyp. (a)-4) | `(hwd : ∀ v ∈ nonnegOrthant n, ∃ y, IsGreatest (producibleOutputs Z v) y)` | LEAN-ONLY | the book's `max`-notation silently presupposes the section set `{x \| (−v, x) ∈ Z}` has an attained greatest element (nonempty + bounded above + attained); made an explicit, disclosed premise (playbook A6 — the exact L06-D4/L06-D5 `hwd` pattern; A7's disclosure discipline). Changes no mathematics: it is precisely the condition under which the book's formula is well-formed. Deliberately NOT secured by quietly assuming any of the five menu assumptions (closedness / free disposal are `L06-C7`'s terrain — that would smuggle conditions); `∃` suffices since a greatest element is unique (`IsGreatest.unique`) |
| "for any positive vector of inputs `v ∈ ℝ^{K−1}₊`" | `(v : Fin n → ℝ) (hv : v ∈ nonnegOrthant n)` | FAITHFUL | **[FLAGGED — Ambiguity 1 resolved, gate (a)]** the nonnegative-orthant reading of the book's symbol `ℝ^{K−1}₊` (L04-D1 `nonnegOrthant`, reused): the book's `ℝ₊`-orthant notation includes `0` on this very page (assumption 2's `Z ∩ ℝ^K₊` contains the vector `0`); when the book means strictly positive it says so explicitly (p. 88: "positive vector `ε` (i.e., `ε_k > 0` for all `k`)"); decisively, the very next sentence (`L06-C7`) imposes `f(0) = 0`, which requires `0 ∈ dom f` — the strictly-positive reading would leave `f(0)` undefined |
| — (definiendum) — "`f(v) = max {x \| (−v, x) ∈ Z}`" | `:= (hwd v hv).choose`, the greatest element of `producibleOutputs Z v = {x \| Fin.snoc (-v) x ∈ Z}` | FAITHFUL | the constructed value: `IsGreatest s y = y ∈ s ∧ y ∈ upperBounds s` is the book's attained max exactly, unique in `ℝ` (`IsGreatest.unique`), so the choice-extracted witness *is* the maximum; `(−v, x)` = `Fin.snoc (-v) x` (Inferred 3), `-v` pointwise; a Definition has no conclusion to launder |

**(b) `derivedTechnology` — the "technology" derived from `f`:**

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| commodities, distinguished output (as (a)) | `{n : ℕ}` (implicit param), ambient space `Fin (n+1) → ℝ`, no typeclass | LEAN-ONLY | same as (a)'s first row |
| "the production function `f`" — a primitive here; domain the input vectors `ℝ^{K−1}₊` (the preceding sentence), codomain unstated (extractor Inferred 6) | `(f : (Fin n → ℝ) → ℝ)` | FAITHFUL | codomain `ℝ` from "the maximum amount of commodity `K`" (a real amount; no `f ≥ 0` stated by the book, none imposed — Inferred 6 echoed, not resolved beyond real-valuedness); the domain `ℝ^{K−1}₊` is rendered by totalizing `f` over `Fin n → ℝ` with the defining existential reading `f` only on `nonnegOrthant n` (playbook A5, the `budgetSet`/`demand`/L06-D3 precedent) — off-orthant values are never referenced, so the totalization changes no mathematics |
| **no** properties of `f` (extractor hyp. (b)-2) | — (none) | FAITHFUL | increasing / continuous / concave / `f(0) = 0` belong exclusively to the follow-on claim `L06-C7` and are deliberately absent (see "Deliberately NOT imposed") |
| — (definiendum) — "`Z(f) = {(−w, x) \| x ≤ y and w ≥ v for some y = f(v)}`" | `{ z \| ∃ (w : Fin n → ℝ) (x : ℝ), z = Fin.snoc (-w) x ∧ ∃ v ∈ nonnegOrthant n, x ≤ f v ∧ v ≤ w }` | FAITHFUL | literal transcription: a single existential over `v` binds both conjuncts (Inferred 5 — the only coherent parse, `v` occurs in both); `w ≥ v` is `v ≤ w` in the ambient componentwise product order (Inferred 4); the literal looseness preserved, not repaired — no lower bound on `x` (negative outputs qualify), `w` unrestricted beyond `w ≥ v`, no single-output condition imposed on `Z(f)` (the extractor's faithful-transcription note; the book's own scare quotes signal the looseness); a Definition has no conclusion to launder |

**Apparatus (this item's own named conditions/sets):**

| Book text | Lean rendering | Status | Reason |
|---|---|---|---|
| "for all `z ∈ Z`, `z_K ≥ 0` and for all `k ≠ K`, `z_k ≤ 0`" | `SingleOutput Z := ∀ z ∈ Z, 0 ≤ z (Fin.last n) ∧ ∀ k, k ≠ Fin.last n → z k ≤ 0` | FAITHFUL | verbatim (output = the last commodity, the book's `K`); a separate imposable condition in the L06-D6 menu style, never bundled into the technology |
| the section set `{x \| (−v, x) ∈ Z}` inside the `max` | `producibleOutputs Z v := {x \| Fin.snoc (-v) x ∈ Z}` | FAITHFUL | the brace set of the book's formula, named first-class (§2.2); no condition beyond the membership predicate |

- **Instances:** none. (No typeclass on `n` or on the carrier `Fin (n+1) → ℝ`
  beyond its standard ambient Pi structure — product order, pointwise negation —
  which the book's own `ℝ^K` carries and L06-D6 already adopted;
  `productionFunction` is `noncomputable` via `Classical.choice` — an axiom use,
  not a typeclass; no `[Fintype]`, `[DecidableEq]`, no `K ≥ 2`.)
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md
  §2.5, §7 red lines 4–6): any of the five menu assumptions (`0 ∈ Z`,
  `NoFreeLunch`, `FreeDisposal`, `IsClosed`, `Convex ℝ`) — they are the terrain of
  the follow-on claim `L06-C7`, and in particular none is used to secure `hwd`;
  any property of the primitive `f` in (b) (increasing / continuous / concave /
  `f(0) = 0` — exclusively `L06-C7`'s); `f(v) ≥ 0` (Inferred 6: codomain
  unstated); the single-output condition on `Z(f)` (the literal definition does
  not satisfy it — transcribed, not repaired); `K ≥ 2` (Inferred 7: the book's
  narrative presupposes an input commodity, but the definitions are coherent
  without one and no bound is added); decidability / finiteness.
- **Laundering:** none to launder — both directions are Definitions with no
  conclusion. `hwd` is a genuine external premise, not a provable fact disguised
  (it is false for, e.g., an open `Z` or an output-unbounded `Z`, so it is not
  mathematically determined by the setup); `_hsector` is the book's own framing
  clause; the follow-on assertion "`Z(f)` satisfies the above assumptions"
  (`L06-C7`) is neither assumed nor encoded here.
- **Verdict:** all rows FAITHFUL except two LEAN-ONLY (the `n+1` dimension
  parameterization; the `hwd` attained-max premise), each with its reason on the
  row; **no DRIFT**. Flagged for gate (a): Ambiguity 1 resolved to the
  nonnegative orthant (grounds on the `hv` row); the two LEAN-ONLY rows; the
  literal looseness of `Z(f)` transcribed unrepaired (the extractor's
  faithful-transcription note). Sniff test (real-valued ⇒ no `decide`): on the
  concrete `n = 1` model `Z = {z | z 0 ≤ 0 ∧ 0 ≤ z 1 ∧ z 1 ≤ −z 0}`,
  `SingleOutput Z` and `hwd` were proven jointly satisfiable (the greatest
  producible output from `v` is `v 0`), so `productionFunction` is instantiable
  and non-vacuous, and its value is pinned (`f(v) = v 0` on the model — the max
  is genuinely attained); `derivedTechnology (fun v => v 0)` proven nonempty
  (contains the idle plan) and proper (excludes output `1` from zero inputs) —
  the defining predicate is neither empty nor trivially universal.

---

### `L06-C7` — `Rubinstein.Lecture06.zero_mem_derivedTechnology`

- **Lean names:** `Rubinstein.Lecture06.zero_mem_derivedTechnology`
  (assumption 1, idleness), `Rubinstein.Lecture06.noFreeLunch_derivedTechnology`
  (assumption 2), `Rubinstein.Lecture06.freeDisposal_derivedTechnology`
  (assumption 3), `Rubinstein.Lecture06.isClosed_derivedTechnology`
  (assumption 4), `Rubinstein.Lecture06.convex_derivedTechnology`
  (assumption 5) — one theorem per numbered assumption of the `L06-D6` menu,
  all in `book/lean/Rubinstein/Lecture06/DerivedTechnology.lean`.
- **Book:** Lecture 6 "More Economic Agents", Part III "A Producer",
  § "Technology", printed p. 89 (PDF p. 99), the section's closing sentence
  (unlabelled running text, asserted without proof). · **Type:** Claim. ·
  **Statement:** if the production function `f` is increasing, continuous and
  concave and satisfies `f(0) = 0`, then the derived technology `Z(f)`
  (`L06-D7`) satisfies the five technology assumptions of printed p. 89
  (`L06-D6`): `0 ∈ Z(f)`, no production with no resources, free disposal,
  closedness, convexity. One-way implication; no converse asserted.
- **Modeling:** rendered as **five theorems, one per numbered assumption**
  (the book's "the above assumptions" resolves to the `L06-D6` menu, which was
  registered as five separately-imposable conditions; each theorem carries the
  book's full four-hypothesis set), conclusions in the registered `L06-D6`
  vocabulary one-for-one; hypotheses on the `L06-D7`-totalized `f` in
  domain-restricted "On (`nonnegOrthant n`)" form; extractor Ambiguity **A-1**
  ("increasing") resolved to **nondecreasing** (`MonotoneOn`) — grounds on the
  `hmono` row; `derivedTechnology`'s literal looseness (extractor flag I-6)
  inherited unrepaired. Full rationale in the file docstring
  (`Lecture06/DerivedTechnology.lean`, § "Modeling").

The five theorems share one hypothesis set (rows below); each is registered by
its own conclusion row.

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| standing (extractor H1): commodities `1, …, K`, commodity `K` produced from `1, …, K−1` (implicitly `K ≥ 2` — extractor flag I-2) | `{n : ℕ}` (implicit param), ambient space `Fin (n+1) → ℝ`, no typeclass | LEAN-ONLY | **[FLAGGED — I-2, gate (a)]** the `L06-D7` parameterization by the number of inputs `n` (book `K = n+1`), inherited with `derivedTechnology` itself; it admits the degenerate `n = 0` (book `K = 1`, no inputs) that the extractor's I-2 reads as excluded by the narrative — there `f(0) = 0` pins `f` on the one-point orthant and `Z(f) = {z ∣ z 0 ≤ 0}` satisfies all five assumptions, a true degenerate instance, so quantifying over it changes no mathematics and no `K ≥ 2` bound is imposed (playbook D2: no guard added where the boundary case is genuinely fine) |
| standing (extractor H2): the production function `f`, real-valued on the domain `ℝ^{K−1}₊` (flag I-1, resolved to the nonnegative orthant at `L06-D7`'s gate (a)) | `(f : (Fin n → ℝ) → ℝ)` | FAITHFUL | the `L06-D7` totalization reused exactly (playbook A5): the book domain is carried by stating every property in "On (`nonnegOrthant n`)" form and by `derivedTechnology` reading `f` only on the orthant — off-orthant values are never referenced; no `f ≥ 0` imposed (none stated) |
| **H3:** "`f` is increasing" (extractor Ambiguity A-1: weak vs. strict, unresolved by the book) | `(hmono : MonotoneOn f (nonnegOrthant n))` | FAITHFUL | **[FLAGGED — A-1 resolved to nondecreasing, gate (a)]** `MonotoneOn` = `v ≤ v′ ⟹ f v ≤ f v′` on the domain, reading (a). Grounds: (i) the book marks strictness explicitly whenever it means it ("any *strictly* increasing function `f : R → R`", Lecture 2; "`M` and `m` are *(weakly) increasing* … and are *strictly increasing* whenever …", PS2; "`M` is *strictly increasing*", this lecture's turtle problem), so bare "increasing" reads weak; (ii) the book's own multivariate calibration (Lecture 4, printed p. 49) pairs bare "increasing" with (weak) "monotonicity" vs. "strongly increasing"/"strong monotonicity" — at any rate not the strict reading (b); (iii) in the *hypothesis* of a one-way implication the weakest reading yields the strongest claim, and a silently stricter reading would strengthen a hypothesis (§7 red line 4 names "strict" as exactly such an extra); if the book intended stricter, this statement still contains it. Readings (b) (`StrictMonoOn`) and (c) (`StrongLT`-based) remain expressible if gate (a) resolves differently. The global `Monotone` was rejected: it would constrain `f` off the orthant (silent strengthening) |
| **H4:** "`f` is continuous" (flag I-5: standard topology) | `(hcont : ContinuousOn f (nonnegOrthant n))` | FAITHFUL | continuity on the domain, product = Euclidean topology (finite-dimensional: all norms equivalent — the registered `L06-D6` reading); the global `Continuous` was rejected for the same off-orthant reason as H3 |
| **H5:** "`f` is concave" (`λf(v₁) + (1−λ)f(v₂) ≤ f(λv₁ + (1−λ)v₂)`, `λ ∈ [0,1]`, on the domain) | `(hconc : ConcaveOn ℝ (nonnegOrthant n) f)` — two-point inequality component | FAITHFUL | Mathlib `ConcaveOn`'s second conjunct is the book's inequality verbatim (`a = λ`, `b = 1−λ`, `0 ≤ a`, `0 ≤ b`, `a + b = 1`), domain-restricted; whole-space concavity rejected for the off-orthant reason |
| — | `(hconc : …)` — bundled `Convex ℝ (nonnegOrthant n)` component | LEAN-ONLY | `ConcaveOn ℝ s f` is definitionally `Convex ℝ s ∧ (inequality)`; the first conjunct is extra relative to the book's letter, but `s = nonnegOrthant n` is concrete and its convexity is a provable fact about the orthant (componentwise nonnegativity is preserved by convex combination) — a constraint on nothing the caller chooses, in particular not on `f` — so the premise is logically equivalent to the bare book inequality; standard vocabulary reused (§2.1; the `L08-C2` disclosed-`ConcaveOn` precedent) |
| **H6:** `f(0) = 0` (`0` the zero vector of `ℝ^{K−1}`) | `(hzero : f 0 = 0)` | FAITHFUL | literal (`0` the Pi zero of `Fin n → ℝ`, which lies in the orthant) |
| — (conclusion 1) — "`0 ∈ Z(f)`" | `(0 : Fin (n+1) → ℝ) ∈ derivedTechnology f` (`zero_mem_derivedTechnology`) | FAITHFUL | assumption 1 in the registered `L06-D6` inline form, of the registered `L06-D7` set; in the conclusion, not a premise |
| — (conclusion 2) — "there is no `z ∈ Z(f) ∩ ℝ^K₊` besides the vector `0`" | `NoFreeLunch (derivedTechnology f)` (`noFreeLunch_derivedTechnology`) | FAITHFUL | the book's literal `⊆ {0}` form (`L06-D6`); the extractor's parenthetical gloss `Z(f) ∩ ℝ^K₊ = {0}` is recovered from conclusions 1 and 2 jointly, exactly as in the menu |
| — (conclusion 3) — free disposal of `Z(f)` | `FreeDisposal (derivedTechnology f)` (`freeDisposal_derivedTechnology`) | FAITHFUL | the registered `L06-D6` rendering (= `IsLowerSet`, componentwise order) |
| — (conclusion 4) — `Z(f)` closed | `IsClosed (derivedTechnology f)` (`isClosed_derivedTechnology`) | FAITHFUL | the registered `L06-D6` rendering (product = Euclidean topology; flag I-5) |
| — (conclusion 5) — `Z(f)` convex | `Convex ℝ (derivedTechnology f)` (`convex_derivedTechnology`) | FAITHFUL | the registered `L06-D6` rendering |

- **Instances:** none. (No typeclass on `n` or on the carrier `Fin (n+1) → ℝ`
  beyond its standard ambient Pi structure — product order, product topology,
  ℝ-module — which the book's own `ℝ^K` carries and `L06-D6`/`L06-D7` already
  adopted; no `[Fintype]`, `[DecidableEq]`, no `K ≥ 2`.)
- **Deliberately NOT imposed** (adding any would silently strengthen —
  CLAUDE.md §2.5, §7 red lines 4–6): the converse direction (the book asserts a
  one-way "if … then" only); `f ≥ 0` / boundedness / differentiability / strict
  concavity (extractor: "nothing else"); the global forms `Monotone` /
  `StrictMono` / `Continuous` / whole-space concavity (they would constrain the
  totalized `f` off the orthant); `SingleOutput` on `Z(f)` ("the above
  assumptions" is the numbered menu only, and the literal `Z(f)` need not
  satisfy it — flag I-6 inherited unrepaired from `L06-D7`); `K ≥ 2`;
  decidability / finiteness.
- **Laundering:** none. All five asserted properties of `Z(f)` sit in the
  conclusions of the five theorems; the four hypotheses are the book's own
  "if" part — genuine external conditions on the caller's `f`, none of them
  determined by the setup (the sniff test's `f ≡ 1` shows the hypothesis set
  genuinely excludes functions whose `Z(f)` violates the conclusions).
- **Verdict:** all rows FAITHFUL except two LEAN-ONLY (the inherited `n+1`
  dimension parameterization; `ConcaveOn`'s bundled orthant-convexity
  conjunct), each with its reason on the row; **no DRIFT**. Flagged for gate
  (a): Ambiguity A-1 resolved to nondecreasing (`MonotoneOn` — grounds on the
  `hmono` row; readings (b)/(c) remain expressible); flag I-2 (the `n = 0` /
  book `K = 1` degenerate instance included, true there); the `ConcaveOn`
  bundle row; flag I-6 (the conclusions are asserted of the *literal*
  `derivedTechnology`, looseness unrepaired). Sniff test (real-valued ⇒ no
  `decide`): on the concrete `n = 1` witness `f v = v 0`, all four hypotheses
  were proven jointly satisfiable (`MonotoneOn` / `ContinuousOn` / `ConcaveOn`
  — including its bundled orthant-convexity conjunct, proven concretely — and
  `f 0 = 0`), and conclusion 1 (`0 ∈ Z(f)`) proven directly on the witness, so
  the statements are neither vacuous nor false there; discrimination: dropping
  `H6` alone (`f ≡ 1`) was proven to *break* conclusion 2 (`¬ NoFreeLunch`,
  witness plan `(−0, 1)`), so the conclusions are not trivially true of every
  `derivedTechnology` and the hypothesis set carries content.

---

### `L06-D8` — `Rubinstein.Lecture06.IsRationalProducerChoiceAt` (+ 4 more)

- **Lean names** (one modeling definition rendered as three declarations, plus
  the behavior definition of example 6 as two):
  - `ProducerSpace` — the space `X` of combinations `(z, π)`.
  - `producerChoiceSet` — the choice set `B(p)`.
  - `IsRationalProducerChoiceAt` — the rational producer's choice at a price
    vector (his *behavior* = this predicate with `p` varying).
  - `returnsRatio` — example 6's objective, the ratio of profits to costs.
  - `IsReturnsMaximizerChoiceAt` — example 6's behavior at a price vector.
- **Book:** Lecture 6 "More Economic Agents", Part III, § "Producer Behavior",
  printed p. 90 (PDF p. 100); unlabelled modeling definition in running text
  ("We think of the producer as an agent who has a preference relation over the
  space `X`, which contains all combinations `(z, π)` where `z ∈ Z` and `π` is a
  number representing his profit. For any given price vector `p`, the producer
  faces a choice set of the type `B(p) = {(z, π) | z ∈ Z and π = p·z}`. A
  rational producer maximizes a preference relation defined over `X`. Given a
  price vector `p`, he chooses `z ∈ Z` to maximize … the vector `(z, p·z)`."),
  followed by a list of seven example behaviors in the `K = 2` focus, of which
  example 6 defines the "returns maximizer" ("maximizes the ratio of profits to
  costs (that is, `π/(p_a·a)`)"). · **Type:** Definition. · **Statement:** the
  producer is an agent with a preference relation over `X = Z × ℝ` (plan–profit
  pairs); at prices `p` he faces `B(p) = {(z, π) | z ∈ Z, π = p·z}` and chooses
  `z ∈ Z` so that `(z, p·z)` is maximal in `B(p)` per his preference; the
  *returns maximizer* (example 6, `K = 2`, commodity 1 the input) instead
  chooses `z ∈ Z` maximizing `π/(p_a·a)` with `a = −z₁`, `p_a = p₁`.
- **Modeling:** carrier `X` = the subtype product `↥Z × ℝ` (`z ∈ Z` carried by
  the carrier, so a "preference on `X`" quantifies over exactly the book's
  pairs; profit coordinate all of `ℝ` — extractor flag I-1); `B(p)` a
  comprehension with the inner product written out (L05 `budgetSet` convention);
  the rational-producer choice reuses `WeakPreference` (L01-D2) + `IsBestIn`
  (L03) and is **price-indexed** — deliberately *not* the L03
  `Context`/`ChoiceFunction` apparatus, which would bundle member-nonemptiness
  (`Z ≠ ∅`) and single-valuedness the passage does not assume and re-index the
  book's `p`-indexed family by sets; example 6's ratio is Lean-totalized (junk
  value `0` at zero cost, where the book's ratio is undefined — flag I-4,
  disclosed). Full rationale in the file docstring
  (`Lecture06/ProducerBehavior.lean`).

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| standing (p. 88): commodities `1, …, K`; production combinations are vectors `z ∈ ℝ^K` (positive components outputs, negative inputs) | `{K : ℕ}` (implicit param), ambient `Fin K → ℝ`; no typeclass | FAITHFUL | the L06-D6 commodity-space rendering (full space, sign convention interpretive); `K` left free, no bound added; the modeling definition is stated at general `K`, the book's `K = 2` focus governing only the example defs below |
| standing (p. 88): `Z ⊆ ℝ^K` a technology — the producer's choice set | `(Z : Set (Fin K → ℝ))` | FAITHFUL | bare set, the registered L06-D6 rendering; **none** of p. 89's five menu restrictions imposed — the Producer-Behavior block does not assume them (extractor flag I-2, surfaced not silent) |
| "a preference relation over the space `X`" | `(pref : WeakPreference (ProducerSpace Z))` | FAITHFUL | the book's plain preference relation (L01-D2: reflexive, complete-on-distinct, transitive; no carrier typeclass), on exactly the book's `X` (next row); not strengthened |
| "`X` … contains all combinations `(z, π)` where `z ∈ Z` and `π` is a number representing his profit" | carrier `ProducerSpace Z := ↥Z × ℝ` | FAITHFUL | the product of the technology subtype (membership `z ∈ Z` carried by the carrier) and a real profit coordinate; the "number" `π` read as ranging over all of `ℝ` — extractor flag I-1, inferred and surfaced here, not silent (profits `p·z` take either sign); no structure on the carrier |
| "for any given price vector `p`" — no domain restriction stated | `(p : Fin K → ℝ)` | FAITHFUL | totalized over all price vectors, the book's literal unrestricted "any given price vector" (extractor flag I-3, surfaced: the book's positive-price convention elsewhere is *not* imposed; a later claim needing positivity carries its own antecedent — the L05/L06-D3 precedent, playbook A5) |
| "he chooses `z ∈ Z`" — the plan | `(z : Z)` (the subtype `↥Z`) | FAITHFUL | the chosen plan with its feasibility `z ∈ Z` carried by the subtype |
| — (definiendum) — `B(p) = {(z, π) \| z ∈ Z and π = p·z}` | `producerChoiceSet Z p := { x \| x.2 = ∑ k, p k * x.1.val k }` | FAITHFUL | the book's comprehension verbatim: `π = p·z` in the book's own orientation, inner product written out on `ℝ` (playbook A2 — no `Matrix`/`EuclideanSpace` import); `z ∈ Z` carried by the carrier; a Definition has no conclusion to launder |
| — (definiendum) — "he chooses `z ∈ Z` to maximize (according to his preferences) the vector `(z, p·z)`" [in the choice set `B(p)`] | `IsRationalProducerChoiceAt pref p z := pref.IsBestIn (producerChoiceSet Z p) (z, ∑ k, p k * z.val k)` | FAITHFUL | the book's maximality via the L03 `IsBestIn` (membership — definitional at `(z, p·z)` — plus `≽`-dominance over all of `B(p)`); price-indexed, ties/non-existence not excluded (the book asserts neither); the *behavior* is this predicate with `p` varying |
| example 6 frame: "the case of `K = 2` where commodity 1 is the input and commodity 2 is the output" (H4, explicit) | `Fin 2` in `returnsRatio` / `IsReturnsMaximizerChoiceAt`; input = index `0`, output = index `1` | FAITHFUL | the book's own "for clarity" focus, governing only these two example-behavior defs; the modeling definition above stays general-`K` |
| — (definiendum) — example 6's objective: "the ratio of profits to costs (that is, `π/(p_a·a)`)" (H6) | `returnsRatio p z := (∑ k, p k * z k) / (p 0 * (-z 0))` | FAITHFUL | numerator the profit `π = p·z`, denominator the cost `p_a·a` (`a = -z 0`, `p_a = p 0`), verbatim wherever the book's ratio is well-formed; Lean's total `/` supplies the junk value `0` at zero cost, where the book's ratio is undefined (extractor flag I-4, the book silent) — disclosed in the docstring, playbook A5 totalization |
| — (definiendum) — "a 'returns maximizer' maximizes the ratio" over `Z` at `p` | `IsReturnsMaximizerChoiceAt p z := ∀ z' : Z, returnsRatio p z'.val ≤ returnsRatio p z.val` | FAITHFUL | the behavior definition only (arg-max of the ratio over the technology, order on the codomain `ℝ` — playbook A2); the sentence the book attaches about representability is claim-content, not encoded here |

- **Not carried — the production-function clause of the p. 90 frame (extractor H5)** (`P-8`,
  *not-carried* branch). `P-8` — **a framing sentence is not a hypothesis.** *"and y = f (a) is
  the producer’s production function:"* (printed p. 90), the closing clause of the frame sentence
  whose `K = 2` clause is transcribed at the *example 6 frame* row of the table above. Its
  rhetorical reach is lecture-global, but this item's hypotheses are exactly what its
  **own** printed sentence carries, and that sentence does not carry this condition. **No artifact
  is owed** — the burden falls on an *import*, never on the default.
- **Not carried — the p. 89 single-output sign gloss** (`P-8`, *not-carried* branch). `P-8` —
  **a framing sentence is not a hypothesis.** *"Consider, for example, the case in which
  commodity K is produced from commodities 1,2, . . . , K − 1, that is, for all z ∈ Z, z_K ≥ 0
  and for all k ≠ K, z_k ≤ 0."* (printed p. 89). Its rhetorical reach is lecture-global, but this item's hypotheses are exactly what its
  **own** printed sentence carries, and that sentence does not carry this condition. **No artifact
  is owed** — the burden falls on an *import*, never on the default.
- **Not carried — the p. 89 restrictions** (`P-8`, *not-carried* branch). `P-8` — **a framing
  sentence is not a hypothesis.** *"The restrictions are often placed on the technology space Z
  (fig. 6.2.): 1. 0 ∈ Z (the producer can remain “idle”). 2. There is no z ∈ Z ∩ ℝ^K_+ besides
  the vector 0 (there is no production with no resources). 3. Free disposal : If z ∈ Z and
  z′ ≤ z, then z′ ∈ Z (i.e., nothing prevents the producer from being inefficient in the sense
  that he uses more resources than necessary to produce a particular amount of commodities).
  4. Z is a closed set. 5. Z is a convex set. (This assumption embodies decreasing marginal
  productivity. Together with 0 ∈ Z, it implies non-increasing returns to scale: if z ∈ Z, then
  for all λ < 1, λz ∈ Z.)"* (printed p. 89). Its rhetorical reach is lecture-global, but this item's hypotheses are exactly what its
  **own** printed sentence carries, and that sentence does not carry this condition. **No artifact
  is owed** — the burden falls on an *import*, never on the default.
- **Instances:** none. (No typeclass on `K`, `Z`, the carrier `↥Z × ℝ`, or the
  parameters; `returnsRatio` is `noncomputable` because `ℝ`'s field operations
  are — a use of classical choice, not a typeclass on any carrier.)
- **Deliberately NOT imposed** (adding any would silently strengthen —
  CLAUDE.md §2.5, §7 red lines 4–6): `Z ≠ ∅` / nonemptiness of `B(p)` (the L03 `Context` bundle);
  single-valuedness of the choice (the L03 `ChoiceFunction` bundle);
  positivity or nonnegativity of `p` (flag I-3); `a ≠ 0` / cost-nonzero guards
  on the ratio (flag I-4); finiteness / decidability
  anywhere.
- **Laundering:** none to launder — Definitions have no conclusions. The
  passage's *assertions* — the framing sentence that behaviors 1–5 and 7 "can
  be rationalized using preference relations on this space" (extractor flag
  I-7) and the representability sentence attached to example 6 — are claims
  *about* these definitions, separate claim-content that is neither assumed
  nor encoded in them.
- **Verdict:** every row FAITHFUL; no LEAN-ONLY, no DRIFT (extractor flags
  I-1, I-2, I-3, I-4 each surfaced on its row; H5's non-entry recorded above).
  Satisfiability check (real-valued ⇒ no `decide`): on the concrete two-plan
  technology `Z = {(−1, 4), (−2, 6)}` at `p = (1, 1)`, all four definitions
  were instantiated and proven jointly satisfiable — `B(p)` inhabited, a
  concrete `WeakPreference` on `X` built, a rational-producer choice and a
  returns-maximizer choice each exhibited with the dominance conjunct checked
  against both plans — and the two behaviors select *different* plans there
  (profit-ranking picks `(−2, 6)`, ratio-ranking picks `(−1, 4)`), so the
  definitions are discriminating, not degenerate.

---

### `L06-D9` — `Rubinstein.Lecture06.supplyFunction`

- **Lean names** (the subsection's three defined objects — the producer's problem,
  the profit function, the supply function — rendered as three top-level
  declarations; the principal one is the supply function, after the subsection's
  title):
  - `IsProducerSolution` — "`z` solves the producer's problem `max_{z∈Z} p∙z`" (the
    profit-maximizer's solution notion: feasible plan `z ∈ Z` maximizing profit over
    the technology; the argmax twin of `L06-D5`'s cost-minimizer `IsDualSolution`).
  - `profitFunction` — `π(p) = max_{z∈Z} p∙z`, the optimal *value* of the producer's
    problem.
  - `supplyFunction` — `z(p)`, the *unique* maximizing plan (the principal
    declaration).
  - *Basic properties (unregistered, §2.8):* `profitFunction_isGreatest` (`π(p)` is
    the attained max of the profit image), `profitFunction_unique` (value uniqueness);
    `supplyFunction_isProducerSolution` (`z(p)` solves the producer's problem),
    `supplyFunction_unique` (every solution equals it).
- **Book:** Lecture 6 "More Economic Agents", Part III "A Producer", § "The Supply
  Function of the Profit-Maximizing Producer", printed p. 91 (PDF p. 101); inline
  unlabelled definitions in running text ("The producer's problem is defined as
  `max_{z∈Z} p∙z`. … When the producer's problem has a unique solution, we denote it
  by `z(p)` and refer to the relation between `p` and `z` as the supply function. …
  The profit function is `π(p) = max_{z∈Z} p∙z`."). · **Type:** Definition (cluster
  of three defined objects; no theorem content — the accompanying existence/uniqueness
  sentence is a non-committal `e.g.` remark, not a proved proposition, and is
  deliberately not formalized, see below). · **Statement:** given a technology `Z ⊆ ℝ^K`
  and a price vector `p`, (a) the *producer's problem* `max_{z∈Z} p∙z` — its solution
  a feasible plan whose profit `p∙z` is greatest over `Z`; (b) the *profit function*
  `π(p) = max_{z∈Z} p∙z`, the optimal value; (c) the *supply function* `z(p)`, the
  unique maximizing plan, defined where the solution is unique.
- **Modeling:** commodity space `ℝ^K = Fin K → ℝ` (the FULL space, plans carry
  negative input components — L06-D6); technology `Z` = the bare `Set (Fin K → ℝ)`
  (L06-D6 vocabulary reused, none of p. 89's five menu assumptions imposed, extractor
  flag 3); profit `p∙z = ∑ₖ pₖ zₖ` written out on `ℝ` (the `budgetSet` /
  `producerChoiceSet` idiom, playbook A2 — order on the profit codomain, no carrier
  typeclass); price `p` unrestricted over `Fin K → ℝ` (flag 2, playbook A5). The
  *solution notion* `IsProducerSolution` is a first-class argmax predicate (feasible
  ∧ profit-maximal), the profit-side twin of `IsDualSolution` (L06-D5) — the book
  states the profit maximizer by a direct scalar objective (example 7), so the general
  preference producer `IsRationalProducerChoiceAt` (L06-D8) is deliberately not routed
  through (playbook A1 — that would drag in a `WeakPreference` on `↥Z × ℝ` needing
  construction). `π(p)` follows the `productionFunction` pattern (L06-D7): the attained
  `IsGreatest` of the profit image, carried by an *existence*-of-max premise (`sSup`
  rejected — junk `0` dissolves the presupposition). `z(p)` follows the `demand` /
  `hicksianDemand` pattern (L06-D4/D5): `.choose` of an `∃!` premise over
  `IsProducerSolution` (playbook A6). `π` needs only `∃` (existence of the max value —
  value uniqueness is automatic, `IsGreatest.unique`) while `z(p)` needs `∃!` (a unique
  maximizer): the extractor's load-bearing split (R5), kept distinct. Full rationale in
  the file docstring (`Lecture06/SupplyFunction.lean`, § "Modeling").

**(a) `IsProducerSolution` — the producer's-problem solution notion:**

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` commodities (extractor's inferred `K ≥ 1`) — the ambient dimension of the plan space `ℝ^K` | `{K : ℕ}` (implicit param), no typeclass | FAITHFUL | number of commodities; left **free** (no `K ≥ 1`), matching L04-D1 / L05 / L06-D3–D8 — `K = 0` a faithful degenerate case that *contains* the book's `K ≥ 1` content; nothing added |
| (standing) technology `Z ⊆ ℝ^K` — a set of production combinations under the output/input sign convention | `(Z : Set (Fin K → ℝ))` | FAITHFUL | L06-D6's vocabulary reused exactly — a bare set of the full space, nothing bundled; the sign convention is interpretive (L06-D6); **none** of the five menu assumptions (`0 ∈ Z`, `NoFreeLunch`, `FreeDisposal`, `IsClosed`, `Convex`) imposed (flag 3) |
| "the producer's problem is defined as `max_{z∈Z} p∙z`" — the price vector `p` (unrestricted; flag 2) | `(p : Fin K → ℝ)`, no positivity | FAITHFUL | the passage states no restriction on `p` (e.g. `p ≥ 0`); totalized over all of `Fin K → ℝ` (the `budgetSet` / `producerChoiceSet` precedent, playbook A5), any positivity a caller's own antecedent |
| — (definiendum) — "`z` solves `max_{z∈Z} p∙z`": a feasible plan maximizing profit | `(z : Fin K → ℝ) : Prop := z ∈ Z ∧ ∀ z' ∈ Z, (∑ k, p k * z' k) ≤ (∑ k, p k * z k)` | FAITHFUL | feasibility (`z ∈ Z`) ∧ profit-maximality over `Z`, the inner product written out; the order on the profit `ℝ`, so no typeclass on the plan carrier `Fin K → ℝ` (playbook A2/A3); the argmax twin of `IsDualSolution` (L06-D5) with the inequality flipped and the feasible set `= Z`; a Definition has no conclusion to launder |

**(b) `profitFunction` — the profit function `π(p) = max_{z∈Z} p∙z`:**

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` commodities; technology `Z ⊆ ℝ^K`; price `p` (as (a)) | `{K : ℕ}`, `(Z : Set (Fin K → ℝ))`, `(p : Fin K → ℝ)` | FAITHFUL | as (a) — free `K`, bare-set `Z`, unrestricted `p` |
| — (implicit; the book's `max` presupposes an attained greatest element) | `(hex : ∃ y, IsGreatest ((fun z => ∑ k, p k * z k) '' Z) y)` | LEAN-ONLY | `π(p) = max_{z∈Z} p∙z` silently presupposes the profit image `{p∙z \| z ∈ Z}` has an attained greatest element (nonempty + bounded above + attained); made an explicit, disclosed premise (the exact `productionFunction` `hwd` pattern, L06-D7; playbook A6/A7 disclosure). Changes no mathematics — it is precisely the condition under which the book's `max`-formula is well-formed; `∃` (not `∃!`) suffices, value uniqueness derived (`IsGreatest.unique`), so `π` is defined wherever the max value exists even with several maximizers (R5). `Z`-nonemptiness (flag 1) subsumed. NOT secured by quietly assuming a menu assumption (that would smuggle conditions) |
| — (definiendum) — "`π(p) = max_{z∈Z} p∙z`" | `:= hex.choose`, the greatest element of the profit image | FAITHFUL | the constructed value: `IsGreatest s y = y ∈ s ∧ y ∈ upperBounds s` is the attained max exactly, unique in `ℝ`, so the choice-extracted witness *is* the maximum; `sSup` rejected (junk `0` on empty/unbounded image, dissolving the presupposition — the `productionFunction` reason); a Definition has no conclusion to launder |

**(c) `supplyFunction` — the supply function `z(p)`:**

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` commodities; technology `Z ⊆ ℝ^K`; price `p` (as (a)) | `{K : ℕ}`, `(Z : Set (Fin K → ℝ))`, `(p : Fin K → ℝ)` | FAITHFUL | as (a) |
| "When the producer's problem has a unique solution, we denote it by `z(p)`" — the well-definedness proviso | `(hwd : ∃! z, IsProducerSolution Z p z)` | FAITHFUL | the book's own explicit conditional under which the notation `z(p)` is defined — existence together with uniqueness of the maximizing plan; a genuine denotation premise for a choice-extracted definition (the exact `demand` / `hicksianDemand` `∃!` pattern, L06-D4/D5; playbook A6), **not** determined by the def's own setup (an arbitrary bounded/unbounded `Z` need have no unique maximizer — the book's own remark says a unique solution requires extra assumptions), so not laundering; existence is *asserted* inside `hwd`, never separately re-proven or smuggled. `Z`-nonemptiness (flag 1) subsumed |
| — (definiendum) — "we denote it by `z(p)`" — that unique solution | `... : Fin K → ℝ := hwd.exists.choose` | FAITHFUL | the constructed plan — the unique producer solution, extracted from `hwd` by `Classical.choice`; a raw production vector in the ambient `Fin K → ℝ` (its feasibility `z(p) ∈ Z` delivered by `supplyFunction_isProducerSolution`), so it "specifies both supply of outputs and demand for inputs" (positive/negative components of one vector); a Definition has no conclusion to launder |

- **Instances:** none. (No typeclass on `K` or on the plan carrier `Fin K → ℝ` beyond
  its standard ambient Pi structure — the profit sum `∑ₖ pₖ zₖ` sums over the finite
  *index* `Fin K` (automatic `Fintype (Fin K)`), **not** a `[Fintype]` on the commodity
  carrier, playbook A2; the order/`IsGreatest` sit on the codomain `ℝ`.
  `profitFunction` / `supplyFunction` are `noncomputable` via `Classical.choice` — an
  axiom use, not a typeclass; no `[Fintype]`, `[DecidableEq]`, `[LinearOrder]`, no
  `K ≥ 1`.)
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md §2.5,
  §7 red lines 4–6): any of the five menu assumptions on `Z` (`0 ∈ Z`, `NoFreeLunch`,
  `FreeDisposal`, `IsClosed`, `Convex ℝ Z` — the producer-supply subsection assumes
  none, flag 3); the `e.g.` remark's two example conditions — `Z` **bounded from
  above** and `Z` **strictly convex** — are illustrative sufficient-flavoured examples
  in a non-committal remark, NOT premises of any definition here (see the scope note
  below); price positivity `p ≥ 0` (flag 2, carried by a caller); a separate
  `Z.Nonempty` (flag 1 — subsumed by `hex` / `hwd`); `K ≥ 1`, finiteness of the
  commodity carrier, decidability.
- **Scope — the existence/uniqueness remark is NOT rendered (extractor's type call;
  flag 4):** the book's sentence "The existence of a unique solution … requires some
  additional assumptions, e.g. that `Z` be bounded from above … and that `Z` be
  strictly convex" is a non-committal `e.g.` **remark**, not a proved proposition — it
  asserts no `bounded + strictly convex ⇒ ∃! maximizer` implication and claims no
  necessity. It is deliberately left unformalized (no theorem, no `def` for its two
  example conditions): turning it into a hypothesis-laden proposition would fabricate a
  claim the book does not make. Extractor flag 4 (the strict-convexity phrasing omits
  `z ≠ z'`; standard reading = distinctness = Mathlib `StrictConvex ℝ Z`) is therefore
  not resolved *here* — it would be owned by a future item that formalizes the remark,
  if any; noted so it is not silently inherited.
- **Laundering:** none to launder — all three are Definitions with no conclusion.
  `hex` and `hwd` are genuine external well-definedness inputs (the caller exhibits
  them; they are false for, e.g., an output-unbounded `Z` (`hex`) or a `Z` with tied
  maximizers (`hwd`), so neither is mathematically determined by the setup); existence
  is *asserted* inside them, never re-proven or disguised. The accompanying
  existence/uniqueness remark and the duality remark (Fig 6.3, "similar to the
  consumer's dual problem") are commentary, neither assumed nor encoded.
- **Verdict:** all rows FAITHFUL except one LEAN-ONLY (`profitFunction`'s `hex`
  attained-max premise — the silent `max`-notation presupposition, the `productionFunction`
  precedent); **no DRIFT**. Note the deliberate premise asymmetry: `supplyFunction`'s
  `∃!` is FAITHFUL (the book's *explicit* "when … has a unique solution" proviso, the
  `demand` precedent) while `profitFunction`'s `∃` is LEAN-ONLY (the book writes
  `π = max` with no existence clause). Flagged for gate (a): the one LEAN-ONLY row; the
  scope call not to formalize the `e.g.` remark (with flag 4 deferred). Satisfiability
  check (real-valued ⇒ no `decide`): on the concrete `K = 1` model
  `Z = {z | z 0 ≤ 1}` (bounded above) at `p ≡ 1` (profit `= z 0`), all three
  definitions were instantiated and proven jointly satisfiable — `IsProducerSolution`
  holds at the maximizer `z ≡ 1` yet *fails* at the zero plan (satisfiable and not
  trivially universal); `∃! z, IsProducerSolution` and `∃ y, IsGreatest (profit '' Z) y`
  both proven, so `supplyFunction` (`= z ≡ 1`) and `profitFunction` (`= 1`) instantiate
  and are pinned — neither vacuous nor degenerate.

---

### `L06-C8` — `Rubinstein.Lecture06.supplyFunction_scale_invariant` (+ 3 more)

- **Lean names** (the book's three properties of the supply function, in
  `SupplyProperties.lean`; property 3 split into its main inequality and its
  single-coordinate specialization):
  - **(1)** `supplyFunction_scale_invariant` — homogeneity of degree zero, `z(λp) = z(p)`.
  - **(2)** `supplyFunction_continuous` — `z` is continuous (asserted in the book, no proof).
  - **(3a)** `supplyFunction_law_of_supply` — the law of supply, `(p − p′)∙[z(p) − z(p′)] > 0`.
  - **(3b)** `supplyFunction_coord_lt_of_price_increase` — the specialization: only the
    `k`'th price rises ⇒ `zₖ` strictly increases.
- **Book:** Lecture 6 "More Economic Agents", Part III "A Producer", § "The Supply
  Function of the Profit-Maximizing Producer", printed p. 92 (PDF p. 102); an inline
  unlabelled **numbered list** ("Following are some properties of the supply function
  which are analogous to those of the consumer's dual problem: 1. `z(λp) = z(p)` … 2.
  `z` is continuous. 3. If `z(p) ≠ z(p′)`, we have `(p − p′)∙[z(p) − z(p′)] = … > 0`; in
  particular, if (only) the `k`'th price increases, then `zₖ` increases …"). ·
  **Type:** Claim(s) (unlabelled; property 3 stated with an embedded proof, property 1
  with a one-line justification, property 2 asserted with no proof). · **Statement:**
  the supply function `z(p)` (`supplyFunction`, L06-D9 — the unique profit-maximizing
  plan) satisfies (1) `z(λp) = z(p)` for `λ > 0`; (2) `z` is continuous in `p`; (3) for
  `p, p′` with `z(p) ≠ z(p′)`, `(p − p′)∙[z(p) − z(p′)] > 0`, and if `p, p′` differ only
  in coordinate `k` with `pₖ > p′ₖ` then `zₖ(p) > zₖ(p′)`.
- **Modeling:** four **separate** theorems (property 3 split into 3a/3b), so each
  property's distinct hypothesis footprint is visible — the sibling `L06-C6` (Hicksian
  properties) practice, which the book itself names as the analogue. The properties are
  about the registered `supplyFunction` (L06-D9), the *choice-extracted* idiom
  (`supplyFunction Z p hwd`, the exact in-file `hicksianDemand_scale_invariant` /
  `hicksianDemand_law_of_demand` shape); the book's "when the producer's problem has a
  unique solution" is carried as an `∃!` well-definedness datum per price named. Prices
  unrestricted over `Fin K → ℝ` (no positivity — extractor flag 5); dot products written
  out as `∑ₖ …` (playbook A2); supply codomain the **raw** `Fin K → ℝ`, coordinates
  `(z p) k` with **no** `.val` (contrast the Hicksian `↥(nonnegOrthant K)`).
  **Technology structure — property-2-only.** For the *algebraic* properties 1 and 3
  (`z(λp)=z(p)`, the law of supply — identities that hold for an arbitrary technology),
  `Z` is the bare `Set (Fin K → ℝ)` with none of p. 89's five menu assumptions nor the
  p. 91 `e.g.` conditions imposed — imposing structure there would silently strengthen
  (flag 2/6). Property **2 (continuity) is the exception**: it genuinely rests on the
  regularity the book imposes on the producer's choice set *in this section* — p. 91
  "the existence of a unique solution … requires … that Z be bounded from above … and
  that Z be strictly convex", and p. 92 "Structure (i.e., continuity and convexity) is
  imposed on the … choice set". So `supplyFunction_continuous` alone carries
  `IsClosed Z` + `Convex ℝ Z` (the L06-D6 renderings of the book's technology
  assumptions 4/5) + bounded-above (`∃ B, ∀ z ∈ Z, ∀ k, z k ≤ B`, the p. 91 clause
  verbatim) — the choice-set-side analogue of the book-named dual `L06-C6`, whose
  Hicksian continuity imposes structure on the *preference* (monotone + continuous).
  Plain `Convex` not `StrictConvex` (strict convexity's uniqueness role is carried by the
  `∃!` data) and bounded **above only** (plans carry negative input components — `Z`
  unbounded below): no compactness / strict convexity is added past the book. Property 2
  also uses a **per-`p′` well-definedness** on the neighborhood quantifier — continuity
  relative to `z`'s domain of definition — a deliberate deviation from the ambient-domain
  `hicksianDemand_continuous` idiom, forced by the unrestricted prices (an ambient
  `∀ p, ∃! z` would hold only for singleton `Z`, via the `p = 0` tie, making the property
  near-vacuous). Full rationale in the file docstring
  (`Lecture06/SupplyProperties.lean`, § "Modeling decisions").

**(1) `supplyFunction_scale_invariant` — homogeneity of degree zero (`z(λp) = z(p)`).**

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` commodities (inferred `K ≥ 1`) | `{K : ℕ}`, no typeclass | FAITHFUL | free (no `K ≥ 1`), matching L04/L05/L06-D9; `K = 0` a faithful degenerate case |
| (standing) technology `Z ⊆ ℝ^K` | `(Z : Set (Fin K → ℝ))` | FAITHFUL | L06-D6/D9 bare set; none of the five menu assumptions, none of the `e.g.` remark's conditions (flag 2) |
| price vector `p` (unrestricted, flag 5) | `(p : Fin K → ℝ)`, no positivity | FAITHFUL | totalized over all of `Fin K → ℝ`; no `p ≫ 0` (that appears only later, cost function) |
| "for all `λ`" — unquantified in the book; inferred `λ > 0` (extractor flag 1) | `(lam : ℝ) (hlam : 0 < lam)` | FAITHFUL | **[FLAGGED — inferred range, gate (a)]** homogeneity of degree zero holds only for positive scaling; the book's own justification ("the producer's preference relation is identical for `p` and `λp`", i.e. the profit ranking is unchanged) is valid exactly for `λ > 0` (`λ = 0` makes every plan a maximizer, `λ < 0` flips max↔min); literal unrestricted `λ` would be false. The exactly-parallel Part-II property 1 `hicksianDemand_scale_invariant` carries the same |
| "when the producer's problem has a unique solution" — at `p` | `(hwd : ∃! z, IsProducerSolution Z p z)` | FAITHFUL | the book's own denotation proviso (L06-D9's `hwd`) at price `p`; a genuine well-definedness datum the dependency `supplyFunction` carries, not a laundered result |
| "when the producer's problem has a unique solution" — at `λp` (so the term `z(λp)` denotes) | `(hwdlam : ∃! z, IsProducerSolution Z (fun k => lam * p k) z)` | FAITHFUL | **[FLAGGED — gate (a): derivable but denotational]** the domain condition "`z(λp)` is defined", needed to even *write* the LHS term `supplyFunction Z (λp) hwdlam`; the exact `hicksianDemand_scale_invariant` precedent. Uniqueness at `λp` is *derivable* from `hwd` for `λ > 0` (positive rescaling preserves the argmax set), but this is a denotational precondition of the notation, not the conclusion in disguise — the conclusion is the equation, not "`z(λp)` well-defined". Not laundering |
| — (conclusion) — "`z(λp) = z(p)`" | `supplyFunction Z (fun k => lam * p k) hwdlam = supplyFunction Z p hwd` | FAITHFUL | the equation (to be proven), book orientation `z(λp) = z(p)`; the scaled maximizer equals the original |

**(2) `supplyFunction_continuous` — the supply function is continuous.**

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`; technology `Z ⊆ ℝ^K` (as (1)) | `{K : ℕ}`, `(Z : Set (Fin K → ℝ))` | FAITHFUL | as (1) |
| p. 92 "Structure (i.e., **continuity** …) is imposed on the … choice set" — `Z` closed | `(hZclosed : IsClosed Z)` | FAITHFUL | **[FLAGGED — gate (a): re-scoping]** the book's own producer-section structure on the choice set; a set's "continuity" = closedness — the exact L06-D6 (`Technology.lean`) rendering of the book's technology assumption 4, restored here because continuity (unlike properties 1/3) rests on it. The Wave-1 arbitrary-`Z` statement dropped it (too weak); this is the book-named dual `L06-C6`'s discipline (structure on the constraint), on the choice set here. Not a laundered result — a genuine external structural datum the caller supplies (false for a non-closed `Z`) |
| p. 91 / p. 92 "**strictly convex**" / "convexity is imposed on the … choice set" — `Z` convex | `(hZconvex : Convex ℝ Z)` | FAITHFUL | **[FLAGGED — gate (a): re-scoping]** the L06-D6 rendering of the book's technology assumption 5. **Plain `Convex`, not `StrictConvex`** — strict convexity's role in the book is to *force* a unique maximizer, and that uniqueness is already carried by the `∃!` data (`hwd` / `hwd′`), so `Convex` is the *weaker* faithful hypothesis; using `StrictConvex` would strengthen past what the `∃!` guard already supplies. A genuine external structural datum, not a laundered result |
| p. 91 "Z **bounded from above** (there is some bound B such that B ≥ zₖ for any z ∈ Z)" | `(_hZbdd : ∃ B : ℝ, ∀ z ∈ Z, ∀ k, z k ≤ B)` | FAITHFUL | **[FLAGGED — gate (a): re-scoping]** the p. 91 clause rendered verbatim — a single scalar bound `B ≥ zₖ` on every coordinate. Bounded **above only**: production plans carry negative input components, so `Z` is unbounded below — **no** `BddBelow` / compactness is added (that would strengthen past the book, which says bounded *above*). A genuine external structural datum |
| base price `p` (unrestricted, flag 5) | `(p : Fin K → ℝ)` | FAITHFUL | as (1); the point continuity is asserted at — no positivity added (flag 5 respected; the structure sits on `Z`, not on `p`) |
| "when the producer's problem has a unique solution" — at the base price `p` | `(hwd : ∃! z, IsProducerSolution Z p z)` | FAITHFUL | the L06-D9 denotation proviso at `p`; the domain condition that `z(p)` is defined |
| — (conclusion, incl. its per-`p′` domain guard) — "`z` is continuous" | `∀ ε > 0, ∃ δ > 0, ∀ p′, ∀ (hwd′ : ∃! z, IsProducerSolution Z p′ z), √(∑ₖ (p′ₖ − pₖ)²) < δ → √(∑ₖ (zₖ(p′) − zₖ(p))²) < ε` | FAITHFUL | continuity **relative to `z`'s domain** (the honest reading for a partial function): the per-`p′` `hwd′` (inside the conclusion's `∀`, a domain guard, not a premise) restricts the comparison to prices where `z(p′)` is defined; explicit Euclidean distances, no carrier typeclass (playbook A2/A3). The book asserts continuity with no proof (flag 4 — a durable source fact). The per-`p′` form (not an ambient `∀ p, ∃! z`) is **[FLAGGED — gate (a): modeling]** the non-degenerate rendering forced by unrestricted prices (ambient form ⇒ singleton `Z` only, via the `p = 0` tie) |

**(3a) `supplyFunction_law_of_supply` — the law of supply (main inequality).**

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`; technology `Z` (as (1)) | `{K : ℕ}`, `(Z : Set (Fin K → ℝ))` | FAITHFUL | as (1) |
| price vectors `p, p′` (unrestricted, flag 5) | `(p p' : Fin K → ℝ)` | FAITHFUL | as (1), both prices |
| "when … has a unique solution" — at `p` and at `p′` | `(hwd : ∃! z, IsProducerSolution Z p z)`, `(hwd' : ∃! z, IsProducerSolution Z p' z)` | FAITHFUL | the L06-D9 denotation provisos at the two prices the inequality names; well-definedness data, not laundered results |
| "If `z(p) ≠ z(p′)`" — the book's own antecedent | `(hne : supplyFunction Z p hwd ≠ supplyFunction Z p' hwd')` | FAITHFUL | the book's explicit hypothesis; the strictness rides on it (the *unique* maximizers make each summand of the displayed split strictly positive once the plans differ) |
| — (conclusion) — "`(p − p′)∙[z(p) − z(p′)] > 0`" | `0 < ∑ k, (p k - p' k) * (supplyFunction Z p hwd k - supplyFunction Z p' hwd' k)` | FAITHFUL | the strict dot-product inequality (to be proven); book orientation `p − p′` and `z(p) − z(p′)`, written out as `∑ₖ`, raw codomain (no `.val`). Strict (`0 < …`), unlike the weak dual `hicksianDemand_law_of_demand` — the "law of supply" for the standard, uniqueness-carrying supply function. The displayed algebraic split is a proof step, not a separate registered claim |

**(3b) `supplyFunction_coord_lt_of_price_increase` — single-coordinate specialization.**

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`; technology `Z`; prices `p, p′` (as (3a)) | `{K}`, `(Z …)`, `(p p' : Fin K → ℝ)` | FAITHFUL | as (3a) |
| "the `k`'th price" — the coordinate | `(k : Fin K)` | FAITHFUL | the distinguished commodity index |
| "if (only) the `k`'th price increases" — `pₖ > p′ₖ`, only coordinate `k` changing | `(hpk : p' k < p k)`, `(hpj : ∀ j, j ≠ k → p j = p' j)` | FAITHFUL | `hpk`: `p` has the higher `k`'th price (the "increase" from `p′` to `p`); `hpj`: `p, p′` agree off coordinate `k` (the book's "(only) the `k`'th") |
| "when … has a unique solution" — at `p` and `p′` | `(hwd : ∃! z, IsProducerSolution Z p z)`, `(hwd' : ∃! z, IsProducerSolution Z p' z)` | FAITHFUL | as (3a) |
| standing hypothesis of property 3: "If `z(p) ≠ z(p′)`" (extractor flag 3) | `(hne : supplyFunction Z p hwd ≠ supplyFunction Z p' hwd')` | FAITHFUL | the specialization is stated *under* property 3's own `z(p) ≠ z(p′)`; with only coordinate `k` differing, that distinctness forces `zₖ(p) ≠ zₖ(p′)` and the main law pins `zₖ(p) > zₖ(p′)`. Without it (`z(p) = z(p′)`) `zₖ` is unchanged — so the strictness is rendered *conditionally*, not as an unconditional strict-increase claim (flag 3) |
| — (conclusion) — "`zₖ` increases", i.e. `zₖ(p) > zₖ(p′)` | `supplyFunction Z p' hwd' k < supplyFunction Z p hwd k` | FAITHFUL | the strict coordinate increase (to be proven); the economic reading (output `k`, `zₖ > 0`: supply rises; input `k`, `zₖ < 0`: demand `−zₖ` falls) is interpretive, carried by this one strict inequality |

- **Instances:** none, on all four — no typeclass on `K` or on the plan carrier
  `Fin K → ℝ` (the profit sum `∑ₖ pₖ zₖ` sums over the finite *index* `Fin K`, automatic
  `Fintype (Fin K)`, playbook A2, **not** a `[Fintype]` on the commodity carrier); every
  datum (`Z`, prices, `hwd` provisos, and property 2's `hZclosed` / `hZconvex` /
  `_hZbdd`) is an explicit `Prop`-valued parameter, each statement `Prop`-valued. No
  `[Fintype]`, `[DecidableEq]`, `[LinearOrder]`, `[MetricSpace]`, `[TopologicalSpace]`,
  no `K ≥ 1`. Property 2's `IsClosed Z` and `Convex ℝ Z` use the **ambient** structure
  of `Fin K → ℝ` — the standard product topology and `ℝ`-module, automatic instances
  inherent to the Pi type — and are *predicates about `Z` supplied as hypotheses*, **not**
  typeclass parameters added to the carrier `K` (so no carrier-strengthening instance is
  introduced — §7 red line 6). `supplyFunction` is `noncomputable` via `Classical.choice`
  (an axiom use inside the reused L06-D9 object, not a typeclass here).
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md §2.5,
  §7 red lines 4–6): on the *algebraic* properties 1, 3a, 3b — **none** of the five menu
  assumptions and **none** of the p. 91 `e.g.` conditions (they hold for arbitrary `Z`).
  On property 2 (continuity), `IsClosed Z` + `Convex ℝ Z` + bounded-above **are** imposed
  (the book's own producer-section structure, p. 91/p. 92 — see the (2) table), but even
  there the following are **NOT** added: the other three menu assumptions `0 ∈ Z`,
  `NoFreeLunch`, `FreeDisposal`; **`StrictConvex ℝ Z`** (the book's word is "strictly
  convex", but its uniqueness role is carried by the `∃!` data, so plain `Convex` is the
  weaker faithful choice); **`BddBelow` / `IsCompact`** (the book says bounded *above*
  only — plans have negative input components, `Z` unbounded below — so no compactness);
  price positivity `p ≫ 0` (flag 5); a separate `Z.Nonempty` (subsumed by each `hwd`);
  `K ≥ 1`, finiteness/decidability of the commodity carrier.
- **Laundering:** none. Every conclusion (the equation `z(λp)=z(p)`, the ε–δ continuity,
  the strict dot-product inequality, the strict coordinate increase) sits in the
  conclusion, not among the premises. Every `hwd` / `hwd′` is a genuine denotation
  proviso (the L06-D9 `∃!` under which the `z(·)` term exists — false for a `Z` with tied
  maximizers, so not determined by the setup), never a result disguised as a premise;
  `hne` is the book's own "If `z(p) ≠ z(p′)`" antecedent, not a laundered fact. Property
  2's three structural hypotheses (`hZclosed`, `hZconvex`, `_hZbdd`) are genuine external
  structural data the caller supplies — each is a property *of `Z`* (false for a suitable
  `Z`, e.g. a non-closed / non-convex / output-unbounded technology), not the continuity
  conclusion in disguise, and none is mathematically determined by the def's setup. In
  property 1 the second datum `hwdlam` is derivable-in-principle from `hwd` for `λ > 0`,
  but is carried as the denotational precondition of writing `z(λp)` (the
  `hicksianDemand_scale_invariant` precedent), not as the (equation) conclusion in
  disguise — flagged for gate (a), not laundering.
- **Verdict:** every row **FAITHFUL**; **no LEAN-ONLY, no DRIFT**. Flagged for gate (a)
  (all FAITHFUL-but-surfaced, none silent): (i) the inferred `λ > 0` in property 1
  (extractor flag 1); (ii) property 1's second denotation datum `hwdlam` (derivable for
  `λ > 0`, carried as a denotational necessity, the surveyor's R3 question); (iii)
  property 2's per-`p′` continuity form (the modeling deviation from the ambient-domain
  Hicksian idiom, chosen to avoid the `p = 0` near-vacuity under unrestricted prices);
  (iv) **property 2's three structural hypotheses `hZclosed` / `hZconvex` / `_hZbdd`** —
  the statement-defect re-scoping restoring the book's own producer-section structure on
  `Z` (p. 91 "bounded from above … strictly convex"; p. 92 "structure … imposed on the
  … choice set"), which the too-weak Wave-1 arbitrary-`Z` statement had dropped; taken at
  the *weakest* faithful strength (plain `Convex`, bounded *above* only — no strict
  convexity, no compactness), the choice-set-side analogue of the book-named dual `L06-C6`.
  **Satisfiability check** (real-valued ⇒ no `decide`; concrete witnesses machine-checked):
  *Properties 1, 3a, 3b* (arbitrary `Z`) on the two-point technology `Z = {![1,0], ![0,1]}`
  over `Fin 2 → ℝ`: at `p = ![2,1]` the unique solution is `![1,0]` and at `p′ = ![1,2]`
  it is `![0,1]` (each `∃!` and each `supplyFunction` value proven), so `z(p) ≠ z(p′)`
  (`hne` satisfiable) and the law-of-supply conclusion `0 < (2−1)(1−0) + (1−2)(0−1) = 2`
  proven to *hold* (correct orientation, not too strong); property 1 at `λ = 3`
  (`z(![6,3]) = z(![2,1]) = ![1,0]`) and the coordinate specialization at `p = ![2,1]`,
  `p′ = ![0,1]` (differ only in coordinate 0, `2 > 0`; conclusion `0 < 1` proven) both
  instantiate with satisfiable hypotheses. *Property 2* (re-scoped, so its structural
  hypotheses must be jointly satisfiable) on the `Fin 1 → ℝ` half-line
  `Z = {z | z 0 ≤ 1}` — closed, convex, bounded above (B = 1), unbounded below: all of
  `IsClosed Z`, `Convex ℝ Z`, `∃ B, ∀ z ∈ Z, ∀ k, z k ≤ B`, and `∃! z, IsProducerSolution
  Z p z` at the base `p = 2` were machine-proven jointly satisfiable, together with a
  **distinct** nearby domain price `p′ = 3 ≠ 2` also carrying `∃!` (both with unique
  maximizer `z ≡ 1`) — so the per-`p′` neighborhood guard is non-vacuous *and* genuinely
  selective (`q 0 ≤ 0` has no / non-unique maximizer, excluded). None of the four
  statements is `False` or vacuous on its model.

---

### `L06-C9` — `Rubinstein.Lecture06.profitFunction_scale_hom` (+ 6 more)

- **Lean names** (the book's five numbered properties of the profit function `π(p)`,
  rendered as seven top-level theorems — Hotelling's lemma (property 4) split into its
  three linked assertions, each hypothesis footprint kept visible):
  - **(1)** `profitFunction_scale_hom` — positive homogeneity of degree one,
    `π(λp) = λπ(p)`.
  - **(2)** `profitFunction_continuous` — `π` is continuous.
  - **(3)** `profitFunction_convex` — `π` is convex in prices.
  - **(4a)** `profitFunction_ge_supply_dot` — the supporting inequality
    `p∙z(p∗) ≤ π(p)`.
  - **(4b)** `profitFunction_hyperplane_tangent` — the hyperplane
    `{(p, π) | π = p∙z(p∗)}` is tangent to (supports) the graph of `π` at `(p∗, π(p∗))`.
  - **(4c)** `profitFunction_hotelling_gradient` — Hotelling's gradient formula
    `∂π/∂pₖ(p∗) = zₖ(p∗)`, under `π`'s book-cited differentiability.
  - **(5)** `supplyFunction_substitution_symmetric` — symmetry of the substitution
    matrix `∂zⱼ/∂pₖ(p∗) = ∂zₖ/∂pⱼ(p∗)`, under `π ∈ C²`.
  - *Internal statement-vocabulary (unregistered, CLAUDE.md §2.8):*
    `HasPriceGradientField` — the elementary gradient field `∇π` of a function of the
    price vector (the price-only counterpart of L04-C12's `HasGradientField` /
    L06-CL1's `HasIndirectGradientField`), used by property 4c. (Property 5 uses
    Mathlib's `ContDiff ℝ 2` / `fderiv` instead — see Modeling bullet 5.)
- **Book:** Lecture 6 "More Economic Agents", Part III "A Producer", § "The Supply
  Function of the Profit-Maximizing Producer", printed p. 92 (PDF p. 102); an inline
  **numbered list of five properties** ("And here are some properties of the profit
  function"), properties 1–2 asserted as corollaries of the supply-function
  properties, 3 with an inline proof, 4 (Hotelling) with an elementary part plus a
  differentiability part **cited to Kreps (2013), not proven in the book**, 5 a
  conditional on twice-continuous-differentiability. · **Type:** Claim(s)
  (unlabelled). · **Statement:** the profit function `π(p) = max_{z∈Z} p∙z`
  (`profitFunction`, L06-D9) and the supply function `z(p)` (`supplyFunction`, L06-D9)
  satisfy: (1) `π(λp) = λπ(p)` for `λ > 0`; (2) `π` continuous; (3) `π` convex,
  `π(λp + (1−λ)p′) ≤ λπ(p) + (1−λ)π(p′)`; (4) Hotelling's lemma — `p∙z(p∗) ≤ π(p)`,
  the induced supporting-hyperplane tangency, and `∂π/∂pₖ(p∗) = zₖ(p∗)`; (5) if `π`
  is `C²`, `∂zⱼ/∂pₖ(p∗) = ∂zₖ/∂pⱼ(p∗)`.
- **Modeling** (delegated / flagged calls resolved and surfaced for gate (a); full
  rationale in the code section docstring, `Lecture06/ProfitProperties.lean`):
  1. **Stated about the registered `profitFunction` / `supplyFunction` (L06-D9)**, with
     the book's definedness data carried per price each property names: `π(p)` carries
     `hex : ∃ y, IsGreatest ((fun z => ∑ k, p k * z k) '' Z) y` (the max value exists),
     `z(p)` carries `hwd : ∃! z, IsProducerSolution Z p z` (the unique solution exists)
     — the exact presuppositions of L06-D9's partial functions instantiated, the
     supply-side twin `SupplyProperties.lean` (L06-C8) / Hicksian `HicksianProperties.lean`
     (L06-C6) idiom. Property 2's continuity carries **per-`p′` `hwd′` / `hex′`** on the
     neighbourhood quantifier (continuity relative to the domain of the partial functions;
     the `supplyFunction_continuous` treatment, avoiding the near-vacuity an ambient datum
     would suffer at `p = 0` under unrestricted prices).
  1b. **Property 2 re-scoped to the book's own producer-section structure on `Z`
     (statement-defect loop-back).** The Wave-1 arbitrary-`Z` continuity statement was
     refuted by a concrete counterexample (an output-unbounded closed convex `Z` on which
     `π` jumps). Like the supply-side twin `supplyFunction_continuous` (L06-C8, the cited
     precedent), continuity genuinely rests on the regularity the book imposes on the
     choice set *in this section* (p. 91 "bounded from above … strictly convex"; p. 92
     "structure … imposed on the … choice set"). So `profitFunction_continuous` alone
     carries `IsClosed Z` + `Convex ℝ Z` + bounded-above `∃ B, ∀ z ∈ Z, ∀ k, z k ≤ B`,
     taken at the *weakest* faithful strength (plain `Convex` not `StrictConvex`; bounded
     *above* only, no compactness). Its domain data are the **unique-solution** `hwd` /
     `hwd′` (the book's own derivation route "follows from the continuity of the supply
     function", `π(p) = p∙z(p)`), plus `hex` / `hex′` for the `profitFunction` symbol
     (derivable from `hwd` / `hwd′`, carried denotationally — the 4b `hwdstar` + `hexstar`
     dual-datum pattern).
  2. **Property 1's `λ > 0` (flag F1)** — the book writes `π(λp) = λπ(p)` unrestricted
     but justifies it "follows from `z(λp) = z(p)`", the supply-side homogeneity of
     degree zero valid only for positive scaling (`λ < 0` turns max into min). `0 < lam`
     surfaces the inferred positive-homogeneity-of-degree-one domain, the same as the
     twins `supplyFunction_scale_invariant` (L06-C8) / `expenditure_scale_linear` (L06-C6).
  3. **Property 3 = the explicit inequality, NOT Mathlib `ConvexOn` (the primary drift
     seam; flag F2's `λ ∈ [0,1]`)** — `ConvexOn ℝ s f` bundles `Convex ℝ s` (the price
     *domain* is a convex set), a condition the book's "convex function" claim does not
     assert; and `π` is a partial function with no total `f` to feed `ConvexOn`. Rendered
     as the explicit inequality at the combined point (the `expenditure_concave`, L06-C6,
     idiom, sign-mirrored), `λ ∈ [0,1]` from the book's own proof. The combined maximizer
     `z∗` of the displayed proof is a proof step, **not** surfaced as a premise (which
     would launder it).
  4. **Property 4 split into three (flag F5), the elementary parts independent of the
     cited differentiability (flag F3)** — 4a/4b are elementary (feasibility + the max's
     upper-bound property); "tangent" of 4b is the **supporting-hyperplane** pair the
     book's own justification gives (through-point + global weak domination), the
     `expenditure_hyperplane_supporting` (L06-C6) / `roy_hyperplane_supporting` (L06-CL1)
     reading, no differentiability. 4c's differentiability of `π` is the book's own
     **externally-cited (Kreps 2013), not-proven** antecedent, carried as a *stated
     antecedent* — a total `pi` tied to the profit function by `hrep`, its elementary
     gradient field `g` (`HasPriceGradientField`, not Mathlib `fderiv`), **and the datum
     `hdef` that `π` is defined on a neighbourhood of `p∗`** (statement-defect loop-back:
     the Wave-1 statement omitted it and was unprovable — "`π` differentiable at `p∗`"
     presupposes `π` defined near `p∗`, without which `hrep` says nothing about `π` near
     `p∗` and the local supporting inequality `π(p) ≥ p∙z(p∗)` pinning the gradient cannot
     be formed). The gradient formula is in the **conclusion**, so differentiability is
     never a laundered premise (flag F3, CLAUDE.md §2.5; the `roy_identity`, L06-CL1,
     treatment).
  5. **Property 5's `C²` rendered via Mathlib `ContDiff ℝ 2` (flag F3, the C² antecedent;
     statement-defect loop-back).** The symmetry conclusion *is* Clairaut / Schwarz, whose
     only reachable proof is Mathlib's (`ContDiffAt.isSymmSndFDerivAt`), stated for the
     Fréchet second derivative — the Wave-1 elementary `HasPriceGradientField` rendering
     was unprovable (elementary Clairaut is a large analytic kernel with no project
     precedent). So the book's own "twice continuously differentiable" is rendered verbatim
     as `hpi : ContDiff ℝ 2 pi`, with the substitution-matrix symmetry spelled out via
     `fderiv`. Uses Mathlib's **ambient** normed structure on the concrete `Fin K → ℝ` (its
     canonical Pi norm — an inferred instance on a concrete type, no signature typeclass
     binder, so no red-line-6 weakening; the same ambient status as property-2's `IsClosed`
     / `Convex`). [Surfaced for gate (a): the *hypothesis* — `π` twice continuously
     differentiable — is the book's own explicit condition, FAITHFUL; the *modeling shift*
     from 4c's elementary `HasPriceGradientField` to Mathlib `ContDiff ℝ 2` / `fderiv` for
     property 5 is the design call, forced by the reachability of Clairaut.]
  6. **`z(p∗)` / `zₖ` rendered on the raw supply codomain `Fin K → ℝ`** (no `.val`;
     negative input components allowed), dot products written out as `∑ₖ pₖ zₖ` (playbook
     A2); prices unrestricted, no technology assumption on `Z`
     (flag F4) — the supply-side twin's treatment.

**(1) `profitFunction_scale_hom` — positive homogeneity of degree one.**

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K` commodities (inferred `K ≥ 1`) | `{K : ℕ}`, no typeclass | FAITHFUL | left free; `K = 0` a faithful degenerate case, matching L04/L05/L06 |
| technology `Z` (bare, no menu assumption) | `(Z : Set (Fin K → ℝ))` | FAITHFUL | L06-D6/D9's bare set; none of p. 89's five assumptions imposed (flag F4) |
| price `p` (unrestricted) | `(p : Fin K → ℝ)` | FAITHFUL | full price space, no `p ≫ 0` (flag F4), the supply-twin treatment |
| "for `λ`" — the inferred positive scaling | `(lam : ℝ) (hlam : 0 < lam)` | FAITHFUL | `λ > 0` from the book's "follows from `z(λp) = z(p)`" (flag F1); the `supplyFunction_scale_invariant` / `expenditure_scale_linear` twin's `0 < lam` |
| `π(p)` is defined (the `max` exists) | `(hex : ∃ y, IsGreatest ((fun z => ∑ k, p k * z k) '' Z) y)` | FAITHFUL | the definedness datum of L06-D9's `profitFunction` at `p`; the book's `max` presupposition, not a laundered result |
| `π(λp)` is defined | `(hexlam : ∃ y, IsGreatest ((fun z => ∑ k, lam * p k * z k) '' Z) y)` | FAITHFUL | the definedness datum at `λp`, without which the term `π(λp)` cannot be written (the `expenditure_scale_linear` precedent) |
| — (conclusion) — `π(λp) = λ·π(p)` | `profitFunction Z (fun k => lam * p k) hexlam = lam * profitFunction Z p hex` | FAITHFUL | the homogeneity equation, in the conclusion |

**(2) `profitFunction_continuous` — continuity** *(re-scoped: the book's producer-section
structure on `Z`, + the unique-solution domain data for the "follows from the continuity
of the supply function" route; the L06-C8 property-2 precedent).*

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`, `Z`, `p` (as (1)) | `{K}`, `(Z …)`, `(p …)` | FAITHFUL | as (1) |
| p. 92 "Structure (i.e., **continuity** …) is imposed on the … choice set" — `Z` closed | `(hZclosed : IsClosed Z)` | FAITHFUL | **[FLAGGED — gate (a): re-scoping]** the book's own producer-section structure; a set's "continuity" = closedness (the L06-D6 rendering of technology assumption 4), restored because continuity (unlike properties 1/3/4a/4b) rests on it — the Wave-1 arbitrary-`Z` statement (refuted by a bounded-above counterexample) dropped it. The exact `supplyFunction_continuous` (L06-C8) discipline. A genuine external structural datum (false for a non-closed `Z`), not a laundered result |
| p. 91 / p. 92 "**strictly convex**" / "convexity is imposed on the … choice set" — `Z` convex | `(hZconvex : Convex ℝ Z)` | FAITHFUL | **[FLAGGED — gate (a): re-scoping]** the L06-D6 rendering of assumption 5. **Plain `Convex`, not `StrictConvex`** — strict convexity's role is to *force* a unique maximizer, and that uniqueness is already carried by the `∃!` data, so `Convex` is the *weaker* faithful hypothesis. A genuine external structural datum |
| p. 91 "Z **bounded from above** (some bound B with B ≥ zₖ for any z ∈ Z)" | `(_hZbdd : ∃ B : ℝ, ∀ z ∈ Z, ∀ k, z k ≤ B)` | FAITHFUL | **[FLAGGED — gate (a): re-scoping]** the p. 91 clause verbatim. Bounded **above only**: production plans carry negative input components, so `Z` is unbounded below — **no** `BddBelow` / compactness added (that would strengthen past the book). A genuine external structural datum |
| "when the producer's problem has a unique solution" — at `p` | `(hwd : ∃! z, IsProducerSolution Z p z)` | FAITHFUL | the L06-D9 unique-solution datum at `p` (the section's standing domain, and the domain of `z` used by the book's own "follows from the continuity of the supply function" derivation route); a genuine well-definedness datum, not a laundered result |
| `π(p)` is defined | `(hex : ∃ y, IsGreatest ((fun z => ∑ k, p k * z k) '' Z) y)` | FAITHFUL | definedness of the `profitFunction` *symbol* at `p` — derivable from `hwd`, carried denotationally to name `π(p)` (the 4b `hwdstar` + `hexstar` dual-datum pattern; the property-1 `hwdlam` precedent), not laundering |
| "when … uniquely solvable" — per compared `p′` | `∀ p′, ∀ hwd′ : ∃! z, IsProducerSolution Z p′ z, …` | FAITHFUL | the per-`p′` unique-solution datum — continuity relative to the domain of the partial functions (the `supplyFunction_continuous` per-point form; prices unrestricted, so the per-point form avoids the `p = 0` near-vacuity an ambient datum would suffer), not laundering |
| `π(p′)` is defined (per compared point) | `∀ hex′ : ∃ y, IsGreatest ((fun z => ∑ k, p′ k * z k) '' Z) y, …` | FAITHFUL | the per-`p′` definedness of the `profitFunction` symbol (derivable from `hwd′`, carried denotationally), not laundering |
| — (conclusion) — `π` continuous at `p` (ε–δ) | `∀ ε > 0, ∃ δ > 0, ∀ p′ hwd′ hex′, √(∑ₖ (p′ₖ−pₖ)²) < δ → \|π(p′) − π(p)\| < ε` | FAITHFUL | explicit Euclidean ε–δ (price distance `√(∑(·)²)`, profit gap `\|·\|`); the book asserts continuity with no self-contained proof (flag F2) |

**(3) `profitFunction_convex` — convexity in prices.**

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`, `Z` (as (1)); prices `p₁, p₂` | `{K}`, `(Z …)`, `(p1 p2 : Fin K → ℝ)` | FAITHFUL | as (1); two price vectors, unrestricted |
| "for `λ`" — the inferred `[0,1]` | `(lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)` | FAITHFUL | `λ ∈ [0,1]` required by the book's own displayed proof (flag F2) |
| `π(p₁)`, `π(p₂)`, `π(λp₁+(1−λ)p₂)` defined | `(hex1 …) (hex2 …) (hexc : ∃ y, IsGreatest ((fun z => ∑ k, (lam*p1 k + (1-lam)*p2 k) * z k) '' Z) y)` | FAITHFUL | definedness of `π` at the three problems the inequality names; the argmax `z∗` is a proof step, **not** premised (no laundering) |
| — (conclusion) — `π(λp₁+(1−λ)p₂) ≤ λπ(p₁)+(1−λ)π(p₂)` | `profitFunction Z (fun k => lam*p1 k+(1-lam)*p2 k) hexc ≤ lam * profitFunction Z p1 hex1 + (1-lam) * profitFunction Z p2 hex2` | FAITHFUL | the convexity inequality (explicit, at the combined point — **not** Mathlib `ConvexOn`, which would add domain-convexity; the drift seam refused, the `expenditure_concave` idiom) |

**(4a) `profitFunction_ge_supply_dot` — the supporting inequality.**

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`, `Z` (as (1)) | `{K}`, `(Z …)` | FAITHFUL | as (1) |
| reference price `p∗`; `z(p∗)` defined | `(pstar : Fin K → ℝ) (hwdstar : ∃! z, IsProducerSolution Z pstar z)` | FAITHFUL | the `z(p∗)` datum (unique solution exists); `p∗` unrestricted |
| price `p`; `π(p)` defined | `(p : Fin K → ℝ) (hex : ∃ y, IsGreatest ((fun z => ∑ k, p k * z k) '' Z) y)` | FAITHFUL | the `π(p)` definedness datum |
| — (conclusion) — `p∙z(p∗) ≤ π(p)` | `∑ k, p k * supplyFunction Z pstar hwdstar k ≤ profitFunction Z p hex` | FAITHFUL | the supporting inequality (`z(p∗) ∈ Z` feasible in the max defining `π(p)`); raw supply codomain, no `.val`; the `expenditure_le_cost_hicksianDemand` mirror |

**(4b) `profitFunction_hyperplane_tangent` — tangency of the supporting hyperplane.**

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`, `Z` (as (1)); reference `p∗`, `z(p∗)` defined | `{K}`, `(Z …)`, `(pstar …) (hwdstar …)` | FAITHFUL | as (4a) |
| `π(p∗)` is defined | `(hexstar : ∃ y, IsGreatest ((fun z => ∑ k, pstar k * z k) '' Z) y)` | FAITHFUL | definedness of `π(p∗)`, so conjunct (i) can name it |
| — (conclusion i) — hyperplane through `(p∗, π(p∗))` | `profitFunction Z pstar hexstar = ∑ k, pstar k * supplyFunction Z pstar hwdstar k` | FAITHFUL | `π(p∗) = p∗∙z(p∗)` (`z(p∗)` the unique maximizer) — the through-point |
| — (conclusion ii) — global weak domination | `∀ p hex, ∑ k, p k * supplyFunction Z pstar hwdstar k ≤ profitFunction Z p hex` | FAITHFUL | the affine map `p ↦ p∙z(p∗)` lies weakly below `π` everywhere (4a, ∀-quantified); "tangent" = supporting hyperplane, no differentiability (`expenditure_hyperplane_supporting` reading) |

**(4c) `profitFunction_hotelling_gradient` — Hotelling's gradient formula** *(re-scoped:
+ the neighbourhood-definedness datum `hdef` that "`π` differentiable at `p∗`"
presupposes).*

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`, `Z` (as (1)) | `{K}`, `(Z …)` | FAITHFUL | as (1) |
| "the function `π` is differentiable (see Kreps (2013))" — the function and its gradient | `(pi : (Fin K → ℝ) → ℝ) (g : (Fin K → ℝ) → (Fin K → ℝ))` | FAITHFUL | the profit function as a differentiable function of prices and its gradient `∇π = g`, carried as data (raw, no nonnegativity); the L04-C12 / L06-CL1 gradient-datum pattern |
| "… differentiable …" — the elementary directional-derivative property | `(hgrad : HasPriceGradientField pi g)` | FAITHFUL | Rubinstein's elementary differentiability written out (ε–δ), the book's own cited antecedent; **not** Mathlib `fderiv` (playbook A2). The **antecedent**, so differentiability is not laundered (flag F3) |
| `pi` is the profit function (identification) | `(hrep : ∀ p, ∀ hex, pi p = profitFunction Z p hex)` | FAITHFUL | ties the differentiable-function datum to the actual `π` on its domain (without it `g` is an arbitrary gradient and the formula false / vacuous); the `roy_identity` `hrep` role |
| reference `p∗`, `z(p∗)` defined | `(pstar …) (hwdstar : ∃! z, IsProducerSolution Z pstar z)` | FAITHFUL | the reference price and its unique supply plan `z(p∗)` |
| "the function `π` is **differentiable** (at `p∗`)" — differentiability presupposes `π` defined on a neighbourhood of `p∗` | `(hdef : ∃ δ > 0, ∀ p′, √(∑ₖ (p′ₖ−p∗ₖ)²) < δ → ∃ y, IsGreatest ((fun z => ∑ k, p′ k * z k) '' Z) y)` | FAITHFUL | **[FLAGGED — gate (a): re-scoping]** part of the very same cited (Kreps 2013) differentiability antecedent — one cannot differentiate a function defined only at a point, so "`π` differentiable at `p∗`" *includes* "`π` defined near `p∗`". The Wave-1 statement omitted it and was therefore unprovable (`hrep` ties `pi` to `π` only where `π` is defined; without `hdef`, nothing is known of `π` near `p∗`, so the local supporting inequality `π(p) ≥ p∙z(p∗)` — Hotelling's "`p∗` minimises `φ = π − p∙z(p∗)`" argument — cannot be formed). A genuine external datum (a property of `Z`, `p∗`), **not** the conclusion in disguise (which is the gradient value, not "`π` defined nearby") |
| commodity `k` | `(k : Fin K)` | FAITHFUL | the coordinate the formula names |
| — (conclusion) — `∂π/∂pₖ(p∗) = zₖ(p∗)` | `g pstar k = supplyFunction Z pstar hwdstar k` | FAITHFUL | the gradient formula (to be proven) in the conclusion, differentiability the hypothesis — the profit-side `roy_identity` analogue |

**(5) `supplyFunction_substitution_symmetric` — symmetry of the substitution matrix**
*(re-scoped: the book's "twice continuously differentiable" rendered via Mathlib
`ContDiff ℝ 2`, so Clairaut / Schwarz is reachable).*

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `K`, `Z` (as (1)) | `{K}`, `(Z …)` | FAITHFUL | as (1) |
| `pi` is the profit function (identification) | `(_hrep : ∀ p hex, pi p = profitFunction Z p hex)` | FAITHFUL | ties `pi` to the actual `π` so `∂π/∂pⱼ = zⱼ` (Hotelling) and the second partials are entries of the *substitution matrix* `∂z/∂p`, not of an arbitrary `C²` function (the `roy_identity` representation-clause role); load-bearing for *meaning*, unused by the Clairaut proof — leading `_` (the `_hu`, L06-D2, unused-but-faithful precedent) |
| "π is **twice continuously** differentiable" — the `C²` antecedent | `(hpi : ContDiff ℝ 2 pi)` | FAITHFUL | **[FLAGGED — gate (a): re-scoping / modeling shift]** the book's own "twice continuously differentiable" rendered verbatim as Mathlib's `ContDiff ℝ 2` (its exact meaning). The Wave-1 elementary `HasPriceGradientField` + `Continuous` rendering was unprovable — the symmetry conclusion *is* Clairaut / Schwarz, whose only reachable proof (`ContDiffAt.isSymmSndFDerivAt`) is stated for the Fréchet second derivative; elementary directional-derivative Clairaut is a large analytic kernel with no project precedent. The *hypothesis* — `π` twice continuously differentiable — is the book's own explicit condition; the *modeling shift* from 4c's elementary vocabulary to `ContDiff`/`fderiv` for property 5 is the design call, forced by reachability. No signature typeclass binder (uses the ambient Pi norm on concrete `Fin K → ℝ`) |
| reference `p∗`; commodities `j, k` | `(pstar : Fin K → ℝ) (j k : Fin K)` | FAITHFUL | the point and the two coordinates the symmetry names |
| — (conclusion) — `∂zⱼ/∂pₖ(p∗) = ∂zₖ/∂pⱼ(p∗)` | `fderiv ℝ (fun p => fderiv ℝ pi p (Pi.single j 1)) pstar (Pi.single k 1)` `= fderiv ℝ (fun p => fderiv ℝ pi p (Pi.single k 1)) pstar (Pi.single j 1)` | FAITHFUL | symmetry of the substitution matrix, spelled via `fderiv`: `zⱼ = ∂π/∂pⱼ = fderiv ℝ pi · (Pi.single j 1)` (Hotelling), so the LHS is `∂zⱼ/∂pₖ(p∗)` and the RHS its `(k,j)`-swap `∂zₖ/∂pⱼ(p∗)`; `Pi.single k 1` the `k`'th basis vector. Clairaut for `C²` `π` (`= H pstar j k = H pstar k j` of the Wave-1 abstract-Hessian form). The economic identity `= ∂zⱼ/∂pₖ` is via the Hotelling tie `∇π = z` (`_hrep`) |

- **Instances:** none, on all seven theorems and on `HasPriceGradientField` — **no
  `[…]` typeclass binder** on `K`, on the plan / price carrier `Fin K → ℝ`, or on any
  datum. Every datum (`Z`, `pi`, `g`) and every clause is an explicit parameter. Property
  2's continuity data (`IsClosed Z`, `Convex ℝ Z`) and property 5's `ContDiff ℝ 2 pi` /
  `fderiv` use Mathlib's **ambient** topology / normed structure on the *concrete* type
  `Fin K → ℝ` (its canonical product topology and Pi norm — inferred instances on a
  concrete type, **not** `[…]` binders added to an abstract carrier, so no red-line-6
  weakening; they are `Prop`-valued predicates *about `Z`* / a `ContDiff` fact *about
  `pi`*, supplied as hypotheses). Property 4c's differentiability is the elementary
  `HasPriceGradientField` (no `fderiv`, no normed structure on any carrier — playbook A2);
  property 5 alone uses `ContDiff`/`fderiv` (see Modeling bullet 5 — the reachability of
  Clairaut forces it).
- **Laundering:** none. Each property's conclusion (the equation / ε–δ / inequality /
  tangency conjunction / gradient formula / symmetry) sits entirely in the conclusion. The
  `hex` / `hwd` data are the definedness presuppositions L06-D9's partial functions already
  carry (the `_format.md` FAITHFUL clause for inherited domain / well-definedness
  conditions), not results disguised as premises. **The re-scoping data are genuine
  external inputs, not laundered results:** property 2's `hZclosed` / `hZconvex` / `_hZbdd`
  are structural properties *of `Z`* (each false for a suitable technology — non-closed /
  non-convex / output-unbounded — so not determined by the setup), the book's own
  producer-section structure; 4c's `hdef` is a property of `Z` and `p∗` (`π` defined near
  `p∗`), part of the cited differentiability antecedent, **not** the gradient value it
  concludes. **Differentiability (4c) and twice-continuous-differentiability (5) are stated
  *antecedents*** — the book's own cited (Kreps 2013) / explicit condition — with the
  gradient formula and the symmetry in the *conclusion*, so nothing that the book proves
  (or that would make Hotelling's lemma vacuous) is laundered into a premise (flag F3,
  CLAUDE.md §2.5). `hrep` / `_hrep` identifies the differentiable-function datum with the
  actual profit function (a "which function" input, the `roy_identity` precedent), not a
  proven fact.
- **Verdict:** every row FAITHFUL; no LEAN-ONLY, no DRIFT. The delegated / flagged calls —
  the `λ`-ranges (F1: `0 < lam`; F2: `λ ∈ [0,1]`), the explicit-inequality convexity
  refusing Mathlib `ConvexOn`'s domain-convexity (the primary drift seam), the
  supporting-hyperplane reading of "tangent" (no differentiability), differentiability
  (4c) and `C²` (5) carried as stated cited antecedents not laundered (F3) — and the
  **three statement-defect re-scopings**: (2) restoring the book's producer-section
  structure `IsClosed Z` / `Convex ℝ Z` / bounded-above (the L06-C8 property-2 precedent,
  after the Wave-1 arbitrary-`Z` statement was refuted) at the weakest faithful strength,
  with the unique-solution route data; (4c) adding `hdef` (`π` defined near `p∗`, part of
  the cited differentiability antecedent, absent from the unprovable Wave-1 statement);
  (5) rendering "twice continuously differentiable" via Mathlib `ContDiff ℝ 2` (the
  reachable Clairaut, after the elementary Wave-1 rendering proved unreachable) — are
  resolved and surfaced (Modeling bullets 1b/4/5 + per-property rows + the code section
  docstring), not silent. The sniff test (real-valued ⇒ no `decide`; concrete witnesses
  machine-checked): on the singleton technology `Z = {fun _ => 1}` (`π(p) = p 0`,
  `z(p) = fun _ => 1`, each `hex` / `hwd` satisfiable; singleton is closed, convex,
  bounded-above `B = 1`, and `π` defined at every price so `hdef` holds) all seven
  statements' hypotheses instantiate: property 1's conclusion `λ·p 0 = λ·p 0`; property
  4c's `g pstar 0 = 1 = z₀(p∗)` with the elementary gradient field `hgrad` satisfiable and
  `hdef` non-vacuous; property 5's `hpi : ContDiff ℝ 2 (fun p => p 0)` machine-verified
  (linear ⇒ `C^∞`) and the symmetry conclusion **proven in general** (via
  `ContDiffAt.isSymmSndFDerivAt` + `fderiv_clm_apply`), so not `False` and not vacuous.
  For **property 2** (re-scoped ⇒ its structural hypotheses must be jointly satisfiable),
  the `Fin 1 → ℝ` half-line `Z = {z | z 0 ≤ 1}` was machine-checked closed + convex +
  bounded-above (`B = 1`, unbounded below), with the base `p = 2` (unique maximizer
  `z ≡ 1`, `hwd` / `hex`) and a distinct nearby domain price `p′ = 3` also uniquely
  solvable — so the neighbourhood guard is non-vacuous and selective; the re-scoped
  statement is the profit-side analogue of the *proven* `supplyFunction_continuous`
  (L06-C8) under identical structural data, so not `False`. On the two-plan technology
  `Z = {fun _ => 0, fun _ => 2}` (`π(p) = max(0, 2·p 0)`), property 3 at `p₁ = 1`,
  `p₂ = −1`, `λ = 1/2` gives the **strict** `π(0) = 0 ≤ 1 = ½π(p₁)+½π(p₂)` (a flipped `≥`
  would be the FALSE `0 ≥ 1`), confirming the convexity direction — none `False`.

---

### `L06-C10` — `Rubinstein.Lecture06.returnsMaximizer_representable`

- **Book:** Lecture 6 "More Economic Agents", Part III, § "Producer Behavior",
  printed p. 90 (PDF p. 100); example 6, the running-text *none-example* Claim
  ("A 'returns maximizer' maximizes the ratio of profits to costs (that is,
  `π/(p_a·a)`). However, such behavior **cannot be represented as the maximization
  of a preference relation on `X`** since it depends on the breakdown of profit into
  revenues and costs and not just on profit."). · **Type:** Claim — the book's
  non-example assertion, **registered here as its machine-checked DISPROOF** (a proven
  theorem, the `L04-C7` disproof precedent), not a `sorry`-parked
  false Claim. · **Statement:** the book asserts the returns maximizer *cannot* be
  represented as maximization of a preference on `X`; at the book's own `K = 2`,
  single-input focus this is **false** — for **every** technology `Z` there is a
  preference `≽` on `X = ProducerSpace Z` whose maximization reproduces the
  returns-maximizer choices at every price with positive input price `p₀ > 0`.
- **Failure under the recorded reading (fully disclosed).** The book's reason — the ratio "depends on the
  breakdown of profit into revenues and costs and not just on profit" — presumes a
  preference on `X` can read only the profit `π`. But `X = (z, π)` carries the whole
  plan `z`, so a preference on `X` *can* read the breakdown. Within `B(p)` the returns
  ratio obeys `π/(p₀·a) = (π/a)/p₀` with `a = −z₀` (an unconditional field identity,
  `div_div`), so for any `p` with `p₀ > 0` ranking by the ratio is order-isomorphic
  (division by the positive constant `p₀`) to ranking by the **fixed** function of `X`,
  `g(z, π) = π/(−z₀)`; the witness `≽` is `g`'s induced total preorder. Disclosed in the code section +
  theorem docstrings (`Lecture06/ProducerBehavior.lean`, § "Example 6's
  non-representability Claim under the recorded reading") and here.
- **Modeling:** the book's Claim is a *negative existential* ("cannot be represented"),
  so its disproof is the **positive existential** representability `∃ pref, ∀ p,
  0 < p 0 → ∀ z, IsReturnsMaximizerChoiceAt p z ↔ IsRationalProducerChoiceAt pref p z`
  — the direct negation of "cannot" (no double negation). Universally quantified over
  `Z` (a single uniform witness works for every technology — the strongest true form).
  Behaviors reuse the file's `IsReturnsMaximizerChoiceAt` / `IsRationalProducerChoiceAt`
  (`L06-D8`); the witnessing `≽` (the `g`-preorder) is produced **inside the proof**
  (a proof-internal construction, not a signature datum). Full rationale in the code
  docstrings.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| standing (p. 88) technology `Z ⊆ ℝ^K`, at example 6's `K = 2` focus (commodity 1 = index `0` the input, commodity 2 = index `1` the output) | `(Z : Set (Fin 2 → ℝ))` | FAITHFUL | the arbitrary technology at the book's own `K = 2`; left **free** — the disproof holds for *every* `Z` with one uniform witness (the strongest refutation of "cannot be represented"), so no menu restriction / nonemptiness / finiteness is added |
| — (conclusion) — the book's "cannot be represented as the maximization of a preference relation on `X`", **negated**: there **is** such a preference reproducing the behavior | `∃ pref : WeakPreference (ProducerSpace Z), ∀ (p : Fin 2 → ℝ), 0 < p 0 → ∀ z : Z, IsReturnsMaximizerChoiceAt p z ↔ IsRationalProducerChoiceAt pref p z` | FAITHFUL | the representability to be proven — a closed `∃` with the witness `≽` bundled inside (playbook A5), sitting entirely in the conclusion, not a premise; the `↔` = the two choice correspondences coincide (genuine "represented as maximization"); `0 < p 0` (positive input price `p_a = p₀`) is the exact condition under which the book's ratio `π/(p_a·a)` is well-defined — a faithful scope on which prices the representation covers, **weaker** than the standing all-positive-price convention (so the disproof is if anything stronger) |

- **Instances:** none. (No typeclass on `Z`, on the carrier `↥Z × ℝ`, or on the
  price/plan; the witness is a `WeakPreference`, which puts no typeclass on its carrier.)
- **Deliberately NOT imposed** (adding/removing any would strengthen or weaken —
  CLAUDE.md §2.5, §7 red lines 4–6): positivity of the whole price vector (only
  `p₀ > 0`, the exact ratio-well-definedness condition — a weaker antecedent, a
  stronger disproof); an `a ≠ 0` / cost-nonzero guard (unneeded — the junk value `0`
  at zero cost aligns on both `returnsRatio` and `g`); `Z ≠ ∅`, nonemptiness of `B(p)`,
  single-valuedness, finiteness, or any menu restriction on `Z`; strengthening the
  witness `≽` beyond a plain `WeakPreference`.
- **Laundering:** none — the theorem carries **no** hypotheses beyond the free datum
  `Z`. The representability (the thing proven) sits entirely in the conclusion as a
  closed `∃`, the witness `≽` and its behavioral match bundled inside (playbook A5), so
  nothing determined-by-the-setup is disguised as a premise; `0 < p 0` is an antecedent
  *inside* the conclusion's `∀ p` — a scope on the claim, not a theorem premise.
- **Verdict:** every row FAITHFUL; **no DRIFT, no LEAN-ONLY**. The book's example-6
  Claim is a **fully-disclosed failure under the recorded reading** (false at the book's own `K = 2`),
  registered as an explicit disproof `returnsMaximizer_representable` (the `L04-C7`
  precedent) rather than a `sorry`-parked false Claim; disclosure lives in the code
  docstrings and above. Design calls surfaced for gate (a): (i) **the book's
  non-representability Claim is FALSE at `K = 2`** — within `B(p)` the returns ratio
  reduces (via `div_div`, order-preserving for `p₀ > 0`) to the fixed function of `X`
  `g(z, π) = π/(−z₀)`, so the returns maximizer *is* rationalizable for every `Z`; (ii) the disproof is rendered as the **positive**
  representability `∃ pref, …` (the direct negation of "cannot", no double negation),
  **universal in `Z`** (single uniform witness — strongest form); (iii) the
  representation is a `↔` on the two choice correspondences, over the price domain
  `p₀ > 0` (the ratio's well-definedness scope, weaker than the standing positive-price
  convention). Sniff test (real-valued ⇒ a concrete witness, not `decide`): on
  `Z = {(−1, 4), (−2, 6)}` at `p = (1, 1)` (`p₀ = 1 > 0`), the `g`-preference witness
  was built and the `↔` proven end-to-end at both plans — `A = (−1, 4)` is **both** a
  returns maximizer and the `≽`-best choice (`r(A) = 3`, `g = 3`), `B = (−2, 6)` is
  **neither** (`r(B) = 2`, `g = 2`) — so the statement is neither vacuous nor false
  there; the `0 < p₀` antecedent is satisfiable and the model discriminating.

---

### `L06-C10-twoinputs` — `Rubinstein.Lecture06.returnsMaximizer_not_representable`

- **Lean names:** `Rubinstein.Lecture06.returnsMaximizer_not_representable` (principal),
  with the vocabulary registered beside it, `Rubinstein.Lecture06.inputOutputReturnsRatio`
  and `Rubinstein.Lecture06.IsInputOutputReturnsMaximizerChoiceAt` — all declared in
  `book/lean/Rubinstein/Lecture06/ReturnsMaximizer.lean`; written over `ProducerSpace` and
  `IsRationalProducerChoiceAt` (`L06-D8`) and `WeakPreference` (`L01-D2`).
- **Book:** Lecture 6 "More Economic Agents", Part III, § "Producer Behavior", example 6,
  printed p. 90 (PDF p. 100); the input/output partition and the input-price domain of the
  Comment of printed p. 92 (PDF p. 102). · **Type:** Theorem — a **self-set target**, our
  corrected version of the printed example-6 sentence, paired with the record `L06-C10-book` of
  that sentence (`CLAUDE.md` §2.8, two entries). · **Statement:** with at least two inputs
  and at least one output, some technology admits no preference relation on `X` whose
  maximization reproduces the returns maximizer's choice at every price vector with positive
  input prices.
- **Modeling:** the cost of a plan with `L` inputs is an election, disclosed in the
  `inputOutputReturnsRatio` row below.

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| printed p. 92, Comment: *"For a producer with a technology Z, where commodities 1, .., L are inputs and L + 1, . . . , K are outputs"*; printed p. 88: *"Denote the commodities, which can be either inputs or outputs in the producer’s production activity, as 1, . . . , K."* | `(L M : ℕ)`; ambient `Fin (L + M) → ℝ`, its first `L` coordinates (`Fin.castAdd M`) the inputs | FAITHFUL | box 1: the printed count `K = L + M` and its partition, in the `Fin (L + M)` rendering of `L06-D10` (`costFunction`); no typeclass instance; the bounds on `L` and `M` are the next two rows |
| — (book-absent; **the condition we add**) | `(hL : 2 ≤ L)` | BOOK-ISSUE | box 3 — the printed sentence (the `— (conclusion) —` row's Book cell) carries no condition on the number of inputs, and its frame has one input. Deleting `hL` makes the registered statement false: at `L = 1`, `M = 1`, where `inputOutputReturnsRatio` is `returnsRatio` and the input-price antecedent is `0 < p 0`, `returnsMaximizer_representable` (ledger `L06-C10`) gives every technology a preference reproducing the choice. Paired record of the printed sentence: `L06-C10-book`. `P-3`'s situation, recorded in that key's citing column and filed under no key |
| — (book-absent; **the condition we add**) | `(hM : 0 < M)` | BOOK-ISSUE | box 3 — the printed sentence carries no condition on the number of outputs. Deleting `hM` makes the registered statement false: at `L = 2`, `M = 0` the input cost of every plan is minus its profit, so on `B(p)` the ratio is the fixed function `π / (-π)` of `(z, π)`, and the preference ranking `ProducerSpace Z` by that function reproduces the choice on every technology `Z`. Paired record of the printed sentence: `L06-C10-book`. `P-3`'s situation and `P-111`'s situation (*A book-silent lower bound on a printed index count*), recorded in those keys' citing columns and filed under no key |
| printed p. 88: *"A producer’s choice set is called a technology and it reflects the production constraints."* | `∃ Z : Set (Fin (L + M) → ℝ)` | FAITHFUL | box 1: the bare technology, the `L06-D6` rendering as in `L06-C10` |
| printed p. 90, example 6: *"a preference relation on X"* | `∀ pref : WeakPreference (ProducerSpace Z)`, under `¬ ∃` | FAITHFUL | box 1: `L01-D2` on the `L06-D8` carrier, as in `L06-C10` |
| printed p. 92, Comment: *"given the price vector p ∈ ℝ^L_{++} of the input commodities 1, . . . , L"*; printed p. 90: *"For any given price vector p"* | `∀ p : Fin (L + M) → ℝ, (∀ i : Fin L, 0 < p (Fin.castAdd M i)) →`, under `¬ ∃` | FAITHFUL | box 1: the printed positive input prices; at `L = 1` it is `L06-C10`'s `0 < p 0`, the domain adjudicated in the `ledger/audit-log/Lecture06.md` entry headed *2026-07-14 — RE-AUDIT (retro suite) of `L06-C10`* |
| printed p. 90: *"he chooses z ∈ Z"* | `∀ z : Z`, under `¬ ∃` | FAITHFUL | box 1: the plan, its feasibility carried by the subtype, as in `L06-D8` |
| — (definiens) — printed p. 90, example 6: *"maximizes the ratio of profits to costs (that is, π/(p_a a))"*; printed p. 92, Comment: *"c(p, y) = min_a{pa\| (−a, y) ∈ Z}"* | `inputOutputReturnsRatio p z := (∑ k, p k * z k) / ∑ i : Fin L, p (Fin.castAdd M i) * (-z (Fin.castAdd M i))` | FAITHFUL | box 1. **Election, disclosed — the cost of a plan with `L` inputs.** The printed ratio is written for one input (`π/(p_a a)`), and the printed minimal cost prices the inputs `a` as `pa`; with `L` inputs the cost is rendered at `∑ i : Fin L, p (Fin.castAdd M i) * (-z (Fin.castAdd M i))`, the input coordinates' prices against the inputs used. **Gate artifact:** the entry headed *2026-10-18 — AUDIT-VERDICT of `L06-C10-twoinputs` (`Rubinstein.Lecture06.returnsMaximizer_not_representable`) and its paired record `L06-C10-book` (no declaration) — gate round 1* of `ledger/audit-log/Lecture06.md` @ `3785cc39`, its **Election adjudicated** bullet. The expenditure on the plan's own negative coordinates, `∑ k, p k * max (-z k) 0` (printed p. 88's sign convention), is not equivalent to this one: at `L = M = 1`, `p = (1, 1)`, `z = (1, -2)` the elected ratio is `1` and the alternative's is `-1/2`. At `L = M = 1` the elected ratio is `returnsRatio` (`L06-D8`); Lean's total `/` gives `0` at zero cost, as for `returnsRatio` |
| — (definiens) — printed p. 90, example 6: *"A ”returns maximizer” maximizes the ratio of profits to costs"* | `IsInputOutputReturnsMaximizerChoiceAt p z := ∀ z' : Z, inputOutputReturnsRatio p z'.val ≤ inputOutputReturnsRatio p z.val` | FAITHFUL | box 1: the arg-max of the ratio over the technology, the shape of `L06-D8`'s `IsReturnsMaximizerChoiceAt` |
| — (conclusion) — printed p. 90, example 6: *"However, such behavior cannot be represented as the maximization of a preference relation on X since it depends on the breakdown of profit into revenues and costs and not just on profit."*; its frame, printed p. 90: *"For clarity, I focus on the case of K = 2 where commodity 1 is the input and commodity 2 is the output and y = f (a) is the producer’s production function:"* | `∃ Z : Set (Fin (L + M) → ℝ), ¬ ∃ pref : WeakPreference (ProducerSpace Z), ∀ p : Fin (L + M) → ℝ, (∀ i : Fin L, 0 < p (Fin.castAdd M i)) → ∀ z : Z, IsInputOutputReturnsMaximizerChoiceAt p z ↔ IsRationalProducerChoiceAt pref p z` | FAITHFUL | the printed "cannot be represented", at the readings of `L06-C10`'s `— (conclusion) —` row — one preference for every price, the per-plan `↔` of the two choice predicates (adjudicated in the `ledger/audit-log/Lecture06.md` entry headed *2026-07-14 — RE-AUDIT (retro suite) of `L06-C10`*) — negated and asserted of some technology; the reading over every technology fails at `Z = ∅`, where every preference reproduces the choice vacuously |

- **Not carried — the production-function clause of the p. 90 frame** (`P-8`, *not-carried*
  branch). `P-8` — **a framing sentence is not a hypothesis.** The framing sentence is
  transcribed once for this item, verbatim with its page, at the `— (conclusion) —` row's second
  quotation, and this bullet points at it. Its rhetorical reach is lecture-global, but this item's hypotheses are exactly what its
  **own** printed sentence carries, and that sentence does not carry this condition. **No artifact
  is owed** — the burden falls on an *import*, never on the default.
- **Not carried — the p. 89 single-output sign gloss** (`P-8`, *not-carried* branch). `P-8` —
  **a framing sentence is not a hypothesis.** *"Consider, for example, the case in which
  commodity K is produced from commodities 1,2, . . . , K − 1, that is, for all z ∈ Z, z_K ≥ 0
  and for all k ≠ K, z_k ≤ 0."* (printed p. 89). Its rhetorical reach is lecture-global, but this item's hypotheses are exactly what its
  **own** printed sentence carries, and that sentence does not carry this condition. **No artifact
  is owed** — the burden falls on an *import*, never on the default.
- **Not carried — the p. 89 restrictions** (`P-8`, *not-carried* branch). `P-8` — **a framing
  sentence is not a hypothesis.** *"The restrictions are often placed on the technology space Z
  (fig. 6.2.): 1. 0 ∈ Z (the producer can remain “idle”). 2. There is no z ∈ Z ∩ ℝ^K_+ besides
  the vector 0 (there is no production with no resources). 3. Free disposal : If z ∈ Z and
  z′ ≤ z, then z′ ∈ Z (i.e., nothing prevents the producer from being inefficient in the sense
  that he uses more resources than necessary to produce a particular amount of commodities).
  4. Z is a closed set. 5. Z is a convex set. (This assumption embodies decreasing marginal
  productivity. Together with 0 ∈ Z, it implies non-increasing returns to scale: if z ∈ Z, then
  for all λ < 1, λz ∈ Z.)"* (printed p. 89). Its rhetorical reach is lecture-global, but this item's hypotheses are exactly what its
  **own** printed sentence carries, and that sentence does not carry this condition. **No artifact
  is owed** — the burden falls on an *import*, never on the default.
- **Not carried — the output domain of the p. 92 Comment** (`P-8`, *not-carried* branch).
  `P-8` — **a framing sentence is not a hypothesis.** *"define c(p, y) to be the minimal cost
  associated with the production of the combination y ∈ ℝ^{K−L}_+"* (printed p. 92), the clause
  of the Comment sentence whose opening and closing clauses are transcribed at the first row and
  at the price row of the table above. Its rhetorical reach is lecture-global, but this item's hypotheses are exactly what its
  **own** printed sentence carries, and that sentence does not carry this condition. **No artifact
  is owed** — the burden falls on an *import*, never on the default.
- **Instances:** none.
- **Laundering:** none — `hL` and `hM` are free data on the commodity counts; the non-representability sits in the conclusion.
- **Verdict:** two **BOOK-ISSUE** rows — `hL : 2 ≤ L` and `hM : 0 < M`, each book-absent and load-bearing, paired with the record `L06-C10-book` of the printed sentence; every other row **FAITHFUL**, the `inputOutputReturnsRatio` row with its election disclosed; no LEAN-ONLY, no OUR-ANSWER, **no DRIFT**.

---

### `L06-C10-book` — (no Lean declaration: the book defines no "represented as the maximization of a preference relation" at this object type)

- **Lean names:** none, and that is the record's content.
  RECORD-SHAPE: NO DECLARATION — the book defines no "represented as the maximization of a preference relation" at this object type; nothing is registered under this ID.
- **Book:** Lecture 6 "More Economic Agents", Part III, § "Producer Behavior", example 6,
  printed p. 90 (PDF p. 100). · **Type:** Claim — the book-literal record of the printed
  example-6 sentence, `BOOK-ISSUE`, never `DONE`, paired with our corrected self-set target
  `L06-C10-twoinputs`. · **Statement:** the printed claim at row **[B3]**, with no condition
  added.
- **Eligibility — the vocabulary test (`_format.md`), run at filing; the audit gate
  re-derives it independently.**
  - **STEP 1 — LOCATE.** Example 6 stands at printed p. 90 (PDF p. 100) of our own copy; the
    coordinate is bare, so by S-a it denotes `[TARGET-2025]` and is checked under Floor F2.
    Located on my own `pdftotext -layout -f 100 -l 100` extraction by the case-sensitive
    string `none-example`, the printed number `90` read off that page's running head, and
    read on a `pdftoppm -r 110` render of that page. Its sentences are transcribed at the
    rows of `L06-C10-twoinputs` that the table below names.
  - **STEP 2 — INK TEST: NO ANCESTOR OBTAINABLE ⇒ trigger A is CLOSED.** Printings examined
    (S-c): `[TARGET-2025]` — our own `book/rubinstein.pdf`, sha256 `bbca1f09…`. Register
    rows not examined, nothing claimed of them: `[PUP2020]`, `[2E-2015]`, `[2E-PUP-PRINT]`,
    `[1E-2005]`, and the unobtained `[REV-2007-CH13]`, `[PRE2015-UNMAPPED]`,
    `[2E-PRINT-2007]`, `[SCAN-2019]`, `[2024-ANNOUNCED]`. The branch that governs is NO
    ANCESTOR OBTAINABLE (`_printings.md` R-2), with its standing re-check obligation; our
    copy's sentences do not break off on their face.
  - **STEP 3 — VOCABULARY ⇒ trigger B.** **Term:** *"represented as the maximization of a
    preference relation"*, row **[B3]**. **Slot:** the relation row **[B3]** denies between
    the returns maximizer's behavior (row **[B2]**) and the maximization of a preference
    relation on `X`. **Object type:** a producer behavior on a technology
    `Z : Set (Fin 2 → ℝ)`, the price-indexed choice predicate `(Fin 2 → ℝ) → ↑Z → Prop`
    that `#check @Rubinstein.Lecture06.IsReturnsMaximizerChoiceAt` prints, against a
    `WeakPreference (ProducerSpace Z)`. **Searches:**
    `grep -rnE '^\s*(noncomputable )?(def|abbrev|structure) .*([Rr]ationaliz|[Rr]epresent)' Rubinstein/`
    → 10 lines, and by my own `#check` none takes a producer behavior:
    `Rubinstein.Lecture02.Represents`, `Rubinstein.Lecture02.HasUtilityRepresentation`,
    `Rubinstein.Lecture02.ExtendedPreference.RepresentedBy` and
    `Rubinstein.Lecture01.WeakPreference.HasTimeAdditiveRepresentation` take a preference
    and a utility, or a preference alone; `Rubinstein.Lecture03.ChoiceFunction.IsRationalized`,
    `Rubinstein.Lecture03.ChoiceFunction.IsRationalizable` and
    `Rubinstein.Lecture03.ChoiceCorrespondence.IsRationalizable` take a choice function or a
    choice correspondence on a `Context`; `Rubinstein.Lecture01.WeakPreference.Rationalizes`
    and `Rubinstein.Lecture01.WeakPreference.FullyRationalizes` take a preference on
    `↑(nonnegOrthant K)` and a demand `(Fin K → ℝ) → ℝ → ↑(nonnegOrthant K)`;
    `Rubinstein.Lecture05.AspirationWitnessRationalizes` takes a preference on
    `↑(nonnegOrthant 2)` alone.
    `grep -niE 'represented as the maximization' ledger/book-reference/*.md` → 3 lines, in
    the entries `L06-C10` (a Claim) and `L06-C10-twoinputs` (a Theorem), none of them a
    `— (definiens) —` or `— (definiendum) —` row. **No entry registers the term at this
    object type.** Registered at this object type, by entry ID: the returns maximizer and its
    ratio (`L06-D8`, `IsReturnsMaximizerChoiceAt`, `returnsRatio`); a preference relation on
    `X` (`L01-D2`'s `WeakPreference` on `L06-D8`'s `ProducerSpace`); its maximization
    (`L06-D8`, `IsRationalProducerChoiceAt`). This change adds no `def`, `abbrev` or
    `structure` under `Rubinstein/`.
  - **STEP 4 — NO BINDER, IN THE RECORD.** No declaration is written under this ID, so no
    binder stands for the term.
  - **Artifact provenance:** the entry headed *2026-10-18 — AUDIT-VERDICT of `L06-C10-twoinputs` (`Rubinstein.Lecture06.returnsMaximizer_not_representable`) and its paired record `L06-C10-book` (no declaration) — gate round 1* of `ledger/audit-log/Lecture06.md` @ `3785cc39`, its **Record-shape re-derivation** bullet.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| **[B1]** the printed frame, transcribed at `L06-C10-twoinputs`'s `— (conclusion) —` row, its second quotation — printed p. 90 | `none` | FAITHFUL | box 1 — printed datum, rendered and classified at `L06-D8`'s example-6 frame row |
| **[B2]** the printed definition of the returns maximizer, transcribed at `L06-C10-twoinputs`'s two `— (definiens) —` rows — printed p. 90 | `none` | FAITHFUL | box 1 — printed datum, rendered and classified at `L06-D8`'s `returnsRatio` and `IsReturnsMaximizerChoiceAt` rows |
| **[B3]** the printed claim, transcribed at `L06-C10-twoinputs`'s `— (conclusion) —` row, its first quotation — printed p. 90 | `none` | BOOK-ISSUE | **box 3, computed in order.** Box 1 fails: the printed claim is false at the readings the falsity line below names. Box 2 fails: `returnsMaximizer_representable` (ledger `L06-C10`) elaborates its negation at those readings. Box 3 **fires**, earned by the compiling counterexample on the falsity line. **Paired corrected target:** `L06-C10-twoinputs`, whose added conditions `hL : 2 ≤ L` and `hM : 0 < M` stand in its own BOOK-ISSUE rows. No condition is added here |

- **— (falsity of the printed sentence) —** `Rubinstein.Lecture06.returnsMaximizer_representable`
  (ledger `L06-C10`): for every `Z : Set (Fin 2 → ℝ)` there is a
  `pref : WeakPreference (ProducerSpace Z)` with
  `IsReturnsMaximizerChoiceAt p z ↔ IsRationalProducerChoiceAt pref p z` for every `p` with
  `0 < p 0` and every `z : Z`. **What it is conditional on, stated plainly:** the readings of
  `L06-C10`'s `— (conclusion) —` row — one preference for every price, the per-plan `↔`, and
  the price domain `0 < p 0` — adjudicated in the `ledger/audit-log/Lecture06.md` entry
  headed *2026-07-14 — RE-AUDIT (retro suite) of `L06-C10`*; and `L06-D8`'s renderings of
  `X` and of the ratio. It holds at every technology, so it does not turn on the quantifier
  over `Z`. **Audit-log provenance:** the entry headed *2026-10-18 — AUDIT-VERDICT of `L06-C10-twoinputs` (`Rubinstein.Lecture06.returnsMaximizer_not_representable`) and its paired record `L06-C10-book` (no declaration) — gate round 1* of `ledger/audit-log/Lecture06.md` @ `3785cc39`, its **Record-shape re-derivation** bullet.
- **Instances:** none — nothing is registered under this ID.
- **Laundering:** none — no declaration, hence no hypothesis; `hL` and `hM` stand openly in `L06-C10-twoinputs`.
- **Verdict:** one **BOOK-ISSUE** row (row **[B3]**, the printed claim), earned by the compiling counterexample on the falsity line and paired with our corrected self-set target **`L06-C10-twoinputs`**; two rows **FAITHFUL**; **no DRIFT**. This item is **`BOOK-ISSUE`**, never `DONE` (`OWNER RULING 2026-08-10`).

---

### `L06-D10` — `Rubinstein.Lecture06.costFunction`

- **Lean names:** `Rubinstein.Lecture06.costFunction` (the cost function `c(p, y)`, the
  registered definition). *Basic properties (unregistered, §2.8):* `costFunction_isLeast`
  (`c(p, y)` is the attained minimum of the input-cost image), `costFunction_unique`
  (every attained minimum equals it).
- **Book:** Lecture 6 "More Economic Agents", Part III "A Producer", § "The Supply
  Function of the Profit-Maximizing Producer", the closing **Comment**, printed p. 92
  (PDF p. 102); Fig. 6.4 "Cost Minimization"; an inline definition in running text
  ("For a producer with a technology `Z`, where commodities `1, .., L` are inputs and
  `L + 1, …, K` are outputs, define `c(p, y)` to be the minimal cost associated with
  the production of the combination `y ∈ ℝ^{K−L}₊` given the price vector `p ∈ ℝ^L₊₊`
  of the input commodities `1, …, L`. In other words, `c(p, y) = min_a {p∙a | (−a, y)
  ∈ Z}`"). · **Type:** Definition (a single defined object — the reduced-form cost
  representation of the producer). · **Statement:** for a producer with a technology
  `Z ⊆ ℝ^K` whose commodities are partitioned into the first `L` inputs and last
  `K − L` outputs, the *cost function* `c(p, y)` is the minimal input cost
  `min_a {p∙a | (−a, y) ∈ Z}` of producing the output combination `y ∈ ℝ^{K−L}₊` at
  input prices `p ∈ ℝ^L₊₊`.
- **Modeling:** the direct min→max dual of `profitFunction` (L06-D9). Commodities
  partitioned `L | M` with `M := K − L`, ambient `Fin (L + M) → ℝ` (the FULL space,
  book `K = L + M`; L06-D6); the pair `(−a, y)` = `Fin.append (-a) y.val` (first `L`
  coordinates the negated inputs, last `M` the outputs — the multi-output analogue of
  `productionFunction`'s single-output `Fin.snoc`, L06-D7); output `y : ↥(nonnegOrthant M)`
  = the book's `y ∈ ℝ^{K−L}₊` (subtype carrier, L04-D1 — the `expenditure` / `hicksianDemand`
  target-bundle `z : ↥(nonnegOrthant K)` precedent, L06-D5); input price `p` totalized
  over `Fin L → ℝ` (positivity a caller's antecedent — the `profitFunction` / `expenditure`
  price precedent, playbook A5); the minimization variable `a` unrestricted (only
  `(−a, y) ∈ Z`, the literal reading — extractor Ambiguity 2). The book's `min` = the
  attained `IsLeast` of the input-cost image `{p∙a | (−a, y) ∈ Z} ⊆ ℝ`, carried by an
  *existence*-of-min premise `hex` (the `productionFunction` / `profitFunction` pattern;
  `sInf` rejected — junk `0` dissolves the presupposition); order on the cost codomain
  `ℝ`, no carrier typeclass (playbook A2/A3). Full rationale in the code section docstring
  (`Lecture06/SupplyFunction.lean`, § "The cost function `c(p, y)`", "Modeling").

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| commodities `1, …, K` partitioned into inputs `1, …, L` and outputs `L + 1, …, K` (`K = L + (K−L)`) | `{L M : ℕ}` (implicit params), ambient space `Fin (L + M) → ℝ`, no typeclass | LEAN-ONLY | parameterized by the number of inputs `L` and outputs `M := K − L` so that the pair `(−a, y)` types as `Fin.append (-a) y.val : Fin (L + M) → ℝ` (book `K = L + M`); encodes the partition exactly and imposes **no** dimensional side-condition — the book's narrative presupposes `1 ≤ L` and `L < K` (both inputs and outputs present), but the definition is coherent without them, and the degenerate cases `L = 0` / `M = 0` stay representable, so no `L ≥ 1` / `M ≥ 1` guard is added (playbook D2/A3, the `productionFunction` treatment of the implicit `K ≥ 1`). Changes no mathematics on the book's own domain |
| (standing) "a producer with a technology `Z`" — the technology `Z ⊆ ℝ^K`, a set of production combinations under the output/input sign convention (positive = output, negative = input) | `(Z : Set (Fin (L + M) → ℝ))` | FAITHFUL | L06-D6's vocabulary reused exactly — a bare set of the full space, nothing bundled; the sign convention is interpretive (L06-D6); **none** of p. 89's five menu assumptions (`0 ∈ Z`, `NoFreeLunch`, `FreeDisposal`, `IsClosed`, `Convex`) imposed (extractor Inferred 3) |
| "the price vector `p ∈ ℝ^L₊₊` of the input commodities `1, …, L`" (strictly positive) | `(p : Fin L → ℝ)`, no positivity | FAITHFUL | **[FLAGGED — design call, gate (a)]** the book here writes `p ∈ ℝ^L₊₊` *explicitly*; `p` is totalized over all of `Fin L → ℝ`, with strict positivity carried by a *caller* as an antecedent wherever a downstream claim about `c` needs it — the standing precedent for producer/consumer value functions (`profitFunction` / `demand` / `hicksianDemand` / `expenditure` all totalize the price, playbook A5; no Mathlib/project `ℝ₊₊`-orthant object to reuse). A faithful generalization: a Definition has no conclusion to weaken, and the totalized `c` agrees with the book's `c` on its stated domain `p ∈ ℝ^L₊₊` (playbook A3 corollary). Alternative rendering, if the human prefers the explicit domain: carry `hp : ∀ i, 0 < p i` |
| "the combination `y ∈ ℝ^{K−L}₊`" (the output combination, nonnegative) | `(y : ↥(nonnegOrthant M))` | FAITHFUL | the book's explicit output domain `y ∈ ℝ^{K−L}₊`, rendered by the subtype carrier `↥(nonnegOrthant M)` (L04-D1, reused) — the exact `expenditure` / `hicksianDemand` treatment of the target bundle `z : ↥(nonnegOrthant K)` (L06-D5); `y.val : Fin M → ℝ` feeds the `Fin.append`. Nonnegativity is thus part of `y`'s type, no separate hypothesis |
| — (implicit; the book's `min` presupposes an attained least element — extractor Inferred 1) | `(hex : ∃ v, IsLeast ((fun a => ∑ i, p i * a i) '' {a \| Fin.append (-a) y.val ∈ Z}) v)` | LEAN-ONLY | `c(p, y) = min_a {p∙a \| (−a, y) ∈ Z}` silently presupposes the input-cost image has an attained least element (nonempty + bounded below + attained); made an explicit, disclosed premise (`IsLeast s v = v ∈ s ∧ v ∈ lowerBounds s`, so "attained minimum" — the exact `productionFunction` / `profitFunction` `hex` pattern, L06-D7/D9; playbook A6/A7 disclosure). Changes no mathematics — it is precisely the condition under which the book's `min`-formula is well-formed; `∃` (not `∃!`) suffices, value uniqueness derived (`IsLeast.unique` on `ℝ`). Deliberately **NOT** secured by quietly assuming a menu assumption (closedness / free disposal — that would smuggle conditions, Inferred 3) |
| — (definiendum) — "`c(p, y) = min_a {p∙a \| (−a, y) ∈ Z}`" | `:= hex.choose`, the least element of the input-cost image `{∑ i, p i * a i \| Fin.append (-a) y.val ∈ Z}` | FAITHFUL | the constructed value: `IsLeast` is the book's attained min exactly, unique in `ℝ` (`IsLeast.unique`), so the choice-extracted witness *is* the minimum; `p∙a = ∑ i, p i * a i` written out (the `budgetSet` idiom, order on the cost `ℝ`, no plan-space typeclass — playbook A2/A3); `(−a, y)` = `Fin.append (-a) y.val` (first `L` coords `-a` pointwise-negated, last `M` coords `y`); the minimization variable `a` ranges over **all** `a ∈ ℝ^L` with `(−a, y) ∈ Z` (no `a ≥ 0` — the literal reading, extractor Ambiguity 2; adding `a ≥ 0` would restrict the feasible set beyond the book's sole constraint); `sInf` rejected (junk `0` on empty/unbounded image dissolves the presupposition — the `productionFunction` reason); a Definition has no conclusion to launder |

- **Instances:** none. (No typeclass on `L`, `M`, or the plan carrier `Fin (L + M) → ℝ`
  beyond its standard ambient Pi structure — the cost sum `∑ i, p i * a i` sums over the
  finite *index* `Fin L` (automatic `Fintype (Fin L)`), **not** a `[Fintype]` on the
  commodity carrier (playbook A2); `IsLeast` needs only `[LE ℝ]` on the cost codomain, not
  on the plan space.
  `costFunction` is `noncomputable` via `Classical.choice` — an axiom use, not a typeclass;
  no `[Fintype]`, `[DecidableEq]`, `[LinearOrder]`, no `L ≥ 1` / `M ≥ 1`.)
- **Deliberately NOT imposed** (adding any would silently strengthen — CLAUDE.md §2.5,
  §7 red lines 4–6): any of p. 89's five menu assumptions on `Z` (`0 ∈ Z`, `NoFreeLunch`,
  `FreeDisposal`, `IsClosed`, `Convex ℝ Z` — extractor Inferred 3; in particular none is
  quietly assumed to secure the `min` of `hex`); `a ≥ 0` on the minimization variable
  (Ambiguity 2 — the book's sole
  constraint is `(−a, y) ∈ Z`); the dimensional bounds `1 ≤ L`, `L < K` (Inferred 4 — the
  boundary is fine, so no guard); price positivity `p ≫ 0` in the definition (carried by a
  caller); a separate `Z.Nonempty` (subsumed by `hex`); finiteness / decidability of the
  commodity carrier.
- **Laundering:** none to launder — a Definition has no conclusion. `hex` is a genuine
  external well-definedness input (the caller exhibits it; it is false for, e.g., an
  input-cost-unbounded-below or empty-feasible-set `(Z, p, y)`, so it is **not**
  mathematically determined by the setup), asserting existence, never re-proven or
  disguised. The Comment's motivational framing ("reduced form … only in the output
  market") adds no hypothesis (extractor Note 5).
- **Verdict:** all rows FAITHFUL except two LEAN-ONLY (the `L + M` dimension
  parameterization; the `hex` attained-min premise), each with its reason on the row;
  **no DRIFT**. Flagged for gate (a): the **`p` totalization** design call (book writes
  `p ∈ ℝ^L₊₊` explicitly; totalized per the value-function precedent — the alternative
  `hp : ∀ i, 0 < p i` is a trivial loop-back); the literal reading of the minimization
  variable `a` (Ambiguity 2, no `a ≥ 0`); the two LEAN-ONLY rows. Sniff test (real-valued
  ⇒ a concrete witness, not `decide`): on the model `L = M = 1`,
  `Z = {z : Fin 2 → ℝ | z 0 ≤ 0 ∧ 0 ≤ z 1 ∧ z 1 ≤ −z 0}`, `p ≡ 1`, `y ≡ 1`, the feasible
  set is exactly `{a | 1 ≤ a 0}` and the cost is `a 0`, so `hex` holds with the minimum
  `1` **genuinely attained** at `a ≡ 1` (`IsLeast` proven end-to-end), and
  `costFunction Z p y hex = 1` (via `costFunction_isLeast` + `IsLeast.unique`) — the
  premise is satisfiable, the feasible set nonempty and nontrivial, and the definition
  returns a meaningful attained value (neither vacuous nor degenerate).
