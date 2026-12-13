# book-reference — Lecture 09 (Social Choice)

Faithfulness ledger for Lecture 09. **Format spec + example entry live in
[`_format.md`](_format.md).** Every entry keeps its per-hypothesis
FAITHFUL / LEAN-ONLY / OUR-ANSWER / BOOK-ISSUE / DRIFT table (`OUR-ANSWER` only on an
authored deliverable, per `_format.md`). When working an item, read `_format.md` + `_precedents.md` +
this file only.

---

### `L09-D1` — `Rubinstein.Lecture09.SocialChoiceModel`

- **Lean names:** `Rubinstein.Lecture09.SocialChoiceModel` (principal — the basic
  model), plus the model's component vocabulary defined with it in
  `book/lean/Rubinstein/Lecture09/SocialChoice.lean`: `Rubinstein.Lecture09.LinearPreference`
  (the book's *ordering* `≻ᵢ`), `Rubinstein.Lecture09.Profile` (a profile
  `(≻₁, …, ≻ₙ)`), and `Rubinstein.Lecture09.SWF` (a social welfare function).
- **Book:** Lecture 9 "Social Choice", printed p. 129 (PDF p. 139), § "The Basic
  Model" (an unlabeled definitional list; output constraint from Note 4). ·
  **Type:** Definition. · **Statement:** a *basic model of social choice* is the
  data of a set `X` of social alternatives, a finite set `N` of individuals, and a
  social welfare function `F` assigning to every *profile* — an `N`-tuple of
  *orderings* `≻ᵢ` (preference relations with no off-diagonal indifference) — a
  single social preference relation (complete, reflexive, transitive).
- **Modeling:** the *ordering* is built on Lecture 1's `WeakPreference` (Def 2 —
  complete/reflexive/transitive) plus the one book field `no_indiff`, **not** on a
  bundled `LinearOrder` (which would smuggle in a decidability instance the book
  never states and sever the `≽`/`∼`/`≻` vocabulary — CLAUDE.md §2.1, §7 red 6);
  the SWF's social output is again a `WeakPreference` (Note 4). Carriers `X`, `N`
  are type parameters (a carrier is never a universe-hostile structure field — the
  Lecture-3 `Context X` idiom). Full rationale in the file/section docstrings
  (§ "The ordering", § "The basic model of social choice").

| Book hypothesis / datum | Lean rendering | Status | Reason |
|---|---|---|---|
| `X` a set of social alternatives, no condition | `(X : Type*)` parameter, no typeclass | FAITHFUL | book imposes nothing on `X` — no nonemptiness, no `\|X\| ≥ 3` (that is the *later* Arrow item, printed p. 131: *"If \|X\| ≥ 3, then any SWF, F, that satisfies conditions P ar and IIA is dictatorial"*), so we add nothing |
| [printed p. 129] *"N: a finite set of individuals (denote the number of elements in N by n)."* | `(N : Type*)` parameter + `[Finite N]` on `SocialChoiceModel` | FAITHFUL | box 1 — the printed datum transcribed; `n := Nat.card N` is `\|N\|`. `Finite` (mere finiteness), not `Fintype` (a computable enumeration the book does not demand — playbook A3) |
| (`N` nonemptiness) | — (no `Nonempty N` / `1 ≤ n`) | FAITHFUL | book states only "finite", never `N ≠ ∅`; none added (resolved flag 1) |
| ordering `≻ᵢ` = a preference relation with no indifferences | `LinearPreference X extends WeakPreference X` (+ field `no_indiff`) | FAITHFUL | `WeakPreference` = Lecture-1 Def-2 preference (complete/reflexive/transitive, `L01-D2`); the ordering *is-a* such preference plus one condition |
| "for no `x ≠ y` is `x ∼ᵢ y`" | field `no_indiff : ∀ x y, x ≠ y → ¬ toWeakPreference.Indiff x y` | FAITHFUL | literal transcription; `Indiff` = the Lecture-1 induced `∼` (`x ≽ y ∧ y ≽ x`); the `x ≠ y` guard keeps reflexive `x ∼ x` (forced by `refl`) — off-diagonal only (resolved flag 3) |
| Profile: an `n`-tuple of orderings `(≻₁, …, ≻ₙ)` | `Profile X N := N → LinearPreference X` | FAITHFUL | the `N`-indexed tuple of orderings; a finiteness-free type synonym (a Definition has no conclusion to weaken — playbook A3; `N`-finiteness is recorded once, on the model) |
| SWF total; domain = the set of *all* profiles | field `swf : Profile X N → WeakPreference X` (a Lean function) | FAITHFUL | totality (defined on every existing/virtual profile — Note 3) is the totality of a Lean function; the strict-profile domain is the book's stated simplification (Note 2), kept faithfully |
| SWF codomain = a preference relation (complete, reflexive, transitive) | codomain `WeakPreference X` | FAITHFUL | Note 4: the output is a complete/reflexive/transitive preference relation (may have indifferences) = a Lecture-1 Def-2 preference |
| (SWF axioms Pareto / IIA) | — (no condition on `swf`) | FAITHFUL | not part of the basic model — they are conditions of the *later* axiomatic analysis / Arrow, so nothing the book states later is laundered into this definition |
| [printed p. 129] *"N: a finite set of individuals (denote the number of elements in N by n)."* | `[Finite N]` (the sole instance; on `SocialChoiceModel`) | FAITHFUL | box 1 — the instance row for the same printed datum the `N`-row above carries, transcribed here too so this row stands on book text of its own rather than on a cross-reference; a required datum, not a smuggled instance |

- **Instances:** `[Finite N]` on `SocialChoiceModel` (the book's "`N` finite"); **none**
  on `X`; `LinearPreference` / `Profile` / `SWF` carry no instance. No `Fintype`, no
  `DecidableEq`, no `Nonempty`, no order typeclass on any carrier.
- **Laundering:** this is a Definition — no conclusion to launder. The SWF's later
  axioms (Pareto, IIA) and Arrow's `|X| ≥ 3` are deliberately **not** baked in; the
  ordering's antisymmetry enters only as the book's own `no_indiff` field, not as a
  reused `LinearOrder` bundle.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT.

---

### `L09-D2` — `Rubinstein.Lecture09.Par`

- **Book:** Lecture 9 "Social Choice", printed p. 130 (PDF p. 140), § "Properties",
  "Condition Par (Pareto)" (the book labels it *Condition*; functionally a Definition
  — it defines a property an SWF may or may not satisfy, no proof body). · **Type:**
  Definition. · **Statement:** an SWF `F` satisfies *Par* iff, for all `x, y` and every
  profile, *unanimous strict individual preference* `x ≻ᵢ y` (for all `i`) implies
  *strict social preference* `x ≻ y` (the strict part of `≽ = F(profile)`).
- **Modeling:** a predicate on `SWF X N` (the book's "Let `F` be an SWF … `F` satisfies
  Par if …"), **finiteness-free** — stating it needs no `[Finite N]`; the individual
  `≻ᵢ` and social `≻` are both rendered as `WeakPreference.Strict` (the individual's on
  `(p i).toWeakPreference`, the social's on the weak output `F p`), per the standing
  convention `≽ = F(≻₁,…,≻ₙ)`. Full rationale in the file/section docstrings (§ "The
  Pareto condition `Par`") and the `Par` docstring.

| Book hypothesis / datum | Lean rendering | Status | Reason |
|---|---|---|---|
| `X` the set of alternatives, no condition | `{X : Type*}` parameter, no typeclass | FAITHFUL | Par imposes nothing on `X`; **no** `\|X\| ≥ 3` (that is the *later* Arrow item, printed p. 131 — *"The four ingredients of the theorem are P ar, IIA, T ransitivity (of the social preferences) and \|X\| ≥ 3"* — listed there as an independent ingredient, not added here) |
| `N` the set of individuals | `{N : Type*}` parameter, **no** `[Finite N]` | FAITHFUL | stating `Par F` needs no finiteness (`∀ i : N` ranges over any `N`); a Definition has no conclusion to weaken, so the model's standing "`N` finite" stays on `SocialChoiceModel`, not re-imposed here (playbook A3) |
| "Let `F` be an SWF"; Par is a property of `F` | `(F : SWF X N)` | FAITHFUL | the SWF the condition is about; `SWF X N` is `L09-D1`'s vocabulary (total map profiles → social `WeakPreference`) |
| "for all `x, y ∈ X`" | `∀ (x y : X)` (body) | FAITHFUL | all pairs; **no** `x ≠ y` guard — on the diagonal the antecedent `x ≻ᵢ y` is impossible (`Strict` irreflexive), so the implication is vacuously true there, needing no exclusion |
| "and every profile `(≻ᵢ)ᵢ∈N`" | `∀ (p : Profile X N)` (body) | FAITHFUL | all profiles; `Profile X N` is `L09-D1`'s `N`-tuple of orderings |
| "if `x ≻ᵢ y` for all `i`" (unanimous individual strict) | `(∀ i : N, (p i).toWeakPreference.Strict x y)` | FAITHFUL | `≻ᵢ` = strict part (`WeakPreference.Strict`) of individual `i`'s ordering `p i`; the implication's antecedent |
| "then `x ≻ y`" (strict social) | `(F p).Strict x y` | FAITHFUL | `≻` = strict part of the weak social relation `≽ = F(p)` (standing convention; there is no separate primitive social strict relation) — the **one-way** implication's consequent |
| — (defined property) — | `Par F : Prop`, a one-way implication (not an iff) | FAITHFUL | the property being defined; a Definition/predicate — no conclusion, nothing to launder |

- **Instances:** **none** — no typeclass on `X` or `N` (in particular **no** `[Finite N]`,
  no `Fintype`, no `DecidableEq`, no `Nonempty`, no order typeclass).
- **Laundering:** a Definition (predicate) — no conclusion to launder. It is a **one-way**
  implication, not an iff; and it deliberately does **not** bundle `|X| ≥ 3`, `n ≥ 1`, or
  any finiteness/instance — those are the *later* Arrow item's, not laundered in here.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT.

---

### `L09-D3` — `Rubinstein.Lecture09.IIA`

- **Book:** Lecture 9 "Social Choice", printed pp. 130–131 (PDF pp. 140–141),
  § "Properties", "Condition IIA (Independence of Irrelevant Alternatives)" (the book
  labels it *Condition*; functionally a Definition — it defines a property an SWF may or
  may not satisfy, no proof body). · **Type:** Definition. · **Statement:** an SWF `F`
  satisfies *IIA* iff, for all `x, y` and every two profiles `P, P′`, whenever the
  individuals' *strict* rankings of the ordered pair `(x, y)` agree profile-for-profile
  (`x ≻ᵢ y ⟺ x ▷ᵢ y` for every `i`), the two resulting *weak* social relations agree on
  `(x, y)` (`x ≿ y ⟺ x ⊵ y`, where `≿ = F(P)`, `⊵ = F(P′)`).
- **Modeling:** a predicate on `SWF X N` (the book's "Let `F` be an SWF … `F` satisfies
  IIA if …"), **finiteness-free** (stating it needs no `[Finite N]`). The load-bearing
  point is the **strict-individual / weak-social asymmetry**: the antecedent compares the
  individual *strict* preferences `WeakPreference.Strict` (on `(p i).toWeakPreference`,
  `(p' i).toWeakPreference`), the consequent compares the *weak* social relations
  `WeakPreference.rel` (on `F p`, `F p'`) — **not** their strict parts (contrast `Par`,
  whose consequent is the strict social `≻`). Full rationale in the file/section
  docstrings (§ "The IIA condition") and the `IIA` docstring.

| Book hypothesis / datum | Lean rendering | Status | Reason |
|---|---|---|---|
| `X` the set of alternatives, no condition | `{X : Type*}` parameter, no typeclass | FAITHFUL | IIA imposes nothing on `X`; **no** `\|X\| ≥ 3` (that is the *later* Arrow item, printed p. 131 — *"The four ingredients of the theorem are P ar, IIA, T ransitivity (of the social preferences) and \|X\| ≥ 3"* — listed there as an independent ingredient, not added here; filed under the same description as the `L09-D1` and `L09-D2` rows for the same absence) |
| `N` the set of individuals | `{N : Type*}` parameter, **no** `[Finite N]` | FAITHFUL | stating `IIA F` needs no finiteness (`∀ i : N` ranges over any `N`); a Definition has no conclusion to weaken, so the model's standing "`N` finite" stays on `SocialChoiceModel`, not re-imposed here (playbook A3) |
| "Let `F` be an SWF"; IIA is a property of `F` | `(F : SWF X N)` | FAITHFUL | the SWF the condition is about; `SWF X N` is `L09-D1`'s vocabulary (total map profiles → social `WeakPreference`) |
| "for any `x, y ∈ X`" | `∀ (x y : X)` (body) | FAITHFUL | all ordered pairs; **no** `x ≠ y` guard — on the diagonal both biconditionals are trivial (strict: both sides false; weak: both sides true by reflexivity), so no exclusion is needed (resolved flag 2) |
| "and any two profiles `P = (≻ᵢ)`, `P′ = (▷ᵢ)`" | `∀ (p p' : Profile X N)` (body) | FAITHFUL | two independent profiles; `Profile X N` is `L09-D1`'s `N`-tuple of orderings |
| antecedent: "if for all `i`, `x ≻ᵢ y ⟺ x ▷ᵢ y`" (individual **strict** agree) | `(∀ i : N, (p i).toWeakPreference.Strict x y ↔ (p' i).toWeakPreference.Strict x y)` | FAITHFUL | `≻ᵢ`, `▷ᵢ` = the **strict** part (`WeakPreference.Strict`) of individual `i`'s orderings `p i`, `p' i`; the single ordered-pair biconditional as literally written — the reverse-pair `y ≻ᵢ x ⟺ y ▷ᵢ x` is **not** added (it is recovered by the outer `∀ x y` at `(y, x)`; resolved flag 3) |
| consequent: "then `x ≿ y ⟺ x ⊵ y`" (social **weak** agree) | `((F p).rel x y ↔ (F p').rel x y)` | FAITHFUL | `≿ = F(P)`, `⊵ = F(P′)` = the **weak** social relation `≽` ("at least as good as") — the plain `WeakPreference.rel` of the SWF's output, **not** its strict part; the load-bearing strict-individual / weak-social asymmetry (resolved flag 1), deliberately unlike `Par` |
| — (defined property) — | `IIA F : Prop`, a one-way implication (iff antecedent → iff consequent) | FAITHFUL | the property being defined; a Definition/predicate — no conclusion, nothing to launder |

- **Instances:** **none** — no typeclass on `X` or `N` (in particular **no** `[Finite N]`,
  no `Fintype`, no `DecidableEq`, no `Nonempty`, no order typeclass).
- **Laundering:** a Definition (predicate) — no conclusion to launder. The outer connective
  is a **one-way** implication (iff antecedent → iff consequent), not a biconditional; and
  it deliberately bundles **no** `|X| ≥ 3`, `n ≥ 1`, or finiteness/instance — those are the
  *later* Arrow item's, not laundered in here.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT.

---

### `L09-C1` — `Rubinstein.Lecture09.arrow_impossibility`

- **Lean names:** `Rubinstein.Lecture09.arrow_impossibility` (principal — the Claim),
  plus `Rubinstein.Lecture09.Dictatorial` (the conclusion property the Claim defines
  inline), both in `book/lean/Rubinstein/Lecture09/Arrow.lean`.
- **Book:** Lecture 9 "Social Choice", printed p. 131 (PDF p. 141), § "Arrow's
  Impossibility Theorem" (the book labels the statement "Claim"; the proof is
  Steps 1–5, pp. 131–133). · **Type:** Claim. · **Statement:** on the basic model
  (a **finite** set `N` of individuals, each with an ordering; an SWF `F` whose social
  output is complete/reflexive/transitive), if `\|X\| ≥ 3` and `F` satisfies Par and
  IIA, then `F` is **dictatorial** — there is one fixed individual `i*` whose ordering
  is the social ranking on **every** profile.
- **Modeling:** two encoding calls, both faithful, both fully argued in the code
  docstrings (§ "The dictatorial property", § "Arrow's Impossibility Theorem" in
  `Arrow.lean`). (i) **`\|X\| ≥ 3`** is rendered as an existential of three distinct
  alternatives `∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c`, **not** `3 ≤ Nat.card X`: `X` is not
  assumed finite (flag D), and `Nat.card X = 0` for infinite `X` would make the
  `Nat.card` form false — so the existential keeps `X` finiteness-free while meaning
  exactly `\|X\| ≥ 3`. (ii) **The conclusion identity `F(≻₁,…,≻ₙ) ≡ ≻ᵢ*`** (a weak
  social order identified with a strict ordering — flag C) is rendered as *their strict
  parts coincide* (`(F p).Strict x y ↔ (p i*).toWeakPreference.Strict x y`), the reading
  the book's proof establishes (Steps 4–5) and — because `≻ᵢ*` is total — equivalent to
  the full weak-relation identity `x ≽ y ⟺ x = y ∨ x ≻ᵢ* y`.

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `X` a set of alternatives, no condition beyond the separate `\|X\| ≥ 3` | `{X : Type*}` parameter, **no** typeclass | FAITHFUL | book imposes no order/finiteness/`DecidableEq`/nonemptiness on `X`; the only `X`-cardinality datum is `hX` below (flag D — no `[Finite X]`/`[Fintype X]`) |
| `N` a **finite** set of individuals (standing basic model, p. 129) | `{N : Type*}` + `[Finite N]` | FAITHFUL | the book's "`N` a finite set" — a genuine standing hypothesis of Arrow (the pivotal-voter argument needs it); `Finite` (mere finiteness), **not** `Fintype` (a computable enumeration the book never demands — playbook A3) |
| (`N` nonemptiness) | — (**no** `Nonempty N` / `n ≥ 1`) | FAITHFUL | the book states only "`N` finite", never `N ≠ ∅`; none added — the empty-`N` corner needs no premise (there `Par` is unsatisfiable, since its vacuous antecedent would force the irreflexive `(F p).Strict x x`) |
| "`F` the SWF" + its social output is complete/reflexive/transitive (**flag B** — "Transitivity of the social preferences", the fourth ingredient, p. 131) | `(F : SWF X N)` | FAITHFUL | the object the Claim is about; `SWF X N` outputs `WeakPreference X`, so the social order's refl/complete/trans is carried by `F`'s **type** (Note 4, p. 129) — the faithful home the book gives it, **not** laundered into a premise (majority rule shows dropping transitivity breaks the theorem) |
| `\|X\| ≥ 3` (Claim's if-clause) | `(hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c)` | FAITHFUL | three *distinct* alternatives = `\|X\| ≥ 3` for a possibly-infinite `X`; existential rendering (not `Nat.card`, false for infinite `X`) keeps `X` finiteness-free (modeling note i, flag D) |
| `F` satisfies **Par** (Claim's if-clause) | `(hPar : Par F)` | FAITHFUL | condition Par as defined in `L09-D2` |
| `F` satisfies **IIA** (Claim's if-clause) | `(hIIA : IIA F)` | FAITHFUL | condition IIA as defined in `L09-D3` |
| — (conclusion) — | `Dictatorial F` | FAITHFUL | the conclusion (to be proven), not a premise: `∃ i, ∀ p x y, (F p).Strict x y ↔ (p i).toWeakPreference.Strict x y` — a fixed dictator whose strict order is the social strict order on every profile (modeling note ii, flag A/C) |

- **Instances:** `[Finite N]` (the sole instance; the book's "`N` finite"). **None** on
  `X` — no `Fintype`, no `Finite`, no `DecidableEq`, no order typeclass; no `Nonempty` on
  either carrier.
- **Laundering:** the conclusion `Dictatorial F` is in the conclusion, not a premise;
  nothing meant to be *proven* sits among the hypotheses. Flag-B transitivity/completeness
  of the social order is supplied by `F`'s type (the SWF codomain `WeakPreference X`, per
  the basic-model definition), the book's own home for it — not disguised as an if-clause
  premise. No `Nonempty N`, no `[Finite X]`, no strengthening.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT.

---

### `L09-C2` — `Rubinstein.Lecture09.antiDictator_witnesses_Par_independence`

- **Lean names:** the two verification Claims registered here —
  `Rubinstein.Lecture09.antiDictator_witnesses_Par_independence` (principal, sub-part i),
  `Rubinstein.Lecture09.exists_nondictatorial_SWF_of_card_two` (sub-part iv) — plus the two
  witness Definitions they use, `Rubinstein.Lecture09.antiDictator` (Example 4) and
  `Rubinstein.Lecture09.majorityRel` (the pairwise majority rule), and the theorem
  `Rubinstein.Lecture09.no_nondictatorial_SWF_at_one_individual`, all in
  `book/lean/Rubinstein/Lecture09/Independence.lean`.
- **Book:** Lecture 9 "Social Choice", printed p. 131 (PDF p. 141) — the *"we verify that
  they are independent"* bulleted list immediately after Arrow's Claim, drawing on the
  aggregation Examples of printed p. 130 (anti-dictator = Example 4) and the Paradox of
  Voting of printed p. 128 (the pairwise majority rule and its Condorcet cycle). ·
  **Type:** Claim (a four-bullet verification list; two sub-parts registered here) + two supporting
  Definitions; sub-part (iv) is a corrected self-set target, paired with the book-literal record
  `L09-C2(iv)-book`, with the theorem that refutes that record at one individual. · **Statement:** Arrow's four ingredients — Par, IIA, transitivity of the social
  order, `|X| ≥ 3` — are *independent*; dropping any one (keeping the other three) admits a
  **nondictatorial** SWF satisfying the others but not the dropped one. Registered here: (i) Par —
  the anti-dictator; (iv) `|X| ≥ 3` — the two-alternative majority rule, with the added
  condition `hN2`, paired with the book-literal record `L09-C2(iv)-book`. **(iii) transitivity is
  registered under `L09-C2(iii)`, paired with the book-literal record `L09-C2(iii)-book`.** **(ii) IIA / Borda is deferred by the book itself
  ("see Problem 1") to Problem Set 9 Problem 1 — not rendered here.**
- **Modeling:** (a) each witness the book names is a first-class Definition — `antiDictator`
  (the converse of `i₀`'s ordering) and `majorityRel` (pairwise counts via `Set.ncard`, no
  carrier instance — playbook A3); full rationale in the section/def docstrings. (b) The
  majority rule is deliberately **not** an `SWF` (its output can be intransitive — that is
  sub-part iii); sub-part iv's transitive `|X|=2` case is rendered as the **existence** of an
  `SWF` witness, its transitivity carried by the `SWF` codomain type.
- **Precedent keys** (`_precedents.md`): `P-111` (*A book-silent lower bound on a printed index
  count*) and `P-3` — the `hN2` row; each recorded in that key's citing column and filed under
  no key.

**Def `antiDictator` (Example 4) — a proof-complete Definition.**

| Book hypothesis / datum | Lean rendering | Status | Reason |
|---|---|---|---|
| Example 4: fix an individual `i`; social preference is the converse of `≻ᵢ` | `(i₀ : N)` parameter | FAITHFUL | the distinguished individual `i` of the anti-dictator; also inhabits `N` |
| `X` a set, no condition | `{X : Type*}`, no typeclass | FAITHFUL | the Example imposes nothing on `X` |
| `N` the individuals | `{N : Type*}`, **no** `[Finite N]` | FAITHFUL | the flip construction needs no finiteness; `N` inhabited by `i₀` |
| output a preference relation (complete/reflexive/transitive — Note 4) | codomain `SWF X N`; the three `WeakPreference` fields discharged inline from `p i₀` | FAITHFUL | the converse of a `WeakPreference` is again one — well-definedness is *proven in the definition*, no deferred proof |

- **Instances:** none. **Laundering:** a Definition — no conclusion; well-definedness (the flip is a valid preference) is discharged, not assumed.

**Def `majorityRel` (pairwise majority rule) — a proof-complete Definition.**

| Book hypothesis / datum | Lean rendering | Status | Reason |
|---|---|---|---|
| printed p. 128: *"A natural criterion for the determination of collective opinion on the basis of individuals’ preference relations is the majority rule."*; *"According to the majority rule, a ≻ b, b ≻ c, and c ≻ a"* | `majorityRel p x y := {i \| (p i).Strict y x}.ncard ≤ {i \| (p i).Strict x y}.ncard` | FAITHFUL | the pairwise (Condorcet) majority — **not** Example 2's count-victories rule (which fails IIA, resolved flag 1); counts via `Set.ncard` |
| `X` a set | `{X : Type*}`, no typeclass | FAITHFUL | none imposed |
| `N` finite (counting votes) | `{N : Type*}`, **no** `[Finite N]` / `[Fintype N]` / `[DecidableEq]` | FAITHFUL |  |

- **Instances:** none. **Laundering:** a Definition — no conclusion.

**Claim (i) `antiDictator_witnesses_Par_independence` — Par is independent.**

Book bullet: *"Par: An anti-dictatorial SWF satisfies IIA but not Par."*

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| the anti-dictator's distinguished individual | `(i₀ : N)` | FAITHFUL | Example 4's `i`; inhabits `N` |
| `\|X\| ≥ 3` — the kept ingredient for the Par-drop case | `(hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c)` | FAITHFUL | exactly Arrow's `\|X\| ≥ 3` (existential, `X` not finite); the ingredient kept when Par is dropped. Proof consumes only `\|X\| ≥ 2`; the extra strength is the book's ambient setting and stays (unused book hypothesis is faithful — playbook D2) |
| `N` finite (standing model) | `{N : Type*}`, **no** `[Finite N]` | FAITHFUL | not consumed here; a faithful generalization (playbook A3), consistent with the finiteness-free `Par`/`IIA` (`L09-D2`/`L09-D3`); model finiteness stays on `SocialChoiceModel` |
| `X` no condition beyond `\|X\| ≥ 3` | `{X : Type*}`, no typeclass | FAITHFUL | no order/finiteness/`DecidableEq` on `X` |
| — (conclusion) — | `IIA (antiDictator i₀) ∧ ¬ Dictatorial (antiDictator i₀) ∧ ¬ Par (antiDictator i₀)` | FAITHFUL | printed p. 131: *"an example of a nondictatorial SWF"* (`L09-C2(iv)-book`'s row [L1]) and *"satisfies IIA but not Par"* (the *Book bullet* above); transitivity (a kept ingredient) is carried by the `SWF` type of `antiDictator`, not a premise |

- **Instances:** none. **Laundering:** conclusion is in the conclusion; the witness's transitivity is supplied by the `SWF` codomain type, not laundered as a premise.

**Claim (iv) `exists_nondictatorial_SWF_of_card_two` — `|X| ≥ 3` is independent.**

Book bullet: *"`|X| ≥ 3`: For `|X| = 2`, the majority rule satisfies Par and IIA and induces a (trivial) transitive relation."*

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `\|X\| = 2` (the dropped ingredient's boundary) | `(hX2 : ∃ a b : X, a ≠ b ∧ ∀ x : X, x = a ∨ x = b)` | FAITHFUL | exactly two alternatives (two distinct, exhausting `X`); existential form (parallels Arrow's `\|X\| ≥ 3`, `X` not finite). Load-bearing: by Arrow the same conclusion is **false** for `\|X\| ≥ 3` |
| — | `(hN2 : ∃ i j : N, i ≠ j)` | BOOK-ISSUE | box 3 — the book prints no lower bound on `n` (`L09-C2(iv)-book`'s row [S2]). Deleting `hN2` makes the registered statement false: at `X := Fin 2` and `N := Fin 1`, `no_nondictatorial_SWF_at_one_individual` shows that no SWF satisfies Par and IIA and is nondictatorial, so the conclusion fails. Paired book-literal record: `L09-C2(iv)-book`. `P-111`'s situation (*A book-silent lower bound on a printed index count*) and `P-3`'s, recorded in those keys' citing columns and filed under no key |
| `N` a finite set (standing model; vote-counting) | `[Finite N]` | FAITHFUL | printed p. 129: *"N: a finite set of individuals"*, consumed by the majority (vote-counting) witness — a required datum, not a smuggled instance |
| `X` no condition beyond `\|X\| = 2` | `{X : Type*}`, no typeclass | FAITHFUL | no order/finiteness/`DecidableEq` on `X` |
| — (conclusion) — | `∃ F : SWF X N, Par F ∧ IIA F ∧ ¬ Dictatorial F` | FAITHFUL | printed p. 131: *"an example of a nondictatorial SWF"* (`L09-C2(iv)-book`'s row [L1]) and *"the majority rule satisfies Par and IIA"* (the *Book bullet* above); transitivity (a kept ingredient) carried by the `SWF` type; existence rendering (the witness supplied at proof stage is `majorityRel` packaged via the `\|X\|=2` transitivity) |

- **Instances:** `[Finite N]` (the sole instance). None on `X`. **Laundering:** the existence is in the conclusion (playbook A5); transitivity is carried by the `SWF` type, not a premise; the `|X| = 2` hypothesis is load-bearing (the conclusion is false for `|X| ≥ 3` by Arrow), so nothing is trivially satisfied; `hN2` is a condition the caller supplies.

**`no_nondictatorial_SWF_at_one_individual`**

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| [S1], as `L09-C2(iv)-book`'s row [S1] transcribes it | `{X : Type*}`, no typeclass | FAITHFUL | box 1 — the printed standing datum, as `L09-D1` renders it; every `X`, including those meeting [T4]'s *"For \|X\| = 2"* |
| — (conclusion) — [L1]'s *"an example of a nondictatorial SWF"* and [T4]'s *"the majority rule satisfies Par and IIA"*, at one individual, as `L09-C2(iv)-book`'s rows [L1] and [T4] transcribe them | `¬ ∃ F : SWF X (Fin 1), Par F ∧ IIA F ∧ ¬ Dictatorial F` | FAITHFUL | the conclusion, not a hypothesis: the conclusion of `exists_nondictatorial_SWF_of_card_two_book` (`L09-C2(iv)-book`) at `N := Fin 1`, a finite set of one individual ([S2]), negated, the registered statement being its refutation |

- **Instances:** none.
- **Laundering:** none — the theorem has no hypothesis.

- **Verdict (whole L09-C2):** one **BOOK-ISSUE** row — `hN2` of `exists_nondictatorial_SWF_of_card_two`, paired with the book-literal record `L09-C2(iv)-book`; every other row **FAITHFUL**; no LEAN-ONLY, no DRIFT, no `OUR-ANSWER`. Sub-part (ii) (Borda / IIA) deferred to Problem Set 9 Problem 1 per the book's own "(see Problem 1)"; sub-part (iii) registered under `L09-C2(iii)`.

---

### `L09-C2(iv)-book` — `Rubinstein.Lecture09.exists_nondictatorial_SWF_of_card_two_book`

- **Lean names:** `Rubinstein.Lecture09.exists_nondictatorial_SWF_of_card_two_book`
  (declared in `book/lean/Rubinstein/Lecture09/Independence.lean`, after the corrected target); it
  registers no vocabulary of its own and reuses `SWF` (`L09-D1`), `Par` (`L09-D2`), `IIA`
  (`L09-D3`) and `Dictatorial` (`L09-C1`) unchanged.
- **Book:** Lecture 9 "Social Choice", printed p. 131 (PDF p. 141), the fourth bullet of the
  list after Arrow's Claim, standing model printed p. 129; the printed texts are transcribed in
  the rows below. · **Type:** Claim — the **book-literal record** of `CLAUDE.md` §2.8's
  two-entry discipline, the printed bullet registered untouched, paired with the corrected
  self-set target `exists_nondictatorial_SWF_of_card_two` (`L09-C2`, sub-part (iv)). ·
  **Statement:** `exists_nondictatorial_SWF_of_card_two` with the premise `hN2` removed: for
  every finite set of individuals and every set of exactly two alternatives, some SWF satisfies
  Par and IIA and is not dictatorial.
- **Modeling:** none of its own — every rendering call is `L09-C2`'s, recorded there and in the
  `book/lean/Rubinstein/Lecture09/Independence.lean` docstrings.
- **Eligibility — the vocabulary test, run at filing; the audit gate re-derives it
  independently.**
  - **STEP 1 — LOCATE.** [T4] stands at printed p. 131 (PDF p. 141) of `[TARGET-2025]`
    (sha256 `bbca1f09…`, 194 pp); read by `pdftotext -layout -f 141 -l 141` (running head
    *"Social Choice 131"*; the extraction prints `P ar` for *Par*).
  - **STEP 2 — INK TEST: NO DELETION ⇒ trigger A is CLOSED.** Printings examined (S-c):
    `[TARGET-2025]`; `[2E-2015]` — sha256 `f7cea2c4…`, 172 pp,
    `Creator: PDFCreator Version 1.7.3`, `Producer: GPL Ghostscript 9.10` — carries [T4] at
    printed p. 125 (PDF p. 139); `[PUP2020]` — sha256 `fe3ee9fd…`, 187 pp,
    `Creator: BaKoMa TeX 11.40 27711P1748/166517659`, `Producer: Ariel Rubinstein` — carries [T4] at printed p. 125
    (PDF p. 143). The diff: [T4] is word for word the same in all three; [L1] reads *"we show
    that the assumptions are independent. Namely, for each of the four assumptions"* and
    *"if that assumption is omitted"* in both ancestors, where our copy reads *"we verify that
    they are independent. Namely, for each of the four conditions"* and *"if that condition is
    omitted"*; every clause of each ancestor's sentences stands in our copy. Register rows not
    examined: `[2E-PUP-PRINT]`, `[1E-2005]`, `[REV-2007-CH13]`, `[PRE2015-UNMAPPED]`,
    `[2E-PRINT-2007]`, `[SCAN-2019]`, `[2024-ANNOUNCED]`. **Procedure:** `shasum -a 256` and
    `pdfinfo` of each file; `pdftotext -layout` of each, the bullet located by the
    case-sensitive string `For |X| = 2, the majority rule`, each printed number read off that
    page's running head.
  - **STEP 3 — VOCABULARY: every term registered ⇒ ORDINARY SHAPE.** **Terms:** "Par" and
    "IIA" ([T4]), "nondictatorial" and "SWF" ([L1]), *"transitive relation"* and *"the
    majority rule"* ([T4]). **Slot:** the conclusion. **Object type:** `SWF X N`, the object
    [L1] names and the one `L09-C2`'s sub-part (iv) `— (conclusion) —` row renders the bullet
    at. **`#check` evidence:** `@Rubinstein.Lecture09.Par : {X : Type u_1} → {N : Type u_2} →
    SWF X N → Prop` (`L09-D2`), `@Rubinstein.Lecture09.IIA : {X : Type u_1} → {N : Type u_2} →
    SWF X N → Prop` (`L09-D3`), `@Rubinstein.Lecture09.Dictatorial : {X : Type u_1} →
    {N : Type u_2} → SWF X N → Prop` (`L09-C1`); `SWF X N := Profile X N → WeakPreference X`
    (`L09-D1`), whose codomain carries [T4]'s transitivity. *"the majority rule"* → the
    existence rendering of `L09-C2`'s sub-part (iv) `— (conclusion) —` row; *"For |X| = 2"* →
    `L09-C2`'s `hX2` row; the standing model → `[Finite N]` (`L09-D1`). The change introduces
    no definiens: `grep -cE '^\+\s*(noncomputable )?(def|abbrev|structure) '` over its diff of
    `Rubinstein/` → 0. **Inherited elections (STEP 3's mandatory disclosure):**
    (1) electing entry `L09-C2`, its sub-part (iv) `— (conclusion) —` row — [T4]'s *"the
    majority rule satisfies Par and IIA"* read as the existence of an SWF satisfying them; gate
    artifact: the entry `2026-07-12 — audit of L09-C2 (the three verification Claims:
    antiDictator_witnesses_Par_independence, majority_can_be_intransitive,
    exists_nondictatorial_SWF_of_card_two) — full proofs` of `ledger/audit-log/Lecture09.md`,
    its *Faithful* bullet, sub-part (iv). Does it bite here: no — the falsity is a `¬ ∃ F`, so
    it refutes the reading at the majority rule packaged as an SWF as well. (2) electing entry
    `L09-C1`, its `— (conclusion) —` row and its *Modeling* bullet (ii) — [D1]'s `≡` (as
    `L09-C2(iii)-book`'s row [D1] transcribes it) read as the coincidence of strict parts; gate
    artifact: the entry `2026-07-11 — audit of L09-C1 (Rubinstein.Lecture09.arrow_impossibility
    + Dictatorial) — full proof` of `ledger/audit-log/Lecture09.md`, its *Faithful* bullet,
    which records that reading pinning the whole weak relation for an ordering. Does it bite
    here: no, by that same record.
  - **STEP 4 — NO BINDER FOR AN UNDETERMINED TOKEN.** The record binds `{X}`, `{N}`,
    `[Finite N]` and `hX2`; each stands for a printed datum or the bullet's printed condition,
    and the record carries no bound on `n`.
- **Precedent keys** (`_precedents.md`): this record carries no book-absent condition, so it
  files no row under `P-111` or `P-3`; the corrected target's `hN2` row is recorded in both
  keys' citing columns.

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| **[S1]** printed p. 129: *"X: a set of social alternatives."* | `{X : Type*}`, no typeclass | FAITHFUL | box 1 — the printed standing datum, as `L09-D1` renders it; the same rendering as `L09-C2`'s sub-part (iv) row of the same Lean cell |
| **[S2]** printed p. 129: *"N: a finite set of individuals (denote the number of elements in N by n)."* — no lower bound on `n` printed | `{N : Type*}` + `[Finite N]` | FAITHFUL | box 1 — a finite set of individuals, as `L09-D1` renders it, bounded nowhere below; this record adds no bound, the one respect in which it differs from `exists_nondictatorial_SWF_of_card_two` |
| **[T4]** printed p. 131: *"\|X\| ≥ 3: For \|X\| = 2, the majority rule satisfies Par and IIA and induces a (trivial) transitive relation."* — its *"For \|X\| = 2"* | `(hX2 : ∃ a b : X, a ≠ b ∧ ∀ x : X, x = a ∨ x = b)` | FAITHFUL | box 1 — the bullet's one printed condition; the same rendering as `L09-C2`'s `hX2` row |
| — (conclusion) — **[L1]** printed p. 131: *"Before presenting the proof, we verify that they are independent. Namely, for each of the four conditions, we present an example of a nondictatorial SWF which demonstrates that the theorem does not hold if that condition is omitted."* — its *"an example of a nondictatorial SWF"*; with [T4]'s *"the majority rule satisfies Par and IIA and induces a (trivial) transitive relation"* | `∃ F : SWF X N, Par F ∧ IIA F ∧ ¬ Dictatorial F` | FAITHFUL | box 1 — the printed conclusion, reused from `L09-C2`'s sub-part (iv) `— (conclusion) —` row unchanged; inherited elections disclosed at this entry's *Eligibility* bullet, STEP 3. **The statement as registered here is false:** at `X := Fin 2` and `N := Fin 1` its hypotheses hold, and `no_nondictatorial_SWF_at_one_individual` (`L09-C2`) shows that no SWF satisfies Par and IIA and is nondictatorial |

- **Instances:** `[Finite N]` (row [S2]). None on `X`.
- **Laundering:** none — the record carries exactly the printed conditions; no lower bound on
  `n` is added to the printed bullet.
- **Verdict:** every row **FAITHFUL** to the printed sentence; no LEAN-ONLY, no DRIFT, no
  BOOK-ISSUE **row**, no `OUR-ANSWER`. The statement as registered here is false, earned by
  `no_nondictatorial_SWF_at_one_individual` (`L09-C2`), so the item is `BOOK-ISSUE`, never
  `DONE`; its paired corrected target is `exists_nondictatorial_SWF_of_card_two` (`L09-C2`).

---

### `L09-C2(iii)` — `Rubinstein.Lecture09.majority_witnesses_transitivity_independence`

- **Lean names** (all in `book/lean/Rubinstein/Lecture09/IndependenceTransitivity.lean`): the principal
  theorem `majority_witnesses_transitivity_independence`; the theorem
  `majority_transitive_at_one_individual`; the Definitions `RelPar`, `RelIIA` and
  `RelDictatorial`. Reused unchanged: `majorityRel` (`L09-C2`), `Profile` and
  `LinearPreference` (`L09-D1`), and `WeakPreference.Strict` (`L01`).
- **Book:** Lecture 9 "Social Choice", printed p. 131 (PDF p. 141), the bullet "Transitivity
  of the Social Order" of the list after Arrow's Claim; its printed texts are transcribed once,
  at `L09-C2(iii)-book`'s rows **[S1]**, **[S2]**, **[S3]**, **[L1]**, **[D1]** and **[T1]**. ·
  **Type:** self-set target (owner instruction 2026-10-18): the corrected version paired with
  the book-literal record `L09-C2(iii)-book` under `CLAUDE.md` §2.8's two-entry discipline, with
  three supporting Definitions and the theorem that refutes [T1] at one individual. ·
  **Statement:** for every finite set of individuals with two distinct members and every set of
  alternatives with three distinct members, the majority rule satisfies IIA and Par, is not
  dictatorial, and at some profile induces a relation that is not transitive; with one
  individual, no profile makes the majority relation intransitive.
- **Modeling:** Par, IIA and dictatorship are stated for a rule assigning a relation to every
  profile, the object type of `majorityRel`; declaration docstrings in
  `book/lean/Rubinstein/Lecture09/IndependenceTransitivity.lean`.
- **Precedent keys** (`_precedents.md`): `P-111` (*A book-silent lower bound on a printed index
  count*) and `P-3` — the `hN` row; `P-108` (*The source prints a restriction on a parameter*) —
  the `hX` row; each recorded in that key's citing column and filed under no key.

**Def `RelPar`.**

| Book hypothesis / datum | Lean rendering | Status | Reason |
|---|---|---|---|
| [S1] and [S2], as `L09-C2(iii)-book`'s rows transcribe them | `{X N : Type*}`, no typeclass | FAITHFUL | box 1 — the printed standing data; stating the condition needs no finiteness, as `L09-D2` files the same binders |
| [T1]'s *"The majority rule satisfies IIA and Par"*, as `L09-C2(iii)-book`'s row [T1] transcribes it — the object Par is predicated of | `(R : Profile X N → X → X → Prop)` | FAITHFUL | box 1 — the majority rule's object type, that of `majorityRel` (`L09-C2`) |
| — (definiens) — condition Par, printed p. 130, as `L09-D2`'s rows transcribe it | `∀ (x y : X) (p : Profile X N), (∀ i : N, (p i).toWeakPreference.Strict x y) → R p x y ∧ ¬ R p y x` | FAITHFUL | box 1 — `L09-D2`'s rendering, the social `x ≻ y` read as the strict part of the rule's relation `R p` |

- **Instances:** none. **Laundering:** a Definition — no conclusion.

**Def `RelIIA`.**

| Book hypothesis / datum | Lean rendering | Status | Reason |
|---|---|---|---|
| [S1] and [S2], as `L09-C2(iii)-book`'s rows transcribe them | `{X N : Type*}`, no typeclass | FAITHFUL | box 1 — the printed standing data; stating the condition needs no finiteness, as `L09-D3` files the same binders |
| [T1]'s *"The majority rule satisfies IIA and Par"*, as `L09-C2(iii)-book`'s row [T1] transcribes it — the object IIA is predicated of | `(R : Profile X N → X → X → Prop)` | FAITHFUL | box 1 — the majority rule's object type, that of `majorityRel` (`L09-C2`) |
| — (definiens) — condition IIA, printed pp. 130–131, as `L09-D3`'s rows transcribe it | `∀ (x y : X) (p p' : Profile X N), (∀ i : N, (p i).toWeakPreference.Strict x y ↔ (p' i).toWeakPreference.Strict x y) → (R p x y ↔ R p' x y)` | FAITHFUL | box 1 — `L09-D3`'s rendering, the social `x ≿ y` and `x ⊵ y` read as the rule's relation at the two profiles |

- **Instances:** none. **Laundering:** a Definition — no conclusion.

**Def `RelDictatorial`.**

| Book hypothesis / datum | Lean rendering | Status | Reason |
|---|---|---|---|
| [S1] and [S2], as `L09-C2(iii)-book`'s rows transcribe them | `{X N : Type*}`, no typeclass | FAITHFUL | box 1 — the printed standing data; stating the property needs no finiteness |
| [L1]'s *"nondictatorial"*, as `L09-C2(iii)-book`'s row [L1] transcribes it — the object it is predicated of | `(R : Profile X N → X → X → Prop)` | FAITHFUL | box 1 — the majority rule's object type, that of `majorityRel` (`L09-C2`) |
| — (definiens) — [D1], as `L09-C2(iii)-book`'s row [D1] transcribes it | `∃ i : N, ∀ (p : Profile X N) (x y : X), (R p x y ∧ ¬ R p y x) ↔ (p i).toWeakPreference.Strict x y` | FAITHFUL | box 1 — [D1]'s fixed individual `i∗`, at every profile. **Election, disclosed — what `≡` asserts of a rule's relation.** [D1] prints `F(≻₁, …, ≻ₙ) ≡ ≻ᵢ∗` for an SWF `F` and not for a rule assigning a relation, and it is rendered at the coincidence of the strict part of `R p` with `i`'s strict ordering, the reading `Dictatorial` (`L09-C1`) takes. **Gate artifact:** finding F5 of the entry `2026-10-18 — AUDIT-VERDICT of L09-C2(iii) + L09-C2(iii)-book (Rubinstein.Lecture09.majority_witnesses_transitivity_independence, Rubinstein.Lecture09.majority_transitive_at_one_individual)` of `ledger/audit-log/Lecture09.md`, landed in commit `f9b23a51`. The coincidence of `R p` itself with `i`'s weak ordering is not equivalent to this one: at `X := Fin 2`, `N := Fin 1` and the rule whose relation at every profile is the one individual's strict ordering, the first reading holds and the second fails |

- **Instances:** none. **Laundering:** a Definition — no conclusion.

**`majority_witnesses_transitivity_independence`**

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| [S1], as `L09-C2(iii)-book`'s row [S1] transcribes it | `{X : Type*}`, no typeclass | FAITHFUL | box 1 — the printed standing datum, as `L09-D1` renders it |
| [S2], as `L09-C2(iii)-book`'s row [S2] transcribes it, and [T1]'s *"regardless of the number of individuals"* | `{N : Type*}` + `[Finite N]` | FAITHFUL | box 1 — a finite set of individuals, `Finite` not `Fintype`, as `L09-D1` renders it; the statement is asserted at every such `N`, its number of elements being `Nat.card N` |
| [T1]'s *"for \|X\| ≥ 3"*, as `L09-C2(iii)-book`'s row [T1] transcribes it | `(hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c)` | FAITHFUL | box 1 — three distinct alternatives, as `L09-C1` renders `\|X\| ≥ 3` (`X` not assumed finite). [T1] prints the restriction and does not print the quantifier's scope; the elected reading is a condition on every such `X`, and the reading considered and not taken is some such `X`. **Election, disclosed — how far the condition reaches.** [T1] prints *"for \|X\| ≥ 3"* after *"satisfies IIA and Par"* and does not print whether it reaches the intransitivity clause, and it is rendered as a condition on the whole statement. **Gate artifact:** finding F4 of the entry `2026-10-18 — AUDIT-VERDICT of L09-C2(iii) + L09-C2(iii)-book (Rubinstein.Lecture09.majority_witnesses_transitivity_independence, Rubinstein.Lecture09.majority_transitive_at_one_individual)` of `ledger/audit-log/Lecture09.md`, landed in commit `f9b23a51`. The reading under which it reaches only IIA and Par is not equivalent to this one: at `X := Fin 2` that reading asserts a profile whose majority relation is not transitive, and `majorityRel_trans_of_card_two` (`book/lean/Rubinstein/Lecture09/Independence.lean`) proves every such relation transitive. `P-108`'s situation (*The source prints a restriction on a parameter*), recorded in that key's citing column and filed under no key |
| — | `(hN : ∃ i j : N, i ≠ j)` | BOOK-ISSUE | box 3 — [S2] prints no lower bound on `n` (`L09-C2(iii)-book`'s row [S2]). Deleting `hN` makes the registered statement false: at `X := Fin 3` and `N := Fin 1`, `majority_transitive_at_one_individual` shows that no profile makes the majority relation intransitive, so the last conjunct fails. Paired book-literal record: `L09-C2(iii)-book`. `P-111`'s situation (*A book-silent lower bound on a printed index count*) and `P-3`'s, recorded in those keys' citing columns and filed under no key |
| — (conclusion) — [T1]'s *"satisfies IIA and Par"* and *"can induce a relation that is not transitive"*, with [L1]'s *"nondictatorial"*, as `L09-C2(iii)-book`'s rows [T1] and [L1] transcribe them | `RelIIA majorityRel ∧ RelPar majorityRel ∧ ¬ RelDictatorial majorityRel ∧ ∃ p : Profile X N, ¬ ∀ x y z : X, majorityRel p x y → majorityRel p y z → majorityRel p x z` | FAITHFUL | box 1 — the majority rule `majorityRel` (`L09-C2`) and the three Definitions above; the transitivity law spelled out as `WeakPreference.trans` states it. **Election, disclosed — the relation *not transitive* is predicated of.** [T1] prints *"can induce a relation that is not transitive"* and does not print whether that relation is the rule's relation or its strict part, and it is rendered at the rule's relation `majorityRel p`. **Gate artifact:** finding F3 of the entry `2026-10-18 — AUDIT-VERDICT of L09-C2(iii) + L09-C2(iii)-book (Rubinstein.Lecture09.majority_witnesses_transitivity_independence, Rubinstein.Lecture09.majority_transitive_at_one_individual)` of `ledger/audit-log/Lecture09.md`, landed in commit `f9b23a51`. The strict part `majorityRel p x y ∧ ¬ majorityRel p y x` is not equivalent to this one: at `X := Fin 3`, `N := Fin 2` and the profile whose two orderings are `0 ≻ 1 ≻ 2` and `1 ≻ 2 ≻ 0`, `majorityRel p` is not transitive and its strict part is transitive |

- **Instances:** `[Finite N]`.
- **Laundering:** none — `hX` and `hN` are conditions the caller supplies, and the four properties are the conclusion.

**`majority_transitive_at_one_individual`**

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| [S1], as `L09-C2(iii)-book`'s row [S1] transcribes it | `{X : Type*}`, no typeclass | FAITHFUL | box 1 — the printed standing datum, as `L09-D1` renders it; every `X`, including those meeting [T1]'s *"for \|X\| ≥ 3"* |
| — (conclusion) — [T1]'s *"can induce a relation that is not transitive regardless of the number of individuals"*, at one individual, as `L09-C2(iii)-book`'s row [T1] transcribes it | `¬ ∃ p : Profile X (Fin 1), ¬ ∀ x y z : X, majorityRel p x y → majorityRel p y z → majorityRel p x z` | FAITHFUL | the conclusion, not a hypothesis: [T1]'s intransitivity clause at `N := Fin 1`, a finite set of one individual ([S2]), negated, the registered statement being its refutation |

- **Instances:** none.
- **Laundering:** none — the theorem has no hypothesis.
- **Verdict:** one **BOOK-ISSUE** row — `hN` of `majority_witnesses_transitivity_independence`,
  paired with the book-literal record `L09-C2(iii)-book`; every other row **FAITHFUL**; no
  LEAN-ONLY, no DRIFT, no `OUR-ANSWER`.

---

### `L09-C2(iii)-book` — (no Lean declaration: the book defines no "IIA" at this object type)

- **Lean names:** none, and that is the record's content.
  RECORD-SHAPE: NO DECLARATION — the book defines no "IIA" at this object type; nothing is registered under this ID.
  This entry is the book-side half of the two-entry discipline (`CLAUDE.md` §2.8) for the
  bullet "Transitivity of the Social Order", filed in the declaration-free book-literal record
  shape of `_format.md`'s *undetermined-content* exception — trigger B.
- **Book:** Lecture 9 "Social Choice", printed p. 131 (PDF p. 141), the third bullet of the
  list after Arrow's Claim, standing model printed p. 129; the printed texts are transcribed in
  the rows below. · **Type:** Claim (an unlabeled verification bullet marked *"(verify)"*; no
  proof printed). · **Statement:** the majority rule satisfies IIA and Par when `|X| ≥ 3`, and
  for every number of individuals some profile makes its relation intransitive; the sentence
  introducing the list calls each bullet's example a nondictatorial SWF.
- **Eligibility — the vocabulary test, run at filing; the audit gate re-derives it
  independently.**
  - **STEP 1 — LOCATE.** [T1] stands at printed p. 131 (PDF p. 141) of `[TARGET-2025]`
    (sha256 `bbca1f09…`, 194 pp); read by `pdftotext -layout -f 141 -l 141` and a 200 dpi
    `pdftoppm` render (running head *"Social Choice 131"*; *Transitivity of the Social Order:*
    italic; *IIA* and *Par* upright in this bullet).
  - **STEP 2 — INK TEST: NO DELETION ⇒ trigger A is CLOSED.** Printings examined (S-c):
    `[TARGET-2025]`; `[2E-2015]` — sha256 `f7cea2c4…`, 172 pp,
    `Creator: PDFCreator Version 1.7.3`, `Producer: GPL Ghostscript 9.10` — carries the bullet
    at printed p. 125 (PDF p. 139): *"Transitivity of the Social Order: The majority rule
    satisfies all assumptions but can induce a relation that is not transitive."* The diff:
    our copy replaces *"all assumptions"* by *"IIA and Par for |X| ≥ 3"* and adds *"regardless
    of the number of individuals (verify)"*; every clause of the `[2E-2015]` sentence stands in
    our copy. Register rows not examined: `[PUP2020]`, `[2E-PUP-PRINT]`, `[1E-2005]`,
    `[REV-2007-CH13]`, `[PRE2015-UNMAPPED]`, `[2E-PRINT-2007]`, `[SCAN-2019]`,
    `[2024-ANNOUNCED]`. **Procedure:** `pdftotext -layout` of each examined file, the bullet
    located by the case-sensitive string `Transitivity of the Social Order`, each printed
    number read off that page's running head.
  - **STEP 3 — VOCABULARY: terms with no registered rendering at their object type ⇒
    trigger B.** **Terms:** "IIA" and "Par" ([T1]'s *"satisfies IIA and Par"*), and [L1]'s
    "nondictatorial". **Slot:** the conclusion. **Object type:** that of the majority rule,
    `Profile X N → X → X → Prop` (`#check @Rubinstein.Lecture09.majorityRel :
    {X : Type u_1} → {N : Type u_2} → Profile X N → X → X → Prop`, `L09-C2`). **`#check`
    evidence:** `@Rubinstein.Lecture09.Par : {X : Type u_1} → {N : Type u_2} → SWF X N → Prop`
    (`L09-D2`), `@Rubinstein.Lecture09.IIA : {X : Type u_1} → {N : Type u_2} → SWF X N → Prop`
    (`L09-D3`) and `@Rubinstein.Lecture09.Dictatorial : {X : Type u_1} → {N : Type u_2} →
    SWF X N → Prop` (`L09-C1`) — each at `SWF X N`, the object printed p. 130 states the
    conditions for: *"Let F be an SWF."* Negative elaboration recorded: `Par (majorityRel
    (X := Fin 3) (N := Fin 2))` fails — *"Application type mismatch: The argument
    `majorityRel` has type `Profile (Fin 3) (Fin 2) → Fin 3 → Fin 3 → Prop` but is expected to
    have type `SWF ?m.1 ?m.2`"*. `RelPar`, `RelIIA` and `RelDictatorial` (`L09-C2(iii)`) are
    introduced in the same change, so none of them is a registered rendering for this test.
    **Every other term is registered at the object type this sentence applies it to:** *"the
    majority rule"* → `majorityRel` (`L09-C2`); *"|X| ≥ 3"* → the three-distinct-alternatives
    rendering of `L09-C1`; the standing model → `LinearPreference`, `Profile`, `[Finite N]`
    (`L09-D1`). **Inherited election (STEP 3's mandatory disclosure):** `majorityRel`'s
    rendering, `L09-C2`'s row whose *Lean rendering* cell is `majorityRel p x y :=
    {i | (p i).Strict y x}.ncard ≤ {i | (p i).Strict x y}.ncard`, which reads *"the majority
    rule"* as the pairwise rule and not as Example 2 of printed p. 130; gate artifact: the
    entry `2026-07-11 — audit of L09-C2 (Definitions only: Rubinstein.Lecture09.antiDictator,
    Rubinstein.Lecture09.majorityRel)` of `ledger/audit-log/Lecture09.md`, landed in commit
    `51ea8474`.
  - **STEP 4 — NO BINDER, IN THE RECORD.** Nothing is registered under this ID, so no binder
    stands for an undetermined token.
  - **Artifact provenance:** finding F8 (STEP 2) and the STEP 3 re-derivation of the entry
    `2026-10-18 — AUDIT-VERDICT of L09-C2(iii) + L09-C2(iii)-book (Rubinstein.Lecture09.majority_witnesses_transitivity_independence, Rubinstein.Lecture09.majority_transitive_at_one_individual)` of `ledger/audit-log/Lecture09.md`, landed in commit `f9b23a51`.
- **Cross-references:** the paired corrected target `L09-C2(iii)`; the bullet's siblings (i)
  and (iv), registered under `L09-C2`.

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| **[S1]** printed p. 129: *"X: a set of social alternatives."* | `none` | FAITHFUL | box 1 — a printed standing datum; rendered and classified under `L09-D1` |
| **[S2]** printed p. 129: *"N : a finite set of individuals (denote the number of elements in N by n)."* — no lower bound on `n` printed | `none` | FAITHFUL | box 1 — a printed standing datum; rendered and classified as `[Finite N]` under `L09-D1` |
| **[S3]** printed p. 129: *"an ordering is a preference relation with no indifferences"*; a profile is *"An n-tuple of orderings"* | `none` | FAITHFUL | box 1 — printed standing data; rendered and classified as `LinearPreference X` and `Profile X N` under `L09-D1` |
| **[L1]** printed p. 131: *"Before presenting the proof, we verify that they are independent. Namely, for each of the four conditions, we present an example of a nondictatorial SWF which demonstrates that the theorem does not hold if that condition is omitted."* — its *"nondictatorial"* | `none` | BOOK-ISSUE | box 3 — false inside the printed scope at one individual: at `X := Fin 3` and `N := Fin 1`, `RelDictatorial majorityRel` holds, earned by `J2` of finding F2 of the entry `2026-10-18 — AUDIT-VERDICT of L09-C2(iii) + L09-C2(iii)-book (Rubinstein.Lecture09.majority_witnesses_transitivity_independence, Rubinstein.Lecture09.majority_transitive_at_one_individual)` of `ledger/audit-log/Lecture09.md`, landed in commit `f9b23a51`. Paired corrected target: `L09-C2(iii)` |
| **[D1]** printed p. 131, Arrow's Claim: *"dictatorial, that is, there is some i∗ such that F(≻₁, …, ≻ₙ) ≡ ≻ᵢ∗"* | `none` | FAITHFUL | box 1 — the printed gloss of the term [L1] negates, printed for an SWF `F` (STEP 3) |
| **[T1]** printed p. 131: *"Transitivity of the Social Order: The majority rule satisfies IIA and Par for \|X\| ≥ 3 but can induce a relation that is not transitive regardless of the number of individuals (verify)."* — its *"for \|X\| ≥ 3"* | `none` | FAITHFUL | box 1 — the bullet's one printed condition |
| — (conclusion) — [T1]'s *"The majority rule satisfies IIA and Par"* | `none` | BOOK-ISSUE | box 3 — false inside the printed scope at zero individuals: at `X := Fin 3` and `N := Empty`, `¬ RelPar majorityRel` holds, earned by `J1` of finding F2 of the entry `2026-10-18 — AUDIT-VERDICT of L09-C2(iii) + L09-C2(iii)-book (Rubinstein.Lecture09.majority_witnesses_transitivity_independence, Rubinstein.Lecture09.majority_transitive_at_one_individual)` of `ledger/audit-log/Lecture09.md`, landed in commit `f9b23a51`. Paired corrected target: `L09-C2(iii)` |
| — (conclusion) — [T1]'s *"can induce a relation that is not transitive regardless of the number of individuals"* | `none` | BOOK-ISSUE | box 3 — false inside the printed scope at one individual, earned by `majority_transitive_at_one_individual` (`L09-C2(iii)`), as the falsity line below records. Paired corrected target: `L09-C2(iii)` |

- **— (falsity of the printed sentence) —** [T1] is false inside its own printed scope: [S2]
  prints no lower bound on `n`, and at `N := Fin 1`, with `X := Fin 3` meeting [T1]'s
  *"for |X| ≥ 3"*, no profile makes the majority relation intransitive. **Earning artifact:**
  `majority_transitive_at_one_individual`
  (`book/lean/Rubinstein/Lecture09/IndependenceTransitivity.lean`, registered under `L09-C2(iii)`).
  **Audit-log provenance:** the `#print axioms` line of the entry `2026-10-18 — AUDIT-VERDICT of L09-C2(iii) + L09-C2(iii)-book (Rubinstein.Lecture09.majority_witnesses_transitivity_independence, Rubinstein.Lecture09.majority_transitive_at_one_individual)` of `ledger/audit-log/Lecture09.md`, landed in commit `f9b23a51`. **What the claim is conditional on:**
  *"the majority rule"* read as `majorityRel` (`L09-C2`), and *"not transitive"* read at the
  rule's relation itself (`L09-C2(iii)`'s `— (conclusion) —` row).
- **Instances:** none (no Lean declaration exists under this item).
- **Laundering:** nothing is rendered ⇒ nothing is laundered; no lower bound on `n` is added to
  the printed bullet.
- **Verdict:** three **BOOK-ISSUE** rows — [L1]'s *"nondictatorial"*; [T1]'s
  *"The majority rule satisfies IIA and Par"*; [T1]'s intransitivity clause,
  earned by `majority_transitive_at_one_individual`; every other row **FAITHFUL**; no LEAN-ONLY,
  no DRIFT, no `OUR-ANSWER`. The item is `BOOK-ISSUE`, never `DONE`; its paired corrected target
  is `L09-C2(iii)`.

---

### `L09-C3` — `Rubinstein.Lecture09.SCF`

- **Lean names:** the four inline-notion Definitions of the "Related Issues" survey
  passage, all in `book/lean/Rubinstein/Lecture09/RelatedIssues.lean`:
  `Rubinstein.Lecture09.SCF`, `Rubinstein.Lecture09.Straightforward` (result 2),
  `Rubinstein.Lecture09.Unanimity`, `Rubinstein.Lecture09.InvariantToProcedure`
  (result 3). **None** of the passage's three cited theorems is rendered, and neither
  are its three remaining inline notions — see the scope disposition below. Each cited
  theorem has its own declaration-free book-literal record (`L09-C3(MS)`,
  `L09-C3(GS)`, `L09-C3(DJL)`); nothing for any of them is registered here.
- **Withdrawn in this change — recorded so nothing reads as a silent deletion.** The
  fifth Definition `Rubinstein.Lecture09.DictatorialSCF`, the declaration
  `Rubinstein.Lecture09.straightforward_imp_dictatorialSCF_book` that consumed it, and
  this entry's `Def DictatorialSCF` table (whose *"… most preferred alternatives"* row
  stood **DRIFT**) are withdrawn. **Ground:** the printed gloss names no comparison set
  for its superlative, so what it determines is a **one-parameter family of predicates,
  not a predicate** — the same word, in the same passage, in the same position of
  absence as in the sibling `L09-C3(DJL)`, and `CLAUDE.md` §2.8's *"one standard,
  everywhere — no second description"* gives the two the same disposition.
  `_format.md`'s **"DOUBT RESOLVES TO THE NO-DECLARATION FORM, NEVER TO A
  DECLARATION"** fixes the direction: a wrongly-written declaration launders an
  authored meaning under the book's ID (§7 red line 5), a wrongly-withheld one costs
  only discoverability. The withdrawal **executes the owner's reserved scoping call**,
  delegated to the adversarial debate (owner instruction 2026-07-30); the DRIFT the
  gate computed and confirmed — tracked audit-log slice
  `ledger/audit-log/Lecture09.md`, entry `2026-08-11 — AUDIT-VERDICT of L09-C3
  (Rubinstein.Lecture09.SCF)`, the one of that slice's same-date `L09-C3`
  verdicts whose F1 carries the sentence *"which reading to register, or whether to
  withdraw the rendering, is not settled by the printed words"* — which recorded that
  the choice of reading **or withdrawal of the rendering** was reserved to the owner —
  is therefore not settled in favour of a reading; it is removed together with the
  rendering that carried it.
- **Prose standard applied in this change to this passage's four records and to the section
  comments of `book/lean/Rubinstein/Lecture09/RelatedIssues.lean` — one standard, no second
  description** (`CLAUDE.md` §2.8). Six gate rounds on `L09-C3(GS)` turned up four false
  sentences in one block of shipped prose, and **every one of them was a universal** — over
  readings, over carriers, over cardinalities, or over what the book does or does not say —
  checkable only by a search over a space the prose itself gave no one a reason to bound.
  The standard now applied uniformly to `L09-C3`, `L09-C3(MS)`, `L09-C3(GS)`,
  `L09-C3(DJL)` and to that file's section comments: **a universal assertion stands only if
  it is (a) discharged by a named compiling artifact, or (b) explicitly bounded to a space a
  reader can exhaust — the quoted sentence, the passage's own cited pages with the search
  procedure recorded (S-c), or the corpus's own declarations by `#check` / grep. Every other
  universal is deleted, and the fact it carried is stated positively or not at all.** In
  particular **no record here asserts what the book does or does not say outside the
  passage's own cited pages**: the record shape turns on STEP 3's mechanical object-type
  test, never on a book-wide claim about where a term is glossed. Three sentences were
  deleted under that rule in this change, named so nothing reads as a silent trim — the
  claim that the book glosses "dictatorship" only for an SWF (**false**: printed p. 176
  prints *"A DR is dictatorial if there is a referee whose view is always accepted."*, a
  third gloss at a third object type); the claim that the p. 133 appositive is the book's
  *other* printed gloss (the same defect in definite-singular form); and the claim that the
  lecture's `|X| ≥ 3` is printed *only* as a local hypothesis of Arrow's Claim (**false**:
  printed p. 137 prints *"Show the necessity of the three conditions P , I, and |X| ≥ 3"*).
  Each is replaced by the bounded fact the record actually needs — that **this passage**,
  printed pp. 133–134, prints no such gloss and no cardinality condition.
  **A further repair round on the same change removed five more sentences, named here for
  the same reason, and the operator was deletion or discharge in every case — never a
  re-wording into a definite singular, which is the same universal in another dress.**
  (1) `L09-C3(MS)`'s STEP 3 *"this passage glosses no dictatorship notion of its own and the
  book's gloss is the p. 131 inline one"* — **false** on both limbs: this passage's own
  printed p. 133 carries the SCF appositive *"a function that consistently picks the
  dictator's most preferred alternatives"*, and glosses stand also at printed p. 131
  (*"dictatorial, that is, there is some i∗ such that F(≻₁, …, ≻ₙ) ≡ ≻ᵢ∗"*) and printed
  p. 176 (*"A DR is dictatorial if there is a referee whose view is always accepted."*) —
  replaced by the corpus census that the shape actually turns on. (2) the
  same entry's conclusion-row *"which glosses the term nowhere"* — false of the passage,
  replaced by the bounded fact about the **quoted sentence**. (3) this entry's flag-6 row
  *"the only reading making the sentence a proposition"* and (4) its re-minted counterpart in
  the `.lean` `Unanimity` note, *"the reading under which the sentence is a proposition"* —
  both refuted by a compiling second reading, replaced by the positive fact that binding `A`
  is what makes `Unanimity Ch` a property of `Ch` alone, with the binding disclosed as ours.
  (5) the descent step stated **without** its membership side condition, at the two sites
  that carried it at `0e041ff`: *"`IsBestIn` is antitone in its comparison set"* on
  `L09-C3(GS)`'s falsity line, and *"Reading the superlative over a larger comparison set
  only strengthens the conclusion it denies"* in the `.lean`. The first is **false** as
  stated — `Rubinstein.Lecture01.WeakPreference.IsBestIn` is `a ∈ A ∧ ∀ x ∈ A, w.rel a x`,
  so descent to a subset holds only for an element lying in that subset. Each site now
  states the step **with** that side condition, which the record's own use discharges
  (`C p ∈ Set.range C` always). **The sites word it differently, and a third statement of
  the same step stands further down the same falsity line as the type of the compiled lemma
  the bound rests on (`isBestIn_antitone`); no uniformity of wording is claimed of them, and
  none is required.** What is asserted of the three, and is what the standard requires, is
  that each carries the membership side condition and none states the step flat. Two evidence sentences were corrected in the same round rather than
  deleted, the fact being true and only its record wrong: `L09-C3(GS)`'s STEP-3 S-c output
  (the recorded output did not reproduce; the procedure now carries its **complete** output
  verbatim) and that entry's falsity-line provenance (a *"throughout"* that was false of
  eight of the artifacts named; provenance is now recorded per artifact).
- **Book:** Lecture 9 "Social Choice", printed pp. 133–134 (PDF pp. 143–144),
  § "Related Issues" — an *unlabeled* survey passage: three impossibility results
  cited from the literature, stated informally and **without proof**, with inline
  definitions. (1) Muller–Satterthwaite (1977): the only SWFs satisfying Par and
  *monotonicity* are dictatorships. (2) Gibbard–Satterthwaite: any *straightforward*
  *SCF* is a *dictatorship*. (3) Dutta–Jackson–Le Breton (2001): only dictatorships
  satisfy *unanimity* and *invariance to the procedure* (for a map `Ch` assigning a
  choice function to every profile). · **Type:** Definition (the survey's inline
  notions); the three cited results are literature reports, not book-labeled Claims.
- **Modeling:** each rendered notion is a first-class Definition on the established
  L09/L03 vocabulary (`Profile`, `WeakPreference.Strict`, `Context`,
  `ChoiceFunction`); *invariance to the procedure* is rendered by reuse
  of PS3-P2's `ChoiceFunction.SatisfiesPathIndependence` — the book's p. 44 "path
  independence" is the same condition, a disclosed label identification. Full
  rationale in the section docstrings of `RelatedIssues.lean`.

**Scope disposition (formalizability — the smith's delegated call per the run
banner and the catalogue's "type / formalizability / scope … extractor's and
statement-smith's call"; surfaced for the owner):**

- **Not rendered — inline notions the text does not determine:**
  - *Monotonicity of an SWF* (result 1): the book's wording pins down neither the
    scope of the profile "change" (only the pair `{a, b}` swaps vs. any new ordering
    moving `a` above `b` — extractor flag 2) nor the meaning of "lowers the ranking
    of `a` relative to `c`" (extractor flag 3); the readings give materially
    different predicates. Any pick would author content those printed words do not fix.
  - *Dictatorship for an SCF* (result 2's conclusion): the sentence's own appositive
    gloss — *"a function that consistently picks the dictator's most preferred
    alternatives"*, printed p. 133 — names **no set** for its superlative. It fixes
    the quantifier (*"consistently … the dictator's"*: one individual, fixed across
    all profiles) and the relation (that individual's ordering), and leaves the
    comparison set open, so what it determines is a one-parameter family of
    predicates rather than a predicate. *"Best in all of `X`"* and *"best in the
    rule's range"* both stand on those words and are **not equivalent** — a constant
    rule's range is a singleton and its pick is best in that singleton by
    reflexivity, so **on a carrier with two distinct alternatives and with at least
    one individual** a constant rule is a dictatorship under the second reading and
    not under the first. **Both halves of that bound are load-bearing:** on a carrier
    with no two distinct alternatives every pick is best in all of `X`, and with no
    individual at all both readings are empty; in either case nothing separates them.
    Any pick would author content those printed words do not fix. (This
    notion **was** rendered, as `DictatorialSCF`, and is withdrawn in this change —
    see the Lean-names bullet above and `L09-C3(GS)`.)
  - *Dictatorship for `Ch`* (result 3's conclusion): the sentence's own page
    (printed p. 134) prints no gloss of the term for the object `Ch` it introduces,
    and no rendering at that object type is declared anywhere in `Rubinstein/`
    (extractor flag 9); the extractor's candidate reading is explicitly an
    analogy-based inference, not the text.
- **The three cited theorems, each false as literally printed** (the
  survey passage states no cardinality/range condition — extractor flag 1, a fact
  of the page read off it; **nothing is asserted here about what the results
  reported carry outside the book**). Each is re-opened as its own item
  (`L09-C3(MS)`, `L09-C3(GS)`, `L09-C3(DJL)`), which carry the full dispositions:
  - (1) M–S: on `|X| = 2`, `n = 3`, the pairwise majority rule is an SWF
    (transitive on two alternatives — the L09-C2(iv) witness) satisfying Par and
    monotonicity under every member of the **enumerated** flag-2 × flag-4 reading
    family (the bound and the domination argument covering that enumeration are in
    `L09-C3(MS)`; nothing is claimed of readings outside it), and is
    nondictatorial. Also its monotonicity ingredient is itself un-rendered (above).
  - (2) G–S: its *conclusion* is the undetermined notion just listed (dictatorship
    for an SCF), and it is false as printed under **every** reading of that gloss
    whose comparison set contains the rule's own range — which is both readings on
    the table. *Reading-robust witness:* for any `X` with two distinct alternatives
    and any `N` with two distinct individuals, the rule picking the second
    alternative exactly when every individual ranks it above the first is
    straightforward, while no fixed individual has its pick best among the
    alternatives it attains; and every reading whose comparison set contains the
    range implies that one, so refuting it refutes them all. **No cardinality *lower
    bound* rescues the sentence** — the construction needs two distinct alternatives
    and two distinct individuals and nothing beyond them, running unchanged at every
    larger `X` and `N`, so adding `|X| ≥ 3` alone would not make the statement true.
    (Both minima are genuine, each earned by its own compiling artifact named on
    `L09-C3(GS)`'s falsity line: on a carrier with no two distinct alternatives every
    SCF is already a dictatorship under both readings, given any individual to serve
    as dictator; and with a single individual this same rule is itself a dictatorship
    at the rule's own range. That is why the qualification is to a *lower* bound.)
    What condition
    would repair the sentence is the owner's call, recorded as a candidate under
    `L09-C3(GS)` and asserted of no source.
  - (3) DJL: its conclusion is undefined in the book (flag 9); under the
    extractor's candidate reading it is false as printed — on `|X| = 2`, `n = 3`,
    the majority-winner `Ch` satisfies unanimity and invariance to the procedure
    and is nondictatorial.
  For **each of the three** a faithful signature cannot be written without authoring
  hypotheses/definitions absent from the book (CLAUDE.md §2.5, §6.1, §7 red 4) —
  (1)'s monotonicity hypothesis, (2)'s and (3)'s conclusions are the three
  undetermined notions listed above — and adding them silently would be DRIFT by
  construction, so **none** is rendered anywhere. Stating a *repaired* version of any
  of the three would be a new self-set principal formalization target — the owner's
  call, not made here.
- **Resolved flags (delegated, all disclosed in the tables/docstrings):** flag 4
  (G–S sentence — read as "any straightforward SCF is a dictatorship", per
  the book's own appositive); flag 5 (best-element existence — surfaced, not
  hypothesized); flags 6–8 (unanimity's `A`-quantifier; the composition formula;
  partition/domain conditions — resolved via the book's own PS3-P2 statement of the
  same condition).

**Def `SCF` — social choice function.**

| Book hypothesis / datum | Lean rendering | Status | Reason |
|---|---|---|---|
| [standing, printed p. 129] `X` a set of social alternatives, **no condition** (no cardinality, finiteness, structure): *"X: a set of social alternatives."* | `(X : Type*)`, no typeclass | FAITHFUL | box 1 — a printed standing datum; the book imposes nothing on `X`, so nothing is imposed here |
| [standing, printed p. 129] `N` a finite set of individuals, no lower bound on `n` printed: *"N : a finite set of individuals (denote the number of elements in N by n)."* | `(N : Type*)`, **no** `[Finite N]` | FAITHFUL | box 1 — the printed standing datum; a Definition has no conclusion to weaken (playbook A3), so the model's standing "`N` finite" stays on `SocialChoiceModel` (as `Profile`/`SWF`, `L09-D1`) rather than being re-imposed here |
| "attaches an alternative to every profile" | `SCF X N := Profile X N → X` | FAITHFUL | totality on all profiles = totality of a Lean function; codomain one element of `X` (contrast `SWF`, which outputs a relation — the book's own opening contrast) |

**Def `Straightforward`.**

| Book hypothesis / datum | Lean rendering | Status | Reason |
|---|---|---|---|
| [standing, printed p. 129] `X` a set of social alternatives, **no condition** (no cardinality, finiteness, structure): *"X: a set of social alternatives."* | `{X : Type*}` (implicit), no typeclass | FAITHFUL | box 1 — a printed standing datum; the book imposes nothing on `X`, so nothing is imposed here |
| [standing, printed p. 129] `N` a finite set of individuals, no lower bound on `n` printed: *"N : a finite set of individuals (denote the number of elements in N by n)."* | `{N : Type*}` (implicit), **no** `[Finite N]` | FAITHFUL | box 1 — the printed standing datum; a Definition has no conclusion to weaken (playbook A3), so the model's standing "`N` finite" stays on `SocialChoiceModel` (as `Profile`/`SWF`, `L09-D1`) rather than being re-imposed here |
| [printed p. 133] the object this condition is predicated of: *"A social choice function (SCF) attaches an alternative to every profile. A SCF is straightforwad if it is never worthwhile for an individual to misrepresent his preferences…"* — the letter `C` fixed by the same sentence's own display, *"C(≻₁, …, ≻′ᵢ, …, ≻ₙ) ≻ᵢ C(≻₁, …, ≻ᵢ, …, ≻ₙ)"* | `(C : SCF X N)` | FAITHFUL | box 1 — the printed subject of the printed definition, transcribed (verified glyph by glyph on a 600 dpi render of the page, running head *"Social Choice \| 133"*: the prime is raised on `≻` with the subscript set beneath it — TeX `\succ'_i` — so the printed order is `≻′ᵢ`, which is also the page's own `pdftotext -layout` text order and the order this file's `[PUP2020]` quotation under `L09-C3(GS)` already carries; the misreport's prime is **not** the load-bearing glyph, the comparison relation between the two `C(…)` terms being the unprimed `≻ᵢ`); its type is the printed object of the preceding sentence, rendered and classified on the `Def SCF` table above as `SCF X N = Profile X N → X`, so nothing is imposed on `C` that the page does not print. Filed under the same description as the two sibling tables' own printed-object rows below — the printed object transcribed, box 1 (§2.8, one standard everywhere) |
| "never … for some individual `i` with preferences `≻ᵢ`" | `∀ (p : Profile X N) (i : N)` | FAITHFUL | "it is never the case that for some …" = universal negation over profiles and individuals; `≻ᵢ` is the **true** ordering `p i` |
| the misreport `≻′ᵢ`, i.e. the profile `(≻₁, …, ≻′ᵢ, …, ≻ₙ)` | `∀ p' : Profile X N` with `(∀ j : N, j ≠ i → p' j = p j)` | FAITHFUL | the single-coordinate change, rendered instance-free (`Function.update` would smuggle `[DecidableEq N]` — §7 red 6, playbook A3); `p' i` is the arbitrary `≻′ᵢ`; the degenerate `p' i = p i` instance is vacuous (`Strict` irreflexive) |
| "it is never the case that `C(≻₁,…,≻′ᵢ,…,≻ₙ) ≻ᵢ C(≻₁,…,≻ᵢ,…,≻ₙ)`" | `¬ (p i).toWeakPreference.Strict (C p') (C p)` | FAITHFUL | the literal one-way "never"; the comparison is by `i`'s **true** preference `p i` (the book's subscript `≻ᵢ`), not the misreport `p' i` |
| — (defined property) — | `Straightforward C : Prop` | FAITHFUL | a Definition/predicate — no conclusion, nothing to launder |

**Def `Unanimity`.**

| Book hypothesis / datum | Lean rendering | Status | Reason |
|---|---|---|---|
| [standing, printed p. 129] `X` a set of social alternatives, **no condition** (no cardinality, finiteness, structure): *"X: a set of social alternatives."* | `{X : Type*}` (implicit), no typeclass | FAITHFUL | box 1 — a printed standing datum; the book imposes nothing on `X`, so nothing is imposed here |
| [standing, printed p. 129] `N` a finite set of individuals, no lower bound on `n` printed: *"N : a finite set of individuals (denote the number of elements in N by n)."* | `{N : Type*}` (implicit), **no** `[Finite N]` | FAITHFUL | box 1 — the printed standing datum; a Definition has no conclusion to weaken (playbook A3), so the model's standing "`N` finite" stays on `SocialChoiceModel` (as `Profile`/`SWF`, `L09-D1`) rather than being re-imposed here |
| "Let `Ch(≻₁,…,≻ₙ)` be a function that assigns a **choice function** to every profile" | `(Ch : Profile X N → ChoiceFunction ctx)` | FAITHFUL | the Lecture-3 choice function (L03-D2 — the concept the passage names); totality over profiles = totality of a Lean function |
| — (this passage prints no domain; extractor flag 8) | `{ctx : Context X}`, a free parameter | LEAN-ONLY | box 2 — **without it the definition does not elaborate at all.** `ChoiceFunction` is indexed by a `Context X` and the domain guard `hA : A ∈ ctx.domain` has no type without one: deleting the binder (auto-bound implicits off, so the deletion is real) fails with *"Unknown identifier `ctx`"*; with them on it fails on the resulting carrier mismatch, *"failed to synthesize instance … `Membership (Set X) (Set (Set X✝))`"*. **Why no mathematics changes:** `ctx` is a free parameter of the Definition, quantified over and never constrained — no particular domain is imposed, so the domain the passage leaves unspecified stays unspecified, and every context is admitted. The one condition it carries, nonemptiness of every `A ∈ D`, is the reused concept's own well-posedness (L03-D1 — a choice from `∅` is undefined), inherited with the printed term *"a choice function"*, not added here. **Box 1 is unavailable, stated plainly:** this passage's own sentence prints no domain, and the printed phrase that does carry one (*"given a context `(X, D)`"*, printed p. 24) is the **dependency's** text — which is `_format.md` box 1's flagged parenthetical, an **open fork reserved to the owner** that expressly bars creating a new FAITHFUL row on it. That is why the same binder reads FAITHFUL on the Lecture-3 items, whose **own** printed sentence transcribes that phrase, and LEAN-ONLY here, whose own printed sentence does not: the box follows the printed text, not the binder. Box-2 evidence and the deletion probe's provenance: the tracked audit-log slice `ledger/audit-log/Lecture09.md`, entries `2026-08-11 — AUDIT-FINDINGS of L09-C3 (Rubinstein.Lecture09.SCF) — third dispatch, on the leg-1 record repair` (whose binder-probe bullet records both quoted messages: the package regime's *"Unknown identifier `ctx`"* and the stock-defaults *"failed to synthesize instance … `Membership (Set X) (Set (Set X✝))`"*) and `2026-08-11 — AUDIT-VERDICT of L09-C3 (Rubinstein.Lecture09.SCF) — third dispatch, on the leg-1 record repair` (which re-derived the deletion failure in all three option regimes and computed box 2 itself). Both are named by their **full** headings because their bare forms are answered by three entries each; the same disambiguation is applied throughout this entry and its `L09-C3(GS)` sibling (stable-anchor clause 1) |
| "for every `(≻₁, …, ≻ₙ)`" | `∀ p : Profile X N` | FAITHFUL | — |
| "for any `x, y ∈ A`" (`A` unbound in the book — extractor flag 6) | `∀ (A : Set X) (x y : X), x ∈ A → y ∈ A` | FAITHFUL | resolved flag 6: `x ∈ A` and `y ∈ A` are transcribed literally; the printed `A`, which this sentence leaves unbound, is bound here **universally**, so that `Unanimity Ch` is a property of `Ch` alone. That binding is stated as this record's reading and **not** as a uniqueness claim: an existential binding also yields a proposition, a different one — compiling separating witness in the tracked audit-log slice `ledger/audit-log/Lecture09.md`, entry `2026-08-11 — AUDIT-FINDINGS of L09-C3 (Rubinstein.Lecture09.SCF) — seventh dispatch, on the class-scoped prose repair`, its **FINDING A4** bullet (named by its **full** heading because the bare form is answered by several entries of the slice; stable-anchor clause 1). The domain guard that accompanies this `∀ A` in the definiens is **not** part of this row: it is the same book silence as the `{ctx : Context X}` row above, and it is rowed separately immediately below, under that row's own description (§2.8, one standard everywhere — one silence, one box) |
| — (this passage prints no domain; extractor flag 8) | `(hA : A ∈ ctx.domain)`, the domain guard on the `∀ A` of the row above | LEAN-ONLY | box 2 — **the same book silence, and the same description, as the `{ctx : Context X}` row above**, which this row does not restate in different words; it is rowed on its own so that one silence carries one box. Without the guard the definition does not elaborate: `ChoiceFunction.choose` has type `(A : Set X) → A ∈ ctx.domain → X`, so deleting the guard leaves `(Ch p).choose A` of type *"`A ∈ ctx.domain → X`"* where an `X` is expected. **Why no mathematics changes:** `ctx` is a free, unconstrained parameter, so **every** context is admitted, the maximal one (whose `domain` is the collection of **all** nonempty subsets of `X`) included; at that context the guard **is** `A.Nonempty`, i.e. L03-D1's own well-posedness `IsChoiceProblem` (a choice from `∅` is undefined), inherited with the printed term *"a choice function"* and not added here — so the domain the passage leaves unspecified stays unspecified. Box 1 is unavailable for exactly the reason given on the `{ctx}` row (the printed phrase that does carry a domain, p. 24's *"given a context `(X, D)`"*, is the **dependency's** text — `_format.md` box 1's flagged parenthetical, an open fork reserved to the owner that bars a new FAITHFUL row on it); box 3 is unreachable, a Definition having no conclusion to be false. Box-2 evidence: the tracked audit-log slice `ledger/audit-log/Lecture09.md`, entry `2026-08-11 — AUDIT-VERDICT of L09-C3 (Rubinstein.Lecture09.SCF) — fourth dispatch, on the A1/A2 record repair`, whose **FINDING F2** bullet records the guard-deletion probe in three option regimes together with the quoted elaboration failure; named by its **full** heading because the bare form is answered by several entries of the slice (stable-anchor clause 1) |
| "if `y ≻ᵢ x` for all `i`" | `(∀ i : N, (p i).toWeakPreference.Strict y x)` | FAITHFUL | `≻ᵢ` = strict part of individual `i`'s ordering `p i` |
| "then `x ≠ Ch(≻₁,…,≻ₙ)(A)`" | `x ≠ (Ch p).choose A hA` | FAITHFUL | the literal (PNG-verified) inequality; only "`x` is not chosen" — nothing asserted about `y`. The `hA` standing here is the guard **applied**, not declared: the binder itself is the LEAN-ONLY row above, and is classified there and only there |
| — (defined property) — | `Unanimity Ch : Prop` | FAITHFUL | a Definition/predicate — no conclusion, nothing to launder |

**Def `InvariantToProcedure`.**

| Book hypothesis / datum | Lean rendering | Status | Reason |
|---|---|---|---|
| [standing, printed p. 129] `X` a set of social alternatives, **no condition** (no cardinality, finiteness, structure): *"X: a set of social alternatives."* | `{X : Type*}` (implicit), no typeclass | FAITHFUL | box 1 — a printed standing datum; the book imposes nothing on `X`, so nothing is imposed here |
| [standing, printed p. 129] `N` a finite set of individuals, no lower bound on `n` printed: *"N : a finite set of individuals (denote the number of elements in N by n)."* | `{N : Type*}` (implicit), **no** `[Finite N]` | FAITHFUL | box 1 — the printed standing datum; a Definition has no conclusion to weaken (playbook A3), so the model's standing "`N` finite" stays on `SocialChoiceModel` (as `Profile`/`SWF`, `L09-D1`) rather than being re-imposed here |
| "Let `Ch(≻₁,…,≻ₙ)` be a function that assigns a **choice function** to every profile of orderings on `X`" (printed p. 134, the object this condition is predicated of) | `(Ch : Profile X N → ChoiceFunction ctx)` | FAITHFUL | box 1 — the printed object, rendered exactly as on the `Def Unanimity` row above: the Lecture-3 choice function (L03-D2, the concept the passage names), with totality over profiles carried by the totality of a Lean function |
| — (this passage prints no domain; extractor flag 8) | `{ctx : Context X}`, a free parameter | LEAN-ONLY | box 2 — the same situation and the same description as the `Def Unanimity` context row above, which this row does not restate in different words: without the binder the definition does not elaborate (`ChoiceFunction` is indexed by a `Context X`; deletion with auto-bound implicits off fails with *"Unknown identifier `ctx`"*), and no mathematics changes because `ctx` is a free, unconstrained parameter — no particular domain is imposed and the passage's unspecified domain stays unspecified; the inherited nonemptiness of every `A ∈ D` is L03-D1's own well-posedness, carried in with the printed term *"a choice function"*. Box 1 is unavailable for the reason given on that row (the phrase carrying a context is the dependency's printed text — `_format.md` box 1's flagged parenthetical, an open fork reserved to the owner that bars a new FAITHFUL row on it). Box-2 evidence: the tracked audit-log slice `ledger/audit-log/Lecture09.md`, entries `2026-08-11 — AUDIT-FINDINGS of L09-C3 (Rubinstein.Lecture09.SCF) — third dispatch, on the leg-1 record repair` and `2026-08-11 — AUDIT-VERDICT of L09-C3 (Rubinstein.Lecture09.SCF) — third dispatch, on the leg-1 record repair` — the same two named in full on the `Def Unanimity` context row above, and named in full for the same reason (their bare headings are each answered by three entries; stable-anchor clause 1) |
| "for every profile" | `∀ p : Profile X N` | FAITHFUL | the outer quantifier; the rest is the reused per-choice-function predicate |
| "for every choice set `A`" + "partition `A` into two sets `A′` and `A″`" | (reused `ChoiceFunction.SatisfiesPathIndependence`, PS3-P2) `∀ A A₁ A₂` with the clauses `A₁.Nonempty → A₂.Nonempty → A = A₁ ∪ A₂ → A₁ ∩ A₂ = ∅` | FAITHFUL | resolved flag 8: "partition into two sets" = nonempty, disjoint, covering — exactly the clauses the book itself makes explicit for this condition at p. 44 (PS3-P2). The four domain-membership guards the same reused predicate carries are **not** part of this row: they are the same book silence as the `{ctx : Context X}` row above, and are rowed separately immediately below, under that row's own description (§2.8, one standard everywhere — one silence, one box) |
| — (this passage prints no domain; extractor flag 8) | (inside the reused `ChoiceFunction.SatisfiesPathIndependence`) the domain guards `(hA : A ∈ ctx.domain) (hA₁ : A₁ ∈ ctx.domain) (hA₂ : A₂ ∈ ctx.domain) (hU : {(Ch p).choose A₁ hA₁, (Ch p).choose A₂ hA₂} ∈ ctx.domain)` | LEAN-ONLY | box 2 — **the same book silence, and the same description, as the `{ctx : Context X}` row above and as the `Def Unanimity` guard row**, which this row does not restate in different words. Without the guards the equation does not elaborate: `ChoiceFunction.choose` has type `(A : Set X) → A ∈ ctx.domain → X`, so each of the four applications is ill-typed without its membership proof (the pair-set application fails already at instance synthesis, *"failed to synthesize instance of type class `Singleton (A₂ ∈ ctx.domain → X) (Set X)`"*). **Why no mathematics changes:** they assert the equation exactly where the four applications of `Ch(p)` are defined and impose **no** closure on `D`; `ctx` being a free, unconstrained parameter, every context is admitted, and at the maximal one (whose `domain` is the collection of **all** nonempty subsets of `X`) each guard **is** nonemptiness of the set concerned — L03-D1's own well-posedness `IsChoiceProblem`, inherited with the printed term *"a choice function"* and not added here. Box 1 is unavailable for exactly the reason given on the `{ctx}` row; box 3 is unreachable, a Definition having no conclusion to be false. PS3-P2's own entry files these same guards **FAITHFUL**, against its own printed p. 44 sentence and under a standing context its Book cell transcribes (*"context `(X, D)` (standing)"*); the divergence is not a second description but the single principle the `{ctx}` row states — **the box follows the printed text of the item's own passage**, and this passage prints no domain. Box-2 evidence: the tracked audit-log slice `ledger/audit-log/Lecture09.md`, entry `2026-08-11 — AUDIT-VERDICT of L09-C3 (Rubinstein.Lecture09.SCF) — fourth dispatch, on the A1/A2 record repair`, whose **FINDING F2** bullet records the guards-deletion probe with the quoted elaboration failure; named by its **full** heading because the bare form is answered by several entries of the slice (stable-anchor clause 1) |
| approaches (a) = (b): "choose an element from `A′` and another from `A″` and then choose one of them" = "choose … from the unpartitioned set `A`" | `(Ch p).choose A hA = (Ch p).choose {(Ch p).choose A₁ hA₁, (Ch p).choose A₂ hA₂} hU` | FAITHFUL | resolved flag 7: all choosing at profile `p` is by the one selector in play, `Ch(p)`; "then choose one of them" = `Ch(p)` on the pair of stage-one picks — the book's own formula for the same condition at p. 44 (`C(A) = C(C(A₁) ∪ C(A₂))`, pair-set for functions). The `hA hA₁ hA₂ hU` standing here are the guards **applied**, not declared: the binders themselves are the LEAN-ONLY row above, and are classified there and only there |
| (the book label "invariant to the procedure") | rendered as `∀ p, (Ch p).SatisfiesPathIndependence` | FAITHFUL | disclosed design call: "invariance to the procedure" (p. 134) and "path independence" (p. 44, PS3-P2) state the **same** condition — same partition clauses, same two-stage-vs-one-shot equation; reuse before reinvention (§2.1) |
| — (defined property) — | `InvariantToProcedure Ch : Prop` | FAITHFUL | a Definition/predicate — no conclusion, nothing to launder |

- **Instances:** **none** in any of the four Definitions — no typeclass on `X` or `N`
  (no `Finite`/`Fintype`, no `DecidableEq`, no `Nonempty`, no order/`LE` typeclass).
- **Laundering:** all four are Definitions — no conclusion to launder. Nothing of the
  three un-rendered notions is smuggled in under this item's name — in particular no
  comparison set for the p. 133 dictatorship gloss and no best-element existence
  condition (flag 5) is hypothesized anywhere. The smuggle temptations
  (`Function.update` → `[DecidableEq N]`, `IsGreatest`/`IsTop` → `[LE X]`,
  `IsMaximalIn` → `Finset` finiteness) were each rejected in favour of instance-free
  renderings.
- **Verdict:** every rendered row **FAITHFUL** except four **LEAN-ONLY** rows, all four
  filed under one and the same description for one and the same book silence — that
  this passage prints no domain. They are the reused choice-function context binder
  `{ctx : Context X}` and the domain guard(s) it makes possible, once each in
  `Def Unanimity` (`hA`) and in `Def InvariantToProcedure` (`hA hA₁ hA₂ hU`, inside the
  reused `ChoiceFunction.SatisfiesPathIndependence`): box 2 — the definitions do not
  elaborate without them, and `ctx` is a free unconstrained parameter that imposes no
  domain, the guards reducing at the maximal context to the reused concept's own
  well-posedness. **No DRIFT**, the `DictatorialSCF` rendering that
  carried the one DRIFT row having been withdrawn (Lean-names bullet above); no
  BOOK-ISSUE row, and no `OUR-ANSWER` (not a Route-D item). The **scope disposition**
  (three cited theorems and three under-determined inline notions not rendered, with
  the falsity/indeterminacy grounds) is surfaced above for the owner.

---

### `L09-C3(MS)` — (no Lean declaration: the book defines no "monotonicity" at this object type)

- **Lean names:** none, and that is the record's content.
  RECORD-SHAPE: NO DECLARATION — the book defines no "monotonicity" at this object type; nothing is registered under this ID.
  This entry is the book-side half of the two-entry discipline (`CLAUDE.md` §2.8) for the
  passage's first cited theorem, filed in the **declaration-free book-literal record** shape
  of `_format.md`'s *undetermined-content* exception — **trigger B** (owner-delegated panel
  verdict of 2026-08-02, as amended by its Amendment No. 1); the heading carries that spec's
  fixed string with the term named. It is **not** the printing-damage record (trigger A):
  our copy's ink is undamaged, as STEP 2 below establishes.
- **Re-filed shape — stated plainly, so nothing reads as a silent relabel.** This record
  formerly stood under the **printing-damage** shape (trigger A) with its scope divergence
  declared open; trigger B is the shape it actually needs, and STEP 2 shows trigger A is
  closed on the ink. Exactly two things move with the shape. (i) The **item's falsity claim**
  now stands on the closing `— (falsity of the printed sentence) —` line together with the
  compiling counterexample that earns it; it was formerly carried by the "no cardinality
  condition printed" row, which transcribes the printed text and is now filed as such —
  box 1 by omission, word-for-word as the sibling `L09-C3(GS)` files its identical absence
  row, so one situation carries one description (`CLAUDE.md` §2.8). (ii) The box-3-vs-blank
  mismatch on the "monotonicity" row now stands where the spec puts it — **open and reserved
  to the owner** (limit 3, re-issued) — instead of resting on a per-entry warrant. Nothing is
  added to the printed sentence, and **no monotonicity reading is elected** anywhere.
- **Eligibility — the vocabulary test, run at filing; the audit gate re-derives it
  independently.**
  - **STEP 1 — LOCATE.** The printed sentence stands at printed p. 133 (PDF p. 143) of our
    own copy and is quoted verbatim in the Statement below; read twice — a `pdftotext
    -layout` extraction of that page and a 400 dpi `pdftoppm` render read glyph by glyph
    (typographic double quotes around *"change"*, *Monotonicity* italic at first occurrence,
    *Par* italic). The sentence is **grammatically complete** and the ink undamaged.
  - **STEP 2 — INK TEST: NO DELETION ⇒ trigger A is CLOSED.** Printings **examined**, one
    line each (S-c). `[TARGET-2025]` — our own `book/rubinstein.pdf`, sha256 `bbca1f09…`,
    194 pp, `Creator: BaKoMa TeX 11.40 27711P1748/166517659`, `Producer: Ariel Rubinstein` —
    carries item 1 at printed p. 133. `[PUP2020]` — sha256 `fe3ee9fd…`, 187 pp, carrying the
    **same** TeX `Creator`/`Producer` as our file and therefore the nearest fingerprinted
    obtainable ancestor — carries item 1 at printed p. 126, reading *"… is now ranked by `i`
    **to be above to be** `b`. Monotonicity requires that there is no alternative `c` such
    that this change **lessens** the ranking of `a` **vs.** `c`. Muller and Satterthwaite
    (1977)'s theorem shows that the only SWF's satisfying `Par` and monotonicity are
    dictatorships."* **The diff:** the M–S sentence itself is **word-for-word identical** in
    the two printings, and the gloss differs by two **rewordings** only ("ranked by `i` to be
    above to be `b`" → "ranked by `i` above `b`"; "lessens the ranking of `a` vs. `c`" →
    "lowers the ranking of `a` relative to `c`"). Our copy carries **every clause its ancestor carries**, so there is **no
    deletion** and this is no printing-damage record. Register rows **not examined**, named
    per S-c with nothing claimed of them: `[2E-2015]`, `[2E-PUP-PRINT]`, `[1E-2005]`, and the
    unobtained `[REV-2007-CH13]`, `[PRE2015-UNMAPPED]`, `[2E-PRINT-2007]`, `[SCAN-2019]`,
    `[2024-ANNOUNCED]`. **Procedure:** `pdftotext -layout` extraction of each file, the
    passage located by the case-sensitive string `Muller and Satterthwaite`, each printed
    number read off that page's own running head; our own page additionally rendered at
    400 dpi.
  - **STEP 3 — VOCABULARY: one term has no registered rendering at its object type ⇒
    trigger B.** **Term:** "monotonicity". **Slot:** the second hypothesis of the printed
    sentence — *"the only SWF’s satisfying `Par` and monotonicity"*. **Object type:**
    `Rubinstein.Lecture09.SWF X N` (`= Profile X N → WeakPreference X`, registered
    `L09-D1`). **`#check` evidence:** every "monoton\*" rendering the corpus registers
    elaborates at a **`WeakPreference` object type** — `WeakPreference.IsMonotone` and
    `WeakPreference.IsStronglyMonotone` at
    `{K : ℕ} → WeakPreference ↑(Rubinstein.Lecture04.nonnegOrthant K) → Prop` (`L04-D1`,
    `L04-D2`), `WeakPreference.IsStronglyMonotoneComm1` at the same type,
    `WeakPreference.SatisfiesWeakMonotonicity` at
    `{K : ℕ} → WeakPreference (Rubinstein.Lecture07.Bet K) → Prop`, and
    `WeakPreference.MonotonicInMoney` at
    `WeakPreference (Rubinstein.Lecture08.Lottery Set.univ) → Prop`; Mathlib's `Monotone`
    elaborates at `{α β} → [Preorder α] → [Preorder β] → (α → β) → Prop`. **None applies to
    an `SWF X N`**, and no `book-reference/` entry registers a monotonicity rendering for an
    SWF. **Grep evidence, with its procedure stated:** a **case-insensitive** search for
    `monoton` over declaration names in `Rubinstein/Lecture09/` returns
    none. **Every other term of the sentence is registered at the object
    type this sentence applies it to:** "SWF" → `SWF` (`L09-D1`); "Par" →
    `Par : SWF X N → Prop` (`L09-D2`); "dictatorships" → `Dictatorial : SWF X N → Prop`
    (`L09-C1`), the extractor's recorded referent and the **one** predicate on an `SWF X N`
    among the names the case-insensitive `dictator` census over declaration names in
    `Rubinstein/` returns, its count recorded at finding **D1** of the `2026-10-18 —
    AUDIT-VERDICT of L09-C3(MS)-companion (Rubinstein.Lecture09.muller_satterthwaite) — gate
    round 2` entry of `ledger/audit-log/Lecture09.md`, landed in commit `d58bed6a`.
    Reading the printed word there is an inheritance, disclosed on the conclusion row
    below. **Nothing is claimed here about where the book glosses the term**: the object-type
    test above is what the shape turns on, and it is mechanical. **No new definiens** is
    introduced by this change
    (`grep -nE '^\+\s*(noncomputable )?(def|abbrev|structure) '` over its diff of
    `Rubinstein/` → no hit).
  - **STEP 4 — NO BINDER, IN THE RECORD.** Nothing is registered under this ID, so the record
    states no proposition of its own: no binder stands for the undetermined token, and there
    is nothing for a binder to erase. (STEP 4 governs the record, not the falsity
    certificate; the certificate below is of the bounded-refutation kind that step's own
    scope line licenses — it is a refutation at the **dominating** reading, never a
    refutation of one authored reading.)
  - **Artifact provenance** — the item's **tracked** audit-log slice
    `ledger/audit-log/Lecture09.md`, entries `2026-08-03 — AUDIT-FINDINGS of L09-C3(MS)` and
    `2026-08-03 — AUDIT-VERDICT of L09-C3(MS)`.
- **Cross-references:** the standing scope disposition under `L09-C3` above (which this entry
  re-opens as its own item, per the owner's L09 cited-theorems run banner of 2026-07-21, on
  the two-entry precedent); the siblings `L09-C3(GS)` and
  `L09-C3(DJL)` for the passage's other two cited theorems.
- **Book:** Lecture 9 "Social Choice", § "Related Issues", printed p. 133 (PDF p. 143),
  numbered item 1; source-paper attribution printed in the sentence: Muller and Satterthwaite
  (1977). Standing model printed pp. 129–131. · **Type:** cited literature theorem (unlabeled
  survey passage — not a book-labeled Claim/Lemma/Theorem), stated without proof, together
  with an inline prose gloss of a new axiom ("Monotonicity"). · **Statement (printed
  sentence, verbatim):** *"Consider a 'change' in a profile so that an alternative a, which
  individual i ranked below b, is now ranked by i above b. Monotonicity requires that there
  is no alternative c such that this change lowers the ranking of a relative to c. Muller and
  Satterthwaite (1977)’s theorem shows that the only SWF’s satisfying Par and monotonicity
  are dictatorships."* (the book's typographic double quotes around *change* are transcribed
  as single quotes here; the item's opening sentence, *"Monotonicity is another axiom that
  has been widely discussed in the literature."*, introduces the term and carries no
  hypothesis). Read in its literal one-way direction (extractor flag 9): for every SWF `F`,
  Par ∧ monotonicity ⟹ dictatorship; the gloss's quantification over the profile, the
  individual, the pair and the changed profile is the implicit universal of the
  "Consider… requires…" construction (flag 1).
- **What the printed gloss leaves open — the fork the record turns on.** The wording pins
  down neither the scope of the profile "change" (extractor flag 2 — readings: (2a) only the
  pair `{a, b}` reordered, itself needing a further sub-choice when a third alternative lies
  strictly between; (2b) `a` moves up past `b`, comparisons not involving `a` unchanged;
  (2c) an arbitrary new ordering of `i` placing `a` above `b`) nor the sense of "lowers the
  ranking of `a` relative to `c`" (flag 4 — (4a) full reversal / (4b) loss of strict / (4c)
  loss of weak / (4d) any strictly downward move among the three social states `a ≻ c`,
  `a ∼ c`, `c ≻ a`). The readings give materially different predicates, so the sentence has
  no single faithful rendering, and writing one would author content those printed words do
  not fix (`CLAUDE.md` §2.5, §7 red lines 4–5). Flags 3 / 7 / 8 (the lowered ranking is the **social**
  one; the changed profile is a valid profile; only `i` changes) are carried as the
  extractor's recorded inferred readings, and the `c`-quantifier is unrestricted as printed
  (nothing excludes `c = a` or `c = b`).
- **Domination note — why one witness covers the whole fork family.** Every candidate reading
  quantifies over a **subclass** of the free changes of class (2c) and flags a
  drop **only if** the three-state social comparison moves strictly down (each (4a)/(4b)/(4c)
  drop is a (4d) drop). Hence an SWF satisfying the (2c)-and-(4d) reading satisfies the gloss
  under **every** reading of the flag-2 × flag-4 family, the sub-choices of (2a) included.
  Independently, at `|X| = 2` the change-scope fork collapses outright: an ordering of two
  alternatives is determined by its one strict comparison, so (2a) = (2b) = (2c) there.
- **Candidate repair — recorded, NOT applied** (`notes/problem-workflow.md` §4.2 Step 2): a
  repaired companion would have to supply two things the passage does not print — a definite
  monotonicity notion and a cardinality condition (the standing `L09-C3` disposition records
  that the passage prints no cardinality/range condition; **nothing is asserted here about
  what the reported result carries outside the book**). **Which**
  monotonicity reading and **which** added condition the repaired companion states is the
  owner's election on the independent-expert debate's recommendation (run banner 2026-07-21;
  two-entry precedent); no reading is picked and no condition is added here or
  anywhere under this item's name. The companion, once elected, gets its own entry; this
  printed-sentence record stays as it is — never strengthened, never done.

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| [standing, printed p. 129] `X` a set of alternatives, **no condition** (no cardinality, finiteness, structure): *"X: a set of social alternatives."* | `none` | FAITHFUL | box 1 — a printed standing datum, transcribed. The faithful vocabulary rendering it, `(X : Type*)` with no typeclass, is registered and classified under `L09-D1`; this record adds nothing to it |
| [standing, printed p. 129] `N` a finite set of individuals, no lower bound on `n` printed: *"N: a finite set of individuals (denote the number of elements in N by n)."* | `none` | FAITHFUL | box 1 — printed standing datum; rendered and classified as `[Finite N]` under `L09-D1` |
| [standing, printed p. 129] each `≻ᵢ` an ordering — a preference relation with no indifferences between distinct alternatives | `none` | FAITHFUL | box 1 — printed standing datum; rendered and classified as `LinearPreference X` under `L09-D1` |
| [standing, printed p. 129] a profile = an `n`-tuple of orderings | `none` | FAITHFUL | box 1 — printed standing datum; rendered and classified as `Profile X N` under `L09-D1` |
| [standing, printed p. 129] `F` an SWF: a function assigning a single social preference relation (indifferences allowed) to **every** profile | `none` | FAITHFUL | box 1 — printed standing datum; rendered and classified as `SWF X N` under `L09-D1`, its output conditions borne by the codomain type |
| `F` satisfies condition Par (printed p. 130) | `none` | FAITHFUL | box 1 — a printed hypothesis of this sentence, transcribed; rendered and classified as `Par F` under `L09-D2` |
| `F` satisfies "monotonicity" — the inline gloss, printed p. 133, quoted verbatim in the Statement above | `none` | BOOK-ISSUE | **the book defines no "monotonicity" at this object type, so this hypothesis is defective as printed.** *What is missing:* a book rendering of the term applicable to an `SWF X N` — the passage supplies only the prose gloss, which fixes neither the scope of the profile "change" (2a/2b/2c) nor the sense of "lowers the ranking of `a` relative to `c`" (4a/4b/4c/4d), each pair of readings giving a materially different predicate. *How established:* STEP 3 of the eligibility bullet above — the `#check` evidence that every registered "monoton\*" rendering lives at a `WeakPreference` object type, the grep evidence that `Rubinstein/Lecture09/` declares none, and the reading fork read off the printed page. **On box 3's artifact requirement, stated plainly rather than stretched:** `CLAUDE.md` §2.8 asks a box-3 row for a *compiling counterexample*, and against an undetermined term there can be none — silence is no false sentence; the falsity of the printed **sentence** is carried, with its artifact, on the closing falsity line below. That mismatch between box 3's mandated artifact form and this defect type is **open and reserved to the owner** (limit 3 of the shape, re-issued by the 2026-08-02 panel verdict; the same mismatch `L04-D15-book` records for its own defect type), and is not resolved here |
| no further hypothesis printed — in particular **no cardinality condition** (contrast Arrow's Claim's printed `\|X\| ≥ 3`, p. 131, not restated here) | `none` | FAITHFUL | box 1 by omission — the printed sentence carries no such condition and this record adds none, exactly as the sibling `L09-C3(GS)` files its identical absence row. What that absence costs the printed sentence — falsity inside its own printed scope — is not a property of any hypothesis and is recorded, with the compiling counterexample that earns it, on the closing falsity line below |
| — (conclusion) — `F` is a dictatorship | `none` | FAITHFUL | box 1 — the printed conclusion, transcribed, and shown as a conclusion so it is visibly not among the hypotheses. **Inherited reading, disclosed:** its term "dictatorships" is read at the gloss Arrow's Claim prints at printed p. 131 (the inline *"dictatorial, that is, there is some i∗ such that F(≻₁, …, ≻ₙ) ≡ ≻ᵢ∗"*, rendered `Dictatorial` under `L09-C1`) — the one rendering of the term this development registers at the `SWF X N` object type this sentence applies it to; reading it there is the extractor's recorded inference and not this passage's own text — the printed sentence transcribed in the Statement above prints no gloss of the term, as its quoted words show, and nothing is claimed here about any other page |

- **— (falsity of the printed sentence) —** The printed sentence is **false inside its own
  printed scope**, and that is what earns this item its `BOOK-ISSUE`. **Earning artifact:**
  `ms_counterexample_full : ∃ F : SWF (Fin 2) (Fin 3), Par F ∧ (the strongest candidate
  reading of the gloss) ∧ ¬ Dictatorial F`, compiled on the repository's own registered
  structures by the audit gate — at `|X| = 2`, `n = 3` the pairwise majority rule satisfies
  `Par` (`L09-D2`) and the strongest candidate reading (free change class (2c), **unrestricted**
  `c`, the (4d) no-strictly-downward-move conclusion) and is not `Dictatorial` (`L09-C1`) —
  together with the reading-free schema
  `ms_refuted_for_any_gloss (M) (hM : ∀ F, Par F → IIA F → M F) : ¬(∀ F, Par F → M F → Dictatorial F)`,
  which elects no reading at all. The witness lies **inside** the printed scope: `X` carries
  no printed condition and `N` no printed lower bound (printed p. 129), Arrow's `|X| ≥ 3` is
  printed at p. 131 and is not restated here, and the book itself notes there that *"For
  |X| = 2, the majority rule satisfies Par and IIA and induces a (trivial) transitive
  relation."* **Provenance:** the tracked audit-log slice `ledger/audit-log/Lecture09.md`,
  entries `2026-07-21 — AUDIT-FINDINGS of L09-C3(MS)`, `2026-07-21 — AUDIT-VERDICT of
  L09-C3(MS)`, `2026-08-02 — AUDIT-FINDINGS of L09-C3(MS)` and `2026-08-02 — AUDIT-VERDICT of
  L09-C3(MS)`. **What the claim is conditional on, stated plainly:** (i) coverage of the whole
  flag-2 × flag-4 family is the **domination note** above — the compiled witness satisfies the
  dominating reading, not one chosen reading; (ii) "dictatorships" is read at the book's
  p. 131 inline gloss (`Dictatorial`, `L09-C1`), this passage defining none; (iii) under the
  extractor's flag-3 alternative (the lowered ranking read as `i`'s own rather than the
  social one) the gloss constrains no SWF at all, and the same witness refutes the sentence
  through `Par` and `¬ Dictatorial` alone. Nothing here is conditional on a condition **added**
  to the printed sentence: none is added.
- **Instances:** none (no Lean declaration exists under this item).
- **Laundering:** nothing is rendered ⇒ nothing is laundered; in particular no monotonicity
  reading and no cardinality condition is smuggled into any registered signature under this
  item's name, and none is added to the printed sentence recorded here.
- **Verdict:** one **BOOK-ISSUE** row — the printed "monotonicity" hypothesis, the term this
  record's shape is named for (the book defines no such predicate at the `SWF X N` object
  type). Every other row is **FAITHFUL** to the printed sentence; **zero DRIFT**; no
  LEAN-ONLY, and no `OUR-ANSWER` (not a Route-D item). The **item** is `BOOK-ISSUE`, earned by
  the compiling counterexample named on the falsity line above, and is **never `DONE`**: the
  printed sentence is never strengthened.
  Its paired corrected target is the owner-adopted **M–S companion** (ruling 2026-07-21),
  registered separately under its own ID when it runs; no repaired statement lives under this
  item's name.

---

### `L09-C3(MS)-refute` — `Rubinstein.Lecture09.ms_counterexample_full`

- **Lean names** (all in `book/lean/Rubinstein/Lecture09/RelatedIssuesRefutations.lean`): the
  principal theorem `ms_counterexample_full`, and `ms_refuted_for_any_gloss`,
  `ms_refuted_under_dominated_reading`, `ms_refuted_under_own_ranking_reading`,
  `ms_refuted_at_every_reading_majority_satisfies`. Reused unchanged: `SWF`, `Profile`,
  `LinearPreference` (`L09-D1`), `Par` (`L09-D2`), `IIA` (`L09-D3`), `Dictatorial`
  (`L09-C1`), `majorityRel` (`L09-C2`), `WeakPreference` (`L01-D2`) and
  `WeakPreference.Strict`.
- **Book:** Lecture 9 "Social Choice", § "Related Issues", numbered item 1; three of its
  sentences are transcribed once each, with their page, under **[M1]**–**[M3]** below. ·
  **Type:** self-set target (owner instruction 2026-10-11): the refutation the book-literal
  record `L09-C3(MS)` claims for the printed sentence [M3], under the readings that record
  names, scoped by `ledger/panel-rulings.md`'s entry of 2026-10-12 on `L08-C4-refute`
  OPEN-2. · **Statement:** at two alternatives and three individuals the printed sentence,
  read one-way as `L09-C3(MS)` reads it, fails at its dominating reading; at every reading
  within the bound of `L09-C3(MS)`'s domination note; at `L09-C3(MS)`'s flag-3 alternative,
  under which the requirement holds for every SWF; at every reading implied by `Par` and `IIA`;
  and at every reading the pairwise majority rule satisfies.
- **Modeling:** five theorems at the instance `X = Fin 2`, `N = Fin 3`, every reading
  written inline (precedent key `P-61`); declaration docstrings in
  `book/lean/Rubinstein/Lecture09/RelatedIssuesRefutations.lean`.
- **Precedent keys** (`_precedents.md`): `P-61`, set by this entry — the eleven rows
  citing it below; `P-3` — the two `hM` rows, recorded in its citing column and filed
  under no key while it stands `⟨unset⟩`.

**`ms_counterexample_full`** — no binder and no typeclass instance; the rows record the
components of the closed statement.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| the standing `X` and `N` (printed p. 129), as `L09-C3(MS)`'s *[standing, printed p. 129]* rows for `X` and `N` transcribe them | the instance `Fin 2`, `Fin 3` | FAITHFUL | box 1 — two alternatives and three individuals, inside the standing data `L09-D1` renders: the counterexample scope `L09-C3(MS)`'s falsity line attaches |
| **[M3]** printed p. 133: *"Muller and Satterthwaite (1977)’s theorem shows that the only SWF’s satisfying Par and monotonicity are dictatorships."* | `∃ F : SWF (Fin 2) (Fin 3), …` | FAITHFUL | box 1 — [M3]'s SWF, rendered `SWF` (`L09-D1`), [M3] read one-way as `L09-C3(MS)`'s Statement reads it; existential, the registered statement being its refutation |
| [M3] — its hypothesis `Par` | `Par F` | FAITHFUL | box 1 — `L09-D2` reused unchanged |
| **[M1]** printed p. 133: *"Consider a “change” in a profile so that an alternative a, which individual i ranked below b, is now ranked by i above b."* **[M2]** printed p. 133: *"Monotonicity requires that there is no alternative c such that this change lowers the ranking of a relative to c."* | `∀ (p p' : Profile (Fin 2) (Fin 3)) (i : Fin 3) (a b : Fin 2), (p i).toWeakPreference.Strict b a → (p' i).toWeakPreference.Strict a b → (∀ j, j ≠ i → p' j = p j) → ∀ c : Fin 2, ((F p).Strict a c → (F p').Strict a c) ∧ ((F p).rel a c → (F p').rel a c)` | FAITHFUL | box 1 (`P-61`): [M1]–[M2] stand here as the dominating reading, inside the printed sentence the statement negates; the readings it carries are those `L09-C3(MS)` records at its *What the printed gloss leaves open* bullet and its falsity line (the free change class (2c), flags 3, 7 and 8, `c` unrestricted, and the (4d) sense in the two-conjunct form the entry `2026-07-21 — AUDIT-FINDINGS of L09-C3(MS)` names), and nothing is elected (`_format.md` STEP 4's scope line) |
| [M3] — its conclusion | `¬ Dictatorial F` | FAITHFUL | box 1 — `L09-C1`'s `Dictatorial` reused unchanged, the reading `L09-C3(MS)`'s conclusion row discloses as inherited; negated, the registered statement being the refutation |

**`ms_refuted_for_any_gloss`**

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| [M3] — its term monotonicity | `(M : SWF (Fin 2) (Fin 3) → Prop)` | FAITHFUL | box 1 (`P-61`): [M3]'s term stands here as a reading binder quantified under the bound `hM`, inside the printed sentence the statement negates; the readings it carries are those `L09-C3(MS)` records at its falsity line's reading-free schema, and nothing is elected (`_format.md` STEP 4's scope line) |
| — | `(hM : ∀ F : SWF (Fin 2) (Fin 3), Par F → IIA F → M F)` | BOOK-ISSUE | box 3 — [M3] carries no such condition. Deleting `hM` makes the registered statement false: at `M := fun _ => False` the printed sentence holds vacuously. Paired book-literal record: `L09-C3(MS)`. It is the bound of `L09-C3(MS)`'s reading-free schema, `P-3`'s situation, recorded in that key's citing column and filed under no key |
| — (conclusion) — [M3] at the reading `M` | `¬ ∀ F : SWF (Fin 2) (Fin 3), Par F → M F → Dictatorial F` | FAITHFUL | box 1 — [M3] read one-way, `Par` (`L09-D2`) and `Dictatorial` (`L09-C1`) reused unchanged, at the instance of the `ms_counterexample_full` row whose Lean cell reads the instance `Fin 2`, `Fin 3`; negated, the registered statement being its refutation |

**`ms_refuted_under_dominated_reading`**

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| [M1] — its change | `(Chg : Profile (Fin 2) (Fin 3) → Profile (Fin 2) (Fin 3) → Fin 3 → Fin 2 → Fin 2 → Prop)` | FAITHFUL | box 1 (`P-61`): [M1]'s change stands here as a reading binder quantified under the bound `hChg`, inside the printed sentence the statement negates; the readings it carries are those `L09-C3(MS)` records at its *Domination note*, and nothing is elected (`_format.md` STEP 4's scope line) |
| [M1] | `(hChg : ∀ p p' i a b, Chg p p' i a b → (p i).toWeakPreference.Strict b a ∧ (p' i).toWeakPreference.Strict a b ∧ ∀ j, j ≠ i → p' j = p j)` | FAITHFUL | box 1 (`P-61`): [M1] stands here as the bound on the readings refuted, inside the printed sentence the statement negates, every change a reading counts lying within the free change class (2c); the readings it carries are those `L09-C3(MS)` records at its *What the printed gloss leaves open* bullet (flags 7 and 8) and its *Domination note*, and nothing is elected (`_format.md` STEP 4's scope line) |
| [M2] — its lowering | `(Drop : WeakPreference (Fin 2) → WeakPreference (Fin 2) → Fin 2 → Fin 2 → Prop)` | FAITHFUL | box 1 (`P-61`): [M2]'s lowering stands here as a reading binder quantified under the bound `hDrop`, inside the printed sentence the statement negates; the readings it carries are those `L09-C3(MS)` records at its *Domination note*, and nothing is elected (`_format.md` STEP 4's scope line) |
| [M2] | `(hDrop : ∀ w w' a c, Drop w w' a c → ¬ ((w.Strict a c → w'.Strict a c) ∧ (w.rel a c → w'.rel a c)))` | FAITHFUL | box 1 (`P-61`): [M2] stands here as the bound on the readings refuted, inside the printed sentence the statement negates, a reading flagging a lowering only where `a` moves strictly down against `c` — the (4d) sense in the two-conjunct form the entry `2026-07-21 — AUDIT-FINDINGS of L09-C3(MS)` names; the readings it carries are those `L09-C3(MS)` records at its *What the printed gloss leaves open* bullet (flag 4) and its *Domination note*, and nothing is elected (`_format.md` STEP 4's scope line) |
| — (conclusion) — [M3], with [M2]'s requirement at the reading `(Chg, Drop)` | `¬ ∀ F : SWF (Fin 2) (Fin 3), Par F → (∀ p p' i a b, Chg p p' i a b → ¬ ∃ c, Drop (F p) (F p') a c) → Dictatorial F` | FAITHFUL | box 1 — [M3] read one-way, [M2]'s quantifier over `c` as `¬ ∃ c`, the lowered ranking the social one (flag 3, as `L09-C3(MS)`'s *What the printed gloss leaves open* bullet carries it), `Par` and `Dictatorial` reused unchanged; negated, the registered statement being its refutation |

**`ms_refuted_under_own_ranking_reading`**

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| [M1] — its change | `(Chg : Profile (Fin 2) (Fin 3) → Profile (Fin 2) (Fin 3) → Fin 3 → Fin 2 → Fin 2 → Prop)` | FAITHFUL | box 1 (`P-61`): [M1]'s change stands here as a reading binder quantified under the bound `hChg`, inside the printed sentence the statement negates; the readings it carries are those `L09-C3(MS)` records at its *Domination note*, and nothing is elected (`_format.md` STEP 4's scope line) |
| [M1] | `(hChg : ∀ p p' i a b, Chg p p' i a b → (p i).toWeakPreference.Strict b a ∧ (p' i).toWeakPreference.Strict a b ∧ ∀ j, j ≠ i → p' j = p j)` | FAITHFUL | box 1 (`P-61`): [M1] stands here as the bound on the readings refuted, inside the printed sentence the statement negates, every change a reading counts lying within the free change class (2c); the readings it carries are those `L09-C3(MS)` records at its *What the printed gloss leaves open* bullet (flags 7 and 8) and its *Domination note*, and nothing is elected (`_format.md` STEP 4's scope line) |
| [M2] — its lowering | `(Drop : WeakPreference (Fin 2) → WeakPreference (Fin 2) → Fin 2 → Fin 2 → Prop)` | FAITHFUL | box 1 (`P-61`): [M2]'s lowering stands here as a reading binder quantified under the bound `hDrop`, inside the printed sentence the statement negates; the readings it carries are those `L09-C3(MS)` records at its *What the printed gloss leaves open* bullet (flag 4) and at clause (iii) of its falsity line, and nothing is elected (`_format.md` STEP 4's scope line) |
| [M2] | `(hDrop : ∀ w w' a c, Drop w w' a c → ¬ ((w.Strict a c → w'.Strict a c) ∧ (w.rel a c → w'.rel a c)))` | FAITHFUL | box 1 (`P-61`): [M2] stands here as the bound on the readings refuted, inside the printed sentence the statement negates, a reading flagging a lowering only where `a` moves strictly down against `c` — the (4d) sense in the two-conjunct form the entry `2026-07-21 — AUDIT-FINDINGS of L09-C3(MS)` names; the readings it carries are those `L09-C3(MS)` records at its *What the printed gloss leaves open* bullet (flag 4) and at clause (iii) of its falsity line, and nothing is elected (`_format.md` STEP 4's scope line) |
| — (conclusion) — [M2]'s requirement at the reading `(Chg, Drop)`, the lowered ranking read as individual `i`'s own | `∀ _F : SWF (Fin 2) (Fin 3), ∀ p p' i a b, Chg p p' i a b → ¬ ∃ c, Drop (p i).toWeakPreference (p' i).toWeakPreference a c` | FAITHFUL | the conclusion, not a hypothesis: [M2] at the flag-3 alternative of `L09-C3(MS)`'s falsity line, its clause (iii), asserted of every SWF as that clause asserts it |
| — (conclusion) — [M3] at that reading | `¬ ∀ F : SWF (Fin 2) (Fin 3), Par F → (∀ p p' i a b, Chg p p' i a b → ¬ ∃ c, Drop (p i).toWeakPreference (p' i).toWeakPreference a c) → Dictatorial F` | FAITHFUL | box 1 — [M3] read one-way at the flag-3 alternative of clause (iii) of `L09-C3(MS)`'s falsity line, `Par` and `Dictatorial` reused unchanged; negated, the registered statement being its refutation |

**`ms_refuted_at_every_reading_majority_satisfies`**

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| [M3] — its term monotonicity | `(M : SWF (Fin 2) (Fin 3) → Prop)` | FAITHFUL | box 1 (`P-61`): [M3]'s term stands here as a reading binder quantified under the bound `hM`, inside the printed sentence the statement negates; the readings it carries are those `L09-C3(MS)` records at the result-1 bullet of `RelatedIssues.lean`'s header, and nothing is elected (`_format.md` STEP 4's scope line) |
| — | `(hM : ∀ F : SWF (Fin 2) (Fin 3), (∀ p x y, (F p).rel x y ↔ majorityRel p x y) → M F)` | BOOK-ISSUE | box 3 — [M3] carries no such condition. Deleting `hM` makes the registered statement false: at `M := fun _ => False` the printed sentence holds vacuously. Paired book-literal record: `L09-C3(MS)`. It is the bound the result-1 bullet of `RelatedIssues.lean`'s header states — the pairwise majority rule (`majorityRel`, `L09-C2`) satisfies the reading — `P-3`'s situation, recorded in that key's citing column and filed under no key |
| — (conclusion) — [M3] at the reading `M` | `¬ ∀ F : SWF (Fin 2) (Fin 3), Par F → M F → Dictatorial F` | FAITHFUL | box 1 — [M3] read one-way, `Par` (`L09-D2`) and `Dictatorial` (`L09-C1`) reused unchanged, at the instance of the `ms_counterexample_full` row whose Lean cell reads the instance `Fin 2`, `Fin 3`; negated, the registered statement being its refutation |

- **Instances:** none.
- **Laundering:** none — each binder is a reading of a printed term or a bound on the readings refuted, a choice the caller supplies, and each refutation sits in its conclusion.
- **Verdict:** twenty rows **FAITHFUL** and two **BOOK-ISSUE** rows — the `hM` bounds of `ms_refuted_for_any_gloss` and of `ms_refuted_at_every_reading_majority_satisfies`, each paired with the book-literal record `L09-C3(MS)`; no LEAN-ONLY, no DRIFT, no `OUR-ANSWER`.

---

### `L09-C3(MS)-companion` — `Rubinstein.Lecture09.muller_satterthwaite`

- **Lean names:** `Rubinstein.Lecture09.muller_satterthwaite`, in
  `book/lean/Rubinstein/Lecture09/MullerSatterthwaite.lean`. Its hypothesis `hSPA` is stated with
  `Rubinstein.Lecture09.StrongPositiveAssociation`, in the same file — unregistered statement
  vocabulary carrying a condition this target adds. Reused unchanged: `SWF`, `Profile` and
  `LinearPreference` (`L09-D1`), `Par` (`L09-D2`), `Dictatorial` (`L09-C1`) and
  `WeakPreference.Strict`.
- **Book:** Lecture 9 "Social Choice", § "Related Issues", numbered item 1; its sentence
  **[M3]** is transcribed once, with its page, below. · **Type:** self-set target (owner
  instruction 2026-10-12, Batch A): the corrected version paired with the book-literal record
  `L09-C3(MS)` under `CLAUDE.md` §2.8's two-entry discipline. · **Statement:** with finitely
  many individuals and three distinct alternatives, every SWF satisfying `Par` and strong
  positive association is dictatorial.
- **Modeling:** the condition `hSPA` is the named `def` `StrongPositiveAssociation`;
  declaration docstrings in `book/lean/Rubinstein/Lecture09/MullerSatterthwaite.lean`.
- **Precedent keys** (`_precedents.md`): `P-3` — the `hX` and `hSPA` rows, recorded in that
  key's citing column and filed under no key while it stands `⟨unset⟩`.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| the standing `X` (printed p. 129), as `L09-C3(MS)`'s *[standing, printed p. 129]* row for `X` transcribes it | `{X : Type*}`, no typeclass | FAITHFUL | box 1 — the printed standing datum, rendered as `L09-D1` renders it |
| the standing `N` (printed p. 129), as `L09-C3(MS)`'s *[standing, printed p. 129]* row for `N` transcribes it | `{N : Type*}` + `[Finite N]` | FAITHFUL | box 1 — the printed standing datum, a finite set of individuals, rendered as `L09-D1` renders it: `Finite`, not `Fintype` |
| **[M3]** printed p. 133: *"Muller and Satterthwaite (1977)’s theorem shows that the only SWF’s satisfying Par and monotonicity are dictatorships."* — its SWF | `(F : SWF X N)` | FAITHFUL | box 1 — `L09-D1`'s `SWF` reused unchanged |
| — | `(hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c)` | BOOK-ISSUE | box 3 — [M3] carries no cardinality condition (`L09-C3(MS)`'s *no further hypothesis printed* row). Deleting `hX` makes the registered statement false: at `X := Fin 2` and `N := Fin 3`, the pairwise majority rule `majoritySWF` (`Independence.lean`) satisfies `Par` and `StrongPositiveAssociation` and is not `Dictatorial`. Paired book-literal record: `L09-C3(MS)`. `P-3`'s situation, recorded in that key's citing column and filed under no key |
| [M3] — its hypothesis `Par` | `(hPar : Par F)` | FAITHFUL | box 1 — `L09-D2` reused unchanged |
| — | `(hSPA : StrongPositiveAssociation F)`, where `StrongPositiveAssociation F` is `∀ (p p' : Profile X N) (a : X), (∀ (i : N) (b : X), (p i).toWeakPreference.Strict a b → (p' i).toWeakPreference.Strict a b) → ∀ c : X, ((F p).Strict a c → (F p').Strict a c) ∧ ((F p).rel a c → (F p').rel a c)` | BOOK-ISSUE | box 3 — [M3]'s hypothesis *monotonicity* has no registered rendering at this object type (`L09-C3(MS)`'s *`F` satisfies "monotonicity"* row), and this condition, carried in its place, is not printed: it is ours. Deleting `hSPA` makes the registered statement false: at `X := Fin 3` and `N := Fin 2`, where `hX` holds, the Borda rule `bordaSWF` (`Borda.lean`) with weights strictly decreasing in rank satisfies `Par` and is not `Dictatorial`. Paired book-literal record: `L09-C3(MS)`. `P-3`'s situation, recorded in that key's citing column and filed under no key |
| — (conclusion) — [M3] — its conclusion | `Dictatorial F` | FAITHFUL | box 1 — [M3] read one-way as `L09-C3(MS)`'s Statement reads it; `L09-C1`'s `Dictatorial` reused unchanged, the reading `L09-C3(MS)`'s conclusion row discloses as inherited |

- **Instances:** `[Finite N]` — the printed type's only `[…]` binder. Printed type: `@Rubinstein.Lecture09.muller_satterthwaite : ∀ {X : Type u_1} {N : Type u_2} [Finite N] (F : Rubinstein.Lecture09.SWF X N), (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c) → Rubinstein.Lecture09.Par F → Rubinstein.Lecture09.StrongPositiveAssociation F → Rubinstein.Lecture09.Dictatorial F`.
- **Laundering:** none — `hX`, `hPar` and `hSPA` are conditions the caller supplies, and the dictatorship is the conclusion.
- **Verdict:** two **BOOK-ISSUE** rows — `hX` and `hSPA`, each paired with the book-literal record `L09-C3(MS)`; every other row **FAITHFUL**; no LEAN-ONLY, no DRIFT, no `OUR-ANSWER`.

---

### `L09-C3(GS)` — (no Lean declaration: the book defines no "dictatorship" at this object type)

- **Lean names:** none, and that is the record's content.
  RECORD-SHAPE: NO DECLARATION — the book defines no "dictatorship" at this object type; nothing is registered under this ID.
  This entry is the book-side half of the two-entry discipline (`CLAUDE.md` §2.8) for the
  passage's second cited theorem, filed in the **declaration-free book-literal record** shape
  of `_format.md`'s *undetermined-content* exception — **trigger B** (owner-delegated panel
  verdict of 2026-08-02, as amended by its Amendment No. 1); the heading carries that spec's
  fixed string with the term named. It is **not** the printing-damage record (trigger A):
  our copy's ink is undamaged, as STEP 2 below establishes.
- **Re-filed shape — stated plainly, so nothing reads as a silent relabel.** This record
  formerly registered a Lean declaration,
  `Rubinstein.Lecture09.straightforward_imp_dictatorialSCF_book`, in `_format.md`'s
  **ordinary** book-literal shape. It did so legitimately at the time: the corpus then
  registered a rendering of "dictatorship" at this sentence's object type —
  `DictatorialSCF`, under `L09-C3` — so the vocabulary test's STEP 3 returned the ordinary
  shape. That rendering **elects** a comparison set the printed gloss does not name, and the
  audit gate computed and confirmed the election as **DRIFT** (tracked audit-log slice
  `ledger/audit-log/Lecture09.md`, entry `2026-08-11 — AUDIT-VERDICT of L09-C3
  (Rubinstein.Lecture09.SCF)`
  whose F1 carries the sentence *"which reading to register, or whether to withdraw the
  rendering, is not settled by the printed words"*),
  routing it to no worker and reserving to the **owner** the choice of reading **or
  withdrawal of the rendering**. That reserved scoping call has been decided — delegated by the owner to the
  adversarial debate (owner instruction 2026-07-30) — in favour of **withdrawal**, on the
  ground of `CLAUDE.md` §2.8's *"one standard, everywhere — no second description"*: the
  passage's own D–J–L sibling files the identical situation — the same word "dictatorship",
  in the same passage, with the same absence of a gloss determining a predicate at the
  object type in question — under the no-declaration shape, and `_format.md`'s **"DOUBT
  RESOLVES TO THE NO-DECLARATION FORM, NEVER TO A DECLARATION"** fixes the direction. With
  `DictatorialSCF` withdrawn (`L09-C3`), STEP 3 now returns **trigger B**, and this record
  moves with it.
  **Exactly three things move with the shape, and nothing else.** (i) The **declaration and
  its `sorry` are withdrawn**: the printed sentence is registered as prose plus a
  certificate, not as a `theorem` the build re-verifies on every run — a different and less
  mechanical guarantee, recorded as the cost it is. (ii) The **item's falsity claim** now
  stands on the closing `— (falsity of the printed sentence) —` line together with the
  compiling counterexample that earns it, and in the **bounded** form the 2026-08-02 panel's
  STEP-4 scope clause mandates where obtainable — a refutation *at the bound*, hence under
  **every** reading obeying it, rather than against one authored reading. (iii) The
  **box-3-vs-blank mismatch** on the conclusion row now stands where the spec puts it —
  **open and reserved to the owner** (limit 3, re-issued) — instead of resting on a
  per-entry warrant. The ordinary shape's **inherited-election disclosure** is not
  relabelled but **retired**: with no rendering registered, there is no election to inherit
  (STEP 3 below records that the two terms this record does consume elect nothing). Nothing
  is added to the printed sentence, and **no dictatorship reading is elected** anywhere.
- **Eligibility — the vocabulary test, run at filing; the audit gate re-derives it
  independently.**
  - **STEP 1 — LOCATE.** The printed sentence stands at printed p. 133 (PDF p. 143) of our
    own copy and is quoted verbatim in the Statement below; read twice — a `pdftotext
    -layout` extraction of that page and a 200 dpi `pdftoppm` render read glyph by glyph
    (running head *"Social Choice | 133"*; *social choice function* italic at first
    occurrence, the abbreviation *(SCF)* upright, *straightforwad* italic, the appositive
    closing the numbered item 2). The sentence is **grammatically defective in one word**
    (the intrusive *"under"*, extractor flag 1) but its ink is undamaged and no clause of it
    is missing; both candidate repairs of that word yield the same content.
  - **STEP 2 — INK TEST: NO DELETION ⇒ trigger A is CLOSED.** Printings **examined**, one
    line each (S-c). `[TARGET-2025]` — our own `book/rubinstein.pdf`, sha256 `bbca1f09…`,
    194 pp, `Creator: BaKoMa TeX 11.40 27711P1748/166517659`, `Producer: Ariel Rubinstein` —
    carries item 2 at printed p. 133. `[PUP2020]` — sha256 `fe3ee9fd…`, 187 pp, carrying the
    **same** TeX `Creator`/`Producer` as our file and therefore the nearest fingerprinted
    obtainable ancestor — carries item 2 across printed pp. 126–127, reading *"An SWF
    specifies a preference relation for every profile. A social choice function attaches an
    alternative to every profile. The Gibbard- Satterthwaite theorem states that any social
    choice function C satisfying the condition that it is never worthwhile for an individual
    to misrepresent his preferences, it is never the case that C(≻₁, …, ≻′ᵢ, …, ≻ₙ) ≻ᵢ
    C(≻₁, …, ≻ᵢ, …, ≻ₙ), is a dictatorship, i.e. a function that consistently picks the
    dictator's most preferred alternatives."* **The diff:** our copy **restructures and
    adds** — it introduces the abbreviation *"(SCF)"*, factors the ancestor's manipulation
    condition out as a *named* inline definition (*"A SCF is straightforwad if …"*), and
    carries the intrusive *"under"* — while the **appositive gloss is word-for-word
    identical** in the two printings and the manipulation condition survives in full. Our
    copy therefore carries **every clause its ancestor carries**; an addition, a
    restructuring and an intrusive word are none of them a deletion, so this is no
    printing-damage record. `[2E-2015]` — sha256 `f7cea2c4…`, 172 pp,
    `Creator: PDFCreator Version 1.7.3`, `Producer: GPL Ghostscript 9.10` — carries item 2
    at printed p. 127, and its sentence ends *"…, is a dictatorship."*, **full stop, with no
    appositive at all**. So the gloss whose indeterminacy this record turns on is a **late
    authorial addition** (absent in `[2E-2015]`, present and identical in `[PUP2020]` and in
    our copy), never lost ink: trigger A is closed twice over, and the indeterminacy is a
    property of the text the author wrote, not of our printing. Register rows **not
    examined**, named per S-c with nothing claimed of them: `[2E-PUP-PRINT]`, `[1E-2005]`,
    and the unobtained `[REV-2007-CH13]`, `[PRE2015-UNMAPPED]`, `[2E-PRINT-2007]`,
    `[SCAN-2019]`, `[2024-ANNOUNCED]`. **Procedure:** `pdftotext -layout` extraction of each
    file, the passage located by the case-sensitive string `Gibbard`, each printed number
    read off that page's own running head; our own page additionally rendered at 200 dpi and
    the `[2E-2015]` page at 300 dpi, both read glyph by glyph.
  - **STEP 3 — VOCABULARY: one term has no registered rendering at its object type ⇒
    trigger B.** **Term:** "dictatorship" (the printed *"is a dictatorship"* with its
    appositive). **Slot:** the **conclusion** of the printed sentence. **Object type:**
    `Rubinstein.Lecture09.SCF X N` (`= Profile X N → X`, registered `L09-C3`; my own
    `#check`: `SCF : Type u_1 → Type u_2 → Type (max u_1 u_2)`). **`#check` evidence:**
    every dictatorship rendering the corpus registers elaborates at a **different** object
    type — `@Rubinstein.Lecture09.Dictatorial : {X} → {N} → SWF X N → Prop` (`L09-C1`),
    `@Rubinstein.Lecture09.WhoIsEconomist.IsDictatorship : {N} → ((N → Set N) → Set N) →
    Prop` (the "who is an economist" model, a different framework entirely), and
    `@Rubinstein.Lecture09.Recommendations.IsDictatorship : {X} → {N} → ((N → X) → X) →
    Prop` (`PS9-P4(a)`; its `#check` recorded at finding **D1** of the `2026-10-18 —
    AUDIT-VERDICT of L09-C3(GS)-companion (Rubinstein.Lecture09.gibbard_satterthwaite) —
    gate round 3, docs-only re-audit` entry of `ledger/audit-log/Lecture09.md`). Negative
    elaboration recorded: applying the first to a `C : SCF (Fin 2) (Fin 2)` fails —
    *"Application type mismatch: The argument `C` has type `SCF (Fin 2) (Fin 2)` but is
    expected to have type `SWF (?m.9 C) (?m.10 C)`"*. **Grep evidence:** a
    **case-insensitive** search for `dictator` over declaration names in `Rubinstein/`, its
    count recorded at finding **D3** of the `2026-10-18 — AUDIT-VERDICT of
    L09-C3(GS)-companion (Rubinstein.Lecture09.gibbard_satterthwaite) — gate round 2,
    docs-only re-audit` entry of `ledger/audit-log/Lecture09.md`, landed in commit
    `89bd49b8`; **none** of the names it returns is a predicate on an
    `SCF X N`, and no `book-reference/` entry registers one. **Why the passage supplies
    none, read off the page rather than inferred — the procedure recorded together with its
    complete output, so a reader can exhaust it.** **Procedure** (S-c): on `[TARGET-2025]`,
    `pdftotext -layout -f 143 -l 144 book/rubinstein.pdf` — printed pp. 133–134 (PDF
    pp. 143–144), the two pages carrying the passage — then a **case-insensitive** search
    for `dictator`. **Output: four matching lines; their texts, verbatim (only the leading
    indentation trimmed) and in order:** *"P ar and monotonicity are dictatorships."* ·
    *"under any straightforward SCF is a dictatorship, i.e. a function"* · *"that
    consistently picks the dictator’s most preferred alternatives."* · *"Dutta, Jackson, and
    Le Breton (2001) show that only dictatorships"*.
    The middle two carry the appositive; the first and the last are the conclusions of the
    passage's items 1 and 3, which use the term without glossing it — as their quoted texts
    show. So across those two pages the appositive is the passage's one gloss; **nothing is
    claimed here of any page outside them**. And that appositive names **no set** for its
    superlative — it fixes the
    quantifier (*"consistently … the dictator’s"*: one individual, fixed across all
    profiles) and the relation (that individual's ordering) and leaves the comparison set
    open, so what it determines is a **one-parameter family of predicates, not a
    predicate**; *"best in all of `X`"* and *"best in the rule's range"* both stand on those
    words and are non-equivalent — earned by the compiling `const_separates_readings`, at
    the bound *two distinct alternatives and at least one individual*, whose two edges are
    themselves compiled (`readings_coincide_at_subsingleton_X`, `no_separation_at_empty_N`),
    all three named on the falsity line below. A further printed gloss of the term stands at
    printed p. 131 (*"dictatorial, that is, there is some i∗ such that F(≻₁, …, ≻ₙ) ≡ ≻ᵢ∗"*),
    at the `SWF X N` object type; **this record makes no claim about where else in the book
    the term is glossed** — the object-type test above is what the shape turns on, and it is
    mechanical. **Every other term of the sentence is registered at the object
    type this sentence applies it to:** the object → `SCF` (`L09-C3`); "straightforward" →
    `@Rubinstein.Lecture09.Straightforward : {X} → {N} → SCF X N → Prop` (`L09-C3`); the
    standing model's ordering / profile / finite `N` → `LinearPreference`, `Profile`,
    `[Finite N]` (`L09-D1`). **No new definiens** is introduced by this change
    (`grep -nE '^\+\s*(noncomputable )?(def|abbrev|structure) '` over its diff of
    `Rubinstein/` → no hit; the change only removes declarations). **Inherited elections
    (STEP 3's mandatory disclosure): none.** The two registered terms this record consumes
    elect nothing. `SCF` is the printed type itself (*"attaches an alternative to every
    profile"* = a total function into `X`). `Straightforward` transcribes the printed
    displayed formula and its printed "never"; its one modeling call — rendering the
    single-coordinate change by the side condition `∀ j ≠ i, p' j = p j` rather than by
    `Function.update` (which would drag in `[DecidableEq N]`) — is not an election but an
    equivalence, established by the gate's own compiling `straightforward_iff_update` in the
    tracked audit-log entry `2026-08-10 — AUDIT-FINDINGS of L09-C3
    (Rubinstein.Lecture09.SCF)` — named with its Lean-name parenthetical because the bare
    form is a proper prefix of that date's `L09-C3(GS)` heading. The election this
    record formerly inherited was `DictatorialSCF`'s, and it is gone with the rendering.
  - **STEP 4 — NO BINDER, IN THE RECORD.** Nothing is registered under this ID, so the
    record states no proposition of its own: no binder stands for the undetermined token,
    and there is nothing for a binder to erase. (STEP 4 governs the record, not the falsity
    certificate; the certificate below is exactly the **bounded-refutation** kind that
    step's own scope line licenses — a refutation at the bound, hence at every reading
    obeying it, never a refutation of one authored reading.)
  - **Artifact provenance** — the item's **tracked** audit-log slice
    `ledger/audit-log/Lecture09.md`, entries `2026-07-21 — AUDIT-FINDINGS of L09-C3(GS)`,
    `2026-07-21 — AUDIT-VERDICT of L09-C3(GS)`, `2026-08-02 — AUDIT-FINDINGS of L09-C3(GS)`,
    `2026-08-02 — AUDIT-VERDICT of L09-C3(GS)`, `2026-08-03 — AUDIT-FINDINGS of L09-C3(GS)`,
    `2026-08-03 — AUDIT-VERDICT of L09-C3(GS)` (both dispatches),
    `2026-08-10 — AUDIT-FINDINGS of L09-C3(GS)`,
    `2026-08-11 — AUDIT-VERDICT of L09-C3(GS) (Rubinstein.Lecture09.straightforward_imp_dictatorialSCF_book)`,
    and — on this record in its present shape —
    `2026-08-11 — AUDIT-FINDINGS of L09-C3(GS) (no Lean declaration registered — trigger-B
    record)`, `2026-08-11 — AUDIT-VERDICT of L09-C3(GS) (no Lean declaration registered —
    trigger-B record) — second dispatch`, `2026-08-11 — AUDIT-FINDINGS of L09-C3(GS) (no Lean
    declaration registered — trigger-B record) — third dispatch, on the leg-2 falsity-line
    repair` and `2026-08-11 — AUDIT-VERDICT of L09-C3(GS) (no Lean declaration registered —
    trigger-B record) — third dispatch, on the leg-2 falsity-line repair`. Where a full heading is nonetheless a proper prefix of
    a longer one — the trigger-B `AUDIT-FINDINGS` heading listed above is a prefix of the
    third dispatch's — the entry meant is the one whose heading **ends there**, carrying no
    dispatch suffix, equivalently the one carrying **FINDING G2**; exactly one entry answers
    either description.
- **Cross-references:** the standing scope disposition under `L09-C3` above (which this
  entry re-opens as its own item, per the owner's L09 cited-theorems run banner of
  2026-07-21, on the two-entry precedent); the siblings
  `L09-C3(MS)` and `L09-C3(DJL)` for the passage's other two cited theorems, both filed in
  this same shape; any owner-elected repaired **companion** is a separate, later,
  fully-disclosed self-set target and is **not** part of this entry.
- **Book:** Lecture 9 "Social Choice", § "Related Issues", printed p. 133 (PDF p. 143),
  numbered item 2; **no source-paper attribution printed in situ** (siblings 1 and 3 each
  carry one — *"Muller and Satterthwaite (1977)"*, printed p. 133; *"Dutta, Jackson, and Le
  Breton (2001)"*, printed p. 134 — so nothing in this record asserts what any theorem
  outside the book states; the lecture's Bibliographic Notes, printed p. 135, mention Reny
  (2001) as linking Arrow's theorem and Gibbard–Satterthwaite). Standing model printed
  pp. 129–131. · **Type:** cited literature theorem (unlabeled survey passage — not a
  book-labeled Claim/Lemma/Theorem), stated without proof, following the passage's own
  inline definitions of *SCF* and *straightforward* (both registered under `L09-C3`). ·
  **Statement (printed sentence, verbatim):** *"The Gibbard-Satterthwaite theorem states
  that under any straightforward SCF is a dictatorship, i.e. a function that consistently
  picks the dictator’s most preferred alternatives."* The word "under" leaves the sentence
  ungrammatical (extractor flag 1); under either candidate repair the appositive *"i.e. a
  function that …"* glosses "a dictatorship" as a **function**, so the reported content is:
  **every straightforward SCF is a dictatorship** — one-way, the converse not asserted —
  matching the standing `L09-C3` resolution of the same sentence. (The passage's "straightforwad"
  at first occurrence is the same term — flag 6.) Read in that one-way
  direction: for every `X` (no condition printed), every finite `N` (standing model, printed
  p. 129) and every `C : SCF X N`, straightforwardness implies dictatorship.
- **What the printed sentence leaves open — the term this record's shape is named for.** Its
  one *hypothesis* is the passage's own inline notion and is determined by its text; the
  **conclusion** is not. The appositive is the passage's only gloss of "dictatorship" and it
  determines a one-parameter family rather than a predicate, exactly as STEP 3 records: it
  fixes the quantifier and the relation and leaves the comparison set of the superlative
  open. The **bound** used below — *"best among the alternatives the rule attains"*,
  i.e. comparison set `Set.range C` — is the **weakest** member of that family and is used
  only so that the falsity claim is stated at a bound rather than at an authored reading; it
  is **written in scratch, registered nowhere**, and asserted of no source.
- **Candidate repair — recorded, NOT applied** (`notes/problem-workflow.md` §4.2 Step 2):
  the candidate on the table is a **range** condition on `C` — a kind of condition the
  passage nowhere prints. What this record's own witnesses fix about it, and all they fix,
  is a **lower bar**: the refuting witness is **onto** at its two-alternative instance
  (`Set.range C = Set.univ`), so *surjectivity alone repairs nothing*; and the witness runs
  for every `X` with two distinct alternatives and every `N` with two distinct individuals,
  however large, so a cardinality **lower bound** alone repairs nothing either (the two
  minima are genuine, each earned by its own compiling artifact on the falsity line below —
  `subsingleton_X_all_dictatorial`: on a carrier with no two distinct alternatives every SCF
  is already a dictatorship under both readings, given any individual to serve as dictator;
  and `gsC_Nec_at_subsingleton_N`: with a single individual this same rule is itself a
  dictatorship at the rule's own range — which is why the qualification
  is to a *lower* bound) — any candidate must therefore bound the **size** of the range,
  not merely its extent. **It is recorded as a candidate and
  nothing more:** no source is claimed for it, and nothing in this record establishes that
  the sentence so repaired is true — that is exactly what a repaired companion would have to
  prove. **Which** exact
  repaired companion statement to elect is the owner's election on the independent-expert
  debate's recommendation (run banner, 2026-07-21; two-entry precedent); no
  condition is added here or anywhere under this item's name. The companion, once elected,
  gets its own entry; this printed-sentence record stays as it is — never strengthened,
  never done.

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| [standing, printed p. 129] `X` a set of alternatives, **no condition** (no cardinality, finiteness, structure): *"X: a set of social alternatives."* | `none` | FAITHFUL | box 1 — a printed standing datum, transcribed. The faithful vocabulary rendering it, `(X : Type*)` with no typeclass, is registered and classified under `L09-D1`; this record adds nothing to it |
| [standing, printed p. 129] `N` a finite set of individuals, no lower bound on `n` printed: *"N : a finite set of individuals (denote the number of elements in N by n)."* | `none` | FAITHFUL | box 1 — printed standing datum; rendered and classified as `[Finite N]` under `L09-D1` |
| [standing, printed p. 129] each `≻ᵢ` an ordering: *"an ordering is a preference relation with no indifferences"* | `none` | FAITHFUL | box 1 — printed standing datum; rendered and classified as `LinearPreference X` under `L09-D1` |
| [standing, printed p. 129] a profile = *"An n-tuple of orderings"* | `none` | FAITHFUL | box 1 — printed standing datum; rendered and classified as `Profile X N` under `L09-D1` |
| [printed p. 133] the object: *"A social choice function (SCF) attaches an alternative to every profile."* | `none` | FAITHFUL | box 1 — the printed object, transcribed; rendered and classified under `L09-C3` (this very passage) as `SCF X N = Profile X N → X`, totality on *every* profile carried by the totality of a Lean function |
| [printed p. 133] `C` straightforward — the passage's own inline definition, the displayed comparison judged by the **true** `≻ᵢ` | `none` | FAITHFUL | box 1 — the sentence's sole printed hypothesis; rendered and classified as `Straightforward C` under `L09-C3`, which encodes the printed "never" as `∀` profile / `∀ i` / `∀` misreport and judges the gain by `i`'s true ordering `p i`. **No inherited election** (STEP 3): its one modeling call is an equivalence, not a choice between non-equivalent readings |
| no further hypothesis printed — in particular **no range / onto condition on `C`** and **no cardinality condition on `X`** (Arrow's Claim's printed *"If \|X\| ≥ 3"*, p. 131, is not restated here) | `none` | FAITHFUL | box 1 by omission — the printed sentence carries no such condition and this record adds none, on the same ground as the siblings `L09-C3(MS)` and `L09-C3(DJL)` file their identical absence rows. What that absence costs the printed sentence — falsity inside its own printed scope — is not a property of any hypothesis and is recorded, with the compiling counterexample that earns it, on the closing falsity line below |
| — (conclusion) — `C` is a **dictatorship**, glossed *"a function that consistently picks the dictator’s most preferred alternatives"* | `none` | BOOK-ISSUE | **the book defines no "dictatorship" at this object type, so this conclusion is defective as printed.** *What is missing:* a book rendering of the term applicable to a `C : SCF X N` — the passage's own appositive is the only gloss standing in the passage (bounded by STEP 3's recorded procedure, whose **complete** four-line output is quoted there for the reader to exhaust), and it names **no set** for its superlative, so it fixes the quantifier and the relation and leaves the comparison set open, determining a one-parameter family of predicates rather than a predicate; a further gloss of the term stands at printed p. 131 (`Dictatorial`, `L09-C1`), at the **`SWF X N`** object type. This row claims nothing about where else in the book the term is glossed — the object-type test is mechanical and is what the shape turns on. *How established:* STEP 3 of the eligibility bullet above — the `#check` evidence that every registered dictatorship rendering elaborates at another object type, the recorded negative elaboration at this one, the grep evidence that `Rubinstein/` declares no such predicate, and the 200 dpi read of printed p. 133 showing the gloss names no comparison set. **On box 3's artifact requirement, stated plainly rather than stretched:** `CLAUDE.md` §2.8 asks a box-3 row for a *compiling counterexample*, and against an undetermined conclusion there can be none — an open parameter is no false sentence; the falsity of the printed **sentence** is carried, with its artifact and with what it is conditional on, on the closing falsity line below. That mismatch between box 3's mandated artifact form and this defect type is **open and reserved to the owner** (limit 3 of the shape, re-issued by the 2026-08-02 panel verdict; the same mismatch `L04-D15-book` records for its own defect type, and the siblings `L09-C3(MS)` / `L09-C3(DJL)` for theirs), and is not resolved here. Shown as a conclusion row so it is visibly not among the hypotheses |

- **— (falsity of the printed sentence) —** The printed sentence is **false inside its own
  printed scope**, and that is what earns this item its `BOOK-ISSUE`. The claim is carried
  in the **bounded** form the 2026-08-02 panel's STEP-4 scope clause mandates where
  obtainable — *"false under every reading obeying `Nec`"* — never against one authored
  reading. **The bound.** `Nec` is the **weakest** member of the family the printed gloss
  determines: `Nec C := ∃ i, ∀ p, (p i).toWeakPreference.IsBestIn (Set.range C) (C p)` — one
  fixed individual, and on every profile the pick is `≽ᵢ`-best among the alternatives the
  rule **attains**. It is written in scratch, registered nowhere, and it is a genuine bound:
  being best in a set descends to a subset **only for an element that is still in the
  subset** — `IsBestIn A a` carries `a ∈ A` as a conjunct, so that side condition cannot be
  dropped — and `C p ∈ Set.range C` always, which discharges it. Hence every reading with
  comparison set `A ⊇ Set.range C` **implies** `Nec`, in particular both readings on the
  table, `A = Set.univ` and `A = Set.range C`; that step is itself compiled and
  **axiom-free** — `bound_is_a_bound`, in the two entries named first below.
  **Earning artifacts.** Each is stated on the repository's own registered `SCF`,
  `Straightforward` and `WeakPreference.IsBestIn` and on **nothing withdrawn**, and each
  compiles against the corpus as it now stands. **Provenance is recorded per artifact, not
  in one sweep.** `general_not_Nec`, `general_gs_refuted`,
  `gs_refuted_at_every_bounded_reading`, `gs_false_at_range`, `gs_false_at_univ`,
  `bound_is_a_bound`, `cmtC_range_proper`, `readings_agree_on_surjective`,
  `manipC_not_straightforward`, `badC_not_straightforward`, `majC_not_constant`,
  `cmtC_not_constant`, `constC_range_singleton`, `constC_best_in_range` and
  `constC_not_best_in_univ` stand in the item's
  **tracked** audit-log slice `ledger/audit-log/Lecture09.md` — the auditor's entry
  `2026-08-11 — AUDIT-FINDINGS of L09-C3(GS) (no Lean declaration registered — trigger-B
  record)` — the entry carrying **FINDING G2** and the *"three-voter pairwise majority
  rule"* witness — and the audit-judge's
  entry `2026-08-11 — AUDIT-VERDICT of L09-C3(GS) (no Lean declaration registered —
  trigger-B record) — second dispatch`, which built its own witness rather than re-running
  the auditor's. The remaining eight — `isBestIn_antitone`, `const_separates_readings`,
  `readings_coincide_at_subsingleton_X`, `no_separation_at_empty_N`,
  `subsingleton_X_all_dictatorial`, `gsC_Nec_at_subsingleton_N`, `gsC_straightforward` and
  `gsC_not_Nec` — stand in **neither** of those two entries. They were compiled at filing,
  and their tracked record is the gate's own re-derivation of each, under the namespace
  `AUD7`, in the same slice's entries `2026-08-11 — AUDIT-FINDINGS of L09-C3(GS) (no Lean
  declaration registered — trigger-B record) — seventh dispatch, on the class-scoped prose
  repair` and `2026-08-11 — AUDIT-VERDICT of L09-C3(GS) (no Lean declaration registered —
  trigger-B record) — seventh dispatch, on the class-scoped prose repair`.
  - **The general refutation** — `general_not_Nec`: for **any** `X` with two distinct
    alternatives and **any** `N` with two distinct individuals, with **no order and no
    finiteness assumption on `X`** in the statement, there is a straightforward SCF failing
    `Nec`; and `general_gs_refuted`, the same fact already in the bounded form. The witness
    is the rule "pick `b` iff every individual ranks `b` above `a`, else `a`": at the profile
    where one individual puts `b` on top and every other puts `a` on top the pick is `a`,
    which is not that individual's best element among the attained alternatives, and the
    argument runs for whichever individual is proposed as the dictator. (Auditor's entry.)
  - **The bounded-refutation shape, at a fixed instance and twice over** —
    `gs_refuted_at_every_bounded_reading (P) (hP : ∀ C, P C → Nec C) : ¬ ∀ C, Straightforward C → P C`,
    with its two instances `gs_false_at_range` and `gs_false_at_univ`. This is the panel's own
    `CURE2.bounded_refutation_is_refutation_at_the_bound` shape, so what is refuted is the
    printed universal under **every** reading `P` obeying the bound, not one authored reading.
    It is compiled on two structurally unlike witnesses — the three-voter pairwise majority
    rule at `X = Fin 2`, `N = Fin 3` (auditor's entry) and the two-member committee-unanimity
    rule at `X = Fin 3`, `N = Fin 3` (audit-judge's entry) — so the ground rests on no single
    construction.
  - **The bound genuinely bites** — on the audit-judge's witness the range is **proper**
    (`cmtC_range_proper : Set.range cmtC ≠ Set.univ`), so there the range reading is strictly
    weaker than the whole-`X` one and the bounded certificate is not a restatement of the
    whole-`X` one. On a witness of full range the two readings coincide
    (`readings_agree_on_surjective`, **axiom-free**, auditor's entry), so on such a witness
    the bounded certificate says no more than the whole-`X` one; the proper-range witness is
    what shows the bound to be a genuine weakening rather than a restatement. Stated so the
    strength of the certificate is not overclaimed: the bounded *shape* is earned by any
    straightforward `C` with `¬ Nec C`, full range or not.
  - **The two bound edges, and the two minima of the general witness** — compiled at filing
    on the corpus's own registered `SCF`, `Straightforward`, `LinearPreference` and
    `WeakPreference.IsBestIn`, with no typeclass and no finiteness on either carrier; the
    audit gate re-derives each independently. `const_separates_readings`: on a carrier with
    two distinct alternatives **and with at least one individual**, a constant rule is a
    dictatorship at the range reading and not at the whole-`X` one — which is what makes the
    two readings non-equivalent and the printed gloss a family rather than a predicate. Both
    halves of that bound are load-bearing, and each edge is compiled —
    `readings_coincide_at_subsingleton_X` and `no_separation_at_empty_N`, both
    **axiom-free**. The general witness's own two minima are likewise compiled:
    `subsingleton_X_all_dictatorial` (**axiom-free**) — on a carrier with no two distinct
    alternatives every SCF is already a dictatorship under both readings, given any
    individual at all to serve as dictator — and `gsC_Nec_at_subsingleton_N` — with a single
    individual the witness rule is itself a dictatorship at the rule's own range. The descent
    step the bound rests on is `isBestIn_antitone` (**axiom-free**), which carries the
    membership side condition explicitly — `A ⊆ B → a ∈ A → IsBestIn B a → IsBestIn A a`; the
    conjunct `a ∈ A` in `IsBestIn` is why it cannot be dropped. The general
    refutation and the bounded-refutation shape named in the two bullets above were
    re-derived at filing on the same vocabulary (`gsC_straightforward`, `gsC_not_Nec`,
    `gs_refuted_at_every_bounded_reading`, `gs_false_at_range`, `gs_false_at_univ`,
    `bound_is_a_bound`), independently of the gate's earlier constructions.
  - **Non-degeneracy** — the printed hypothesis is a real constraint and not vacuously met
    (`manipC_not_straightforward`, `badC_not_straightforward`), and neither witness is a
    constant rule (`majC_not_constant`, `cmtC_not_constant`).
  The witnesses lie **inside** the printed scope: `X` carries no printed condition and
  `N` no printed lower bound (printed p. 129), Arrow's *"If |X| ≥ 3"* is printed at p. 131
  and is not restated here, and the book itself notes there that *"For |X| = 2, the majority
  rule satisfies Par and IIA and induces a (trivial) transitive relation."*
  **What the claim is conditional on, stated plainly:** it is conditional on the **bound** —
  a reading of *"most preferred alternatives"* whose comparison set does **not** contain the
  alternatives the rule attains is outside the certificate, and this record claims nothing
  about such a reading. Nothing here is conditional on a condition **added** to the printed
  sentence: none is added. **What no longer carries the ground, recorded rather than dropped.**
  (i) The standing constant-SCF witness (`X = Fin 2`, `N = Fin 1`; provenance the same slice,
  entries `2026-07-21 — AUDIT-FINDINGS of L09-C3(GS)` and `2026-07-21 — AUDIT-VERDICT of
  L09-C3(GS)`) refutes the sentence only at comparison set `Set.univ` — a constant rule's
  range is a singleton and its pick is best in that singleton by reflexivity — so it is
  **not** a bounded refutation and the item's ground does not rest on it; that fact itself is
  compiled in surviving vocabulary (`constC_range_singleton`, `constC_best_in_range`,
  `constC_not_best_in_univ`, auditor's entry above). (ii) The artifacts this line named
  **before** the `DictatorialSCF` withdrawal — `robC_range`, `robC_collapse`,
  `robC_not_dictatorial_range`, `general_witness_no_order`, `myC_not_dictatorial_range`,
  `myC_collapse`, `printed_false_range` — were written against that declaration and **no
  longer elaborate**; `general_witness_no_order`'s own *statement* names it, so it cannot now
  even be stated. Established in the two
  2026-08-11 trigger-B entries named above.
- **Instances:** none (no Lean declaration exists under this item).
- **Laundering:** nothing is rendered ⇒ nothing is laundered; in particular no comparison
  set for the printed superlative, no range/onto condition and no cardinality condition is
  smuggled into any registered signature under this item's name, and none is added to the
  printed sentence recorded here.
- **Verdict:** one **BOOK-ISSUE** row — the printed conclusion, the term this record's shape
  is named for (the book defines no such predicate at the `SCF X N` object type). Every
  other row is **FAITHFUL** to the printed sentence; **zero DRIFT**; no LEAN-ONLY, and no
  `OUR-ANSWER` (not a Route-D item). The **item** is `BOOK-ISSUE`, earned by the compiling
  counterexample named on the falsity line above, and is **never `DONE`**: the printed sentence is never strengthened. Its
  paired corrected target is the **G–S companion**, registered
  separately under its own ID when it runs; no repaired statement lives under this item's
  name.

---

### `L09-C3(GS)-refute` — `Rubinstein.Lecture09.gs_refuted_at_every_bounded_reading`

- **Lean names** (all in `book/lean/Rubinstein/Lecture09/RelatedIssuesRefutations.lean`): the
  principal theorem `gs_refuted_at_every_bounded_reading`, and `gs_bound_is_a_bound`,
  `gs_refuted_at_range`, `gs_refuted_at_univ`, `gs_exists_not_straightforward`. Reused
  unchanged: `SCF` and `Straightforward` (`L09-C3`), `Profile` and `LinearPreference`
  (`L09-D1`), and `WeakPreference.IsBestIn` (`L03-D3`'s supporting def).
- **Book:** Lecture 9 "Social Choice", § "Related Issues", numbered item 2; its printed
  sentence is transcribed once, with its page, under **[G1]** below. · **Type:** self-set
  target (owner instruction 2026-10-11): the refutation the book-literal record `L09-C3(GS)`
  claims for [G1], under the readings that record names, scoped by `ledger/panel-rulings.md`'s
  entry of 2026-10-12 on `L08-C4-refute` OPEN-2. · **Statement:** [G1], read one-way as
  `L09-C3(GS)` reads it, fails at every carrier with two distinct alternatives and every index
  type with two distinct individuals, at every reading of its conclusion obeying the bound of
  `L09-C3(GS)`'s falsity line and at the reading whose comparison set is the rule's range;
  every reading whose comparison set contains the rule's range obeys that bound; [G1] fails at
  every carrier with two distinct alternatives and every index type at the reading whose
  comparison set is all of `X`; and at every carrier with two distinct alternatives and every
  nonempty index type some SCF is not straightforward.
- **Modeling:** five theorems at arbitrary carriers, every reading written inline (precedent
  key `P-61`); declaration docstrings in `book/lean/Rubinstein/Lecture09/RelatedIssuesRefutations.lean`.
- **Precedent keys** (`_precedents.md`): `P-61`, amended by this entry — the five rows citing
  it below; `P-3` — the four `hX` rows, and `P-111` (*A book-silent lower bound on a printed index count*) — the three `hN` rows, each recorded in that
  key's citing column and filed under no key while it stands `⟨unset⟩`.

**`gs_refuted_at_every_bounded_reading`**

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| the standing `X` (printed p. 129), as `L09-C3(GS)`'s *[standing, printed p. 129]* row for `X` transcribes it | `{X : Type*}`, no typeclass | FAITHFUL | box 1 — the printed standing datum, rendered as `L09-D1` renders it |
| the standing `N` (printed p. 129), as `L09-C3(GS)`'s *[standing, printed p. 129]* row for `N` transcribes it | `{N : Type*}`, **no** `[Finite N]` | FAITHFUL | box 1 — the printed standing datum; `[Finite N]` is not consumed here, a faithful generalization (playbook A3), as `L09-C2`'s claim-(i) row files the same binder; model finiteness stays on `SocialChoiceModel` |
| — | `(hX : ∃ a b : X, a ≠ b)` | BOOK-ISSUE | box 3 — the book prints no condition on `X` (`L09-C3(GS)`'s *[standing, printed p. 129]* row for `X`). Deleting `hX` makes the registered statement false: at `X := PUnit`, `N := Fin 2` and `P` the bound itself, every SCF obeys the bound, so the printed sentence holds there. Paired book-literal record: `L09-C3(GS)`. `P-3`'s situation, recorded in that key's citing column and filed under no key |
| — | `(hN : ∃ i j : N, i ≠ j)` | BOOK-ISSUE | box 3 — the book prints no lower bound on `n` (`L09-C3(GS)`'s *[standing, printed p. 129]* row for `N`). Deleting `hN` makes the registered statement false: at `X := Fin 2`, `N := PUnit` and `P` the bound itself, every straightforward SCF obeys the bound, so the printed sentence holds there. Paired book-literal record: `L09-C3(GS)`. `P-111`'s situation (*A book-silent lower bound on a printed index count*), recorded in that key's citing column and filed under no key |
| **[G1]** printed p. 133: *"The Gibbard-Satterthwaite theorem states that under any straightforward SCF is a dictatorship, i.e. a function that consistently picks the dictator’s most preferred alternatives."* — its conclusion term | `(P : SCF X N → Prop)` | FAITHFUL | box 1 (`P-61`): [G1]'s conclusion term stands here as a reading binder quantified under the bound `hP`, inside the printed sentence the statement negates; the readings it carries are those `L09-C3(GS)` records at its falsity line, and nothing is elected (`_format.md` STEP 4's scope line) |
| [G1] — its appositive | `(hP : ∀ C : SCF X N, P C → ∃ i : N, ∀ p : Profile X N, (p i).toWeakPreference.IsBestIn (Set.range C) (C p))` | FAITHFUL | box 1 (`P-61`): [G1]'s appositive stands here as the bound on the readings refuted, inside the printed sentence the statement negates, its comparison set the alternatives the rule attains — the bound `gs_bound_is_a_bound` proves of every reading whose comparison set contains them; the readings it carries are those `L09-C3(GS)` records at its falsity line (*The bound*), and nothing is elected (`_format.md` STEP 4's scope line) |
| — (conclusion) — [G1] at the reading `P` | `¬ ∀ C : SCF X N, Straightforward C → P C` | FAITHFUL | box 1 — [G1] read one-way as `L09-C3(GS)`'s Statement reads it, its object `SCF` and its hypothesis `Straightforward` (`L09-C3`) reused unchanged; negated, the registered statement being its refutation |

**`gs_bound_is_a_bound`**

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| the standing `X` (printed p. 129), as `L09-C3(GS)`'s *[standing, printed p. 129]* row for `X` transcribes it | `{X : Type*}`, no typeclass | FAITHFUL | box 1 — the printed standing datum, rendered as `L09-D1` renders it |
| the standing `N` (printed p. 129), as `L09-C3(GS)`'s *[standing, printed p. 129]* row for `N` transcribes it | `{N : Type*}`, **no** `[Finite N]` | FAITHFUL | box 1 — the printed standing datum; `[Finite N]` is not consumed here, a faithful generalization (playbook A3), as `L09-C2`'s claim-(i) row files the same binder; model finiteness stays on `SocialChoiceModel` |
| [G1] — its object, an SCF | `(C : SCF X N)` | FAITHFUL | box 1 — `L09-C3`'s `SCF` reused unchanged |
| [G1] — its appositive's comparison set | `(B : Set X)` | FAITHFUL | box 1 (`P-61`): [G1]'s appositive stands here as a reading binder of the theorem proving the bound, in its antecedent, each comparison set containing the alternatives the rule attains being `Set.range C ∪ B` for some `B` (`Set.union_eq_self_of_subset_left`); the readings it carries are those `L09-C3(GS)` records at its falsity line (*The bound*), and nothing is elected (`_format.md` STEP 4's scope line) |
| — (conclusion) — | `(∃ i : N, ∀ p : Profile X N, (p i).toWeakPreference.IsBestIn (Set.range C ∪ B) (C p)) → ∃ i : N, ∀ p : Profile X N, (p i).toWeakPreference.IsBestIn (Set.range C) (C p)` | FAITHFUL | the conclusion, not a hypothesis: [G1]'s appositive at each such reading implies the bound, as `L09-C3(GS)`'s falsity line (*The bound*) asserts it |

**`gs_refuted_at_range`**

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| the standing `X` (printed p. 129), as `L09-C3(GS)`'s *[standing, printed p. 129]* row for `X` transcribes it | `{X : Type*}`, no typeclass | FAITHFUL | box 1 — the printed standing datum, rendered as `L09-D1` renders it |
| the standing `N` (printed p. 129), as `L09-C3(GS)`'s *[standing, printed p. 129]* row for `N` transcribes it | `{N : Type*}`, **no** `[Finite N]` | FAITHFUL | box 1 — the printed standing datum; `[Finite N]` is not consumed here, a faithful generalization (playbook A3), as `L09-C2`'s claim-(i) row files the same binder; model finiteness stays on `SocialChoiceModel` |
| — | `(hX : ∃ a b : X, a ≠ b)` | BOOK-ISSUE | box 3 — the book prints no condition on `X` (`L09-C3(GS)`'s *[standing, printed p. 129]* row for `X`). Deleting `hX` makes the registered statement false: at `X := PUnit` and `N := Fin 2`, every SCF's pick is best for an individual among the alternatives the rule attains, so the printed sentence holds there at this reading. Paired book-literal record: `L09-C3(GS)`. `P-3`'s situation, recorded in that key's citing column and filed under no key |
| — | `(hN : ∃ i j : N, i ≠ j)` | BOOK-ISSUE | box 3 — the book prints no lower bound on `n` (`L09-C3(GS)`'s *[standing, printed p. 129]* row for `N`). Deleting `hN` makes the registered statement false: at `X := Fin 2` and `N := PUnit`, every straightforward SCF's pick is best for the one individual among the alternatives the rule attains, so the printed sentence holds there at this reading. Paired book-literal record: `L09-C3(GS)`. `P-111`'s situation (*A book-silent lower bound on a printed index count*), recorded in that key's citing column and filed under no key |
| — (conclusion) — [G1], at the reading of its appositive whose comparison set is the rule's range | `¬ ∀ C : SCF X N, Straightforward C → ∃ i : N, ∀ p : Profile X N, (p i).toWeakPreference.IsBestIn (Set.range C) (C p)` | FAITHFUL | box 1 (`P-61`): [G1]'s appositive stands here as the dominating reading, inside the printed sentence the statement negates — [G1] read one-way as `L09-C3(GS)`'s Statement reads it, `SCF` and `Straightforward` (`L09-C3`) reused unchanged, negated, the registered statement being its refutation; the readings it carries are those `L09-C3(GS)` records at its falsity line (*The bound*, its reading `A = Set.range C`), and nothing is elected (`_format.md` STEP 4's scope line) |

**`gs_refuted_at_univ`**

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| the standing `X` (printed p. 129), as `L09-C3(GS)`'s *[standing, printed p. 129]* row for `X` transcribes it | `{X : Type*}`, no typeclass | FAITHFUL | box 1 — the printed standing datum, rendered as `L09-D1` renders it |
| the standing `N` (printed p. 129), as `L09-C3(GS)`'s *[standing, printed p. 129]* row for `N` transcribes it | `{N : Type*}`, **no** `[Finite N]` | FAITHFUL | box 1 — the printed standing datum; `[Finite N]` is not consumed here, a faithful generalization (playbook A3), as `L09-C2`'s claim-(i) row files the same binder; model finiteness stays on `SocialChoiceModel` |
| — | `(hX : ∃ a b : X, a ≠ b)` | BOOK-ISSUE | box 3 — the book prints no condition on `X` (`L09-C3(GS)`'s *[standing, printed p. 129]* row for `X`). Deleting `hX` makes the registered statement false: at `X := PUnit` and `N := PUnit`, every SCF's pick is best in all of `X` for the one individual, so the printed sentence holds there at this reading. Paired book-literal record: `L09-C3(GS)`. `P-3`'s situation, recorded in that key's citing column and filed under no key |
| — (conclusion) — [G1], at the reading of its appositive whose comparison set is all of `X` | `¬ ∀ C : SCF X N, Straightforward C → ∃ i : N, ∀ p : Profile X N, (p i).toWeakPreference.IsBestIn Set.univ (C p)` | FAITHFUL | box 1 (`P-61`): [G1]'s appositive stands here as the reading `A = Set.univ` the record names, inside the printed sentence the statement negates — [G1] read one-way as `L09-C3(GS)`'s Statement reads it, `SCF` and `Straightforward` (`L09-C3`) reused unchanged, negated, the registered statement being its refutation; the readings it carries are those `L09-C3(GS)` records at its falsity line (*The bound*, its reading `A = Set.univ`), and nothing is elected (`_format.md` STEP 4's scope line) |

**`gs_exists_not_straightforward`**

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| the standing `X` (printed p. 129), as `L09-C3(GS)`'s *[standing, printed p. 129]* row for `X` transcribes it | `{X : Type*}`, no typeclass | FAITHFUL | box 1 — the printed standing datum, rendered as `L09-D1` renders it |
| the standing `N` (printed p. 129), as `L09-C3(GS)`'s *[standing, printed p. 129]* row for `N` transcribes it | `{N : Type*}`, **no** `[Finite N]` | FAITHFUL | box 1 — the printed standing datum; `[Finite N]` is not consumed here, a faithful generalization (playbook A3), as `L09-C2`'s claim-(i) row files the same binder; model finiteness stays on `SocialChoiceModel` |
| — | `(hX : ∃ a b : X, a ≠ b)` | BOOK-ISSUE | box 3 — the book prints no condition on `X` (`L09-C3(GS)`'s *[standing, printed p. 129]* row for `X`). Deleting `hX` makes the registered statement false: at `X := PUnit` and `N := Fin 2`, every SCF is `Straightforward`, a one-point carrier admitting no strict preference. Paired book-literal record: `L09-C3(GS)`. `P-3`'s situation, recorded in that key's citing column and filed under no key |
| — | `(hN : Nonempty N)` | BOOK-ISSUE | box 3 — the book prints no lower bound on `n` (`L09-C3(GS)`'s *[standing, printed p. 129]* row for `N`). Deleting `hN` makes the registered statement false: at `X := Fin 2` and `N := PEmpty`, every SCF is `Straightforward`, there being no individual. Paired book-literal record: `L09-C3(GS)`. `P-111`'s situation (*A book-silent lower bound on a printed index count*), recorded in that key's citing column and filed under no key |
| — (conclusion) — [G1]'s hypothesis, straightforwardness, not met by every SCF | `∃ C : SCF X N, ¬ Straightforward C` | FAITHFUL | the conclusion, not a hypothesis: the non-degeneracy of [G1]'s hypothesis that `L09-C3(GS)`'s falsity line records (*Non-degeneracy*), `Straightforward` (`L09-C3`) reused unchanged |

- **Instances:** none.
- **Verdict:** nineteen rows **FAITHFUL** and seven **BOOK-ISSUE** rows — the `hX` rows of
  `gs_refuted_at_every_bounded_reading`, `gs_refuted_at_range`, `gs_refuted_at_univ` and
  `gs_exists_not_straightforward`, and the `hN` rows of `gs_refuted_at_every_bounded_reading`,
  `gs_refuted_at_range` and `gs_exists_not_straightforward`, each paired with the book-literal
  record `L09-C3(GS)`; no LEAN-ONLY, no DRIFT, no `OUR-ANSWER`.

---

### `L09-C3(GS)-companion` — `Rubinstein.Lecture09.gibbard_satterthwaite`

- **Lean names:** `Rubinstein.Lecture09.gibbard_satterthwaite`, in
  `book/lean/Rubinstein/Lecture09/GibbardSatterthwaite.lean`. Reused unchanged: `SCF` and
  `Straightforward` (`L09-C3`), `Profile` and `LinearPreference` (`L09-D1`), and
  `WeakPreference.IsBestIn` (`L03-D3`'s supporting def).
- **Book:** Lecture 9 "Social Choice", § "Related Issues", numbered item 2; its printed
  sentence is transcribed once, with its page, under **[G1]** below. · **Type:** self-set
  target (owner instruction 2026-10-12, Batch A): the corrected version paired with the
  book-literal record `L09-C3(GS)` under `CLAUDE.md` §2.8's two-entry discipline. ·
  **Statement:** with finitely many individuals and three distinct alternatives, every
  straightforward SCF onto `X` has one individual whose ordering ranks the SCF's pick best in
  all of `X` at every profile.
- **Modeling:** the conclusion is written inline, as `L09-C3(GS)-refute` writes its readings
  (precedent key `P-61`); declaration docstring in
  `book/lean/Rubinstein/Lecture09/GibbardSatterthwaite.lean`.
- **Precedent keys** (`_precedents.md`): `P-61`, amended by this entry — the conclusion row;
  `P-3` — the `hX` and `hsurj` rows, recorded in that key's citing column and filed under no
  key while it stands `⟨unset⟩`.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| the standing `X` (printed p. 129), as `L09-C3(GS)`'s *[standing, printed p. 129]* row for `X` transcribes it | `{X : Type*}`, no typeclass | FAITHFUL | box 1 — the printed standing datum, rendered as `L09-D1` renders it |
| the standing `N` (printed p. 129), as `L09-C3(GS)`'s *[standing, printed p. 129]* row for `N` transcribes it | `{N : Type*}` + `[Finite N]` | FAITHFUL | box 1 — the printed standing datum, a finite set of individuals, rendered as `L09-D1` renders it: `Finite`, not `Fintype` |
| **[G1]** printed p. 133: *"The Gibbard-Satterthwaite theorem states that under any straightforward SCF is a dictatorship, i.e. a function that consistently picks the dictator’s most preferred alternatives."* — its object, an SCF, as `L09-C3(GS)`'s *[printed p. 133] the object* row transcribes the passage's definition of it | `(C : SCF X N)` | FAITHFUL | box 1 — `L09-C3`'s `SCF` reused unchanged |
| — | `(hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c)` | BOOK-ISSUE | box 3 — the passage prints no cardinality condition on `X` (`L09-C3(GS)`'s *no further hypothesis printed* row). Deleting `hX` makes the registered statement false: at `X := Fin 2` and `N := Fin 2`, the SCF picking the second alternative exactly when both individuals rank it strictly above the first is straightforward and onto, and for each individual, at the profile where that individual ranks the second alternative above the first and the other individual ranks the first above the second, the pick is the first alternative, which is not that individual's best in all of `X`. Paired book-literal record: `L09-C3(GS)`. `P-3`'s situation, recorded in that key's citing column and filed under no key |
| [G1] — its one printed hypothesis, `C` straightforward | `(hC : Straightforward C)` | FAITHFUL | box 1 — `L09-C3`'s `Straightforward` reused unchanged |
| — | `(hsurj : Function.Surjective C)` | BOOK-ISSUE | box 3 — the passage prints no range or onto condition on `C` (`L09-C3(GS)`'s *no further hypothesis printed* row). Deleting `hsurj` makes the registered statement false: at `X := Fin 3` and `N := Fin 1`, a constant SCF is straightforward, and at the profile whose one ordering ranks another alternative first its pick is not that individual's best in all of `X`. Paired book-literal record: `L09-C3(GS)`. `P-3`'s situation, recorded in that key's citing column and filed under no key |
| — (conclusion) — [G1] — its conclusion, with its appositive | `∃ i : N, ∀ p : Profile X N, (p i).toWeakPreference.IsBestIn Set.univ (C p)` | FAITHFUL | box 1 (`P-61`): [G1]'s appositive stands here as the reading `A = Set.univ` the record names, inside the printed sentence the corrected target asserts under its added conditions; the readings it carries are those `L09-C3(GS)` records at its falsity line (*The bound*), and nothing is elected (under `hsurj` those readings are one predicate, `Function.Surjective.range_eq`) |

- **Instances:** `[Finite N]`.
- **Laundering:** none — `hX` and `hsurj` are conditions the caller supplies, and the
  dictatorship is the conclusion.
- **Verdict:** two **BOOK-ISSUE** rows — `hX` and `hsurj`, each paired with the book-literal
  record `L09-C3(GS)`; every other row **FAITHFUL**; no LEAN-ONLY, no DRIFT, no `OUR-ANSWER`.

---

### `L09-C3(DJL)` — (no Lean declaration: the book defines no "dictatorship" at this object type)

- **Lean names:** none, and that is the record's content.
  RECORD-SHAPE: NO DECLARATION — the book defines no "dictatorship" at this object type; nothing is registered under this ID.
  This entry is the book-side half of the two-entry discipline (`CLAUDE.md` §2.8) for the
  passage's third cited theorem, filed in the **declaration-free book-literal record** shape
  of `_format.md`'s *undetermined-content* exception — **trigger B** (owner-delegated panel
  verdict of 2026-08-02, as amended by its Amendment No. 1); the heading carries that spec's
  fixed string with the term named. It is **not** the printing-damage record (trigger A):
  our copy's ink is undamaged, as STEP 2 below establishes.
- **Re-filed shape — stated plainly, so nothing reads as a silent relabel.** This record
  formerly stood under the **printing-damage** shape (trigger A) with its scope divergence
  declared open; trigger B is the shape it actually needs, and STEP 2 shows trigger A is
  closed on the ink. Exactly two things move with the shape, the same two that moved on the
  sibling `L09-C3(MS)`. (i) The **item's falsity claim** now stands on the closing
  `— (falsity of the printed sentence) —` line together with the compiling counterexample
  that earns it and, plainly, what that counterexample is conditional on; it was formerly
  carried by the "no cardinality / no IIA condition printed" row, which transcribes the
  printed text and is now filed as such — box 1 by omission, on the same ground as the
  siblings `L09-C3(MS)` and `L09-C3(GS)` file their identical absence rows, so one situation
  carries one description (`CLAUDE.md` §2.8). (ii) The box-3-vs-blank mismatch on the
  conclusion row now stands where the spec puts it — **open and reserved to the owner**
  (limit 3, re-issued) — instead of resting on a per-entry warrant.
- **Eligibility — the vocabulary test, run at filing; the audit gate re-derives it
  independently.**
  - **STEP 1 — LOCATE.** The printed sentence stands at printed p. 134 (PDF p. 144) of our
    own copy and is quoted verbatim in the Statement below; read twice — a `pdftotext
    -layout` extraction of that page and a 400 dpi `pdftoppm` render read glyph by glyph
    (running head *"134 | Lecture Nine"*; the sentence is the closing paragraph of numbered
    item 3). The sentence is **grammatically complete** and the ink undamaged, and the page
    prints **no** definition of "dictatorship" for the object `Ch` it introduces.
  - **STEP 2 — INK TEST: NO DELETION ⇒ trigger A is CLOSED.** Printings **examined**, one
    line each (S-c). `[TARGET-2025]` — our own `book/rubinstein.pdf`, sha256 `bbca1f09…`,
    194 pp, `Creator: BaKoMa TeX 11.40 27711P1748/166517659`, `Producer: Ariel Rubinstein` —
    carries item 3 at printed p. 134. `[PUP2020]` — sha256 `fe3ee9fd…`, 187 pp, carrying the
    **same** TeX `Creator`/`Producer` as our file and therefore the nearest fingerprinted
    obtainable ancestor — carries item 3 at printed p. 127, whose closing paragraph reads
    *"Dutta, Jackson, and Le Breton (2001) show that only dictatorships satisfy both
    unanimity and invariance to the procedure."* **The diff** (mechanical, word by word over
    the whole of item 3 in both printings): the D–J–L sentence itself is **word-for-word
    identical**, and item 3's surrounding text shows exactly two textual differences, both of
    which our copy **adds or rewords**, never drops — the ancestor's *"A concept to SWF is
    the following"* is repaired in our copy to *"A concept **similar to** SWF is the
    following"*, and its *"then choose one of **the two**"* is reworded to *"then choose one
    of **them**"*. (The word diff's only further entry is the ancestor's line-break
    hyphenation of *"satisfy"*, a typesetting artifact of the extraction, not a textual
    difference.) Our copy carries **every clause its ancestor carries**,
    so there is **no deletion** and this is no printing-damage record. Register rows **not
    examined**, named per S-c with nothing claimed of them: `[2E-2015]`, `[2E-PUP-PRINT]`,
    `[1E-2005]`, and the unobtained `[REV-2007-CH13]`, `[PRE2015-UNMAPPED]`,
    `[2E-PRINT-2007]`, `[SCAN-2019]`, `[2024-ANNOUNCED]`. **Procedure:** `pdftotext -layout`
    extraction of each file, the passage located by the case-sensitive string `Dutta`, each
    printed number read off that page's own running head; our own page additionally rendered
    at 400 dpi and the ancestor's at 300 dpi.
  - **STEP 3 — VOCABULARY: one term has no registered rendering at its object type ⇒
    trigger B.** **Term:** "dictatorship" (the printed plural *"dictatorships"*).
    **Slot:** the **conclusion** of the printed sentence — *"only dictatorships satisfy
    both unanimity and invariance to the procedure"*. **Object type:**
    `Profile X N → ChoiceFunction ctx` with `{ctx : Context X}` — the type of the object
    `Ch` the passage itself introduces, registered under `L09-C3`. **`#check` evidence:**
    every dictatorship rendering the corpus registers elaborates at a **different** object
    type — `@Rubinstein.Lecture09.Dictatorial : {X N} → SWF X N → Prop` (`L09-C1`),
    `@Rubinstein.Lecture09.WhoIsEconomist.IsDictatorship : {N} → ((N → Set N) → Set N) → Prop`
    (the "who is an economist" model, a different framework entirely), and
    `@Rubinstein.Lecture09.Recommendations.IsDictatorship : {X} → {N} → ((N → X) → X) →
    Prop` (`PS9-P4(a)`; its `#check` recorded at finding **D1** of the `2026-10-18 —
    AUDIT-VERDICT of L09-C3(GS)-companion (Rubinstein.Lecture09.gibbard_satterthwaite) —
    gate round 3, docs-only re-audit` entry of `ledger/audit-log/Lecture09.md`). Negative elaboration
    recorded: applying the first to a `Ch : Profile (Fin 2) (Fin 3) →
    ChoiceFunction ctx2` fails to elaborate — *"Application type mismatch: The argument `Ch`
    has type `Profile (Fin 2) (Fin 3) → ChoiceFunction ctx2` but is expected to have type
    `SWF …`"*. (An earlier `DictatorialSCF : SCF X N → Prop` also elaborated at a different
    object type and has since been **withdrawn** — `L09-C3`, `L09-C3(GS)` — so it no longer
    figures here at all.) **Grep evidence:** a **case-insensitive** search for `dictator` over
    declaration names in `Rubinstein/`, its command and its count recorded at finding **F4**
    of the `2026-10-18 — AUDIT-FINDINGS of L09-C3(DJL)-companion (Rubinstein.Lecture09.choice_arrow)`
    entry of `ledger/audit-log/Lecture09.md`, landed in commit `27cf05ad`; **none** of the
    names it returns is a predicate on a map returning a choice function, and no
    `book-reference/` entry registers one. **Every other term of
    the sentence is registered at the object type this sentence applies it to:** the object
    `Ch` → `Ch : Profile X N → ChoiceFunction ctx` (`L09-C3`); "unanimity" →
    `@Rubinstein.Lecture09.Unanimity : {X N} → {ctx : Context X} → (Profile X N →
    ChoiceFunction ctx) → Prop` (`L09-C3`); "invariance to the procedure" →
    `@Rubinstein.Lecture09.InvariantToProcedure`, at the same type (`L09-C3`). **No new
    definiens** is introduced by this change (`grep -nE '^\+\s*(noncomputable )?(def|abbrev|structure) '`
    over its diff of `Rubinstein/` → no hit). **Inherited elections, disclosed** (STEP 3's
    mandatory disclosure): the two registered hypotheses each carry an election made in
    `L09-C3` and adjudicated there, named on their rows in the table below — `Unanimity`'s
    universal reading of the book's unbound `A`, and `InvariantToProcedure`'s identification
    of the p. 134 label with the book's own p. 44 "path independence". The undetermined
    **conclusion** inherits nothing, because nothing is registered for it.
  - **STEP 4 — NO BINDER, IN THE RECORD.** Nothing is registered under this ID, so the record
    states no proposition of its own: no binder stands for the undetermined token, and there
    is nothing for a binder to erase. (STEP 4 governs the record, not the falsity
    certificate; what the certificate below is conditional on is stated plainly on the
    falsity line, not bounded away.)
  - **Artifact provenance** — the item's **tracked** audit-log slice
    `ledger/audit-log/Lecture09.md`, entries `2026-07-21 — AUDIT-FINDINGS of L09-C3(DJL)`,
    `2026-07-21 — AUDIT-VERDICT of L09-C3(DJL)`, `2026-08-02 — AUDIT-FINDINGS of L09-C3(DJL)`
    and `2026-08-02 — AUDIT-VERDICT of L09-C3(DJL)`.
- **Cross-references:** the standing scope disposition under `L09-C3` above (which this entry
  re-opens as its own item, per the owner's L09 cited-theorems run banner of 2026-07-21, on
  the two-entry precedent); the siblings `L09-C3(MS)` and
  `L09-C3(GS)` for the passage's other two cited theorems.
- **Book:** Lecture 9 "Social Choice", § "Related Issues", printed p. 134 (PDF p. 144),
  numbered item 3; source-paper attribution printed in the sentence: Dutta, Jackson, and Le
  Breton (2001). Standing model printed pp. 129–131. · **Type:** cited literature theorem
  (unlabeled survey passage — not a book-labeled Claim/Lemma/Theorem), stated without proof,
  following the passage's own inline definitions of the object `Ch`, *unanimity* and
  *invariance to the procedure* (the latter two registered under `L09-C3`). ·
  **Statement (printed sentence, verbatim):** *"Dutta, Jackson, and Le Breton (2001) show
  that only dictatorships satisfy both unanimity and invariance to the procedure."* Read in
  its literal one-way sense (*"only … satisfy"* = the set satisfying both is contained in the
  dictatorships; the converse is not asserted): for every map `Ch` assigning a choice function
  to every profile, (unanimity ∧ invariance-to-the-procedure) ⟹ dictatorship.
- **What the printed sentence leaves open — the term this record's shape is named for.** Both
  *hypotheses* are the passage's own inline notions and are determined by its text; the
  **conclusion** is not. No dictatorship rendering at this object type is declared anywhere
  in `Rubinstein/` and none is registered in `book-reference/` (STEP 3's `#check` and grep
  evidence). The gloss Arrow's Claim prints at printed p. 131 — *"dictatorial, that is, there
  is some i∗ such that F(≻₁, …, ≻ₙ) ≡ ≻ᵢ∗"* — is at the **`SWF X N`** object type, a
  different one from a map `Ch` that returns a whole choice function; and the nearest printed
  gloss, the **SCF** appositive of printed p. 133, *"a dictatorship, i.e. a function that
  consistently picks the dictator's most preferred alternatives"*, is at a different object
  type again **and** names no comparison set for its superlative, so nothing is registered
  for it either (`L09-C3(GS)`). **This record makes no claim about where else in the book the
  term is glossed:** the object-type test is what the shape turns on, and it is mechanical.
  The sentence's own page (printed p. 134, read at 400 dpi — STEP 1) supplies
  no gloss of its own, so the printed conclusion determines no predicate at this object type
  and the sentence determines no single proposition until one is authored. The **candidate
  reading** used below is the standard literature notion (Ehlers–Weymark's dictator for a
  social choice map: one fixed `d` whose `≻_d`-best element of **each menu `A`** is the pick,
  menu-relative rather than best in all of `X`): it is **authored by us**, disclosed as such,
  registered nowhere, and named only so that what the falsity claim is conditional on is
  stated rather than hidden.
- **Candidate repair** (`notes/problem-workflow.md` §4.2 Step 2; the
  printed sentence stays BOOK-ISSUE, never strengthened, never done). Unlike the siblings, whose repair only *adds
  a condition*, a D–J–L companion must also **author the conclusion notion this passage does
  not supply**.
  - **(R1) the conclusion `DictatorialCh` — AUTHORED** (no rendering of dictatorship for a
    choice map is printed by this passage or registered anywhere in the corpus): one fixed voter `d` such that for every profile `p` and every
    admissible menu `A`, the pick `(Ch p).choose A hA` is `≻_d`-best **in `A`**
    (`WeakPreference.IsBestIn A`, menu-relative rather than one global winner, since `Ch`
    picks per menu); best-element existence surfaced, not hypothesized
    (playbook A6); instance-free.
  - **(R2) `|X| ≥ 3` — AUTHORED added hypothesis** (D–J–L's `m ≥ 3`), rendered as an
    existential of three distinct alternatives so `X` stays finiteness-free (the `L09-C1`
    `hX` precedent, **not** `Nat.card`; playbook A3). Load-bearing: path independence is
    vacuous at `|X| = 2`.
  - **(R3) Independence of Infeasible Alternatives — AUTHORED added hypothesis** (the axiom
    the passage drops): a choice-function sibling of the registered SWF `IIA` (`L09-D3`) —
    the pick from `A` depends only on the profile's rankings *within* `A`, stated by direct
    agreement on `A` so no `Function.update` and no `[DecidableEq]` is dragged in. A
    **third, independent** premise; folding it silently into `Unanimity` or
    `InvariantToProcedure` would be DRIFT.

  Whether to register such a companion at all, and every open choice inside it — the exact
  `IIAChoice` form; menu-relative R1 versus the weaker D–J–L "dictator for large elections";
  whether `[Finite N]` is a genuine premise — is the **owner's election** (run banner ruling
  2026-07-21; two-entry precedent). Nothing of R1–R3 is registered, here or
  anywhere under this item's name. Per `CLAUDE.md` §3.3 a companion would be re-derived in
  Lean from Mathlib and our own results only; D–J–L 2001 / Grether–Plott / Ehlers–Weymark are
  method inspiration, never a citation leaned on.

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| [standing, printed p. 129] `X` a set of alternatives, **no condition** (no cardinality, finiteness, structure): *"X: a set of social alternatives."* | `none` | FAITHFUL | box 1 — a printed standing datum, transcribed. The faithful vocabulary rendering it, `(X : Type*)` with no typeclass, is registered and classified under `L09-D1`; this record adds nothing to it |
| [standing, printed p. 129] `N` a finite set of individuals, no lower bound on `n` printed: *"N : a finite set of individuals (denote the number of elements in N by n)."* | `none` | FAITHFUL | box 1 — printed standing datum; rendered and classified as `[Finite N]` under `L09-D1` |
| [standing, printed p. 129] each `≻ᵢ` an ordering: *"an ordering is a preference relation with no indifferences"* | `none` | FAITHFUL | box 1 — printed standing datum; rendered and classified as `LinearPreference X` under `L09-D1` |
| [standing, printed p. 129] a profile = *"An n-tuple of orderings"* | `none` | FAITHFUL | box 1 — printed standing datum; rendered and classified as `Profile X N` under `L09-D1` |
| [printed p. 134] the object `Ch`: *"Let Ch(≻₁, …, ≻ₙ) be a function that assigns a choice function to every profile of orderings on X."* (the Lecture-3 choice function; the domain left unspecified by the book) | `none` | FAITHFUL | box 1 — the printed object, transcribed; rendered and classified under `L09-C3` (this very passage) as `Ch : Profile X N → ChoiceFunction ctx` with `{ctx : Context X}` free, the unspecified domain kept free rather than fixed |
| [printed p. 134] `Ch` satisfies **unanimity** (the passage's own inline definition) | `none` | FAITHFUL | box 1 — a printed hypothesis of this sentence, transcribed; rendered and classified as `Unanimity Ch` under `L09-C3`. **Inherited election, disclosed** (STEP 3): the book writes *"for any x, y ∈ A"* with `A` unbound, and `L09-C3`'s row *"for any `x, y ∈ A`" (`A` unbound in the book — extractor flag 6)* elects the universal reading over the admissible domain `ctx.domain`; adjudicated by the gate in the tracked audit-log entry `2026-07-11 — audit of L09-C3` (*"`Unanimity` literal, `A` universal over `ctx.domain` (well-definedness guard; `ctx` free, its nonemptiness bundled by L03-D1, inherited not added) ✓"*) |
| [printed p. 134] `Ch` **invariant to the procedure** (the passage's own inline definition) | `none` | FAITHFUL | box 1 — a printed hypothesis of this sentence, transcribed; rendered and classified as `InvariantToProcedure Ch` under `L09-C3`. **Inherited election, disclosed** (STEP 3): `L09-C3`'s row *(the book label "invariant to the procedure")* identifies this p. 134 label with the book's own p. 44 "path independence" and reuses `ChoiceFunction.SatisfiesPathIndependence` (PS3-P2); adjudicated by the gate in the tracked audit-log entry `2026-07-11 — audit of L09-C3` (*"reused predicate read at source … and found identical to the book's own p.44 statement of the same condition (both passages read; label identification disclosed in docstring + ledger) ✓"*) |
| no further hypothesis printed — in particular **no `\|X\| ≥ 3`** and **no range / IIA condition on `Ch`** (Arrow's Claim's printed *"If \|X\| ≥ 3"*, p. 131, is not restated here) | `none` | FAITHFUL | box 1 by omission — the printed sentence carries no such condition and this record adds none, on the same ground as the siblings `L09-C3(MS)` and `L09-C3(GS)` file their identical absence rows. What that absence costs the printed sentence — falsity inside its own printed scope — is not a property of any hypothesis and is recorded, with the compiling counterexample that earns it, on the closing falsity line below |
| — (conclusion) — `Ch` is a **dictatorship** | `none` | BOOK-ISSUE | **the book defines no "dictatorship" at this object type, so this conclusion is defective as printed.** *What is missing:* a book rendering of the term applicable to a map `Ch : Profile X N → ChoiceFunction ctx` — the gloss printed at p. 131 (`Dictatorial`, `L09-C1`) is at the **`SWF X N`** object type, a **different** one; the **SCF** appositive (printed p. 133) is at a different object type again and itself names no comparison set for its superlative, so nothing is registered for it either (`L09-C3(GS)`); and this passage supplies no gloss of its own. This row claims nothing about where else in the book the term is glossed — the object-type test above is mechanical and is what the shape turns on. *How established:* STEP 3 of the eligibility bullet above — the `#check` evidence that every registered dictatorship rendering elaborates at another object type, the recorded negative elaboration at this one, the grep evidence that `Rubinstein/` declares no such predicate, and the 400 dpi read of printed p. 134. **On box 3's artifact requirement, stated plainly rather than stretched:** `CLAUDE.md` §2.8 asks a box-3 row for a *compiling counterexample*, and against an undefined conclusion there can be none — silence is no false sentence; the falsity of the printed **sentence** is carried, with its artifact and with what it is conditional on, on the closing falsity line below. That mismatch between box 3's mandated artifact form and this defect type is **open and reserved to the owner** (limit 3 of the shape, re-issued by the 2026-08-02 panel verdict; the same mismatch `L04-D15-book` records for its own defect type), and is not resolved here. Shown as a conclusion row so it is visibly not among the hypotheses |

- **— (falsity of the printed sentence) —** Under the candidate reading of its undefined
  conclusion the printed sentence is **false inside its own printed scope**, and that is what
  earns this item its `BOOK-ISSUE`. **Earning artifact:**
  `djl_cx : ∃ Ch, Unanimity Ch ∧ InvariantToProcedure Ch ∧ ¬ DictatorialCh Ch`, compiled on
  the repository's own registered `Unanimity` and `InvariantToProcedure` (`L09-C3`) with the
  authored menu-relative conclusion written in scratch only and registered nowhere — at
  `X = Fin 2`, `N = Fin 3`, on the context of all nonempty subsets, with `unanimity_biasCh`
  and `not_dictatorial_biasCh` proved **separately**. The witness lies **inside** the printed
  scope: `X` carries no printed condition and `N` no printed lower bound (printed p. 129),
  Arrow's *"If |X| ≥ 3"* is printed at p. 131 and is not restated here, and the book itself
  notes there that *"For |X| = 2, the majority rule satisfies P ar and IIA and induces a
  (trivial) transitive relation."* **Provenance:** the tracked audit-log slice
  `ledger/audit-log/Lecture09.md`, entries `2026-07-21 — AUDIT-FINDINGS of L09-C3(DJL)`,
  `2026-07-21 — AUDIT-VERDICT of L09-C3(DJL)`, `2026-08-02 — AUDIT-FINDINGS of L09-C3(DJL)`
  and `2026-08-02 — AUDIT-VERDICT of L09-C3(DJL)`. **What the claim is conditional on, stated
  plainly:** (i) it is conditional on reading the book's **undefined** conclusion at the
  candidate meaning described above — that is the very defect the conclusion row records, and
  no reading is registered anywhere; (ii) at `|X| = 2` the **invariance conjunct is vacuous**
  — every choice function on that domain clears it (`pathIndep_vacuous_card2`, same
  provenance) — so the witness's force comes from `Unanimity` and the negated conclusion,
  which are proved separately and which refute even the vacuity-stripped sentence *"only
  dictatorships satisfy unanimity"*; §2.5 forbids adding `|X| ≥ 3` to rescue the printed
  sentence, so the vacuity is disclosed rather than repaired. Nothing here is conditional on
  a condition **added** to the printed sentence: none is added. *Advisory lead carrying no
  load, labelled as such:* a Borda-maximum `Ch` is expected to refute the sentence
  non-vacuously for every `|X| ≥ 2` (path independence forces each `Ch(p)` to be a
  linear-order maximizer, whereupon the sentence reduces to an Arrow-without-IIA claim), which
  would show IIA to be a **second** missing axiom; it is uncompiled, nothing rests on it, and
  the `|X| = 2` witness above alone earns this line.
- **Instances:** none (no Lean declaration exists under this item).
- **Laundering:** nothing is rendered ⇒ nothing is laundered; in particular no
  dictatorship-for-`Ch` reading, no `|X| ≥ 3` and no IIA condition is smuggled into any
  registered signature under this item's name, and none is added to the printed sentence
  recorded here.
- **Verdict:** one **BOOK-ISSUE** row — the printed conclusion, the term this record's shape
  is named for (the book defines no such predicate at the `Profile X N → ChoiceFunction ctx`
  object type). Every other row is **FAITHFUL** to the printed sentence; **zero DRIFT**; no
  LEAN-ONLY, and no `OUR-ANSWER` (not a Route-D item). The **item** is `BOOK-ISSUE`, earned by
  the compiling counterexample named on the falsity line above, and is **never `DONE`**: the
  printed sentence is never strengthened.
  Its paired corrected target is `L09-C3(DJL)-companion` (`Rubinstein.Lecture09.choice_arrow`),
  registered separately under its own ID; no repaired statement lives under this item's name.

---

### `L09-C3(DJL)-refute` — `Rubinstein.Lecture09.djl_refuted_at_menu_relative_reading`

- **Lean names** (all in `book/lean/Rubinstein/Lecture09/RelatedIssuesRefutationsDJL.lean`): the
  principal theorem `djl_refuted_at_menu_relative_reading`, and
  `djl_unanimity_alone_refuted_at_menu_relative_reading`,
  `djl_invariance_vacuous_on_two_alternatives`. Reused unchanged: `Unanimity` and
  `InvariantToProcedure` (`L09-C3`), `Profile` and `LinearPreference` (`L09-D1`),
  `WeakPreference` (`L01-D2`), `Context` (`L03-D1`), `ChoiceFunction` (`L03-D2`),
  `WeakPreference.IsBestIn` (`L03-D3`'s supporting def),
  `ChoiceFunction.SatisfiesPathIndependence` (`PS3-P2`) and `fullContext` (`PS3-P3`).
- **Book:** Lecture 9 "Social Choice", § "Related Issues", numbered item 3; its printed
  sentence is transcribed once, with its page, under **[D1]** below. · **Type:** self-set
  target (owner instruction 2026-10-11): the refutation the book-literal record `L09-C3(DJL)`
  claims for [D1], under the reading that record names, scoped by `ledger/panel-rulings.md`'s
  entry of 2026-10-12 on `L08-C4-refute` OPEN-2. · **Statement:** at two alternatives and
  three individuals, on the context of all nonempty subsets, [D1], read one-way as
  `L09-C3(DJL)` reads it, fails at the candidate reading of its conclusion that record names;
  the vacuity-stripped sentence that record names — [D1] with its hypothesis invariance to the
  procedure struck — fails at the same reading; and on two alternatives, at that context,
  every choice function satisfies path independence and every map assigning one to each
  profile of three individuals is invariant to the procedure.
- **Modeling:** three theorems at the instance `X = Fin 2`, `N = Fin 3`, on the context
  `fullContext (Fin 2)`, the candidate reading written inline (precedent key `P-61`);
  declaration docstrings in `book/lean/Rubinstein/Lecture09/RelatedIssuesRefutationsDJL.lean`.
- **Precedent keys** (`_precedents.md`): `P-61`, amended by this entry — the two rows citing
  it below.

**`djl_refuted_at_menu_relative_reading`** — no hypothesis and no typeclass instance; the rows record the components of the closed statement.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| the standing `X` and `N` (printed p. 129), as `L09-C3(DJL)`'s *[standing, printed p. 129]* rows for `X` and `N` transcribe them | the instance `Fin 2`, `Fin 3` | FAITHFUL | box 1 — two alternatives and three individuals, inside the standing data `L09-D1` renders: the counterexample scope `L09-C3(DJL)`'s falsity line attaches |
| **[D1]** printed p. 134: *"Dutta, Jackson, and Le Breton (2001) show that only dictatorships satisfy both unanimity and invariance to the procedure."* — its object `Ch`, as `L09-C3(DJL)`'s *[printed p. 134] the object `Ch`* row transcribes it | `∃ Ch : Profile (Fin 2) (Fin 3) → ChoiceFunction (fullContext (Fin 2)), …` | FAITHFUL | box 1 — [D1]'s object, rendered `Profile X N → ChoiceFunction ctx` as `L09-C3` renders it, its domain — which `L09-C3(DJL)`'s *[printed p. 134] the object `Ch`* row records as left unspecified by the book — fixed at `fullContext` (`PS3-P3`), every nonempty subset: the counterexample scope `L09-C3(DJL)`'s falsity line attaches; [D1] read one-way as `L09-C3(DJL)`'s Statement reads it; existential, the registered statement being its refutation |
| [D1] — its hypothesis unanimity | `Unanimity Ch` | FAITHFUL | box 1 — `L09-C3`'s `Unanimity` reused unchanged. **Inherited election, disclosed:** electing entry `L09-C3`, its `Def Unanimity` row whose Lean cell is `∀ (A : Set X) (x y : X), x ∈ A → y ∈ A`; gate artifact: the tracked `ledger/audit-log/Lecture09.md` entry `2026-07-11 — audit of L09-C3` |
| [D1] — its hypothesis invariance to the procedure | `InvariantToProcedure Ch` | FAITHFUL | box 1 — `L09-C3`'s `InvariantToProcedure` reused unchanged. **Inherited election, disclosed:** electing entry `L09-C3`, its `Def InvariantToProcedure` row whose Lean cell renders it as `∀ p, (Ch p).SatisfiesPathIndependence`; gate artifact: the tracked `ledger/audit-log/Lecture09.md` entry `2026-07-11 — audit of L09-C3` |
| — (conclusion) — [D1] — its conclusion term, at the reading (R1) `L09-C3(DJL)` names | `¬ ∃ d : Fin 3, ∀ (p : Profile (Fin 2) (Fin 3)) (A : Set (Fin 2)) (hA : A ∈ (fullContext (Fin 2)).domain), (p d).toWeakPreference.IsBestIn A ((Ch p).choose A hA)` | FAITHFUL | box 1 (`P-61`): [D1]'s conclusion term stands here as the reading (R1) the record names, inside the printed sentence the statement negates — one fixed individual `d` such that, at every profile, the pick from every admissible menu is a best element of that menu under `d`'s ordering, `WeakPreference.IsBestIn` (`L03-D3`'s supporting def) reused unchanged; negated, the registered statement being its refutation; the readings it carries are those `L09-C3(DJL)` records at its *What the printed sentence leaves open* bullet and at item (R1) of its *Candidate repair* bullet, and nothing is elected (`_format.md` STEP 4's scope line) |

**`djl_unanimity_alone_refuted_at_menu_relative_reading`** — no hypothesis and no typeclass instance; the rows record the components of the closed statement.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| the standing `X` and `N` (printed p. 129), as `L09-C3(DJL)`'s *[standing, printed p. 129]* rows for `X` and `N` transcribe them | the instance `Fin 2`, `Fin 3` | FAITHFUL | box 1 — two alternatives and three individuals, inside the standing data `L09-D1` renders: the counterexample scope `L09-C3(DJL)`'s falsity line attaches |
| [D1] — its object `Ch`, as `L09-C3(DJL)`'s *[printed p. 134] the object `Ch`* row transcribes it | `∃ Ch : Profile (Fin 2) (Fin 3) → ChoiceFunction (fullContext (Fin 2)), …` | FAITHFUL | box 1 — [D1]'s object, rendered `Profile X N → ChoiceFunction ctx` as `L09-C3` renders it, its domain — which `L09-C3(DJL)`'s *[printed p. 134] the object `Ch`* row records as left unspecified by the book — fixed at `fullContext` (`PS3-P3`), every nonempty subset: the counterexample scope `L09-C3(DJL)`'s falsity line attaches; existential, the registered statement being the refutation of the vacuity-stripped sentence that falsity line names |
| [D1] — its hypothesis unanimity | `Unanimity Ch` | FAITHFUL | box 1 — `L09-C3`'s `Unanimity` reused unchanged. **Inherited election, disclosed:** electing entry `L09-C3`, its `Def Unanimity` row whose Lean cell is `∀ (A : Set X) (x y : X), x ∈ A → y ∈ A`; gate artifact: the tracked `ledger/audit-log/Lecture09.md` entry `2026-07-11 — audit of L09-C3` |
| — (conclusion) — the vacuity-stripped sentence `L09-C3(DJL)`'s falsity line names — [D1] with its hypothesis invariance to the procedure struck — its conclusion term at the reading (R1) `L09-C3(DJL)` names | `¬ ∃ d : Fin 3, ∀ (p : Profile (Fin 2) (Fin 3)) (A : Set (Fin 2)) (hA : A ∈ (fullContext (Fin 2)).domain), (p d).toWeakPreference.IsBestIn A ((Ch p).choose A hA)` | FAITHFUL | box 1 (`P-61`): [D1]'s conclusion term stands here as the reading (R1) the record names, inside the weaker sentence the statement negates — [D1] with its hypothesis invariance to the procedure struck, as `L09-C3(DJL)`'s falsity line names it — one fixed individual `d` such that, at every profile, the pick from every admissible menu is a best element of that menu under `d`'s ordering, `WeakPreference.IsBestIn` (`L03-D3`'s supporting def) reused unchanged; negated, the registered statement being its refutation; the readings it carries are those `L09-C3(DJL)` records at its *What the printed sentence leaves open* bullet and at item (R1) of its *Candidate repair* bullet, and nothing is elected (`_format.md` STEP 4's scope line) |

**`djl_invariance_vacuous_on_two_alternatives`** — no hypothesis and no typeclass instance; the rows record the components of the closed statement.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| the standing `X` and `N` (printed p. 129), as `L09-C3(DJL)`'s *[standing, printed p. 129]* rows for `X` and `N` transcribe them | the instance `Fin 2`, and `Fin 3` in the second conjunct | FAITHFUL | box 1 — two alternatives and three individuals, inside the standing data `L09-D1` renders: the scope `L09-C3(DJL)`'s falsity line attaches to the vacuity |
| [D1] — its object `Ch` and the Lecture-3 choice functions it assigns, as `L09-C3(DJL)`'s *[printed p. 134] the object `Ch`* row transcribes them | `∀ C : ChoiceFunction (fullContext (Fin 2))` and `∀ Ch : Profile (Fin 2) (Fin 3) → ChoiceFunction (fullContext (Fin 2))` | FAITHFUL | box 1 — the choice function `L03-D2` renders and [D1]'s object as `L09-C3` renders it, at the context `fullContext` (`PS3-P3`), every nonempty subset: the domain on which `L09-C3(DJL)`'s falsity line discloses the vacuity |
| — (conclusion) — [D1]'s hypothesis invariance to the procedure, vacuous on that domain | `(∀ C : ChoiceFunction (fullContext (Fin 2)), C.SatisfiesPathIndependence) ∧ ∀ Ch : Profile (Fin 2) (Fin 3) → ChoiceFunction (fullContext (Fin 2)), InvariantToProcedure Ch` | FAITHFUL | the conclusion, not a hypothesis: the vacuity of [D1]'s invariance conjunct that `L09-C3(DJL)`'s falsity line discloses at its clause (ii), in its two forms — every choice function on that domain clears it, and the conjunct is vacuous — `ChoiceFunction.SatisfiesPathIndependence` (`PS3-P2`) and `InvariantToProcedure` (`L09-C3`) reused unchanged |

- **Instances:** none.
- **Laundering:** none — each statement is closed and carries no hypothesis; the candidate
  reading sits in the conclusion, in negative position, and each refutation and the vacuity
  are conclusions.
- **Verdict:** twelve rows **FAITHFUL**; no LEAN-ONLY, no BOOK-ISSUE, no DRIFT, no
  `OUR-ANSWER`.

---

### `L09-C3(DJL)-companion` — `Rubinstein.Lecture09.choice_arrow`

- **Lean names:** `Rubinstein.Lecture09.choice_arrow`, in
  `book/lean/Rubinstein/Lecture09/ChoiceArrow.lean`. Its hypothesis `hIIA` is stated with
  `Rubinstein.Lecture09.IIAChoice`, in the same file — unregistered statement vocabulary
  carrying a condition this target adds. Reused unchanged: `Unanimity` and
  `InvariantToProcedure` (`L09-C3`), `Profile` and `LinearPreference` (`L09-D1`), `Context`
  (`L03-D1`), `ChoiceFunction` (`L03-D2`), `WeakPreference.IsBestIn` (`L03-D3`'s supporting
  def) and `WeakPreference.Strict`.
- **Book:** Lecture 9 "Social Choice", § "Related Issues", numbered item 3; its printed
  sentence is transcribed once, with its page, under **[D1]** below. · **Type:** self-set
  target (owner instruction 2026-10-12, Batch A): the corrected version paired with the
  book-literal record `L09-C3(DJL)` under `CLAUDE.md` §2.8's two-entry discipline. ·
  **Statement:** with finitely many individuals and three distinct alternatives, every map
  assigning to each profile a choice function on a context whose domain contains every
  nonempty finite subset of `X`, and satisfying unanimity, invariance to the procedure and
  `IIAChoice`, has one individual whose ordering ranks the pick from every admissible menu
  best in that menu, at every profile.
- **Modeling:** the condition `hIIA` is the named `def` `IIAChoice`; the conclusion is written
  inline, at the reading its row discloses; declaration docstrings in
  `book/lean/Rubinstein/Lecture09/ChoiceArrow.lean`.
- **Precedent keys** (`_precedents.md`): `P-3` — the `hX`, `hfin` and `hIIA` rows, recorded
  in that key's citing column and filed under no key while it stands `⟨unset⟩`; `P-61` — the
  conclusion row, under that key's closing clause (5): this target's added conditions do not
  make the readings the record names one predicate, so the rendering is an election, disclosed
  in `_format.md`'s electing shape.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| the standing `X` (printed p. 129), as `L09-C3(DJL)`'s *[standing, printed p. 129]* row for `X` transcribes it | `{X : Type*}`, no typeclass | FAITHFUL | box 1 — the printed standing datum, rendered as `L09-D1` renders it |
| the standing `N` (printed p. 129), as `L09-C3(DJL)`'s *[standing, printed p. 129]* row for `N` transcribes it | `{N : Type*}` + `[Finite N]` | FAITHFUL | box 1 — the printed standing datum, a finite set of individuals, rendered as `L09-D1` renders it: `Finite`, not `Fintype` |
| — (the passage prints no domain, as `L09-C3(DJL)`'s *[printed p. 134] the object `Ch`* row records) | `{ctx : Context X}`, a free parameter | LEAN-ONLY | box 2 — without the binder the statement does not elaborate, `ChoiceFunction` being indexed by a `Context X`. The binder is quantified universally; the condition `hfin` places on the context is classified on its own row below |
| **[D1]** printed p. 134: *"Dutta, Jackson, and Le Breton (2001) show that only dictatorships satisfy both unanimity and invariance to the procedure."* — its object `Ch`, as `L09-C3(DJL)`'s *[printed p. 134] the object `Ch`* row transcribes it | `(Ch : Profile X N → ChoiceFunction ctx)` | FAITHFUL | box 1 — [D1]'s object, rendered `Profile X N → ChoiceFunction ctx` as `L09-C3` renders it |
| — | `(hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c)` | BOOK-ISSUE | box 3 — [D1] carries no cardinality condition (`L09-C3(DJL)`'s *no further hypothesis printed* row). Deleting `hX` makes the registered statement false: at `X := Fin 2` and `N := Fin 3`, on `fullContext (Fin 2)`, where `hfin` holds, the map `aux_djl_switchCh` (`RelatedIssuesRefutationsDJL.lean`) satisfies `Unanimity`, `InvariantToProcedure` and `IIAChoice`, and no individual's ordering ranks its pick from every menu best in that menu at every profile. Paired book-literal record: `L09-C3(DJL)`. `P-3`'s situation, recorded in that key's citing column and filed under no key |
| — | `(hfin : ∀ A : Set X, A.Nonempty → A.Finite → A ∈ ctx.domain)` | BOOK-ISSUE | box 3 — [D1] carries no condition on the domain of the choice functions `Ch` assigns, which `L09-C3(DJL)`'s *[printed p. 134] the object `Ch`* row records as left unspecified by the book. Deleting `hfin` makes the registered statement false: at `X := Fin 3` and `N := Fin 2`, where `hX` holds, on the context whose one admissible menu is `{0, 1}`, the map picking `1` from it when both individuals rank `1` strictly above `0`, and `0` otherwise, satisfies `Unanimity`, `InvariantToProcedure` and `IIAChoice`, and no individual's ordering ranks its pick best in that menu at every profile. Paired book-literal record: `L09-C3(DJL)`. `P-3`'s situation, recorded in that key's citing column and filed under no key |
| [D1] — its hypothesis unanimity | `(hU : Unanimity Ch)` | FAITHFUL | box 1 — `L09-C3`'s `Unanimity` reused unchanged. **Inherited election, disclosed:** electing entry `L09-C3`, its `Def Unanimity` row whose Lean cell is `∀ (A : Set X) (x y : X), x ∈ A → y ∈ A`; gate artifact: the tracked `ledger/audit-log/Lecture09.md` entry `2026-07-11 — audit of L09-C3` |
| [D1] — its hypothesis invariance to the procedure | `(hI : InvariantToProcedure Ch)` | FAITHFUL | box 1 — `L09-C3`'s `InvariantToProcedure` reused unchanged. **Inherited election, disclosed:** electing entry `L09-C3`, its `Def InvariantToProcedure` row whose Lean cell renders it as `∀ p, (Ch p).SatisfiesPathIndependence`; gate artifact: the tracked `ledger/audit-log/Lecture09.md` entry `2026-07-11 — audit of L09-C3` |
| — | `(hIIA : IIAChoice Ch)`, where `IIAChoice Ch` is `∀ (p p' : Profile X N) (A : Set X) (hA : A ∈ ctx.domain), (∀ (i : N) (x y : X), x ∈ A → y ∈ A → ((p i).toWeakPreference.Strict x y ↔ (p' i).toWeakPreference.Strict x y)) → (Ch p).choose A hA = (Ch p').choose A hA` | BOOK-ISSUE | box 3 — [D1] carries no independence condition on `Ch` (`L09-C3(DJL)`'s *no further hypothesis printed* row), and this condition is not printed: it is ours. Deleting `hIIA` makes the registered statement false: at `X := Fin 3` and `N := Fin 2`, on `fullContext (Fin 3)`, where `hX` and `hfin` hold, the map picking from each menu its best element by individual `0`'s ordering when that ordering ranks `0` first, and by individual `1`'s ordering otherwise, satisfies `Unanimity` and `InvariantToProcedure`, and no individual's ordering ranks its pick from every menu best in that menu at every profile. Paired book-literal record: `L09-C3(DJL)`. `P-3`'s situation, recorded in that key's citing column and filed under no key |
| — (conclusion) — [D1] — its conclusion term | `∃ d : N, ∀ (p : Profile X N) (A : Set X) (hA : A ∈ ctx.domain), (p d).toWeakPreference.IsBestIn A ((Ch p).choose A hA)` | FAITHFUL | box 1 — [D1] read one-way as `L09-C3(DJL)`'s Statement reads it; `WeakPreference.IsBestIn` (`L03-D3`'s supporting def) reused unchanged. `P-61` clause (5) does not reach this row: under this target's added conditions the readings `L09-C3(DJL)` names are not one predicate (the instance below). **Election, disclosed — the reading of [D1]'s conclusion term at this object type.** [D1]'s conclusion term determines no predicate at this object type, as `L09-C3(DJL)`'s *What the printed sentence leaves open* bullet records, and it is rendered at item (R1) of that record's *Candidate repair* bullet — one fixed individual `d` such that, at every profile, the pick from every admissible menu is a best element of that menu by `d`'s ordering — the `DictatorialCh` the owner's adoption names (`ledger/STATUS.md`, block *OWNER ruling (2026-07-21) — all three companions ADOPTED*, item (3)). **Gate artifact:** finding **F8** of the `2026-10-18 — AUDIT-VERDICT of L09-C3(DJL)-companion (Rubinstein.Lecture09.choice_arrow)` entry of `ledger/audit-log/Lecture09.md`, landed in commit `43ba2ced`. The reading at comparison set `Set.univ`, which item (R1) sets this one against, is not equivalent to this one: at `X := Fin 3` and `N := Fin 1`, on `fullContext (Fin 3)`, where every hypothesis of the registered statement holds, the map picking the individual's best element of each menu meets this reading, and at a profile whose one ordering ranks `1` first its pick `0` from the menu `{0}` is not best in all of `X`. The D–J–L "dictator for large elections", which the closing paragraph of that record's *Candidate repair* bullet sets against this one, is not equivalent to this one: at `X := Fin 4` and `N := Fin 1`, on `fullContext (Fin 4)`, the map picking the individual's best element from every menu of at least three alternatives — all of `X` and each menu missing one alternative among them — and from every smaller menu the best element by one fixed ordering fails this reading: at a profile whose one ordering ranks first the element of `{0, 1}` that the fixed ordering does not pick, its pick from `{0, 1}` is not best in that menu. This map does not satisfy `Unanimity`. |

- **Instances:** `[Finite N]` — the printed type's only `[…]` binder. Printed type: `@Rubinstein.Lecture09.choice_arrow : ∀ {X : Type u_1} {N : Type u_2} [Finite N] {ctx : Rubinstein.Lecture03.Context X} (Ch : Rubinstein.Lecture09.Profile X N → Rubinstein.Lecture03.ChoiceFunction ctx), (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c) → (∀ (A : Set X), A.Nonempty → A.Finite → A ∈ ctx.domain) → Rubinstein.Lecture09.Unanimity Ch → Rubinstein.Lecture09.InvariantToProcedure Ch → Rubinstein.Lecture09.IIAChoice Ch → ∃ d, ∀ (p : Rubinstein.Lecture09.Profile X N) (A : Set X) (hA : A ∈ ctx.domain), (p d).IsBestIn A ((Ch p).choose A hA)`.
- **Laundering:** none — `hX`, `hfin` and `hIIA` are conditions the caller supplies,
  `Unanimity` and `InvariantToProcedure` are [D1]'s printed hypotheses, and the dictatorship
  is the conclusion.
- **Verdict:** three **BOOK-ISSUE** rows — `hX`, `hfin` and `hIIA`, each paired with the
  book-literal record `L09-C3(DJL)`; one **LEAN-ONLY** row — the `{ctx : Context X}` binder;
  every other row **FAITHFUL**, the conclusion row's reading an
  **election, disclosed** in that row; no DRIFT, no `OUR-ANSWER`.

---
