# book-reference — Lecture 01 (Preferences)

Faithfulness ledger for Lecture 01. **Format spec + example entry live in
[`_format.md`](_format.md).** Every entry keeps its per-hypothesis
FAITHFUL / LEAN-ONLY / OUR-ANSWER / BOOK-ISSUE / DRIFT table (`OUR-ANSWER` only on an
authored deliverable, per `_format.md`). When working an item, read `_format.md` + `_precedents.md` +
this file only.

---
### `L01-D1` — `Rubinstein.Lecture01.Preferences` (with `Rubinstein.Lecture01.PrefValue`)

- **Book:** Lecture 1, p. 3, Definition 1 (PDF p. 13). · **Type:** Definition. ·
  **Statement:** *preferences on `X`* are a questionnaire-answer
  function `f` assigning to each pair of **distinct** elements one of `x ≻ y`, `y ≻ x`,
  `I`, subject to No-order-effect (`f(x,y)=f(y,x)`) and two transitivity clauses
  (strict→strict, `I`→`I`) over distinct triples.
- **Modeling:** *semantic-winner* codomain `PrefValue X` (`prefers a` / `indiff`) renders
  the book's three values, making "No order effect" literal equality `f x y = f y x`; the
  rejected slot-code alternative and why are in the file docstring (§ "Encoding decision").
  `PrefValue` is a first-class native type (CLAUDE.md §2.2); Mathlib has no equivalent.

| Book hypothesis / datum | Lean rendering | Status | Reason |
|---|---|---|---|
| `X` a set, no structure | `(X : Type*)`, no typeclass | FAITHFUL | book imposes nothing on `X`; we add nothing |
| `f` assigns each distinct pair one of three values | field `f : X → X → PrefValue X` | FAITHFUL | the questionnaire-answer function (semantic-winner encoding) |
| legal answer: one of `x≻y`, `y≻x`, `I` per distinct pair | field `legal : ∀ x y, x ≠ y → f x y = prefers x ∨ f x y = prefers y ∨ f x y = indiff` | FAITHFUL | confines the named winner to one of the two alternatives; `≠` keeps the domain distinct |
| domain = distinct pairs; diagonal undefined | every field quantified with `≠` side conditions; **no** law on `x = x` | FAITHFUL | book defines `f` only on distinct elements; diagonal left unconstrained (not invented as `indiff`) |
| No order effect: `f(x,y)=f(y,x)` | field `no_order_effect : ∀ x y, x ≠ y → f x y = f y x` | FAITHFUL | literal equality under the semantic-winner encoding |
| Transitivity (strict): `f(x,y)=x≻y ∧ f(y,z)=y≻z → f(x,z)=x≻z` | field `trans_pref : ∀ x y z, x≠y → y≠z → x≠z → f x y = prefers x → f y z = prefers y → f x z = prefers x` | FAITHFUL | direct transcription; one-way implication |
| Transitivity (indiff): `f(x,y)=I ∧ f(y,z)=I → f(x,z)=I` | field `trans_indiff : ∀ x y z, x≠y → y≠z → x≠z → f x y = indiff → f y z = indiff → f x z = indiff` | FAITHFUL | direct transcription; mixed cases deliberately **not** constrained (book imposes none) |

- **Instances:** none. (`PrefValue` carries no `deriving`; no instance on `X`.)
- **Laundering:** none — all four laws are the book's defining conditions (caller-supplied
  data). The mixed-transitivity facts the book *derives* later are deliberately not fields.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT.

---

### `L01-C1` — `Rubinstein.Lecture01.Preferences.strict_trans_indiff`

- **Book:** Lecture 1, p. 5 (PDF p. 15), *"Did we require too little?"*; unnumbered
  **Claim** (the first of the two consistency properties; the second is `L01-C2`). ·
  **Type:** Claim (one obligation). · **Statement:** for
  any Definition-1 preferences `f`, if `f(x,y)=x≻y` and `f(y,z)=I` then `f(x,z)=x≻z`.
- **Modeling:** reuses the `L01-D1` framework verbatim (the `f`-world, not Definition 2's
  `≽`); no new judgment call. Symbol map as in `L01-D1`.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `X` a set, no structure | `{X : Type*}`, no typeclass | FAITHFUL | book imposes nothing; nonemptiness not assumed, not added |
| `f` a Definition-1 preference (standing setup) | `(p : Preferences X)` | FAITHFUL | the object the claim is about (dependency `L01-D1`); caller-supplied data |
| `x, y, z` range over `X` | `(x y z : X)` | FAITHFUL | the quantified triple |
| `x ≠ y` (distinct-pairs domain) | `(hxy : x ≠ y)` | FAITHFUL | well-definedness side condition (also entailed by `hpref`; kept explicit for visibility) |
| `y ≠ z` | `(hyz : y ≠ z)` | FAITHFUL | well-definedness; `f(y,z)=I` does not itself force `y ≠ z` |
| `x ≠ z` | `(hxz : x ≠ z)` | FAITHFUL | well-definedness for the conclusion's pair |
| `f(x,y)=x≻y` | `(hpref : p.f x y = PrefValue.prefers x)` | FAITHFUL | first antecedent |
| `f(y,z)=I` | `(hindiff : p.f y z = PrefValue.indiff)` | FAITHFUL | second antecedent |
| — (conclusion) — `f(x,z)=x≻z` | `p.f x z = PrefValue.prefers x` | FAITHFUL | the conclusion (to be proven), not a premise |

- **Instances:** none.
- **Laundering:** none — the conclusion sits in the conclusion; all rows are external
  inputs (carrier, preference, triple, three distinctness side conditions, two antecedents).
  Distinctness is the minimal Definition-1 domain, mirroring the `Preferences` fields'
  own `≠` conditions — not over-strengthening (extractor pairwise-distinctness flag,
  resolved FAITHFUL, not DRIFT).
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT.

---

### `L01-C2` — `Rubinstein.Lecture01.Preferences.indiff_trans_strict`

- **Book:** Lecture 1, p. 5 (PDF p. 15), *"Did we require too little?"*; unnumbered
  **Claim** introduced by "Similarly, …" (the second consistency property; companion of
  `L01-C1`). · **Type:** Claim (one obligation). ·
  **Statement (verbatim):** *"for any preferences `f`, if `f(x,y)=I` and `f(y,z)=y≻z`,
  then `f(x,z)=x≻z`."*
- **Modeling:** reuses the `L01-D1` framework verbatim (the `f`-world; extractor Flag D
  resolved); no new judgment call. Symbol map as in `L01-D1`.

| Book hypothesis / datum | Lean hypothesis | Status | Reason |
|---|---|---|---|
| `X` a set, no structure | `{X : Type*}`, no typeclass | FAITHFUL | book imposes nothing; nonemptiness not assumed, not added (extractor Flag B) |
| `f` a Definition-1 preference (standing setup) | `(p : Preferences X)` | FAITHFUL | the object the claim is about (dependency `L01-D1`); caller-supplied data |
| `x, y, z` range over `X` | `(x y z : X)` | FAITHFUL | the quantified triple |
| `x ≠ y` (distinct-pairs domain) | `(hxy : x ≠ y)` | FAITHFUL | well-definedness (already entailed by `hindiff`; kept explicit for visibility) |
| `y ≠ z` | `(hyz : y ≠ z)` | FAITHFUL | well-definedness (already entailed by `hpref`) |
| `x ≠ z` | `(hxz : x ≠ z)` | FAITHFUL | well-definedness for the conclusion's pair; the genuinely extra one — neither antecedent forces it (extractor Flag A) |
| `f(x,y)=I` | `(hindiff : p.f x y = PrefValue.indiff)` | FAITHFUL | first antecedent |
| `f(y,z)=y≻z` | `(hpref : p.f y z = PrefValue.prefers y)` | FAITHFUL | second antecedent |
| — (conclusion) — `f(x,z)=x≻z` | `p.f x z = PrefValue.prefers x` | FAITHFUL | the conclusion (to be proven), not a premise |

- **Instances:** none.
- **Laundering:** none — conclusion in the conclusion; all rows external inputs.
  Distinctness is the minimal Definition-1 domain, mirroring `L01-C1` — not
  over-strengthening (extractor Flag A, resolved FAITHFUL, not DRIFT).
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT.

---

### `L01-D2` — `Rubinstein.Lecture01.WeakPreference`

- **Book:** Lecture 1, p. 6, Definition 2 (PDF p. 16). · **Type:** Definition. ·
  **Statement:** a binary relation `≿` on `X` is *preferences on `X`* iff
  reflexive (`∀ x, x ≿ x`), complete on distinct pairs (`x ≠ y → x ≿ y ∨ y ≿ x`), and
  transitive (`∀ x y z, x ≿ y ∧ y ≿ z → x ≿ z`).
- **Modeling:** keep the book's literal three-condition shape — reflexivity *separate*,
  completeness on *distinct* pairs — rather than reuse Mathlib `Std.Total` (all-pairs
  totality, implies reflexivity) or `IsLinearOrder` (bundles antisymmetry the book does
  not assume); equivalent in total effect but not the same conditions (CLAUDE.md §6.1,
  extractor Flag 1). Full rationale in the file docstring (§ "Modeling decision").
  `WeakPreference` is a first-class native structure reusing no order typeclass.

| Book hypothesis / datum | Lean rendering | Status | Reason |
|---|---|---|---|
| `X` a set, no structure | `(X : Type*)`, no typeclass | FAITHFUL | book imposes nothing; nonemptiness not assumed, not added (extractor Flag 4) |
| `≿` a binary relation on `X` | field `rel : X → X → Prop` | FAITHFUL | the weak "at least as preferred as" relation `≿` (not strict `≻` / indiff `∼`; extractor Flag 5) |
| Reflexivity: `∀ x, x ≿ x` | field `refl : ∀ x, rel x x` | FAITHFUL | kept as a separate condition, exactly as the book lists it |
| Completeness on distinct pairs: `∀ x y, x ≠ y → x ≿ y ∨ y ≿ x` | field `complete : ∀ x y, x ≠ y → rel x y ∨ rel y x` | FAITHFUL | `x ≠ y` restriction preserved (extractor Flag 1) — not broadened to `Std.Total`; "or" inclusive (Flag 2) |
| Transitivity: `∀ x y z, x ≿ y ∧ y ≿ z → x ≿ z` | field `trans : ∀ x y z, rel x y → rel y z → rel x z` | FAITHFUL | no distinctness restriction added (extractor Flag 3: book states it for all triples) |

- **Instances:** none. (In particular no `Preorder`/`LinearOrder`/`IsTotal`, which would
  bundle conditions in a shape differing from the book's three explicit ones.)
- **Laundering:** Definition, no conclusion to launder; all three laws are the book's
  defining conditions. Strict `≻`, indifference `∼`, and the equivalence with Definition 1
  are *later* derived notions, deliberately not part of this structure.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT.

---

### `L01-T1` — `Rubinstein.Lecture01.Translation` (equivalence of the two definitions)

- **Lean names** (one Theorem, rendered as `def`s + named lemmas):
  `translationRel` (helper `def`); `Translation` (forward map `def`);
  `translationRel_refl` / `_complete` / `_trans` (codomain-correctness obligations);
  `Translation_injOn_distinct` (one-to-one); `Translation_surjective` (onto);
  `Translation_prefers_iff` / `_indiff_iff` (interpretation-preserving, Table 1.1).
- **Book:** Lecture 1, pp. 7–9 (PDF pp. 17–19), *"The Equivalence of the Two
  Definitions,"* around Table 1.1 (p. 8); unnumbered **Theorem**. · **Type:** Theorem
  (`def`s + seven named obligations). · **Statement:** the map
  `Translation` (sending each Definition-1 `f` to `≿` with, for distinct `x,y`, `x ≿ y` iff
  `f(x,y) ∈ {x≻y, I}`, and `x ≿ x` by convention) is a one-to-one correspondence between
  Definition-1 and Definition-2 preferences and preserves the interpretation of responses.
- **Modeling:** the two sides have **different carriers** (Definition-1 `f` is off-diagonal
  only; the total Lean `f x x` is unconstrained junk), so a literal `Preferences X ≃
  WeakPreference X` (Mathlib `Equiv`) is **false** (round-trip forgets the diagonal) and is
  **rejected**. The bijection is rendered as the book states/proves it on the off-diagonal
  carrier: codomain-correctness + one-to-one (on distinct pairs) + onto. Full rationale in
  the file docstring (§ "carrier-mismatch decision"); this is the item's one substantive
  judgment call, reviewed and passed at gate (a).

| Book hypothesis / datum | Lean rendering | Status | Reason |
|---|---|---|---|
| `X` a set, no structure | `{X : Type*}`, no typeclass (every `def`/lemma) | FAITHFUL | book imposes nothing; empty/singleton edge cases left as the book leaves them (extractor H0, flag 8) |
| a Definition-1 preference `f` | `(p : Preferences X)` (dependency `L01-D1`) | FAITHFUL | the input the map acts on (bundles H1–H4) |
| a Definition-2 preference `≿` | `(w : WeakPreference X)` (dependency `L01-D2`) | FAITHFUL | the target object (bundles H5–H7) |
| `Translation` reads Table 1.1: distinct `x,y`, `x ≿ y` iff `f(x,y) ∈ {x≻y, I}`; `x ≿ x` by convention | `def translationRel p x y := x = y ∨ p.f x y = prefers x ∨ p.f x y = indiff`; `def Translation p : WeakPreference X` with `rel := translationRel p` | FAITHFUL | direct transcription of Table 1.1; `x = y` disjunct is the standing convention `R(x,x)=`Yes (H0′) |
| codomain correctness: `Translation(f)` is a Definition-2 preference | `translationRel_refl` / `_complete` (uses `x ≠ y`) / `_trans` (named top-level lemmas); legality/well-definedness from `p`'s `legal` + `no_order_effect` | FAITHFUL | the book's "first verify `Translation(f)` is a preference" (part 1) — derived, not assumed |
| one-to-one: different `Q`-responses differ on some `Q(x,y)` | `theorem Translation_injOn_distinct (p₁ p₂) (h : Translation p₁ = Translation p₂) : ∀ x y, x ≠ y → p₁.f x y = p₂.f x y` | FAITHFUL | the book's exact injectivity, on **distinct pairs**; no claim about the unused diagonal (part 2 / flag 2) |
| onto: every Definition-2 preference is in the range | `theorem Translation_surjective (w) : ∃ p : Preferences X, Translation p = w` | FAITHFUL | the book's surjectivity; witness's reverse reading uses completeness (H6) inside the proof, not a hypothesis (part 3 / flag 7) |
| interpretation (strict): `f(x,y)=x≻y` ↔ `x ≿ y ∧ ¬ y ≿ x` | `theorem Translation_prefers_iff (p) (x y) (h : x ≠ y) : p.f x y = prefers x ↔ ((Translation p).rel x y ∧ ¬ (Translation p).rel y x)` | FAITHFUL | the table read back (part 4), not a new axiom |
| interpretation (indiff): `f(x,y)=I` ↔ `x ≿ y ∧ y ≿ x` | `theorem Translation_indiff_iff (p) (x y) (h : x ≠ y) : p.f x y = indiff ↔ ((Translation p).rel x y ∧ (Translation p).rel y x)` | FAITHFUL | the table read back (part 4), not a new axiom |

- **Instances:** none on any `def`/lemma. (No `[DecidableRel _]`: the surjectivity
  witness decides `≿` classically **inside the proof**, not as an instance on `X`.) The
  `x ≠ y` side conditions on `_complete`, `_injOn_distinct`, `_prefers_iff`, `_indiff_iff`
  restrict to the distinct-pairs carrier the book uses, not added strengthenings.
- **Laundering:** none — the three codomain-correctness facts, injectivity, surjectivity,
  and the two interpretation lemmas are all **conclusions** on named top-level lemmas,
  derived from `p`/`w`'s laws, never assumed. The codomain-correctness lemmas are split out
  (not buried inside the `Translation` `def`, §2.7). Carrier-mismatch (extractor flag 2)
  resolved by stating one-to-one on distinct pairs — not shipping a false `Equiv`, not
  pinning `L01-D1`'s diagonal; both alternatives would be DRIFT.
- **Verdict:** all FAITHFUL; no LEAN-ONLY, no DRIFT.

---

