/-
Lecture 3 — Choice · Extended choice functions (default / status-quo bias).

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition).

This file formalizes Lecture 3's **extended-choice / default-bias** sub-topic
(§ "Modeling Choice Procedures", printed pp. 38–39, PDF pp. 48–49), which enriches
a choice problem to carry not only the set of available alternatives but also a
*default* option:

* **page 38 (PDF p. 48), § "Modeling Choice Procedures"** — the *extended choice
  function* `c`: a single-valued selector defined on every pair `(A, a)` with
  `A ⊆ X` and `a ∈ A` (`a` the default drawn from `A`), with `c(A, a) ∈ A`
  (`ExtendedChoiceFunction`).
* **page 39 (PDF p. 49), § "Modeling Choice Procedures", example 6 "Default bias"**
  — the *default-bias procedure* `DBP_{u,β}`: the extended choice function built from
  a utility `u : X → ℝ` and a non-negative bias function `β : X → ℝ`, selecting the
  unique strict `u`-maximizer of `A − {a}` when it strictly beats the boosted default
  `u(a) + β(a)`, and the default `a` otherwise (`defaultBiasProcedure`, via the
  selection predicate `IsDBPChoice`).

Further items of this sub-topic (the other choice-procedure examples, the WA / DT
axioms on extended choice functions, and the default-bias characterization
Proposition) are added to this same concept file as they are formalized (one
concept per file, CLAUDE.md §2.3).

This is a *sibling* of the ordinary choice function of `Choice.lean`, not a
dependency of it: an extended choice function adds a default `a` to each problem
and does **not** formally reference the ordinary `ChoiceFunction` / `Context`. So
this file does not import `Choice.lean`.

Import narrowly (CLAUDE.md §3.4): `Set X` with set membership and difference
(`Mathlib.Data.Set.Basic`), the real-valued utility / bias `X → ℝ` with its
order and addition (`Mathlib.Data.Real.Basic`), and the `Finite` typeclass
(`Mathlib.Data.Finite.Defs`) for the finite-`X` half of the default-bias
characterization Proposition.

The representation direction of that Proposition (`⇒`, finite `X`) builds a
strict relation on `X × Bool`, extends it to a complete linear order, and reads
off a utility representing it. That step draws on cross-lecture machinery,
imported here — dependencies run one way (none of these files depends on
Lecture 3), so the import graph stays acyclic (CLAUDE.md §3.3):
* the order-extension results (`exists_completeOrdering_extension_general`,
  `IsAcyclic`, `RelExtends`, `IsCompleteOrdering`) from
  `Rubinstein.Lecture01.OrderExtension`;
* the finite utility representation (`WeakPreference.exists_natValued_representation`,
  `Represents`) from `Rubinstein.Lecture02.Utility`;
* the `Finite (X × Bool)` product instance from `Mathlib.Data.Finite.Prod`
  (`Mathlib.Data.Finite.Defs` supplies only `Finite Bool`, not the product).
-/

import Mathlib.Data.Set.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finite.Prod
import Rubinstein.Lecture01.OrderExtension
import Rubinstein.Lecture02.Utility

namespace Rubinstein.Lecture03

/-!
## The extended choice function `c` (Lecture 3, p. 38 — § "Modeling Choice Procedures")

*"We wish to enrich the concept of a choice problem to include not only the set of
alternatives but also a default option. The statement `c(A, a) = b` means that when
facing the choice problem `A` when the default alternative is `a` the decision maker
chooses `b`. … Let `X` be a finite set of alternatives. Define an extended choice
function to be a function that assigns a unique element in `A` to every pair `(A, a)`
where `A ⊆ X` and `a ∈ A`."*

This is a *definition* — it fixes data (a selector), with no proposition to prove.
An extended choice function is the default-aware analogue of the ordinary choice
function: each problem carries a distinguished **default** `a ∈ A` (thought to boost
its alternative — *status-quo bias*), and `c(A, a)` is the element chosen from `A`
given that default.

### Modeling decisions

**Grand set as the type parameter.** As throughout Lecture 3, the grand set `X` is
the *type parameter* `ExtendedChoiceFunction X`, and `A ⊆ X` is rendered by
`A : Set X` (a subset of the type `X` is automatically `⊆ X`, so "A ⊆ X" needs no
separate hypothesis).

**Domain = every pair `(A, a)` with `a ∈ A` — no restricted domain `D`.** Unlike the
ordinary `ChoiceFunction`, which is defined only on a *restricted* admissible domain
`D` of a `Context (X, D)` (`Choice.lean`, L03-D2), the book defines an extended
choice function on **every** pair `(A, a)` with `A ⊆ X` and `a ∈ A` ("assigns … to
every pair `(A, a)`"). So there is no `Context`/`domain` here: the selector `choose`
is *total* on the collection of all such pairs. Reusing a restricted `Context` would
narrow the definition the book states — a silent strengthening (CLAUDE.md §2.5) — so
none is imposed.

**Total, single-valued, valued in `A`.** The book's "a function that assigns a
**unique** element **in `A`** to **every** pair `(A, a)`" is rendered by a dependent
selector `choose : (A : Set X) → (a : X) → a ∈ A → X` (total on every pair `(A, a)`
with `a ∈ A`; single-valued because it is an ordinary function) subject to the one
defining condition `choose A a ha ∈ A` (`choose_mem`). The membership witness
`ha : a ∈ A` is a `Prop`, so by proof irrelevance `choose A a ha` depends only on the
pair `(A, a)`, matching the book's `c(A, a)`.

**"unique element" = single-valued, not "the optimum".** As with the ordinary choice
function, "unique" means `c` returns one *definite* element of `A` (a genuine
selection, not "either `a` or `b`"), **not** that `A` has a unique element with a
special (e.g. `≽`-maximal) property. No preference relation, utility, or bias appears
in the bare definition — the specific procedures (default bias `DBPu,β`, Buridan's
donkey, …) are later, separate constructions of *particular* extended choice
functions, not part of this definition.

**Default `a` is always an actual member of `A`.** The default is a genuine element
`a ∈ A`; there is no "no-default" / null marker, and `a ∈ A` already forces `A`
nonempty, so nonemptiness is not a separate condition.

**Finiteness deliberately NOT imposed here.** The book's section setup states "Let `X`
be a finite set of alternatives", but the *bare definition* of an extended choice
function uses finiteness nowhere — it is a pure selector on pairs `(A, a)`, and
`choose A a ha ∈ A` is satisfiable for any `X` (`a` itself works). Attaching
`[Finite X]` / `[Fintype X]` to the definition would make every downstream notion
built on it (the choice-procedure examples, the WA / DT axioms) carry finiteness even
where the mathematics does not use it, hiding *where* finiteness is genuinely
load-bearing. So `X : Type*` carries **no** typeclass here (matching the rest of
Lecture 3, where finiteness/richness/closure conditions are attached per item exactly
where the book's argument uses them). Finiteness is honored where the book's
mathematics actually needs it — the default-bias characterization Proposition (later
in this sub-topic), which will carry `[Finite X]` / `[Fintype X]` explicitly. Keeping
the definition finiteness-free is a faithful *generalization* of the definitional
content (the book's finite-`X` extended choice functions are exactly its `[Finite X]`
special case), not a dropped premise: a Definition has no conclusion to weaken. This
modeling call is flagged for the faithfulness checkpoint.
-/

/-- An **extended choice function** `c` on the grand set `X` (Lecture 3, p. 38 —
§ "Modeling Choice Procedures"). It enriches a choice problem with a *default* option:
to **every** pair `(A, a)` with `A ⊆ X` (i.e. `A : Set X`) and `a ∈ A` — `A` the
available alternatives, `a` the default drawn from `A` — it assigns a single element
`choose A a ha : X`, the book's `c(A, a)`, subject to the one defining condition
`choose A a ha ∈ A`. The reading `c(A, a) = b` is "faced with available set `A` and
default `a`, the decision maker chooses `b`".

It is the default-aware sibling of the ordinary `ChoiceFunction` (`Choice.lean`,
L03-D2): the selector is **total on every pair** `(A, a)` with `a ∈ A` (there is no
restricted domain `D`), single-valued, and returns a definite member of `A`. No
preference relation, utility, bias, or typeclass on `X` is involved — those enter
only in the *particular* extended choice functions built later (default bias, …).
`a ∈ A` forces `A` nonempty (no separate condition, no null-default marker). `X`
carries no finiteness instance; see the section docstring for that modeling
decision. -/
structure ExtendedChoiceFunction (X : Type*) where
  /-- The selection map: to every pair `(A, a)` with `a ∈ A` (default `a`, membership
  witness `ha`) it assigns the chosen element `choose A a ha` of `X` — the book's
  `c(A, a)`. Total on all such pairs and single-valued; by proof irrelevance on
  `ha : a ∈ A` it depends only on the pair `(A, a)`. -/
  choose : (A : Set X) → (a : X) → a ∈ A → X
  /-- The defining condition: the chosen element belongs to the available set it is
  chosen from — `c(A, a) ∈ A`. -/
  choose_mem : ∀ (A : Set X) (a : X) (ha : a ∈ A), choose A a ha ∈ A

variable {X : Type*}

/-!
## The default-bias procedure `DBP_{u,β}` (Lecture 3, p. 39 — § "Modeling Choice Proc.", ex. 6)

*"Default bias: The decision maker is characterized by a utility function `u` and a
'bias function' `β`, which assigns a non-negative number to each alternative. The
function `u` is interpreted as representing the 'true' preferences. The number `β(x)`
is interpreted as the bonus attached to `x` when it is the default alternative. Given an
extended choice problem `(A, a)`, the choice procedure, denoted by `DBP_{u,β}`, is as
follows:*

    DBP_{u,β}(A, a) =
      x ∈ A − {a}   if  u(x) > u(a) + β(a)  and  u(x) > u(y)  for any y ∈ A − {a, x}
      a             if  u(a) + β(a) ≥ u(x),  ∀ x ∈ A − {a}"

`DBP_{u,β}` is the sixth example of an *extended choice function* (`ExtendedChoiceFunction`
above): from a utility `u : X → ℝ` and a non-negative bias `β : X → ℝ` it selects, for
each extended choice problem `(A, a)`,

* the **unique strict `u`-maximizer** `x` of the non-default alternatives `A − {a}` —
  provided its utility *strictly* beats the boosted default, `u(x) > u(a) + β(a)`; or
* the **default `a`** — when the boosted default is at least as high as every non-default
  alternative, `u(a) + β(a) ≥ u(x)` for all `x ∈ A − {a}`.

The strict / weak asymmetry (`>` to choose a non-default, `≥` to keep the default) is the
**default-favoring tie-break**: when the best non-default merely ties the boosted default,
the default is kept. It is preserved exactly.

### Modeling decisions

**The selection rule is a predicate `IsDBPChoice`, mirroring `IsSatisficingChoice`.** The
book's two-branch rule is transcribed literally into `IsDBPChoice u β A a c` ("`c` is the
DBP-choice from `(A, a)`"), preserving the `>` (non-default) / `≥` (default) glyphs
exactly. `A − {a}` is the set difference `A \ {a}`; the book's `y ∈ A − {a, x}` is rendered
`y ∈ A \ {a}` with `y ≠ c`, which is exactly `y ∈ A − {a, c}`.

**Well-definedness carried by `hwd` — NOT by injectivity of `u`, NOT by finiteness.** The
book presents `DBP_{u,β}` *as* an extended choice function (total, single-valued, valued in
`A`), but the two branches, though mutually exclusive, are **not jointly exhaustive**: if
the `u`-maximum over `A − {a}` is attained by *two or more tied* alternatives and *strictly
exceeds* `u(a) + β(a)`, the non-default branch fails (no *unique* strict maximizer) and the
default branch fails (some `u(x) > u(a) + β(a)`), so the rule selects nothing. For
`DBP_{u,β}` to be a genuine extended choice function this gap must be excluded. It is
carried by the well-definedness hypothesis `hwd : ∀ A a, a ∈ A → ∃! c, IsDBPChoice u β A a c`
— a genuine external side condition on `(u, β)`, exactly the device used for the rational
choice function `C≽` (L03-D3) and the satisficing choice function `C_{v,v*,O}` (L03-D6). Its
**existence** part is the genuine content (it fails precisely in the tied-maximizers-above-
default case, and for an infinite `A` on which `u` attains no maximum over `A − {a}`); its
**uniqueness** part demands nothing extra of the caller — the strict inequalities already
force at most one DBP-choice (two strict maximizers would each strictly exceed the other; a
default choice and a non-default choice contradict the `<` / `≤` split) — so `∃!` is
equivalent to `∃` here and merely makes `DBP_{u,β}(A, a)` *the* element the book's definite
article names.

Two heavier alternatives are **deliberately rejected as unfaithful strengthenings**
(CLAUDE.md §2.5, §7 red lines 4–6):

* requiring `u` **injective** (strict "true" preferences) would rule out the tie gap, but
  injectivity excludes *every* utility with ties — far more than the gap needs (a tie
  *below* the boosted default is harmless) — a genuine over-restriction of the `(u, β)`
  class the book states no such condition on;
* imposing `[Finite X]` / `[Fintype X]` would secure existence of the maximum but not its
  uniqueness (ties survive on a finite set), and is a carrier typeclass the bare definition
  does not need. It is kept **out** here, exactly as the parent `ExtendedChoiceFunction`
  keeps finiteness out, to be honored later where the characterization Proposition's
  mathematics genuinely uses it.

`hwd` is the minimal, precise, precedented condition, faithful to the book's own implicit
"`DBP_{u,β}` is an extended choice function" presumption.

**`β` is a non-negative bias function.** The book's "bias function `β`, which assigns a
non-negative number to each alternative" is `β : X → ℝ` together with `_hβ : ∀ x, 0 ≤ β x`.
`β` is a *function* (each default `a` contributes its own bonus `β(a)`), not a scalar. `_hβ`
is the book's defining constraint on `β` (what makes it a *bias*); it is a genuine book
datum, carried in the signature though the bare selector construction (which reads only
`hwd`) does not reference it — exactly as `satisficingChoiceFunction` carries the
unused-in-body ordering axioms `_hO` — hence the leading underscore.

The construction reads off the (unique) DBP-choice via classical choice, so it is
`noncomputable` — a proof-internal use of `Classical.choice`, **not** a typeclass on `X`.
-/

/-- **The DBP-choice from `(A, a)`** (Lecture 3, p. 39, example 6 "Default bias"): `c` is
the element the default-bias procedure `DBP_{u,β}` selects from the extended choice problem
`(A, a)`, under utility `u` and bias `β`. The book's two complementary cases:

* **non-default** — `c ∈ A − {a}` is the *unique strict* `u`-maximizer of the non-default
  alternatives whose utility strictly beats the boosted default: `u(a) + β(a) < u(c)` and
  `u(y) < u(c)` for every other `y ∈ A − {a}` (the book's `u(x) > u(a) + β(a)` and
  `u(x) > u(y)` for `y ∈ A − {a, x}`); or
* **default** — `c = a`, when the boosted default is at least as high as every non-default
  alternative: `u(x) ≤ u(a) + β(a)` for all `x ∈ A − {a}` (the book's `u(a) + β(a) ≥ u(x)`).

The strict (`<`) non-default vs. weak (`≤`) default asymmetry is the default-favoring
tie-break and is preserved exactly. See the section docstring for the modeling rationale
(why well-definedness is a hypothesis, not injectivity/finiteness). -/
def IsDBPChoice (u : X → ℝ) (β : X → ℝ) (A : Set X) (a c : X) : Prop :=
  (c ∈ A \ {a} ∧ u a + β a < u c ∧ ∀ y ∈ A \ {a}, y ≠ c → u y < u c)
  ∨ (c = a ∧ ∀ x ∈ A \ {a}, u x ≤ u a + β a)

/-- (Internal helper, not a book item.) The DBP-choice from `(A, a)` lies in `A`: in the
non-default case it is a member of `A − {a} ⊆ A`, in the default case it is `a ∈ A`. Used
to discharge the `choose_mem` field of `defaultBiasProcedure`. -/
lemma mem_of_isDBPChoice {u : X → ℝ} {β : X → ℝ} {A : Set X} {a c : X}
    (h : IsDBPChoice u β A a c) (ha : a ∈ A) : c ∈ A := by
  rcases h with ⟨hc, _, _⟩ | ⟨rfl, _⟩
  · exact Set.mem_of_mem_sdiff hc
  · exact ha

/-- **The default-bias procedure `DBP_{u,β}`** (Lecture 3, p. 39, § "Modeling Choice
Procedures", example 6 "Default bias"). From a utility function `u : X → ℝ` and a
non-negative *bias function* `β : X → ℝ` (`_hβ : ∀ x, 0 ≤ β x`), and *assuming it is
well-defined* — every extended choice problem `(A, a)` (with `a ∈ A`) has a unique DBP-choice
(`hwd`) — `DBP_{u,β}` is the `ExtendedChoiceFunction` assigning to each `(A, a)` that
DBP-choice: the unique strict `u`-maximizer of `A − {a}` when it strictly beats the boosted
default `u(a) + β(a)`, otherwise the default `a`.

The two-branch selection rule (`IsDBPChoice`) preserves the book's `>` (non-default) / `≥`
(default) tie-break exactly. Well-definedness is carried by `hwd` — a genuine external side
condition on `(u, β)`, the same device as `inducedChoiceFunction` (L03-D3) and
`satisficingChoiceFunction` (L03-D6) — and is **not** obtained by strengthening `u` to
injective or by imposing finiteness on `X` (both rejected as unfaithful; see the section
docstring). `_hβ` is the book's defining non-negativity constraint on the bias function,
carried as a datum though the bare construction (which reads only `hwd`) does not reference
it. See the section docstring above for the full modeling rationale. -/
noncomputable def defaultBiasProcedure
    (u : X → ℝ) (β : X → ℝ) (_hβ : ∀ x, 0 ≤ β x)
    (hwd : ∀ (A : Set X) (a : X), a ∈ A → ∃! c, IsDBPChoice u β A a c) :
    ExtendedChoiceFunction X where
  choose A a ha := (hwd A a ha).exists.choose
  choose_mem A a ha := mem_of_isDBPChoice (hwd A a ha).exists.choose_spec ha

/-!
## The Weak Axiom (WA) for extended choice functions (Lecture 3, p. 40 — § "Modeling Choice Proc.")

*"We say that an extended choice function `c` satisfies the Weak Axiom if there are no
sets `A` and `B`, `a, b ∈ A ∩ B`, `a ≠ b` and `x, y ∉ {a, b}` (`x` and `y` are not
necessarily distinct) such that:*

    1. c(A, a) = a  and  c(B, a) = b   or
    2. c(A, x) = a  and  c(B, y) = b."

The book glosses the two forbidden revealed-preference reversals:

1. **`a`-is-default conflict.** If `a` is revealed better than `b` in a problem where
   `a` is the default (`c(A, a) = a`, with `a, b ∈ A`), then in no problem with `a`
   again the default can `b` be revealed better than `a` (`c(B, a) = b`, with `a, b ∈ B`).
2. **neither-is-default conflict.** If `a` is revealed better than `b` where neither is
   the default (default `x ∉ {a, b}`, so `c(A, x) = a`), then in no problem where again
   neither is the default (default `y ∉ {a, b}`) can `b` be revealed better than `a`
   (`c(B, y) = b`).

WA is the **default-argument analogue** of the correspondence-form Weak Axiom of
Revealed Preference (`Correspondences.lean`, L03-D9): here each problem carries a
default and WA is a **predicate on** an `ExtendedChoiceFunction` (a `Prop`), not new
data. (It is a *distinct* item from L03-D9, on a distinct object.)

### Modeling decisions

**Two separate prohibitions, not one joint existential (the `x, y` binding).** The
book's single `¬∃`-with-a-disjunction is transcribed as the **conjunction of two
independently quantified negations**: clause 1 quantifies over `A, B, a, b` only (it
mentions no `x, y`), while clause 2 quantifies over `A, B, a, b, x, y` with
`x, y ∉ {a, b}` bound **inside** it. This is the reading the book's English gloss
fixes — statement 1 carries no `x, y` condition (it is unconditional), statement 2 is
the "neither-default" case governed by `x, y ∉ {a, b}`. The alternative, a single `∃`
over all six variables, would spuriously make clause 1's prohibition conditional on the
existence of some `x, y ∉ {a, b}` (hence vacuous when `|X| ≤ 2`); the two readings
coincide only for `|X| ≥ 3`, and the two-prohibition form is the faithful,
`|X|`-independent rendering. `x` and `y` are **not** required distinct from each other
(the book's parenthetical).

**Membership proofs thread the book's `∈` conditions.** The `choose` field of
`ExtendedChoiceFunction` takes the default's membership proof, so every `c(·, ·)` term
structurally carries one: `c(A, a)` needs `a ∈ A`, `c(B, a)` needs `a ∈ B`, `c(A, x)`
needs `x ∈ A`, `c(B, y)` needs `y ∈ B`. The book's quantifier constraint `a, b ∈ A ∩ B`
supplies `a ∈ A`, `a ∈ B`, `b ∈ A`, `b ∈ B`, and **all four are kept as binders** in
both clauses — dropping any would quantify over strictly more tuples and so *strengthen*
the axiom (a drift). The clause-2 domain conditions `x ∈ A`, `y ∈ B` are the
well-definedness side conditions the book's `c(A, x)`, `c(B, y)` notation already
presupposes (the selector is undefined off the default's set), threaded through the
`choose` membership argument.

**No finiteness.** WA is a pure quantified statement over subsets and elements of `X`
and invokes finiteness nowhere, so `X` carries **no** `[Finite X]` / `[Fintype X]`
instance — matching the parent `ExtendedChoiceFunction`, which deliberately keeps
finiteness out. Adding one would be an unfaithful strengthening (CLAUDE.md §2.5, §7 red
line 6). No `[DecidableEq X]` either: `{a, b}` and `∉` here are propositional set
membership, needing no decidability.
-/

/-- **The Weak Axiom (WA)** for an extended choice function `c` (Lecture 3, p. 40 —
§ "Modeling Choice Procedures"). `c` satisfies WA iff no `A, B ⊆ X`, `a, b ∈ A ∩ B` with
`a ≠ b`, and defaults, realize either forbidden revealed-preference reversal:

* **clause 1** (`a` the default in both problems): `c(A, a) = a` and `c(B, a) = b`;
* **clause 2** (neither `a` nor `b` the default — defaults `x, y ∉ {a, b}`):
  `c(A, x) = a` and `c(B, y) = b`.

Rendered as the conjunction of two independently quantified negations — clause 1 over
`A, B, a, b`; clause 2 over `A, B, a, b, x, y` with `x, y ∉ {a, b}` bound inside — so
clause 1's prohibition is unconditional (the book's intended reading; `x, y` need not be
distinct from each other). The `∈`-conditions `a, b ∈ A ∩ B` and the structural
`x ∈ A`, `y ∈ B` are the `choose`-membership witnesses. `X` carries no finiteness or
decidability instance. See the section docstring for the full modeling rationale. -/
def ExtendedChoiceFunction.SatisfiesWeakAxiom (c : ExtendedChoiceFunction X) : Prop :=
  (∀ (A B : Set X) (a b : X)
      (haA : a ∈ A) (haB : a ∈ B) (_hbA : b ∈ A) (_hbB : b ∈ B),
      a ≠ b → ¬ (c.choose A a haA = a ∧ c.choose B a haB = b))
  ∧
  (∀ (A B : Set X) (a b x y : X)
      (_haA : a ∈ A) (_haB : a ∈ B) (_hbA : b ∈ A) (_hbB : b ∈ B)
      (hxA : x ∈ A) (hyB : y ∈ B),
      a ≠ b → x ∉ ({a, b} : Set X) → y ∉ ({a, b} : Set X) →
        ¬ (c.choose A x hxA = a ∧ c.choose B y hyB = b))

/-!
## Default Tendency (DT) for extended choice functions (Lecture 3, p. 40)

*"We say that an extended choice function `c` satisfies Default Tendency if for every set `A`,
`c(A, x) = a` implies that `c(A, a) = a`.*

*This assumption states that if the decision maker chooses `a` from a set `A` when `x ≠ a` is the
default, he does not change his mind if `x` is replaced by `a` as the default alternative."*

DT is a **predicate on** an `ExtendedChoiceFunction` (a `Prop`), not new data — the second of the
two axioms (with WA above) whose conjunction characterizes the default-bias procedures
(`defaultBiasProcedure`, L03-D13). It says: once an alternative is chosen, promoting it to the
default cannot dislodge it. (It is a *distinct* item from WA, on the same object.)

### Modeling decisions

**Closed-form encoding — the substitution `a := c(A, x)`.** The book's formal line is the
implication "`c(A, x) = a` implies `c(A, a) = a`", with `a` a variable pinned by the antecedent to
the single value `c(A, x)`. Substituting that value gives the equivalent **closed form**
`c(A, c(A, x)) = c(A, x)`, which is what is rendered. The two are logically equivalent: the
antecedent admits no other `a`, and the reverse direction uses proof irrelevance of the membership
witness (`c(A, a)` with `a = c(A, x)` is `c(A, c(A, x))`). The closed form is the minimal, idiomatic
rendering — a plain equation with no free `a` and no redundant binder.

**No `x ≠ a` premise.** The book's *formal* DT line quantifies over all `x` with **no** `x ≠ a`
restriction; the `x ≠ a` appears only in the *following descriptive sentence* ("when `x ≠ a` is the
default"), which names the interesting case in prose, not the formal condition. In the closed form,
the `x` with `c(A, x) = x` (i.e. `a = x`) case is `c(A, x) = c(A, x)`, trivially true, so
quantifying over **all** `x ∈ A` with no `x ≠ a` guard is faithful — the extra instances are
vacuous. Adding an
`x ≠ a` premise would be logically equivalent but is **not** the faithful rendering of the formal
line (which carries no such restriction).

**Minimal membership threading.** The `choose` field takes the default's membership proof, so only
`hx : x ∈ A` is threaded — the one unavoidable witness needed to write `c(A, x)` (the innermost
term). The second membership `c(A, x) ∈ A` (the book's "`a = c(A, x)`, so `a ∈ A` automatically") is
supplied *structurally* by `choose_mem`, **not** as a separate binder, so no redundant `a ∈ A`
hypothesis is introduced.

**No finiteness / decidability.** DT is a pure quantified statement over subsets and elements of `X`
and invokes finiteness nowhere (the section's standing "`X` finite" is consumed only later, in the
characterization Proposition's proof), so `X` carries **no** `[Finite X]` / `[Fintype X]` /
`[DecidableEq X]` instance — matching the parent `ExtendedChoiceFunction` and the WA definition
above. Adding one would be an unfaithful strengthening (CLAUDE.md §2.5, §7 red line 6).
-/

/-- **Default Tendency (DT)** for an extended choice function `c` (Lecture 3, p. 40 —
§ "Modeling Choice Procedures"). `c` satisfies DT iff for every `A ⊆ X` (i.e. `A : Set X`) and every
`x ∈ A`, the element chosen under default `x`, once installed as the default, is chosen again:
`c(A, c(A, x)) = c(A, x)`.

This is the closed form of the book's "`c(A, x) = a` implies `c(A, a) = a`" — substituting the only
value the antecedent allows, `a := c(A, x)` — and is equivalent to it. There is **no** `x ≠ a`
premise (the book's formal line carries none; `x ≠ a` is descriptive prose) and **no**
finiteness/decidability instance on `X`. The one membership witness `hx : x ∈ A` is the
well-definedness side condition the book's `c(A, x)` presupposes; the second, `c(A, x) ∈ A`, comes
structurally from `choose_mem`. See the section docstring for the full modeling rationale. -/
def ExtendedChoiceFunction.SatisfiesDefaultTendency (c : ExtendedChoiceFunction X) : Prop :=
  ∀ (A : Set X) (x : X) (hx : x ∈ A),
    c.choose A (c.choose A x hx) (c.choose_mem A x hx) = c.choose A x hx

/-!
## The default-bias characterization Proposition (Lecture 3, pp. 40–41 — § "Modeling Choice Proc.")

*"Proposition: An extended choice function `c` satisfies WA and DT if and only if it is a
default-bias procedure."*

This is Lecture 3's only explicit biconditional — a **representation / characterization
theorem**. The two behavioural axioms WA (`SatisfiesWeakAxiom`, L03-D14) and DT
(`SatisfiesDefaultTendency`, L03-D15) hold together on an extended choice function `c`
**exactly** when `c` arises as a default-bias procedure `DBP_{u,β}` (`defaultBiasProcedure`,
L03-D13). Its two directions have genuinely different shapes and hypotheses (in particular,
one needs finiteness and the other does not), so they are stated as **three** named results:

* **Soundness (⇐), finiteness-free** — every default-bias procedure `DBP_{u,β}` satisfies WA
  and DT (`defaultBiasProcedure_satisfiesWeakAxiom_and_defaultTendency`). The book's forward
  proof (p. 41) is a direct computation from the DBP selection rule and the `u`/`β`
  inequalities; it uses finiteness **nowhere**.
* **Representation (⇒), finite `X`** — every `c` satisfying WA and DT is a default-bias
  procedure (`isDefaultBiasProcedure_of_weakAxiom_and_defaultTendency`). The book's reverse
  proof (pp. 41–42) defines a strict relation `≻` on `X × {0,1}`, shows (via WA and DT) that
  it is asymmetric and acyclic, extends it to a complete linear order (Szpilrajn / PS1-P4),
  and reads off a **real utility** `v` representing that order — the step that needs
  `X × {0,1}` finite. This is where the section's standing "`X` finite" is load-bearing.
* **The Proposition (↔), finite `X`** —
  `weakAxiom_and_defaultTendency_iff_isDefaultBiasProcedure`: the book's biconditional itself,
  stated over finite `X` (the section's standing assumption), packaging the two directions.

### Modeling decisions

**"`c` is a default-bias procedure" = `ExtendedChoiceFunction.IsDefaultBiasProcedure`.** The
right-hand side of the book's iff is rendered by the named property
`IsDefaultBiasProcedure c` — there exist a utility `u : X → ℝ` and a non-negative bias
`β : X → ℝ` (`hβ : ∀ x, 0 ≤ β x`) for which `DBP_{u,β}` is a well-defined extended choice
function (`hwd`) and `c = DBP_{u,β}`, i.e. `c(A, a) = DBP_{u,β}(A, a)` for every `(A, a)`.
The witness `(u, β)` **and** the DBP well-definedness data `hwd` are bundled **inside the
existential** (asserted to exist), exactly as `ChoiceFunction.IsRationalizable` (L03-D4)
bundles `(≽, hwd)` — so nothing is laundered in as a caller premise. "`c = DBP_{u,β}`" is the
pointwise agreement `∀ A a ha, c.choose A a ha = (defaultBiasProcedure u β hβ hwd).choose A a ha`
(two extended choice functions are equal iff they agree on every pair), the faithful analogue
of L03-D4's `C = C≽`.

**Finiteness placement — attached only where the mathematics uses it.** `[Finite X]` is on the
**representation** theorem and the **iff** (both need the real utility `v` of a linear order on
the *finite* type `X × {0,1}`), and is FAITHFUL there — it is the section's standing "`X`
finite". It is deliberately **absent** from the **soundness** lemma: the book's forward
argument uses finiteness nowhere, so imposing `[Finite X]` there would be a silent
strengthening (CLAUDE.md §2.5, §7 red line 6). The soundness lemma proving the forward
direction for *arbitrary* `X` is a faithful generalization, not a dropped premise — the
book's finite-`X` is a section convenience unused in that direction (cf. the finiteness-free
`L03-P2`). `[Finite X]` (not `[Fintype X]`) is chosen as the minimal finiteness assumption,
matching "`X` is a finite set" without imposing a concrete enumeration.

**`β ≥ 0`, not `β > 0`.** `IsDefaultBiasProcedure` and the soundness lemma carry only
`hβ : ∀ x, 0 ≤ β x` — the book's defining constraint on a *bias* function. The reverse
construction happens to yield `β(x) > 0` strictly (from `(x,1) ≻ (x,0)`), but the property
asserts only `≥ 0`; tightening to `> 0` would be an unfaithful strengthening of the
characterized class.

**DBP well-definedness `hwd` is a genuine premise of the forward direction.** The soundness
lemma is stated about the constructed `defaultBiasProcedure u β hβ hwd`, which already carries
`hwd` (the `∃!` DBP-choice data) — one cannot form `DBP_{u,β}` as an extended choice function
without it. This is the book's own presumption "consider a default-bias procedure `c`
characterized by `u` and `β`", not a laundered result (the well-definedness of `DBP_{u,β}` is
data supplied with `(u, β)`, exactly as for L03-D13).
-/

/-- **`c` is a default-bias procedure** (Lecture 3, p. 40 — the right-hand side of the
characterization Proposition). The extended choice function `c` is a default-bias procedure iff
there exist a utility function `u : X → ℝ` and a non-negative bias function `β : X → ℝ`
(`hβ : ∀ x, 0 ≤ β x`) such that `DBP_{u,β}` is a well-defined extended choice function
(`hwd`: every `(A, a)` with `a ∈ A` has a unique DBP-choice) and `c` **is** `DBP_{u,β}` —
`c(A, a) = DBP_{u,β}(A, a)` for every pair `(A, a)`.

The witness `(u, β)` together with the well-definedness data `hwd` are bundled **inside the
existential** (asserted to exist), so none is a laundered caller premise — the exact device of
`ChoiceFunction.IsRationalizable` (L03-D4). "`c = DBP_{u,β}`" is rendered as the pointwise
agreement of the two selectors. `β` is required only non-negative (`≥ 0`), the book's bias
constraint — **not** strengthened to `> 0` (which the reverse construction happens to yield).
See the section docstring for the full modeling rationale. -/
def ExtendedChoiceFunction.IsDefaultBiasProcedure (c : ExtendedChoiceFunction X) : Prop :=
  ∃ (u : X → ℝ) (β : X → ℝ) (hβ : ∀ x, 0 ≤ β x)
      (hwd : ∀ (A : Set X) (a : X), a ∈ A → ∃! d, IsDBPChoice u β A a d),
    ∀ (A : Set X) (a : X) (ha : a ∈ A),
      c.choose A a ha = (defaultBiasProcedure u β hβ hwd).choose A a ha

/-- (Internal helper, not a book item.) The element `DBP_{u,β}` selects from `(A, a)`
satisfies the DBP selection rule `IsDBPChoice` — it *is* the unique DBP-choice that `hwd`
provides. Used throughout the soundness and representation proofs. -/
lemma isDBPChoice_defaultBiasProcedure_choose
    (u β : X → ℝ) (hβ : ∀ x, 0 ≤ β x)
    (hwd : ∀ (A : Set X) (a : X), a ∈ A → ∃! c, IsDBPChoice u β A a c)
    (A : Set X) (a : X) (ha : a ∈ A) :
    IsDBPChoice u β A a ((defaultBiasProcedure u β hβ hwd).choose A a ha) :=
  (hwd A a ha).exists.choose_spec

/-- (Internal helper, not a book item.) `DBP_{u,β}` picks the *unique* element satisfying the
selection rule: if `IsDBPChoice u β A a d`, then `DBP_{u,β}(A, a) = d`. -/
lemma defaultBiasProcedure_choose_eq
    (u β : X → ℝ) (hβ : ∀ x, 0 ≤ β x)
    (hwd : ∀ (A : Set X) (a : X), a ∈ A → ∃! c, IsDBPChoice u β A a c)
    (A : Set X) (a : X) (ha : a ∈ A) {d : X} (hd : IsDBPChoice u β A a d) :
    (defaultBiasProcedure u β hβ hwd).choose A a ha = d :=
  (hwd A a ha).unique (isDBPChoice_defaultBiasProcedure_choose u β hβ hwd A a ha) hd

/-- (Internal helper, not a book item.) When the DBP default `a` is itself the chosen
element, the boosted default `u a + β a` weakly dominates every non-default alternative. -/
lemma isDBPChoice_eq_default {u β : X → ℝ} {A : Set X} {a : X}
    (h : IsDBPChoice u β A a a) : ∀ z ∈ A \ {a}, u z ≤ u a + β a := by
  rcases h with ⟨hmem, _, _⟩ | ⟨_, hle⟩
  · rw [Set.mem_sdiff_singleton] at hmem
    exact absurd rfl hmem.2
  · exact hle

/-- (Internal helper, not a book item.) When the DBP choice `c` differs from the default `a`,
it is the strict `u`-maximizer of `A \ {a}` and strictly beats the boosted default. -/
lemma isDBPChoice_ne_default {u β : X → ℝ} {A : Set X} {a c : X}
    (h : IsDBPChoice u β A a c) (hca : c ≠ a) :
    c ∈ A \ {a} ∧ u a + β a < u c ∧ ∀ y ∈ A \ {a}, y ≠ c → u y < u c := by
  rcases h with h1 | ⟨rfl, _⟩
  · exact h1
  · exact absurd rfl hca

/-- (Internal helper, not a book item.) Two extended choice functions that agree pointwise on
`choose` are equal: the only other field, `choose_mem`, is a `Prop`, equal by proof
irrelevance. Lets the pointwise agreement `c = DBP_{u,β}` transport WA / DT between them. -/
lemma ExtendedChoiceFunction.ext_choose {c d : ExtendedChoiceFunction X}
    (h : ∀ (A : Set X) (a : X) (ha : a ∈ A), c.choose A a ha = d.choose A a ha) : c = d := by
  obtain ⟨cch, cmem⟩ := c
  obtain ⟨dch, dmem⟩ := d
  have hch : cch = dch := by
    funext A a ha
    exact h A a ha
  subst hch
  rfl

/-- **Soundness of the default-bias procedure** (Lecture 3, p. 41 — the forward direction of the
characterization Proposition). Every default-bias procedure `DBP_{u,β}` — built from a utility
`u`, a non-negative bias `β` (`hβ`), and its well-definedness data `hwd` — satisfies both the
Weak Axiom (WA) and Default Tendency (DT).

This is the book's "consider a default-bias procedure `c` characterized by `u` and `β`; it
satisfies DT and WA", a direct computation from the DBP selection rule. It carries **no**
finiteness instance: the forward argument uses finiteness nowhere, so this holds for arbitrary
`X`. See the section docstring for the finiteness-placement rationale. -/
theorem defaultBiasProcedure_satisfiesWeakAxiom_and_defaultTendency
    (u : X → ℝ) (β : X → ℝ) (hβ : ∀ x, 0 ≤ β x)
    (hwd : ∀ (A : Set X) (a : X), a ∈ A → ∃! c, IsDBPChoice u β A a c) :
    (defaultBiasProcedure u β hβ hwd).SatisfiesWeakAxiom ∧
      (defaultBiasProcedure u β hβ hwd).SatisfiesDefaultTendency := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- WA, clause 1: `c(A, a) = a` (default kept) and `c(B, a) = b` (b ≠ a chosen) clash.
    intro A B a b haA haB _hbA hbB hab
    rintro ⟨h1, h2⟩
    -- `c(A, a) = a` ⇒ default branch at `(A, a)`, so `u b ≤ u a + β a` (b ∈ A \ {a}).
    have hAa : IsDBPChoice u β A a a := by
      have h := isDBPChoice_defaultBiasProcedure_choose u β hβ hwd A a haA
      rwa [h1] at h
    have hle : u b ≤ u a + β a :=
      isDBPChoice_eq_default hAa b (Set.mem_sdiff_singleton.mpr ⟨_hbA, hab.symm⟩)
    -- `c(B, a) = b` with `b ≠ a` ⇒ non-default branch at `(B, a)`, so `u a + β a < u b`.
    have hBa : IsDBPChoice u β B a b := by
      have h := isDBPChoice_defaultBiasProcedure_choose u β hβ hwd B a haB
      rwa [h2] at h
    obtain ⟨_, hbeat, _⟩ := isDBPChoice_ne_default hBa hab.symm
    linarith
  · -- WA, clause 2: `c(A, x) = a`, `c(B, y) = b`, defaults `x, y ∉ {a, b}`.
    intro A B a b x y _haA haB hbA _hbB hxA hyB hab hx hy
    rintro ⟨h1, h2⟩
    have hxa : x ≠ a := fun h => hx (by rw [h]; exact Set.mem_insert _ _)
    have hxb : x ≠ b := fun h => hx (by rw [h]; exact Set.mem_insert_of_mem _ rfl)
    have hya : y ≠ a := fun h => hy (by rw [h]; exact Set.mem_insert _ _)
    have hyb : y ≠ b := fun h => hy (by rw [h]; exact Set.mem_insert_of_mem _ rfl)
    -- `c(A, x) = a` with `a ≠ x` ⇒ non-default at `(A, x)`: `a` is strict max over `A \ {x}`.
    have hAx : IsDBPChoice u β A x a := by
      have h := isDBPChoice_defaultBiasProcedure_choose u β hβ hwd A x hxA
      rwa [h1] at h
    obtain ⟨_, _, hmaxA⟩ := isDBPChoice_ne_default hAx (Ne.symm hxa)
    have hba : u b < u a := hmaxA b (Set.mem_sdiff_singleton.mpr ⟨hbA, Ne.symm hxb⟩) hab.symm
    -- `c(B, y) = b` with `b ≠ y` ⇒ non-default at `(B, y)`: `b` is strict max over `B \ {y}`.
    have hBy : IsDBPChoice u β B y b := by
      have h := isDBPChoice_defaultBiasProcedure_choose u β hβ hwd B y hyB
      rwa [h2] at h
    obtain ⟨_, _, hmaxB⟩ := isDBPChoice_ne_default hBy (Ne.symm hyb)
    have hab' : u a < u b := hmaxB a (Set.mem_sdiff_singleton.mpr ⟨haB, Ne.symm hya⟩) hab
    linarith
  · -- DT (closed form): `c(A, c(A, x)) = c(A, x)`. Write `a := c(A, x)`.
    intro A x hx
    have hspec : IsDBPChoice u β A x ((defaultBiasProcedure u β hβ hwd).choose A x hx) :=
      isDBPChoice_defaultBiasProcedure_choose u β hβ hwd A x hx
    -- It suffices to show `a := c(A, x)` is itself the DBP-choice under default `a`.
    have hgoal : IsDBPChoice u β A ((defaultBiasProcedure u β hβ hwd).choose A x hx)
        ((defaultBiasProcedure u β hβ hwd).choose A x hx) := by
      by_cases hax : (defaultBiasProcedure u β hβ hwd).choose A x hx = x
      · -- `a = x`: `c(A, x) = x`, so the spec `IsDBPChoice u β A x x` is what we need.
        rw [hax]
        rw [hax] at hspec
        exact hspec
      · -- `a ≠ x`: `a` strictly maximizes `A \ {x}` above `u x + β x`; show default branch at `a`.
        obtain ⟨_, hbeat, hmax⟩ := isDBPChoice_ne_default hspec hax
        refine Or.inr ⟨rfl, ?_⟩
        intro z hz
        rw [Set.mem_sdiff_singleton] at hz
        obtain ⟨hzA, _hzna⟩ := hz
        by_cases hzx : z = x
        · -- `z = x`: `u x ≤ u x + β x < u a ≤ u a + β a` (uses `β ≥ 0`).
          rw [hzx]
          linarith [hβ x, hβ ((defaultBiasProcedure u β hβ hwd).choose A x hx), hbeat]
        · -- `z ≠ x`: `u z < u a ≤ u a + β a` by strict maximality.
          have := hmax z (Set.mem_sdiff_singleton.mpr ⟨hzA, hzx⟩) _hzna
          linarith [hβ ((defaultBiasProcedure u β hβ hwd).choose A x hx)]
    exact defaultBiasProcedure_choose_eq u β hβ hwd A
      ((defaultBiasProcedure u β hβ hwd).choose A x hx)
      ((defaultBiasProcedure u β hβ hwd).choose_mem A x hx) hgoal

/-- (Internal helper, not a book item.) The DBP selection rule has at most one solution: the
strict inequalities force uniqueness (a general fact, needing neither WA nor finiteness). Used
to discharge the uniqueness half of `hwd` in the representation direction. -/
lemma isDBPChoice_unique {u β : X → ℝ} {A : Set X} {a d₁ d₂ : X}
    (h₁ : IsDBPChoice u β A a d₁) (h₂ : IsDBPChoice u β A a d₂) : d₁ = d₂ := by
  rcases h₁ with ⟨hm₁, hb₁, hmax₁⟩ | ⟨rfl, hle₁⟩
  · rcases h₂ with ⟨hm₂, hb₂, hmax₂⟩ | ⟨rfl, hle₂⟩
    · by_contra hne
      have hlt₁ : u d₂ < u d₁ := hmax₁ d₂ hm₂ (fun h => hne h.symm)
      have hlt₂ : u d₁ < u d₂ := hmax₂ d₁ hm₁ hne
      linarith
    · exfalso; have := hle₂ d₁ hm₁; linarith
  · rcases h₂ with ⟨hm₂, hb₂, hmax₂⟩ | ⟨rfl, hle₂⟩
    · exfalso; have := hle₁ d₂ hm₂; linarith
    · rfl

/-- (Internal helper, not a book item.) The book's strict relation `≻` on `X × Bool`
(Lecture 3, pp. 41–42), built from an extended choice function `c`. The `Bool` tag names the
two copies of each alternative: `(x, true)` is the book's `(x, 1)` (the *default* copy),
`(x, false)` its `(x, 0)` (the *non-default* copy). The four defining clauses are the book's:

* clause 1 — `(x, 1) ≻ (y, 0)` whenever some `(A, x)` has `c(A, x) = x` and `y ∈ A − {x}`;
* clause 2a — `(m, 0) ≻ (d, 1)` whenever some `(A, d)` has `c(A, d) = m ≠ d`;
* clause 2b — `(m, 0) ≻ (z, 0)` whenever some `(A, d)` has `c(A, d) = m ≠ d` and `z ∈ A − {d, m}`;
* clause 3 — `(x, 1) ≻ (x, 0)` for every `x`.

Extended to a complete linear order and read off by a real utility `v`, this yields the
witness `u(x) = v(x, 0)`, `β(x) = v(x, 1) − v(x, 0)` of the representation direction. -/
def dbpStrictRel (c : ExtendedChoiceFunction X) : X × Bool → X × Bool → Prop := fun p q =>
  (p.2 = true ∧ q.2 = false ∧
      ∃ (A : Set X) (hx : p.1 ∈ A), c.choose A p.1 hx = p.1 ∧ q.1 ∈ A \ {p.1})
  ∨ (p.2 = false ∧ q.2 = true ∧
      ∃ (A : Set X) (hd : q.1 ∈ A), c.choose A q.1 hd = p.1 ∧ p.1 ≠ q.1)
  ∨ (p.2 = false ∧ q.2 = false ∧
      ∃ (A : Set X) (d : X) (hd : d ∈ A),
        c.choose A d hd = p.1 ∧ p.1 ≠ d ∧ q.1 ∈ A \ {d, p.1})
  ∨ (p.2 = true ∧ q.2 = false ∧ p.1 = q.1)

/-- (Internal helper, not a book item.) Under the Weak Axiom, the book's strict relation
`dbpStrictRel c` is **asymmetric** (Lecture 3, p. 41: "by WA it is asymmetric"). The proof is
casework on the four defining clauses of each direction: the `Bool`-tag constraints eliminate
all but five clause-pairs, each closed by a WA clause (clauses 1/2a by WA·1, clause 2b by WA·2)
or a direct tag/element contradiction (clause 3). -/
lemma dbpStrictRel_asymm (c : ExtendedChoiceFunction X) (hWA : c.SatisfiesWeakAxiom) :
    ∀ p q : X × Bool, dbpStrictRel c p q → ¬ dbpStrictRel c q p := by
  obtain ⟨hWA1, hWA2⟩ := hWA
  rintro p q hpq hqp
  rcases hpq with ⟨hp2, hq2, hpq'⟩ | ⟨hp2, hq2, hpq'⟩ | ⟨hp2, hq2, hpq'⟩ | ⟨hp2, hq2, hpq'⟩
  · -- forward clause 1: p = (x, true), q = (y, false)
    rcases hqp with ⟨hq2', hp2', _⟩ | ⟨hq2', hp2', hqp'⟩ | ⟨hq2', hp2', _⟩ | ⟨hq2', hp2', _⟩
    · exact absurd (hq2.symm.trans hq2') (by decide)
    · -- reverse clause 2a: WA·1 with a := x, b := y
      obtain ⟨A, hx, hcA, hyd⟩ := hpq'
      obtain ⟨B, hd, hcB, hne⟩ := hqp'
      have hyA : q.1 ∈ A := Set.mem_of_mem_sdiff hyd
      have hyB : q.1 ∈ B := by rw [← hcB]; exact c.choose_mem B p.1 hd
      exact hWA1 A B p.1 q.1 hx hd hyA hyB (Ne.symm hne) ⟨hcA, hcB⟩
    · exact absurd (hp2.symm.trans hp2') (by decide)
    · exact absurd (hq2.symm.trans hq2') (by decide)
  · -- forward clause 2a: p = (m, false), q = (d, true)
    rcases hqp with ⟨hq2', hp2', hqp'⟩ | ⟨hq2', hp2', _⟩ | ⟨hq2', hp2', _⟩ | ⟨hq2', hp2', hqp'⟩
    · -- reverse clause 1: WA·1 with a := d, b := m
      obtain ⟨A, hd, hcA, hne⟩ := hpq'
      obtain ⟨B, hx, hcB, hpd⟩ := hqp'
      have hpB : p.1 ∈ B := Set.mem_of_mem_sdiff hpd
      have hpA : p.1 ∈ A := by rw [← hcA]; exact c.choose_mem A q.1 hd
      exact hWA1 B A q.1 p.1 hx hd hpB hpA (Ne.symm hne) ⟨hcB, hcA⟩
    · exact absurd (hq2.symm.trans hq2') (by decide)
    · exact absurd (hq2.symm.trans hq2') (by decide)
    · -- reverse clause 3: q.1 = p.1 clashes with m ≠ d
      obtain ⟨A, hd, hcA, hne⟩ := hpq'
      exact absurd hqp'.symm hne
  · -- forward clause 2b: p = (m, false), q = (z, false)
    rcases hqp with ⟨hq2', hp2', _⟩ | ⟨hq2', hp2', _⟩ | ⟨hq2', hp2', hqp'⟩ | ⟨hq2', hp2', _⟩
    · exact absurd (hq2.symm.trans hq2') (by decide)
    · exact absurd (hp2.symm.trans hp2') (by decide)
    · -- reverse clause 2b: WA·2 with a := m, b := z, x := d, y := d'
      obtain ⟨A, d, hd, hcA, hpd, hqmem⟩ := hpq'
      obtain ⟨B, d', hd', hcB, hqd', hpmem⟩ := hqp'
      have hqmem2 := Set.notMem_of_mem_sdiff hqmem
      have hpmem2 := Set.notMem_of_mem_sdiff hpmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hqmem2 hpmem2
      have hpA : p.1 ∈ A := by rw [← hcA]; exact c.choose_mem A d hd
      have hqB : q.1 ∈ B := by rw [← hcB]; exact c.choose_mem B d' hd'
      refine hWA2 A B p.1 q.1 d d' hpA (Set.mem_of_mem_sdiff hpmem) (Set.mem_of_mem_sdiff hqmem)
        hqB hd hd' hpmem2.2 ?_ ?_ ⟨hcA, hcB⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨Ne.symm hpd, Ne.symm hqmem2.1⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨Ne.symm hpmem2.1, Ne.symm hqd'⟩
    · exact absurd (hq2.symm.trans hq2') (by decide)
  · -- forward clause 3: p = (x, true), q = (x, false), p.1 = q.1
    rcases hqp with ⟨hq2', hp2', _⟩ | ⟨hq2', hp2', hqp'⟩ | ⟨hq2', hp2', _⟩ | ⟨hq2', hp2', _⟩
    · exact absurd (hq2.symm.trans hq2') (by decide)
    · -- reverse clause 2a: q.1 ≠ p.1 clashes with p.1 = q.1
      obtain ⟨B, hd, hcB, hne⟩ := hqp'
      exact absurd hpq'.symm hne
    · exact absurd (hp2.symm.trans hp2') (by decide)
    · exact absurd (hq2.symm.trans hq2') (by decide)

/-- (Internal helper, not a book item.) Decode a `false→false` edge of `dbpStrictRel`:
`(x,0) ≻ (y,0)` is exactly clause 2b — some `(A, d)` with `c(A,d) = x ≠ d` and `y ∈ A − {d,x}`. -/
lemma dbp_ff_ff {c : ExtendedChoiceFunction X} {x y : X}
    (h : dbpStrictRel c (x, false) (y, false)) :
    ∃ (A : Set X) (d : X) (hd : d ∈ A), c.choose A d hd = x ∧ x ≠ d ∧ y ∈ A \ {d, x} := by
  rcases h with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩ | ⟨h1, _, _⟩
  · simp at h1
  · simp at h2
  · exact h3
  · simp at h1

/-- (Internal helper, not a book item.) Decode a `false→true` edge of `dbpStrictRel`:
`(x,0) ≻ (y,1)` is exactly clause 2a — some `(A, y)` with `c(A,y) = x ≠ y`. -/
lemma dbp_ff_ft {c : ExtendedChoiceFunction X} {x y : X}
    (h : dbpStrictRel c (x, false) (y, true)) :
    ∃ (A : Set X) (hd : y ∈ A), c.choose A y hd = x ∧ x ≠ y := by
  rcases h with ⟨h1, _, _⟩ | ⟨_, _, h2⟩ | ⟨_, h3, _⟩ | ⟨h1, _, _⟩
  · simp at h1
  · exact h2
  · simp at h3
  · simp at h1

/-- (Internal helper, not a book item.) Decode a `true→false` edge of `dbpStrictRel`:
`(x,1) ≻ (y,0)` is either clause 1 (some `(A, x)` with `c(A,x) = x` and `y ∈ A − {x}`) or clause 3
(`x = y`). -/
lemma dbp_tf {c : ExtendedChoiceFunction X} {x y : X}
    (h : dbpStrictRel c (x, true) (y, false)) :
    (∃ (A : Set X) (hx : x ∈ A), c.choose A x hx = x ∧ y ∈ A \ {x}) ∨ x = y := by
  rcases h with ⟨_, _, h1⟩ | ⟨h2, _, _⟩ | ⟨h2, _, _⟩ | ⟨_, _, h3⟩
  · exact Or.inl h1
  · simp at h2
  · simp at h2
  · exact Or.inr h3

/-- (Internal helper, not a book item.) There is no `dbpStrictRel` edge between two `true`-tagged
nodes: every clause forces the target (or source) tag opposite to `true`. -/
lemma dbp_tt {c : ExtendedChoiceFunction X} {x y : X}
    (h : dbpStrictRel c (x, true) (y, true)) : False := by
  rcases h with ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ <;> simp at h

/-- (Internal helper, not a book item.) Build a clause 1 edge `(x,1) ≻ (y,0)`. -/
lemma intro_clause1 {c : ExtendedChoiceFunction X} {x y : X}
    (A : Set X) (hx : x ∈ A) (h : c.choose A x hx = x) (hy : y ∈ A \ {x}) :
    dbpStrictRel c (x, true) (y, false) := Or.inl ⟨rfl, rfl, A, hx, h, hy⟩

/-- (Internal helper, not a book item.) Build a clause 2a edge `(x,0) ≻ (y,1)`. -/
lemma intro_clause2a {c : ExtendedChoiceFunction X} {x y : X}
    (A : Set X) (hy : y ∈ A) (h : c.choose A y hy = x) (hxy : x ≠ y) :
    dbpStrictRel c (x, false) (y, true) := Or.inr (Or.inl ⟨rfl, rfl, A, hy, h, hxy⟩)

/-- (Internal helper, not a book item.) Build a clause 2b edge `(x,0) ≻ (z,0)`. -/
lemma intro_clause2b {c : ExtendedChoiceFunction X} {x z : X}
    (A : Set X) (d : X) (hd : d ∈ A) (h : c.choose A d hd = x) (hxd : x ≠ d)
    (hz : z ∈ A \ {d, x}) :
    dbpStrictRel c (x, false) (z, false) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, rfl, A, d, hd, h, hxd, hz⟩))

/-- (Internal helper, not a book item.) Build a clause 3 edge `(x,1) ≻ (x,0)`. -/
lemma intro_clause3 {c : ExtendedChoiceFunction X} {x : X} :
    dbpStrictRel c (x, true) (x, false) :=
  Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))

/-- (Internal helper, not a book item.) Weak-Axiom expansion: adding one alternative `e` to a menu
`M` can only leave the choice with default `d` unchanged (`= m`) or switch it to the newcomer
(`= e`). This is the "`c(A ∪ {x}, z) ∈ {x, y}`" step used throughout the book's cycle-shortening
argument (Lecture 3, pp. 41–42); it uses WA·1 and WA·2 only. -/
lemma wa_expand {c : ExtendedChoiceFunction X} (hWA : c.SatisfiesWeakAxiom)
    {M : Set X} {d m : X} (hd : d ∈ M) (hcM : c.choose M d hd = m)
    (e : X) (hd' : d ∈ M ∪ {e}) :
    c.choose (M ∪ {e}) d hd' = m ∨ c.choose (M ∪ {e}) d hd' = e := by
  obtain ⟨hWA1, hWA2⟩ := hWA
  have hmM : m ∈ M := hcM ▸ c.choose_mem M d hd
  have hwmem : c.choose (M ∪ {e}) d hd' ∈ M ∪ {e} := c.choose_mem (M ∪ {e}) d hd'
  rcases hwmem with hwM | hwe
  · left
    by_cases hmd : m = d
    · by_contra hwm
      exact absurd
        (hWA1 M (M ∪ {e}) d _ hd hd' hwM (Set.mem_union_left {e} hwM)
          (Ne.symm (hmd ▸ hwm)) ⟨hcM.trans hmd, rfl⟩)
        (by simp)
    · by_cases hwdeq : c.choose (M ∪ {e}) d hd' = d
      · exact absurd ⟨hwdeq, hcM⟩
          (hWA1 (M ∪ {e}) M d m hd' hd (Set.mem_union_left {e} hmM) hmM
            (Ne.symm hmd))
      · by_contra hwm
        have hdmw : d ∉ ({m, c.choose (M ∪ {e}) d hd'} : Set X) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨Ne.symm hmd, Ne.symm hwdeq⟩
        exact absurd ⟨hcM, rfl⟩
          (hWA2 M (M ∪ {e}) m _ d d hmM (Set.mem_union_left {e} hmM) hwM
            (Set.mem_union_left {e} hwM) hd hd' (Ne.symm hwm) hdmw hdmw)
  · right
    exact Set.mem_singleton_iff.mp hwe

/-- (Internal helper, not a book item.) Default-Tendency fixed point: if `c(A,d) = m` then, with `m`
as its own default, `c(A,m) = m` (the closed-form DT of `SatisfiesDefaultTendency`). -/
lemma dt_fix {c : ExtendedChoiceFunction X} (hDT : c.SatisfiesDefaultTendency)
    {A : Set X} {d m : X} (hd : d ∈ A) (h : c.choose A d hd = m) (hm : m ∈ A) :
    c.choose A m hm = m := by
  have hdt := hDT A d hd
  simp only [h] at hdt
  exact hdt

/-- (Internal helper, not a book item.) Book step (a) (Lecture 3, p. 41): there is no
`(x,0) ≻ (y,0) ≻ (x,1)`. From `(x,0) ≻ (y,0)` (clause 2b, some `c(A,d) = x`) DT gives `c(A,x) = x`,
so `(x,1) ≻ (y,0)` (clause 1), which WA/asymmetry forbids against `(y,0) ≻ (x,1)`. -/
lemma step_a {c : ExtendedChoiceFunction X} (hWA : c.SatisfiesWeakAxiom)
    (hDT : c.SatisfiesDefaultTendency) (x y : X) :
    ¬ (dbpStrictRel c (x, false) (y, false) ∧ dbpStrictRel c (y, false) (x, true)) := by
  rintro ⟨h1, h2⟩
  obtain ⟨C, d, hd, hcCd, hxd, hyC⟩ := dbp_ff_ff h1
  have hxC : x ∈ C := hcCd ▸ c.choose_mem C d hd
  have hcCx : c.choose C x hxC = x := dt_fix hDT hd hcCd hxC
  have hyCmem := Set.mem_of_mem_sdiff hyC
  have hynot := Set.notMem_of_mem_sdiff hyC
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hynot
  have hyCx : y ∈ C \ {x} := Set.mem_sdiff_singleton.mpr ⟨hyCmem, hynot.2⟩
  have e1 : dbpStrictRel c (x, true) (y, false) := intro_clause1 C hxC hcCx hyCx
  exact dbpStrictRel_asymm c hWA _ _ e1 h2

/-- (Internal helper, not a book item.) Book step (b) (Lecture 3, p. 41): shorten a segment
`(x,0) ≻ (y,0) ≻ (z,1)` to `(x,0) ≻ (z,1)`. -/
lemma shorten_b {c : ExtendedChoiceFunction X} (hWA : c.SatisfiesWeakAxiom)
    (hDT : c.SatisfiesDefaultTendency) {x y z : X}
    (h1 : dbpStrictRel c (x, false) (y, false))
    (h2 : dbpStrictRel c (y, false) (z, true)) :
    dbpStrictRel c (x, false) (z, true) := by
  obtain ⟨A, hzA, hcAz, hyz⟩ := dbp_ff_ft h2
  obtain ⟨C, d, hd, hcCd, hxd, hyC⟩ := dbp_ff_ff h1
  have hynot := Set.notMem_of_mem_sdiff hyC
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hynot
  have hyx : y ≠ x := hynot.2
  have hzx : z ≠ x := by
    intro h; exact step_a hWA hDT x y ⟨h1, h ▸ h2⟩
  have hzA' : z ∈ A ∪ {x} := Set.mem_union_left {x} hzA
  rcases wa_expand hWA hzA hcAz x hzA' with hcy | hcx
  · exfalso
    have hxmem : x ∈ (A ∪ {x}) \ {z, y} := by
      refine ⟨Set.mem_union_right A rfl, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨Ne.symm hzx, Ne.symm hyx⟩
    have e : dbpStrictRel c (y, false) (x, false) :=
      intro_clause2b (A ∪ {x}) z hzA' hcy hyz hxmem
    exact dbpStrictRel_asymm c hWA _ _ h1 e
  · exact intro_clause2a (A ∪ {x}) hzA' hcx (Ne.symm hzx)

/-- (Internal helper, not a book item.) Book step (c) (Lecture 3, pp. 41–42): shorten a segment
`(x,0) ≻ (y,0) ≻ (z,0)` to `(x,0) ≻ (z,0)`. -/
lemma shorten_c {c : ExtendedChoiceFunction X} (hWA : c.SatisfiesWeakAxiom)
    (hDT : c.SatisfiesDefaultTendency) {x y z : X}
    (h1 : dbpStrictRel c (x, false) (y, false))
    (h2 : dbpStrictRel c (y, false) (z, false)) :
    dbpStrictRel c (x, false) (z, false) := by
  obtain ⟨A, a, ha, hcAa, hya, hzA⟩ := dbp_ff_ff h2
  obtain ⟨C, d, hd, hcCd, hxd, hyC⟩ := dbp_ff_ff h1
  have hynot := Set.notMem_of_mem_sdiff hyC
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hynot
  have hyx : y ≠ x := hynot.2
  have hzAmem := Set.mem_of_mem_sdiff hzA
  have hznot := Set.notMem_of_mem_sdiff hzA
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hznot
  have hzx : z ≠ x := by
    intro h; exact dbpStrictRel_asymm c hWA _ _ h1 (h ▸ h2)
  have hax : a ≠ x := by
    intro h
    apply step_a hWA hDT x y
    refine ⟨h1, ?_⟩
    rw [← h]
    exact intro_clause2a A ha hcAa hya
  have haA' : a ∈ A ∪ {x} := Set.mem_union_left {x} ha
  rcases wa_expand hWA ha hcAa x haA' with hcy | hcx
  · have hxmem : x ∈ (A ∪ {x}) \ {a, y} := by
      refine ⟨Set.mem_union_right A rfl, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨Ne.symm hax, Ne.symm hyx⟩
    have e : dbpStrictRel c (y, false) (x, false) :=
      intro_clause2b (A ∪ {x}) a haA' hcy hya hxmem
    exact absurd e (dbpStrictRel_asymm c hWA _ _ h1)
  · have hzmem : z ∈ (A ∪ {x}) \ {a, x} := by
      refine ⟨Set.mem_union_left {x} hzAmem, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hznot.1, hzx⟩
    exact intro_clause2b (A ∪ {x}) a haA' hcx (Ne.symm hax) hzmem

/-- (Internal helper, not a book item.) Book step (d) (Lecture 3, p. 42): shorten a segment
`(x,0) ≻ (y,1) ≻ (z,0)` (with `y ≠ z`) to `(x,0) ≻ (z,0)`. -/
lemma shorten_d {c : ExtendedChoiceFunction X} (hWA : c.SatisfiesWeakAxiom) {x y z : X}
    (h1 : dbpStrictRel c (x, false) (y, true))
    (h2 : dbpStrictRel c (y, true) (z, false))
    (hyz : y ≠ z) :
    dbpStrictRel c (x, false) (z, false) := by
  obtain ⟨A, hyA, hcAy, hxy⟩ := dbp_ff_ft h1
  have hzx : z ≠ x := by
    intro h; exact dbpStrictRel_asymm c hWA _ _ h1 (h ▸ h2)
  have hyA' : y ∈ A ∪ {z} := Set.mem_union_left {z} hyA
  rcases wa_expand hWA hyA hcAy z hyA' with hcx | hcz
  · have hzmem : z ∈ (A ∪ {z}) \ {y, x} := by
      refine ⟨Set.mem_union_right A rfl, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨Ne.symm hyz, hzx⟩
    exact intro_clause2b (A ∪ {z}) y hyA' hcx hxy hzmem
  · exfalso
    have e : dbpStrictRel c (z, false) (y, true) :=
      intro_clause2a (A ∪ {z}) hyA' hcz (Ne.symm hyz)
    exact dbpStrictRel_asymm c hWA _ _ h2 e

/-- (Internal helper, not a book item.) Book step (e), `true` target (Lecture 3, p. 42): combine
`(x,0) ≻ (y,1)` with `(y,0) ≻ (z,1)` (the `(y,1) ≻ (y,0)` middle being clause 3) into
`(x,0) ≻ (z,1)`. -/
lemma stepE_true {c : ExtendedChoiceFunction X} (hWA : c.SatisfiesWeakAxiom)
    (hDT : c.SatisfiesDefaultTendency) {x y z : X}
    (h1 : dbpStrictRel c (x, false) (y, true))
    (h2 : dbpStrictRel c (y, false) (z, true)) :
    dbpStrictRel c (x, false) (z, true) := by
  obtain ⟨A, hyA, hcAy, hxy⟩ := dbp_ff_ft h1
  obtain ⟨B, hzB, hcBz, hyz⟩ := dbp_ff_ft h2
  have hyB : y ∈ B := hcBz ▸ c.choose_mem B z hzB
  have hzx : z ≠ x := by
    intro h
    have hxB : x ∈ B := h ▸ hzB
    have hcBy : c.choose B y hyB = y := dt_fix hDT hzB hcBz hyB
    have hxA : x ∈ A := hcAy ▸ c.choose_mem A y hyA
    exact hWA.1 B A y x hyB hyA hxB hxA (Ne.symm hxy) ⟨hcBy, hcAy⟩
  have hzB' : z ∈ B ∪ {x} := Set.mem_union_left {x} hzB
  rcases wa_expand hWA hzB hcBz x hzB' with hcy | hcx
  · have hxmem : x ∈ (B ∪ {x}) \ {z, y} := by
      refine ⟨Set.mem_union_right B rfl, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨Ne.symm hzx, hxy⟩
    have e : dbpStrictRel c (y, false) (x, false) :=
      intro_clause2b (B ∪ {x}) z hzB' hcy hyz hxmem
    exact absurd ⟨e, h1⟩ (step_a hWA hDT y x)
  · have hymem : y ∈ (B ∪ {x}) \ {z, x} := by
      refine ⟨Set.mem_union_left {x} hyB, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hyz, Ne.symm hxy⟩
    have e : dbpStrictRel c (x, false) (y, false) :=
      intro_clause2b (B ∪ {x}) z hzB' hcx (Ne.symm hzx) hymem
    exact shorten_b hWA hDT e h2

/-- (Internal helper, not a book item.) Book step (e), `false` target (Lecture 3, p. 42): combine
`(x,0) ≻ (y,1)` with `(y,0) ≻ (z,0)` into `(x,0) ≻ (z,0)`. -/
lemma stepE_false {c : ExtendedChoiceFunction X} (hWA : c.SatisfiesWeakAxiom)
    (hDT : c.SatisfiesDefaultTendency) {x y z : X}
    (h1 : dbpStrictRel c (x, false) (y, true))
    (h2 : dbpStrictRel c (y, false) (z, false)) :
    dbpStrictRel c (x, false) (z, false) := by
  obtain ⟨A, hyA, hcAy, hxy⟩ := dbp_ff_ft h1
  obtain ⟨C, d, hd, hcCd, hyd, hzC⟩ := dbp_ff_ff h2
  have hyC' : y ∈ C := hcCd ▸ c.choose_mem C d hd
  have hcCy : c.choose C y hyC' = y := dt_fix hDT hd hcCd hyC'
  have hzCmem := Set.mem_of_mem_sdiff hzC
  have hznot := Set.notMem_of_mem_sdiff hzC
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hznot
  have hzx : z ≠ x := by
    intro h; exact absurd ⟨h ▸ h2, h1⟩ (step_a hWA hDT y x)
  have hxd : x ≠ d := by
    intro h
    have hxC : x ∈ C := by rw [h]; exact hd
    have hxA : x ∈ A := hcAy ▸ c.choose_mem A y hyA
    exact hWA.1 C A y x hyC' hyA hxC hxA (Ne.symm hxy) ⟨hcCy, hcAy⟩
  have hd' : d ∈ C ∪ {x} := Set.mem_union_left {x} hd
  rcases wa_expand hWA hd hcCd x hd' with hcy | hcx
  · have hxmem : x ∈ (C ∪ {x}) \ {d, y} := by
      refine ⟨Set.mem_union_right C rfl, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hxd, hxy⟩
    have e : dbpStrictRel c (y, false) (x, false) :=
      intro_clause2b (C ∪ {x}) d hd' hcy hyd hxmem
    exact absurd ⟨e, h1⟩ (step_a hWA hDT y x)
  · have hzmem : z ∈ (C ∪ {x}) \ {d, x} := by
      refine ⟨Set.mem_union_left {x} hzCmem, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hznot.1, hzx⟩
    exact intro_clause2b (C ∪ {x}) d hd' hcx hxd hzmem

/-- (Internal helper, not a book item.) Collapse lemma — the engine of the acyclicity argument
(Lecture 3, pp. 41–42, replacing the book's shortest-cycle induction by a `Relation.TransGen`
induction). Every `TransGen`-successor `q` of a `false`-node `(x,0)` is reachable by a **single**
`dbpStrictRel` edge: either `(x,0) ≻ q` directly, or `q = (y,0)` with `(x,0) ≻ (y,1)`. The
book's steps (b)–(e) are exactly the induction steps. -/
lemma dbpStrictRel_collapse {c : ExtendedChoiceFunction X} (hWA : c.SatisfiesWeakAxiom)
    (hDT : c.SatisfiesDefaultTendency) (x : X) :
    ∀ q : X × Bool, Relation.TransGen (dbpStrictRel c) (x, false) q →
      dbpStrictRel c (x, false) q ∨
        (∃ y : X, q = (y, false) ∧ dbpStrictRel c (x, false) (y, true)) := by
  intro q hq
  induction hq with
  | single hedge => exact Or.inl hedge
  | @tail m q'' hprev hedge ih =>
    obtain ⟨mv, mb⟩ := m
    obtain ⟨qv, qb⟩ := q''
    cases mb
    · cases qb
      · rcases ih with hL | ⟨y, hy, hR⟩
        · exact Or.inl (shorten_c hWA hDT hL hedge)
        · rw [Prod.mk.injEq] at hy
          obtain ⟨hmv, _⟩ := hy
          rw [← hmv] at hR
          exact Or.inl (stepE_false hWA hDT hR hedge)
      · rcases ih with hL | ⟨y, hy, hR⟩
        · exact Or.inl (shorten_b hWA hDT hL hedge)
        · rw [Prod.mk.injEq] at hy
          obtain ⟨hmv, _⟩ := hy
          rw [← hmv] at hR
          exact Or.inl (stepE_true hWA hDT hR hedge)
    · cases qb
      · rcases ih with hL | ⟨y, hy, _⟩
        · rcases dbp_tf hedge with hc1 | hc3
          · obtain ⟨A, hmvA, hcA, hqvA⟩ := hc1
            have hmvqv : mv ≠ qv := by
              have hh := Set.notMem_of_mem_sdiff hqvA
              simp only [Set.mem_singleton_iff] at hh
              exact Ne.symm hh
            exact Or.inl (shorten_d hWA hL hedge hmvqv)
          · exact Or.inr ⟨mv, by rw [hc3], hL⟩
        · rw [Prod.mk.injEq] at hy; simp at hy
      · exact (dbp_tt hedge).elim

/-- (Internal helper, not a book item.) Under WA and DT, `dbpStrictRel c` has no
`Relation.TransGen` self-loop. From `dbpStrictRel_collapse`: a loop at a `false`-node collapses to
`(w,0) ≻ (w,0)` (irreflexive) or `(w,0) ≻ (w,1)` (clause 2a needs `w ≠ w`), both impossible; a loop
at a `true`-node peels a first edge `(w,1) ≻ (u,0)` and collapses the remainder to `(u,0) ≻ (w,1)`,
which asymmetry forbids. -/
lemma dbpStrictRel_no_transGen_self {c : ExtendedChoiceFunction X} (hWA : c.SatisfiesWeakAxiom)
    (hDT : c.SatisfiesDefaultTendency) :
    ∀ p : X × Bool, ¬ Relation.TransGen (dbpStrictRel c) p p := by
  rintro ⟨w, b⟩ hloop
  cases b
  · rcases dbpStrictRel_collapse hWA hDT w (w, false) hloop with hL | ⟨y, hy, hR⟩
    · exact dbpStrictRel_asymm c hWA _ _ hL hL
    · rw [Prod.mk.injEq] at hy
      obtain ⟨hwy, _⟩ := hy
      rw [← hwy] at hR
      obtain ⟨A, hd, hc, hne⟩ := dbp_ff_ft hR
      exact hne rfl
  · obtain ⟨v, hedge, hrest⟩ := Relation.TransGen.head'_iff.mp hloop
    obtain ⟨vv, vb⟩ := v
    have hvb : vb = false := by
      rcases hedge with ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩
      · exact h
      · simp at h
      · simp at h
      · exact h
    subst hvb
    have hne : ((vv, false) : X × Bool) ≠ (w, true) := by simp
    have htg : Relation.TransGen (dbpStrictRel c) (vv, false) (w, true) :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp hrest).resolve_left (Ne.symm hne)
    rcases dbpStrictRel_collapse hWA hDT vv (w, true) htg with hL | ⟨y, hy, _⟩
    · exact dbpStrictRel_asymm c hWA _ _ hedge hL
    · rw [Prod.mk.injEq] at hy; simp at hy

/-- (Internal helper, not a book item.) Under WA and DT, the book's strict relation
`dbpStrictRel c` is **acyclic** (Lecture 3, pp. 41–42: "we only need to show that the relation does
not have cycles", steps a–e). Acyclicity is reduced to the absence of a `Relation.TransGen`
self-loop (`isAcyclic_of_no_transGen_self`), discharged by `dbpStrictRel_no_transGen_self`. -/
lemma dbpStrictRel_acyclic (c : ExtendedChoiceFunction X)
    (hWA : c.SatisfiesWeakAxiom) (hDT : c.SatisfiesDefaultTendency) :
    Rubinstein.Lecture01.IsAcyclic (dbpStrictRel c) :=
  Rubinstein.Lecture01.isAcyclic_of_no_transGen_self
    (dbpStrictRel_no_transGen_self hWA hDT)

/-- **Representation by a default-bias procedure** (Lecture 3, pp. 41–42 — the reverse direction
of the characterization Proposition). On a **finite** `X`, every extended choice function `c`
that satisfies the Weak Axiom (WA) and Default Tendency (DT) is a default-bias procedure: there
exist `u, β` (with `β ≥ 0`) such that `c = DBP_{u,β}`.

The book's proof builds a strict relation `≻` on `X × {0,1}`, shows via WA and DT that it is
asymmetric and acyclic, extends it to a complete linear order (Szpilrajn / PS1-P4), and takes a
real utility `v` representing that order — the last step needs `X × {0,1}` finite, which is why
`[Finite X]` appears here (and is FAITHFUL: the section's standing "`X` finite"). Setting
`u(x) = v(x,0)`, `β(x) = v(x,1) − v(x,0)` gives the witness. See the section docstring. -/
theorem isDefaultBiasProcedure_of_weakAxiom_and_defaultTendency [Finite X]
    (c : ExtendedChoiceFunction X)
    (hWA : c.SatisfiesWeakAxiom) (hDT : c.SatisfiesDefaultTendency) :
    c.IsDefaultBiasProcedure := by
  haveI : Finite (X × Bool) := inferInstance
  -- Extend the book's strict relation `≻` to a complete ordering `r'` (Szpilrajn, PS1-P4).
  obtain ⟨r', hext, hco⟩ := Rubinstein.Lecture01.exists_completeOrdering_extension_general
    (dbpStrictRel c) (dbpStrictRel_asymm c hWA) (dbpStrictRel_acyclic c hWA hDT)
  -- Read off a real utility `v` of the reflexive closure of `r'`, so `r' p q ↔ v q < v p`.
  obtain ⟨v, hv⟩ : ∃ v : X × Bool → ℝ, ∀ p q, (r' p q ∨ p = q) ↔ v p ≥ v q := by
    obtain ⟨N, hN⟩ := (show Rubinstein.Lecture01.WeakPreference (X × Bool) from
      { rel := fun p q => r' p q ∨ p = q
        refl := fun _ => Or.inr rfl
        complete := fun p q hpq => by
          rcases hco.complete p q hpq with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
        trans := fun p q z h1 h2 => by
          rcases h1 with h1 | rfl
          · rcases h2 with h2 | rfl
            · exact Or.inl (hco.trans _ _ _ h1 h2)
            · exact Or.inl h1
          · exact h2 }).exists_natValued_representation
    exact ⟨fun p => (N p : ℝ), fun p q => hN p q⟩
  have hrv : ∀ p q : X × Bool, r' p q ↔ v q < v p := by
    intro p q
    constructor
    · intro hr
      have h1 : v q ≤ v p := (hv p q).mp (Or.inl hr)
      rcases lt_or_eq_of_le h1 with h | h
      · exact h
      · exfalso
        rcases (hv q p).mpr (le_of_eq h.symm) with hqp | hqp
        · exact hco.asymm p q hr hqp
        · rw [hqp] at hr; exact hco.asymm p p hr hr
    · intro hlt
      rcases (hv p q).mpr (le_of_lt hlt) with hpq | hpq
      · exact hpq
      · exfalso; rw [hpq] at hlt; exact lt_irrefl _ hlt
  -- Clause 3 gives `(x,1) ≻ (x,0)`, hence `v (x,true) > v (x,false)`, i.e. `β x ≥ 0`.
  have hr3 : ∀ x : X, r' (x, true) (x, false) :=
    fun x => hext _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
  -- The witness: `u x := v (x, false)`, `β x := v (x, true) − v (x, false)`.
  refine ⟨fun x => v (x, false), fun x => v (x, true) - v (x, false), ?_, ?_, ?_⟩
  · -- `β x ≥ 0`
    intro x
    have h := (hrv (x, true) (x, false)).mp (hr3 x)
    simp only; linarith
  · -- `hwd`: existence via `c.choose`, uniqueness via `isDBPChoice_unique`.
    have hc_isDBP : ∀ (A : Set X) (a : X) (ha : a ∈ A),
        IsDBPChoice (fun x => v (x, false)) (fun x => v (x, true) - v (x, false)) A a
          (c.choose A a ha) := by
      intro A a ha
      by_cases hm : c.choose A a ha = a
      · -- default branch: `c(A,a) = a`
        rw [hm]
        refine Or.inr ⟨rfl, fun z hz => ?_⟩
        have hrel : dbpStrictRel c (a, true) (z, false) := Or.inl ⟨rfl, rfl, A, ha, hm, hz⟩
        have hlt := (hrv (a, true) (z, false)).mp (hext _ _ hrel)
        simp only at hlt ⊢; linarith
      · -- non-default branch: `m := c(A,a) ≠ a`
        refine Or.inl ⟨Set.mem_sdiff_singleton.mpr ⟨c.choose_mem A a ha, hm⟩, ?_, ?_⟩
        · have hrel : dbpStrictRel c (c.choose A a ha, false) (a, true) :=
            Or.inr (Or.inl ⟨rfl, rfl, A, ha, rfl, hm⟩)
          have hlt := (hrv (c.choose A a ha, false) (a, true)).mp (hext _ _ hrel)
          simp only at hlt ⊢; linarith
        · intro y hy hym
          have hyA : y ∈ A := Set.mem_of_mem_sdiff hy
          have hya : y ≠ a := by
            have := Set.notMem_of_mem_sdiff hy; simpa using this
          have hymem : y ∈ A \ {a, c.choose A a ha} := by
            refine ⟨hyA, ?_⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            exact ⟨hya, hym⟩
          have hrel : dbpStrictRel c (c.choose A a ha, false) (y, false) :=
            Or.inr (Or.inr (Or.inl ⟨rfl, rfl, A, a, ha, rfl, hm, hymem⟩))
          have hlt := (hrv (c.choose A a ha, false) (y, false)).mp (hext _ _ hrel)
          simp only at hlt ⊢; linarith
    intro A a ha
    exact ⟨c.choose A a ha, hc_isDBP A a ha, fun d hd => isDBPChoice_unique hd (hc_isDBP A a ha)⟩
  · -- pointwise agreement `c = DBP_{u,β}`
    have hc_isDBP : ∀ (A : Set X) (a : X) (ha : a ∈ A),
        IsDBPChoice (fun x => v (x, false)) (fun x => v (x, true) - v (x, false)) A a
          (c.choose A a ha) := by
      intro A a ha
      by_cases hm : c.choose A a ha = a
      · rw [hm]
        refine Or.inr ⟨rfl, fun z hz => ?_⟩
        have hrel : dbpStrictRel c (a, true) (z, false) := Or.inl ⟨rfl, rfl, A, ha, hm, hz⟩
        have hlt := (hrv (a, true) (z, false)).mp (hext _ _ hrel)
        simp only at hlt ⊢; linarith
      · refine Or.inl ⟨Set.mem_sdiff_singleton.mpr ⟨c.choose_mem A a ha, hm⟩, ?_, ?_⟩
        · have hrel : dbpStrictRel c (c.choose A a ha, false) (a, true) :=
            Or.inr (Or.inl ⟨rfl, rfl, A, ha, rfl, hm⟩)
          have hlt := (hrv (c.choose A a ha, false) (a, true)).mp (hext _ _ hrel)
          simp only at hlt ⊢; linarith
        · intro y hy hym
          have hyA : y ∈ A := Set.mem_of_mem_sdiff hy
          have hya : y ≠ a := by
            have := Set.notMem_of_mem_sdiff hy; simpa using this
          have hymem : y ∈ A \ {a, c.choose A a ha} := by
            refine ⟨hyA, ?_⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            exact ⟨hya, hym⟩
          have hrel : dbpStrictRel c (c.choose A a ha, false) (y, false) :=
            Or.inr (Or.inr (Or.inl ⟨rfl, rfl, A, a, ha, rfl, hm, hymem⟩))
          have hlt := (hrv (c.choose A a ha, false) (y, false)).mp (hext _ _ hrel)
          simp only at hlt ⊢; linarith
    intro A a ha
    exact (defaultBiasProcedure_choose_eq _ _ _ _ A a ha (hc_isDBP A a ha)).symm

/-- **The default-bias characterization Proposition** (Lecture 3, p. 40 — § "Modeling Choice
Procedures"). On a **finite** `X`, an extended choice function `c` satisfies the Weak Axiom (WA)
and Default Tendency (DT) **if and only if** it is a default-bias procedure `DBP_{u,β}`.

The book's biconditional itself, stated over finite `X` (its standing assumption). Its `⇐`
half is the finiteness-free soundness lemma
(`defaultBiasProcedure_satisfiesWeakAxiom_and_defaultTendency`) and its `⇒` half is the
representation theorem (`isDefaultBiasProcedure_of_weakAxiom_and_defaultTendency`). See the
section docstring for the split and finiteness-placement rationale. -/
theorem weakAxiom_and_defaultTendency_iff_isDefaultBiasProcedure [Finite X]
    (c : ExtendedChoiceFunction X) :
    (c.SatisfiesWeakAxiom ∧ c.SatisfiesDefaultTendency) ↔ c.IsDefaultBiasProcedure := by
  constructor
  · rintro ⟨hWA, hDT⟩
    exact isDefaultBiasProcedure_of_weakAxiom_and_defaultTendency c hWA hDT
  · rintro ⟨u, β, hβ, hwd, hpt⟩
    -- `c = DBP_{u,β}` (pointwise, hence equal), and `DBP_{u,β}` satisfies WA and DT (soundness).
    rw [ExtendedChoiceFunction.ext_choose hpt]
    exact defaultBiasProcedure_satisfiesWeakAxiom_and_defaultTendency u β hβ hwd

end Rubinstein.Lecture03
