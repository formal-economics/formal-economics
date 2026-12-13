# CLAUDE.md

**Read this file at the start of every session, before doing any work on the project. Its rules are binding on every task.**

## 0. Document map

This project's guidance lives in four documents, with distinct jobs:

- **CLAUDE.md (this file) = the constitution.** It sets the project's non-negotiable goals and discipline: the formalization mission, the faithfulness red lines, the hypothesis discipline, the directory and naming conventions, the list of prohibitions. It answers *"why we do this, and what must never be violated."* It binds every session and every subagent.
- **`notes/workflow.md` = the pipeline manual (sequential).** It specifies the concrete workflow of an agent that *runs the pipeline*: given one item, in what fixed order to dispatch the worker subagents, how each step hands off to the next, and at which points to stop and wait for human confirmation. It answers *"how one **book Claim / Lemma / Theorem** is proven, step by step."*
- **`notes/problem-workflow.md` = the problem pipeline manual.** It specifies how a **Problem-Set problem** is formalized — the front-end that reads the whole problem, cuts it into typed sub-targets (prove / disprove / construct / decide / characterize / non-formal), and routes each; the difficulty dial driven by the book's own printed tag; and the problem-specific loop-backs (a counterexample discovered on the prove path). It reuses the same workers and gates as `workflow.md`, adds the **problem-triage**, **witness-constructor**, **research-scout**, and **problem-supervisor** workers, and overrides neither `workflow.md` nor this constitution. In **parallel mode** it is run by a **`problem-set-orchestrator`** — scoped to **one big problem** (owner policy 2026-07-20): a fresh orchestrator per problem, retiring at that problem's committed-clean boundary, the set's problems run by a **succession** of them, serially, in the set's one worktree (its §10) — never by a `lecture-orchestrator` (red line 15). *(Current status: all four routes live — A (prove), B (construct a witness / counterexample), C (decide an unknown-truth question), D (characterize).)*
- **`notes/parallel-workflow.md` = the coordination manual (parallel).** It specifies how *several **units** run at once* — a **unit** is a **lecture** or a **problem set** — one git worktree per unit, a fleet coordinator over N **unit-orchestrators** (a **`lecture-orchestrator`** for a lecture, running `workflow.md`; a **`problem-set-orchestrator`** for the current **problem** of a problem set — one fresh per big problem — running `problem-workflow.md`), and how their results merge back. It sits **on top of** `workflow.md` / `problem-workflow.md` and overrides neither them nor this constitution. **The two-wave phase ordering is a lecture-only shape; a problem-set track never runs it** (§4a of that file, `problem-workflow.md` §10, red line 15).

**Which manual is yours — the reading standard.** Read the set for *your* role, in this order; do **not** read the whole pile. This is what keeps roles from wandering the docs unable to tell primary from secondary:

| You are | Read, in this order |
|---|---|
| the **main agent, one unit at a time** (sequential orchestrator) | this constitution → `notes/workflow.md` (a book Claim / Lemma / Theorem) → `notes/problem-workflow.md` (a Problem-Set problem) |
| the **main agent, several units at once** (fleet coordinator) | this constitution → `notes/parallel-workflow.md` (**your primary manual**) → `notes/workflow.md` (the pipeline a lecture track runs) → `notes/problem-workflow.md` (the pipeline a problem-set track runs) |
| a **lecture-orchestrator** (owns one **lecture** in one worktree) | this constitution → your role file → `notes/workflow.md` (**your operating manual — you run the pipeline**) → `notes/parallel-workflow.md` (the coordination rules you live under). **You never own a problem set or a problem** — those are the `problem-set-orchestrator`'s lane (red line 15). |
| a **problem-set-orchestrator** (owns one **big problem** of one problem set, in the set's worktree) | this constitution → your role file → `notes/problem-workflow.md` (**your operating manual — you run the problem pipeline**) → `notes/workflow.md` (the shared spine it sits on: handoff rule, checkpoints, loop-backs, lane matrix) → `notes/parallel-workflow.md` (the coordination rules you live under). **You never own a lecture** (red line 15). |
| a **worker** (extractor / problem-triage / surveyor / statement-smith / planner / scout / witness-constructor / research-scout / prover / auditor / audit-judge / reviewer / problem-supervisor) | this constitution → your own role file in `.claude/agents/` — **not** the orchestration manuals |

**Already in your context — never re-open it.** `CLAUDE.md` is auto-loaded, and a subagent's own role
file IS its system prompt: both are present verbatim before its first turn. A worker or coordinator that
`Read`s either back buys **nothing** and pays the project's single largest measured waste — 41 of 44
recorded auditor runs opened their own role file on turn 1, 10.5% of that role's all-time tokens and
3.58% of the project's. Every *"read X"* below therefore means **obey X**; `Read` a governing document
only to quote or diff its exact current bytes, and then only the range needed.

Rule of thumb: **CLAUDE.md binds everyone; the manuals are read only by the agents that coordinate — and each coordinator reads the manual of *its own unit*; each worker reads only its own role file.** When the main agent runs an orchestration task it must follow its manual above in addition to obeying this constitution.

## 1. Mission

Formalize Ariel Rubinstein's *Lecture Notes in Microeconomic Theory: The Economic Agent* in Lean — state and prove every Claim, Lemma, and Theorem in the book, **as well as the problems in its Problem Sets** (each problem is a formalization target, run through the dedicated problem pipeline — `notes/problem-workflow.md`, which reuses the same workers and gates and adds a problem-shaped front-end).

## 2. Method

### 2.1 Build our own mathematical library

Treat this project as building a small, coherent mathematical library, not a pile of one-off, mutually isolated proofs: every definition and theorem should be structured and reusable, with later results building on earlier ones. Because the book's core notions — preference relations, completeness, transitivity, utility functions, choice functions — are largely elementary order theory, much of what we need very likely already lives in Mathlib. So **reuse before reinvention**: for each concept, first search Mathlib for an existing equivalent and build on it; define our own only when Mathlib genuinely lacks it, or when its version does not match the book's. The library should sit on top of Mathlib, not duplicate it.

### 2.2 When you must define your own, make it a first-class library component

Never improvise a definition inside a single proof and throw it away. Instead: (1) give it a clear name reflecting its mathematical content; (2) prove its basic properties (e.g. reflexivity, transitivity, compatibility with the related Mathlib structures); (3) put it in the relevant file (§2.3).

### 2.3 Organize by concept, in a folder per lecture — never one theorem per file

The unit of organization is a **concept**: one file gathers a concept's definition together with all the lemmas and theorems about it (tightly related results that share a definition belong together — **never one theorem per file**). Each lecture gets its own folder `book/lean/Rubinstein/LectureNN/`, and inside it concepts are split into files named after the concept (e.g. `book/lean/Rubinstein/Lecture01/Preferences.lean`), with the book's lecture and page in a comment at the top of each file.

**Grow on demand (§3.1).** A lecture built around a single core concept needs just one file in its folder (Lecture 1 → `Preferences.lean`); split out a second file (e.g. `Utility.lean`) only once the first grows bloated (≈300 lines) or clearly mixes independent concepts — never up front. For cross-lecture reuse a later file imports the earlier one directly rather than redefining it; shared cross-lecture definitions go in `Basic.lean`.

**One layout for every textbook** (`OWNER RULING 2026-12-12`, recorded in `ledger/STATUS.md`). Every textbook's Lean library lives under `book/lean/`, one folder and one Lake library per textbook, side by side: the Rubinstein library at `book/lean/Rubinstein/`, a later textbook at `book/lean/<Book>/`. A module that holds only Problem-Set items of Lecture NN lives in `book/lean/Rubinstein/LectureNN/Problems/`. No module of the Rubinstein library outside a `Problems/` folder imports a module inside one, and neither does any module of `Papers/KamenicaGentzkow2011`, `Papers/KahnemanTversky1979`, `Papers/Holmstrom1979`, `Papers/RichterRubinstein2019` or `Exams/MIT14121`.

### 2.4 Statement first, proof second

On entering an unproven area, write out the precise Lean statement of every sub-lemma in its dependency tree before filling in the proof of any one of them. This has two benefits: (1) it makes the structure of the gap visible — you can see at a glance which sub-lemmas the whole proof needs and how they support one another; (2) since the statements are fixed, you can freely reorder the proofs without breaking the downstream results that depend on them.

### 2.5 Hypothesis discipline

Every hypothesis in a theorem's signature declares what the caller must supply, so classify each one honestly. A hypothesis is legitimate only as a genuine external input — data or a choice the user is free to give (which preference relation we study; whether it is complete or transitive), i.e. the "if …" part of the book's theorem. Anything mathematically determined by the setup and meant to be *proven* (e.g. "a utility function representing the preference exists") must never sit among the hypotheses: derive it inside the proof, or record it honestly as a separate named theorem (left `sorry`) — never disguise it as a premise. This matters because Lean's automatic checks (`lake build | grep sorry`, `#print axioms`) see only explicit gaps and are blind to a hypothesis parameter; such *hypothesis laundering* yields a misleading "clean" build that has actually proven nothing. Two points to enforce: (1) **never strengthen a hypothesis to make a proof go through** — Rubinstein proves strong results under deliberately weak conditions, so check item by item that the signature's hypotheses match the book's exactly; any extra one, even an innocent-looking "continuous", "finite", or "strict", is an error; (2) **instance constraints are hypotheses too** — a typeclass added only to reuse a Mathlib lemma (e.g. `[Fintype X]`, `[LinearOrder X]`) that the book does not require is a silent weakening, equally forbidden. Before declaring a main theorem done, cross-check both the mechanical pass (no stray `sorry`, clean `#print axioms`) and an item-by-item match of the signature's hypotheses, conclusion, and instance constraints against the book's statement; early on this can simply be listing the book's hypotheses in a comment and checking them by hand, with no special tooling.

### 2.6 Small steps, no heroics

Do not try to discharge an entire theorem in one go. Decompose it along its dependency structure into sub-lemmas and attack one at a time: prove a single sub-lemma cleanly, confirm it type-checks, then move to the next. Any proof attempt whose success is uncertain must be time-boxed — fix a limit on time or effort up front, and when you reach it without succeeding, stop that path and either switch approach or mark the goal as a TODO. Never grind indefinitely on one goal. (For an automated proving agent this limit is critical: it stops the agent from burning resources stuck on a hard goal and forces it to escalate what it cannot crack.)

### 2.7 A `sorry` is planned, visible debt — not a dodge

Every `sorry` must stand on a named, clearly stated top-level lemma. Never put a `sorry` on a temporary in-proof step (a `have`): that buries the gap deep inside a proof where it is invisible from outside, so no one later realizes unproven content remains. Instead, lift whatever you cannot yet prove into its own named top-level lemma and leave the `sorry` there, so the proof debt surfaces at the top level of the file for anyone to spot at a glance. Every `sorry` must be named, well-defined, and explicitly visible — never anonymous or hidden.

### 2.8 Faithfulness audit infrastructure

To make *hypothesis laundering* (see §2.5) impossible to hide, faithfulness is audited through three components. This is binding discipline, not advice.

**Main vs. auxiliary.** Only **main theorems** — the book's formally stated Definitions / Claims / Lemmas / Theorems, plus our principal formalization targets — are registered in the ledger. **Auxiliary / internal lemmas** (steps that exist only to prove a main theorem) are *not* registered, to keep the ledger from bloating; their nature is noted only as an inline code comment.

**(a) Reference ledger — `ledger/book-reference.md`** (an index; entries split into **one file per lecture / problem set** under `ledger/book-reference/`). The single source of truth: a per-hypothesis, line-by-line correspondence between each main theorem's Lean signature (typeclass instance constraints included) and the hypotheses of the original result in the book. Each entry is **slim** — a per-hypothesis **table** (one row per Lean hypothesis, instances included, with columns *Book hypothesis · Lean hypothesis · Status · Reason*) is the core; surrounding prose is held to a one-line identity, a one-line modeling note **pointing to the code docstring** for any encoding rationale (the ledger references it, never duplicates it), and one-line instances / laundering / verdict lines. Every hypothesis is classified by **one mechanical rule, applied in this order — never a case-by-case judgment** (owner policy 2026-07-27, replacing the three-box scheme):

1. **The book prints it** → **FAITHFUL**.
2. **Without it the statement cannot be written in Lean at all** — typing, decidability, universes, partial functions → **LEAN-ONLY**.
3. **Without it the theorem is false or vacuous** → the book's printed sentence is **defective** → **BOOK-ISSUE**.
4. **Anything else** → **DRIFT** (added / dropped / strengthened — a red alert).

**What "the book prints it" covers: the result's printed context** (`OWNER RULING 2026-11-15`,
recorded in `ledger/STATUS.md`).

- **Where a condition counts as printed.** A condition is **printed for a result** when the source
  states that condition (not a weaker, stronger or neighbouring one) in one of these places: the
  result's own statement; the sentences that introduce it (the same paragraph or the paragraph just
  before); the standing assumptions of the model or section the result belongs to; a definition the
  statement uses (that definition's own printed text, not its section's standing assumptions); a
  footnote attached to any of these; or the result's own printed proof. In the proof, only a
  condition stated on the model's primitives counts: an assumption the proof makes and does not
  discharge (never one case of a case split, or a supposition for contradiction), or a fact about
  them it states and uses. Never a step it derives about the object the result is about.
  A condition the source states only for another model, section or example is not printed for
  this result.
- **What never counts.** A proposition the result asserts, or is asked to show, is never a
  condition printed for it (§2.5). A sentence that announces conditions without stating them
  (*"under reasonable assumptions"*, *"some technical assumptions which we do not spell out are
  needed"*) states none.
- **The import test is unchanged.** Whether a printed condition that the result's own statement
  does not carry enters a registered statement at all is decided as before, by the governing
  precedent key. Under `_precedents.md` `P-8` and `P-189` it enters only on an artifact: a printed
  proof step of that very statement which rests on it, or a compiling counterexample showing the
  statement false without it. Under `P-107` a numbered problem's printed head is carried into every
  part. Where no key governs, `P-8`'s standard applies until the owner sets another. Under any key,
  a condition printed only in the result's own proof enters only on a compiling counterexample,
  never on that proof's own steps.
- **This ruling fixes only the box such a condition lands in.** Once the import test admits it, the
  condition is **box 1**, never box 3. Its *Book* cell quotes the printed words with their page, or
  points at the cell of this entry that does. Carried without that admission, it is box 2 where the
  statement cannot be written in Lean without it, and box 4 otherwise.
- **What box 3 then needs.**
  - The condition is printed **nowhere** in the result's printed context, and the *Reason* carries
    `_format.md`'s fixed clause naming the pages read. On a box-3 row filed under a precedent key,
    that clause is added to the key's wording and is no deviation from it.
  - On the falsity arm, the compiling counterexample's artifact also proves that the witness
    **satisfies every condition printed in that context**.
- **When the witness does not satisfy a printed condition.** A witness shown to **violate** one
  refutes only our registered statement, never the source. That statement then carries the
  printed condition, box 1, and no `BOOK-ISSUE` is filed. A condition the artifact settles
  **neither way** earns no box 3: the item goes back to the prover once to settle it. If the prover
  cannot settle it, or the same condition comes back unsettled a second time, the item escalates to
  the owner: our statement is refuted, and the source's truth is not yet established.
- **Not retroactive.** An entry filed before this ruling stands as filed until it is re-filed under
  it, and no gate condemns such an entry on this ground meanwhile. The re-filing, with the
  `_precedents.md` rows those entries cite, is recorded as owed in `ledger/STATUS.md`; the owner
  schedules it.

A reason is mandatory on every LEAN-ONLY, **OUR-ANSWER**, BOOK-ISSUE, and DRIFT row.

**The authored-deliverable rule — the rows the four boxes do not classify** (owner ruling 2026-07-27, **widened from the Route-D answer form to every route by `OWNER RULING 2026-09-17`**, recorded in `ledger/STATUS.md`). The four boxes classify **hypotheses**. `OUR-ANSWER` classifies the rows registering an **authored deliverable** — an object the **cited page printed an instruction to supply, and whose content that page assigns to the reader**, printing no definiens, criterion or content for it. **Two shapes, and no third:**

1. on a target triage typed **CHARACTERIZE** (Route D, `notes/problem-workflow.md` §9), the **answer form `F`** — the single `def` the entry's Lean-names bullet registers as `F` — rowed in the table under the fixed sentinel **`— (answer form F) —`**;
2. on **any route**, a **`— (definiens) —`** row registering an object a printed instruction on the item's own cited page (*"define …"*, *"suggest …"*, *"formulate …"*, *"state …"*) **demands and renders nowhere**.

**`OUR-ANSWER` on a binder, an instance, or a conclusion row is still itself DRIFT** — those are what a *caller* supplies, and labelling one "ours" is the filing variant of laundering (§2.5, §7 red line 5). **The count follows the page:** where the printed instruction fixes a **number** (*"state **two** properties"*), the entry carries **one `OUR-ANSWER` row per authored object**, each with its own disclosure; otherwise **at most one**. Every other row, `— (conclusion) —` included, is untouched by this rule.

**What this widens, and what it does not.** It widens **which row** may carry the label — nothing else. The four boxes, the disclosure discipline, the freeze, the closure of boxes 2 and 3, and red line 5 are **unchanged and now apply to every `OUR-ANSWER` row**. It reaches only a page that prints an **instruction to supply** and **no content**; where the page prints a description, a criterion or a definiens — however partial — the deliverable renders printed text and the row stays **box 1 FAITHFUL on the transcription, with the rendering election disclosed** (`_precedents.md` `P-15`, `P-23`, `P-25`, `P-27`). **A DRIFT that was only ever a missing label becomes `OUR-ANSWER`; a DRIFT that is a reshaped object stays DRIFT.**

**Widened by `OWNER RULING 2026-09-01` (recorded at `ledger/book-reference/_precedents.md` key `P-11`):** where the cited page prints only a **question** and prints **no formula** for the prose describing the object it asks about, the entry's registered **reading `R`** is rowed under the fixed sentinel `— (our reading R) —` and classified by this same rule, on `P-11`'s mechanical discriminator and its **SAFETY PROPERTY** — every non-equivalent reading registered as its own target, none elected, non-equivalence earned by a compiling separating artifact; register only one and the row is **DRIFT**. It does **not** reach a FORK between two notions the book **does** print. Still at most **one** `OUR-ANSWER` row per entry. **Widened again by `OWNER RULING 2026-09-01 (b-paren)` (recorded at `ledger/book-reference/_precedents.md` key `P-12`):** where the cited page prints a term **bare** inside a **question** and the book prints **two or more** non-equivalent definitions of that term, each already registered, the entry's registered **reading `R`** is rowed under the fixed sentinel `— (unelected reading R) —` and classified by this same rule, on `P-12`'s mechanical discriminator and its **SAFETY PROPERTY** — every printed definition registered as its own target and answered on its own merits, none elected, non-equivalence earned by a compiling separating witness, and the **answers coinciding** under every registered reading, earned by a compiling artifact; register only one and the row is **DRIFT**. Still at most **one** `OUR-ANSWER` row per entry.

**Boxes 2 and 3 are closed to an authored deliverable, always.** LEAN-ONLY on one is the filing variant of laundering (§2.5, §7 red line 5) — the authored object *is* the mathematical content. BOOK-ISSUE is a falsity claim about a **printed sentence**, and a book-silent deliverable has none; worse, an `F`-side box 3 would accept the very object that blocks the hard direction as a licence to *enlarge* the answer. **Two provenances, decided by transcribing the cited page** — they arise on shape 1; on shape 2 provenance 1 cannot arise, the page's printing no content being the trigger itself, so a shape-2 row is **always `OUR-ANSWER`**:

1. **The book prints the answer form** → **FAITHFUL — by correspondence, never by citation.** The audit gate produces either a **compiling `F_book ↔ F_Lean`** (with `F_book` an independent Lean rendering of the printed sentence) or a **compiling separating witness**; a surviving separation is **DRIFT** — *a reshaped `F` is the characterize-form of laundering* — and neither artifact compiling is a **FORK**, never a FAITHFUL on prose.
2. **The book prints only the question** ("characterize …", "what can you say about …") → **`OUR-ANSWER`**. It is not FAITHFUL — there is no book sentence to be faithful to — and it is not DRIFT, because nothing was reshaped. **An `OUR-ANSWER` item reaches `DONE` on the pipeline's own verdict** — audit gate (auditor → audit-judge) → reviewer → problem-supervisor — with **no per-item owner election**.

**`OUR-ANSWER`'s fixed disposition — the open declaration, one sentence, three places.** The *Book hypothesis* cell carries the book's printed **question** (shape 1) or printed **instruction** (shape 2) quoted verbatim with its page; and one of the two sentences below stands **character-for-character** in the ledger row's *Reason*, in the **registering declaration's docstring**, and in the item's `STATUS.md` note. **The shape picks the sentence; it is never paraphrased and never blended:**

> `ANSWER-FORM: OURS — the book prints only the question; F is ours, not Rubinstein's.`

> `ANSWER-FORM: OURS — the book prints only the instruction to supply it; this object is ours, not Rubinstein's.`

On an entry whose source is not the Rubinstein book, the sentence ends `not the source's.` in place of `not Rubinstein's.`; an entry filed earlier with `not Rubinstein's.` stands as filed until it is re-filed.

The entry's Verdict line names the count and the shape — *"one **OUR-ANSWER** row (the Route-D answer form, openly ours; the book prints only the question)"*, or *"⟨n⟩ **OUR-ANSWER** row(s) (the authored deliverable(s), openly ours; the book prints only the instruction to supply them)"* — **never "all rows FAITHFUL"**. Any one of the four presences missing ⇒ the row is **DRIFT**.

**Variant — the cited page NAMES the answer form and defines it nowhere** (`PANEL RULING
2026-09-05`, `ledger/panel-rulings.md`; flagged **`OWNER-REVIEW`**, executed
**provisionally**, reversible by the owner). A page can print an **assertion** that *names* an
answer form without printing its **definiens** — so it neither prints the form nor asks a
question, and neither box's trigger fires as worded. Box 1 is unavailable: its first conjunct
requires the page to print the **form**, a definiens and not a name, and `_format.md`'s
unconditional bound is *"never a FAITHFUL rendered on prose"*. **Box 2 governs**, on its own
operative ground — there is no printed sentence rendering `F` to be faithful to, and nothing
was reshaped. Two things change and **nothing else**: the *Book* cell carries the printed
**naming** sentence in place of a printed question, and the declaration reads

> `ANSWER-FORM: OURS — the source names the form and defines it nowhere; F is ours, not the source's.`

**`F` is NOT re-cut — the label, never `F`'s shape** — and the freeze, the three other
presences, the Verdict line naming the one `OUR-ANSWER` row, and every other row of the entry
stand exactly as above.

**The freeze — on every `OUR-ANSWER` row, both shapes.** The authored deliverable is **frozen** at the commit of the audit gate's statement-only early-pass `AUDIT-VERDICT`; the row records `FROZEN <sha>` together with the unregistered helper `def`s it unfolds to. *(On a Problem-Set problem that pass no longer exists and the anchor is the commit that registers the object — §2.10, *The per-problem audit gate*.)* **Changing it — its own body or any named helper — after a prover has been *dispatched* on either direction is DRIFT, whatever the new object's merits**, and escalates to the **owner** (a scoping call). **This is what stops the widening from becoming a back door:** without it an authored property could be quietly re-cut to whatever makes the proof go through, which is exactly red line 5. Dispatch is read off the audit-log slice, `blocked.md`, and `STATUS.md` — **never** off whether a `sorry` was removed; an ordinary `BLOCKED` is a dispatch. A change with no dispatch yet is not a break: re-run the early pass and re-freeze. An `F` that must genuinely change after a dispatch takes `problem-workflow.md` §9.4's honest partial characterization, never a silent re-cut.

**One standard, everywhere — no second description** (owner instruction 2026-07-27). Two controls make it computable rather than urged:

- **The precedent index — `ledger/book-reference/_precedents.md`.** Before classifying a book-absent condition or a recurring modeling situation, the statement-smith greps it. Listed ⇒ the entry **must** use the listed box and the listed wording, citing the key; deviating is **DRIFT**. Not listed ⇒ the smith **adds the row in the same change** (no backlog), naming this entry as the setter. The **audit-judge** checks every row against the index; a divergence not amended in the same change is finding **`PRECEDENT-CONFLICT` → DEFECT → statement-smith**. Amending a precedent row obliges re-filing **every** entry listed in it — a standard can be changed, never forked.
- **No book-absent FAITHFUL binder.** A row whose *Lean* cell is a **binder or a typeclass instance** and whose *Book* cell carries **no transcribed book text** (`—`, "no book premise", "book-absent") may **never** be FAITHFUL: it is box 2, 3, or 4, each with its mandatory artifact. Finding: **`NO-BOOK-FAITHFUL` → DEFECT → statement-smith.**
- **The pipe rule — a record whose columns have shifted is not a record** (owner ruling
  2026-08-20, closing the `MALFORMED-TABLE-ROW` class escalated 2026-08-13). Every literal
  `|` inside a ledger table cell is written **`\|`**, **code spans included**, because
  GitHub-flavored Markdown splits a row on pipes *before* it parses inline code; an
  unescaped content pipe shifts every later cell and the *Status* label is then read out of
  the wrong column. **The check is column-assigned, never count-based** —
  `python3 tools/check_ledger_tables.py` reads the cell at the header's `Status` index —
  since escaping the *delimiter* pipe restores the cell count while leaving the label in the
  wrong cell. The command is quoted **bare** — its own default corpus is the whole ledger, and
  that bare string is canonical everywhere, so the audit-judge's re-run computes the same host
  list wherever it read the rule. **Pass the script no flag it does not know:** an unknown flag
  exits **2** and the census did **not** run — never read a 2 as clean (repaired 2026-08-23; it
  previously accepted any flag and exited 0). Finding: **`MALFORMED-TABLE-ROW`**, routed **by host** (a
  `book-reference/` row → statement-smith; a `STATUS.md` / `blocked.md` row → that file's
  writer; an `audit-log/` entry → that entry's own author, in a new entry).
  **This class is never a `RECORDED-ITEM` (§2.10) — both codes, every host, fully blocking.**
  **It is also the one class that routes REPO-WIDE, outside the item's auditable corpus**, by the
  printed *Unchanged* clause of §2.10's *The one-round gate*, Rule 1: the bare command's own
  default corpus is the whole ledger, and every host it returns is condemned, never
  `OBSERVATION`. A
  demotion of the `CELL-COUNT` half was drafted under the 2026-08-23 recordkeeping ruling and
  **rejected on the tool's own source**: `tools/check_ledger_tables.py` appends `CELL-COUNT` and
  **`continue`s**, so a column-shifted row never reaches the `STATUS-LABEL` check. `CELL-COUNT` is
  therefore *the code a shifted Status label produces*, not evidence that none shifted — verified
  2026-08-23 on a row whose `DRIFT` had been pushed into the *Reason* column. Demoting it would
  have inverted the column-assigned rule stated just above, and would have made every malformation
  of `ledger/book-reference/_precedents.md` permanently demotable, its header having no
  classification column at all. Full statement, with
  the sibling **`FIGURE-ROW`** rule (no row is FAITHFUL on a printed figure):
  `ledger/book-reference/_format.md` *Iron laws*.

**LEAN-ONLY is strictly limited to conditions that change no mathematical content.** A book-absent condition whose removal makes the statement **false** is **never** LEAN-ONLY, however good the reason — *"the book presupposes it anyway"* included; it is **BOOK-ISSUE**. Any doubt about whether a book-absent binder is content-neutral resolves to **BOOK-ISSUE**, never LEAN-ONLY.

**BOOK-ISSUE's fixed disposition — two entries, never one** (now the standard handling): the book's printed sentence stays registered **verbatim and untouched**, its item recorded `BOOK-ISSUE` — never `DONE`, awaiting the owner's ruling on the printed claim (`notes/problem-workflow.md` §4.2 — **that ruling has since been given, standingly: see the STANDING ANSWER paragraph below**); **our corrected version is registered separately as a self-set target** (§1), carrying the added condition **openly stated** in its ledger row (status **BOOK-ISSUE**, reason mandatory), its docstring, and `STATUS.md`. A BOOK-ISSUE row **never stands alone**: without its paired book-literal record, the book's false claim has been silently "fixed" — laundering (§2.5). Box 3 is a **falsity claim**, so it is earned exactly as §2.10 requires — a **compiling counterexample**, never prose. This applies to lecture items and Problem-Set items alike.

**STANDING ANSWER — the printed sentence is never amended, so a `BOOK-ISSUE` is a TERMINAL state** (`OWNER RULING 2026-08-10`, recorded in full in `ledger/STATUS.md` — or, for a block predating the 2026-08-20 campaign, in `ledger/STATUS-archive.md`). `notes/problem-workflow.md` §4.2 Step 2(i) reserves to the owner exactly one question — *whether the **printed claim itself** is amended, restoring the book's presumed intent* — and the owner has now answered it **standingly, for every item, present and future: NO.** The book's printed sentence is **never** rewritten to what we believe Rubinstein meant; it stays registered verbatim and untouched, `BOOK-ISSUE`, never `DONE`, and our separately registered corrected version **is** the project's answer and the whole remedy required. Consequently a book-literal `BOOK-ISSUE` record is at its **terminal, correct, finished state** — **not** an open debt, **not** blocked, **not** something anyone is waiting on: no session routes it to a worker, escalates it, or counts it unfinished on this ground, and **a run that ends with `BOOK-ISSUE` items outstanding is a COMPLETE run**. **This answers that one question and widens nothing else — read this before citing it:** the **two-entry discipline stands in full** (a corrected target without its paired book-literal entry is still `ORPHAN-BOOK-ISSUE`, still a defect); a `BOOK-ISSUE` is still **earned, never assumed** — box 3 still demands its compiling counterexample; the **audit gate still owns that verdict**, so whether a *particular* row is correctly filed box 3 remains an open question for the gate, which this ruling does not settle; and it grants **no** licence to add a hypothesis to a false statement (§2.5, red line 5) — "do not amend the book" is the opposite of a rescue.

**The one carve-out — a printed *question* owes no book-literal record** (owner ruling 2026-08-04a). The two-entry disposition presupposes that the book **printed a sentence** our version departs from. Where the cited page prints only a **question** — *"characterize …"*, *"what can you say about …"* — there is no printed claim to register verbatim, and manufacturing one would oblige the statement-smith to **author a conclusion the page does not print**: precisely the laundering the two-entry rule exists to prevent. So a target whose book text is a printed question **owes no paired book-literal record**, and that absence is never `ORPHAN-BOOK-ISSUE`. The honesty obligation is carried instead, in full, by the **`OUR-ANSWER`** discipline — the answer form filed `OUR-ANSWER`, its open declaration standing character-for-character in all four presences, and the Verdict line naming it. **Scope, strictly:** this reaches only the *book-literal record*, and only where the cited page prints no claim. It changes no box, licenses no added hypothesis, and leaves the two-entry disposition untouched wherever the book **does** print a sentence — there both entries stay mandatory. A book-absent row filed FAITHFUL is unaffected and remains `NO-BOOK-FAITHFUL`. **Provenance is settled by transcribing the cited page, never by inference.**

A main theorem carrying any **DRIFT** must never be marked done; a **BOOK-ISSUE** row is admissible only on the corrected self-set target, under the two-entry discipline above. An **`OUR-ANSWER`** row never blocks `DONE`; a **DRIFT** always does, the answer-form row included. The entry is updated in the *same* change as the signature: no backlog, and no unclassified hypothesis. The exact field-by-field format lives in `ledger/book-reference/_format.md` (the ledger's own spec + example entry); §2.8 fixes only these invariants.

**(b) Audit log — `ledger/audit-log.md`** (the index + format spec). An append-only history of audit actions — what was checked against the book and what was found. Entries are split into **one file per lecture / problem set** under `ledger/audit-log/`, and each audit is recorded as **two short entries** in the mandatory templates defined in that file's header — the auditor's `AUDIT-FINDINGS` (checks run, each finding with its artifact, `#print axioms`; **no verdict line**) and the audit-judge's `AUDIT-VERDICT` (the verdict + one adjudication line per finding), each ≤ ~20 lines. **The cap is a drafting target — ≤ ~20 lines AND ≤ 2,500 bytes, measured EXCLUDING the `DISPOSITIONS` and `RECORDED-ITEMS` fields, and ADVISORY: never a routed finding, never a bar to a PASS** (`ledger/audit-log.md`, owner ruling 2026-08-23) — the line cap alone stopped binding once lines reached 654 bytes, and those two fields sit outside both caps so a large class and every deferred finding are still recorded in full. It records *events over time*; `STATUS.md` records the *current snapshot*. The two must not duplicate each other.

**Evidence must survive a fresh clone — and a docstring is not an audit log** (owner ruling 2026-07-29, restoring the project's own long-standing practice rather than adding to it). The two carry different obligations because they are different kinds of writing:

- **An audit-log entry is an event record.** It says *what was run and what came back*, at a moment in time, and it may cite the scratch artifact that existed then — `scratchpad/…`, exit code and all. That is what a log is for, and ~196 such citations already stand across the slices. **Unchanged.**
- **A `.lean` docstring is durable, shipped content.** It makes a standing claim to every future reader of the code. **It may never cite a path under `scratchpad/`, or any untracked location, as its evidence** — the file is absent from a fresh clone and a `git clean` erases it locally, so the citation points at nothing while *looking* like proof. That is worse than no citation.

So a docstring assertion of mathematical fact carries **one of**: (i) a **book line**, quoted with its page; (ii) the **fact stated plainly**, with no file pointer (*"on `Z = {0,2}` it fails"*); or (iii) a pointer to a **tracked** record — the item's `audit-log/` entry, which holds the artifact's provenance. **With none of the three, the sentence comes out.** The auditor reports a scratch-path citation in a `.lean` file as a finding; the audit-judge computes it as a defect routed to the statement-smith.

**Why this is a restoration, not a new standard:** `main` carries **zero** such citations in `Rubinstein/`. The practice appeared only inside one run's worktrees, where the audit gate caught it. Adding a tracked evidence directory was considered and rejected — it would have created exactly the two-standard split (old items without artifacts, new ones with) that §2.8's uniformity discipline exists to prevent.

**(c) Check script — `tools/audit_main_sig.sh` (planned; not yet built).** Two independent lines of defense, both required:

- **Script — code ↔ ledger (mechanical, first line).** Extracts each main theorem's actual hypotheses (typeclass instances included) from its Lean signature and compares them item-by-item with the ledger; any mismatch is a FAIL. It also checks mechanically that no `sorry` remains and that `#print axioms` is clean (no `sorryAx`, no suspicious axioms).
- **Human / audit gate — ledger ↔ book (mathematical, second line).** Judges whether the book-hypotheses recorded in the ledger are truly faithful to Rubinstein's text. This needs reading the book and is never delegated to the script.

**Why deferred.** Extracting hypotheses from Lean code depends on the actual signature style of Lecture 1, the final ledger format, and the shape of the instance constraints that Mathlib reuse introduces — all unknown until Lecture 1 builds. Writing the script without a real sample would almost certainly mismatch the real code and fail. So script development is deferred until Lecture 1 is through, using the finished theorems as test samples. Until then, ledger and log are checked entirely by a human / the audit gate (the auditor's evidence, the audit-judge's verdict).

### 2.9 Division of responsibility — single owner, no buck-passing

The work is split across specialized roles — the extract → survey → state → plan → search → prove → audit → review pipeline (see `.claude/agents/` and `notes/workflow.md`) — and that split is only trustworthy if accountability is unambiguous. The governing rule is **single owner**: every quality guarantee belongs to exactly one role, never shared. Shared ownership is no ownership — it is precisely the seam where failures slip through and roles blame one another. Faithfulness in particular is owned link by link: the extractor owns the informal statement's fidelity to the book; the statement-smith owns the Lean signature's fidelity to that informal statement; the prover owns that the proof is real; the auditor owns surfacing, with compiling evidence, whatever still slipped through; the audit-judge owns the verdict rendered on that evidence. So every defect traces back to exactly one owning stage.

Two rules keep the seams clean, both binding: (1) **never silently fix an upstream defect** — if the input you were handed is itself wrong, stop and flag it back, rather than quietly patching it (a quiet patch hides who erred and corrupts the audit trail) or quietly ignoring it; (2) **never punt a known defect downstream** — never ship below-bar work in the hope that a later stage (the auditor, the reviewer) will catch it; your bar is met at your own stage. **One exception, and it is computed rather than chosen:** a finding the audit-judge has itself computed into `RECORDED-ITEMS` under its printed closed non-blocking set (§2.10) is *sustained, routed and openly carried*, not punted — it is deferred to a named owner at a named boundary, and the item's status says so in writing (`DONE (records open: n)`). No other role may defer anything on this ground, and the router defers nothing. This holds whether the roles are played by separate subagents or by one agent wearing each hat in turn.

**The orchestrator is a router, not a contributor — and this is absolute. This is the single canonical statement of the rule; §2.10 and red lines §7.9–§7.11 point here rather than restate it.** The orchestrating (main) agent coordinates *only*; it produces **no mathematical content of any kind** and exerts **no subjective influence whatsoever** on the workers or on the handoffs between them. It is categorically forbidden to put into any worker's brief its own proof, its own **proof sketch / "suggested route" / per-step strategy**, a Lean signature, definition, encoding, or formula it wrote or co-wrote, a **design** choice (how to model something), or a **faithfulness / scoping judgment** — *nothing* mathematical, however small and however certain it feels. **Nor any guidance on *how* to do the work:** not "the specific things to pin down", not "what to check / focus on", not "how to approach it", not a worked recipe or hint — a worker's *method* comes **solely** from its own role file (`.claude/agents/<role>.md`), and the orchestrator never coaches. Every such call — which encoding to use, whether a statement is faithful, what the formalization target includes, even whether a proof needs a Mathlib-lemma search or a statement a vocabulary search (so the **scout** — for every item that has a proof — and the **surveyor** — for every item, Definitions included — are **standard steps, never skipped at the orchestrator's discretion**; §2.1) — belongs to the owning worker, or is escalated to the human; the orchestrator decides only *which worker runs next, on which item*. When it carries one worker's output to the next it relays that output **verbatim**, adding, trimming, paraphrasing, or "improving" **nothing** of its substance — so a task brief contains only: which item, neutral logistics (book location, file paths), the **verbatim** output of upstream workers, and "act per your role file." The reason is exact and was learned the hard way: the instant the orchestrator injects content *or influence*, the worker it briefs stops being an independent link and merely **ratifies the orchestrator's hidden work** — the division of labour and the audit's independence collapse, and a wrong idea (e.g. a subtly *false* statement) is laundered through the worker's name. A "helpful hint" is precisely the failure this rule forbids. (Operating detail: `notes/workflow.md` §1, §3; the red-line form: §7.9–§7.11.)

### 2.10 Gates, write-permissions, and loop-back discipline

The single-owner rule (§2.9) fixes not only *who owns each guarantee* but *who may
write what*, *which gate catches what*, and *what happens when a gate finds a defect*.
All three are binding; the operational tables are in `notes/workflow.md` §5
(loop-backs) and §7 (the lane matrix).

**Write-permissions — only two roles touch Lean.** Only the **statement-smith** (Lean
signatures / definitions, the file/section docstrings, the item's entry in its
`book-reference/` lecture file, `import` lines) and the **prover** (proof bodies, auxiliary lemmas,
**proof-internal auxiliary `def`s — non-ledger data scaffolding such as a constructed
relation, which cannot be a `lemma` because it is data, not a proof**, `sorry`-debt
lemmas) may edit a `.lean` file. (A `def` that is a **registered book concept /
formalization target** stays the statement-smith's; only *proof-internal, unregistered*
`def`s are the prover's — the same boundary as auxiliary lemmas.) The **extractor**, **surveyor**,
**planner**, **scout**, **auditor**, **audit-judge**, and **reviewer** are **read-only on
the code** — the surveyor and scout use scratch files only, the planner returns text only,
the auditor writes only its own `AUDIT-FINDINGS` (and `IN-ROUTE ARTIFACT VERIFICATION`) entries
in the item's file under `ledger/audit-log/` plus scratch evidence files (compiling probes; never a
repository `.lean`), the audit-judge likewise only its own `AUDIT-VERDICT` (and `IN-ROUTE ARTIFACT
VERIFICATION`) entries plus scratch probes, and the reviewer only its own **`CLOSE-OUT-VERIFICATION`** entries in the item's
`ledger/audit-log/` slice (*The one-round gate*, Rule 2) plus scratch files — nothing else, and
never another author's entry. **The four problem-pipeline workers**
(`notes/problem-workflow.md`) are **read-only on the code** too: the **problem-triage** and
**research-scout** return text only; the **witness-constructor** writes only a scratch
`.lean` for `decide` probes; the **problem-supervisor** writes only its own
`TERMINAL / REFEREE` verdict entries in the item's `ledger/audit-log/ProblemSetN.md` slice.
Every audit-log slice is **append-only with fixed entry authors, each the single owner of
its own entry type** — a lecture slice has three (auditor: `AUDIT-FINDINGS`; audit-judge:
`AUDIT-VERDICT`; reviewer: `CLOSE-OUT-VERIFICATION`), a problem-set slice four (those plus the
supervisor's `TERMINAL / REFEREE`), and on either the auditor and the audit-judge also each write
their own `IN-ROUTE ARTIFACT VERIFICATION` entries; none may edit, amend, or delete another's entry (a judge or
supervisor whose re-derivation contradicts an earlier entry records that in **its own**
entry and routes the defect — §2.9). The
orchestrator **never edits a `.lean` file**. A **`sorry`** may be placed or removed
only by the statement-smith (the initial `sorry` on a fresh named signature) or the
prover (lifting genuine debt onto a named top-level lemma, and discharging it) — no
other role touches one.

**Audit ≠ review, and audit is never skipped.** Gate (b) is the **only** stage that
catches an unsound or unfaithful proof — `#print axioms` and no hidden `sorry`, every
hypothesis faithful to the book, no laundering, no cycle, not vacuous — and it is **two
roles in fixed order**: the **auditor** (stage 5a) produces artifact-backed findings and
**renders no verdict**; the **audit-judge** (stage 5b) adjudicates every finding in
writing and renders the gate's only verdict (**PASS / PASS-WITH-RECORDED-ITEMS /
DEFECT → owning stage**). The split
is measured, not stylistic: a single role holding both jobs rationalized its own findings
at the verdict step (149/149 forward passes, none on a judgment call ever failed). The
**reviewer** (stage 6) is final acceptance — build green, zero `sorry`, every finding
resolved, library-grade — **relying on and confirming** the judge's verdict but **not**
re-doing the audit and **not** itself a fake-proof catcher. Auditor → audit-judge →
reviewer is fixed; review is **never** a substitute for audit, and the orchestrator never
routes an item to review without an audit-judge **PASS** or **PASS-WITH-RECORDED-ITEMS**.

**The third verdict — `PASS-WITH-RECORDED-ITEMS`** (owner ruling 2026-08-23: *recordkeeping
strictness may be relaxed; the mathematics may not*). Measured first, because the rule is only
as good as its evidence: of 1,295 adjudications 974 (75%) are NO-DEFECT; of 124 DEFECT verdicts
91 (73%) condemn nothing mathematical; of 282 statement-smith condemnations 267 (95%) condemn a
sentence, a label, a citation, a row or a pipe; **no proof has ever been condemned unsound**; and
no item in 205 rounds has ever passed in one. The gate was spending rounds policing records about
mathematics that was already right. So the judge may now render a **third** verdict: every
sustained finding is real, adjudicated and routed, **and every one of them falls inside a closed,
printed, exhaustive NON-BLOCKING set** — the item proceeds to the reviewer, its `STATUS.md` row
reading **`DONE (records open: n)`**, never bare `DONE`.

**Three properties make this safe, and none is negotiable.** (i) **The list is INVERTED and
CLOSED** — what is printed is the non-blocking set (the *form* of a record: citation
format, a resolving stale coordinate, a stale count or file list in a dated
block, a scratch-path citation's form, a colliding identifier, a naming/reuse note, a style lint,
a glyph). Anything not on it **blocks**, with no residual discretion; *"it is only recordkeeping"*
is not a reason. (ii) **The item is not finished.** A RECORDED-ITEM is deferred to a **named owner
at a named boundary** — a problem set → the problem-supervisor's terminal boundary for that
problem; a lecture → the lecture-complete / merge gate — closed out by **one brief per owning stage named in the `RECORDED-ITEMS` field**, reading that stage verbatim off the field and re-routing nothing (§2.9): a `book-reference/` row or a `.lean` docstring → a **statement-smith** brief; a `STATUS.md` / `blocked.md` row → **that file's writer**; an `audit-log/` entry → **that entry's own author, in a new entry** (append-only, red line 12). **The arms are bounded by Rule 1's corpus** (*The one-round gate*): a `blocked.md` row, and any `audit-log/` entry that is not an **(E)** host, are **out of corpus** — such a record is never a `RECORDED-ITEM` in the first place, and is carried as an **`OBSERVATIONS`** line instead. Each brief names only the `ledger/audit-log/` slice and the item IDs; each worker reads the `RECORDED-ITEMS` entries itself and repairs **only the hosts in its own lane** (`notes/workflow.md` §7 lane matrix). However many briefs the batch needs, the close-out is **a write, then a machine verification run by the reviewer — never an audit**: no auditor dispatch, no audit-judge dispatch, and **a batch closes exactly once** (*The one-round gate*, Rule 2, below). (iii) **The boundary list below stays blocking.**

**Recordkeeping that carries MATHEMATICAL FORCE — always blocking, never a RECORDED-ITEM.** Form
is releasable; these are content wearing a record's clothes: **1.** a four-box **Status** cell on a
load-bearing condition (a `MALFORMED-TABLE-ROW` that shifts one included); **2.** a **Book** cell
transcription where it is the only provenance; **3.** a **Reason** cell that *is* the warrant —
*delete-test*: strike the sentence, and if the Status label is left with no stated ground it stays;
**4.** the `UNDISCLOSED-ELECTION` disclosure, its "does it bite here" clause included; **5.** the
**`OUR-ANSWER` four presences**, character-for-character, wherever they sit; **6.** `FROZEN <sha>`
and `F`'s helper `def`s; **7.** a two-entry `BOOK-ISSUE` pairing whose corrected target is missing;
**8.** **undeterminacy on a load-bearing object** — a surviving `FORK` / `NEITHER-SETTLED` /
not-yet-established (*no warrant at all blocks exactly as hard as a circular one*); **9.** a
counterexample scan that **succeeded**; **10.** **any durable sentence about what was proven, or
about what the book prints, that an artifact or a printed line refutes** — the largest
round-generator in the record (60 of 151). **Detection is not narrowed**: every such sentence is
still found, condemned and **removed**. Its *disposition* is fixed by the **L1–L8 positional test**
of *The one-round gate*, Rule 3, below — **LOAD-BEARING ⇒ blocking exactly as before; DECORATIVE ⇒
struck in the same round**; **11.**
`CLOSURE-INCOMPLETE` / `CLOSURE-UNREPAIRED` whose KEY is itself blocking; **12.** **check 1** —
never downgraded to a RECORDED-ITEM in any mode, and never skipped or collapsed beyond the
omission its own mode's skip set prints (`.claude/agents/auditor.md`, *Modes*); **13.** the **anachronism closure trace** — a green build
certifies acyclicity, never book order.
**Meta-rule, learned from two rejected proposals: never let an audit's domain be fixed by a cell
the audited party wrote.**

**THE ONE-ROUND GATE — three rules** (`OWNER RULING 2026-09-01`, recorded in `ledger/STATUS.md`;
this is the canonical statement, and the role files carry only its operative half). Measured over
2026-08-20 → 2026-09-01: of **82** routings, **73** went to the statement-smith and **0** to the
prover; no signature and no proof body was condemned once, and nine verdicts open by exculpating
the mathematics outright. **8 of the 10 sustained findings** in the campaign's last three rounds
were written **by the gate itself**, four of them by the very round that condemned them; one
`PS4-P8` round's DOMAIN swept **48 hosts across 9 files** — governing documents and three other
lectures' ledgers — while the item's **own** 107 hosts returned **1** condemned; and six successive
close-out rounds each declared itself *"the one close-out docs-only re-audit owed"*. The gate had
become a producer of its own audit surface. **Nothing that has ever caught a mathematical defect is
released** — the preserved core is printed at the end of this block.

**Rule 1 — the item's auditable corpus is CLOSED, PRINTED and EXHAUSTIVE.** Every DOMAIN a gate
enumerates for an item is bounded by this list, and **nothing outside it is a condemnable host of
that item**: **(A)** the item's own `.lean` file(s) — every registered signature, definiens, proof
body, `import`, comment and docstring; **(B)** the item's `book-reference/` entry **and its paired
book-literal entry** — every table cell and every bullet; **(C)** the item's `ledger/STATUS.md`
**row** — its *Status* and *Notes* cells; **(D)** the **Status / Book / Lean cells only — never the
prose** — of (i) every `book-reference/` row registering a declaration in the item's own **check-7
dependency closure** and (ii) every `_precedents.md` key the item's entry **cites or is bound by**
(typically 0–3), these two being the hosts on which a laundered inherited definiens and a circular
classification standard have **actually** been caught; **(E)** an `audit-log/` entry **that a
shipped docstring or ledger cell of this item names as its warrant** (cure (iii)) — in corpus for
**exactly the claim it warrants**: the pointer must resolve and the entry must contain the asserted
fact. **Outside every item's audit domain, and never routed by an item's gate:** any other
`audit-log/` entry; any governing document (`CLAUDE.md`, `notes/*`, `_format.md`, the body of
`_precedents.md`, `.claude/agents/*`); any dated block or banner of `STATUS.md`; any other item's
entry or row; `notes/proof-playbook.md`; `notes/construction-library.md`; `ledger/departures.md`.
**And no gate condemns a sentence a gate wrote** — its own entry, another round's entry, or a count
a prior verdict computed — the same principle the durable-prose contract's rule 4 already applies to
a scratch file and a handoff report. **Carve-out, absolute:** that clause reaches a gate's
**narrative prose only**; a gate's **completeness apparatus** — its DOMAIN command, its disposition
list, its check-run list, its `RECORDED-ITEMS` and `STRIKE-LIST` fields — **stays in domain**, so
`CLOSURE-INCOMPLETE`, `CLOSURE-UNREPAIRED` and a **missing mandated gate record** are untouched and
still ⇒ not PASS (red line 13). **Something wrong outside the corpus** is recorded in the gate's own
entry under the mandatory **`OBSERVATIONS`** field — *host · what is wrong · the artifact* — which
**routes nothing, blocks nothing, and enters no `RECORDED-ITEMS` batch**;
`OBSERVATION: <host> · <what> · <artifact>` **is a complete disposition**, and the auditor's *"'out
of scope' is itself a finding"* clause does **not** reach it. The unit boundary — a problem set →
the problem-supervisor's `TERMINAL` entry; a lecture → the lecture-complete / merge gate — reads the
accumulated `OBSERVATIONS` **once** and dispatches **at most one brief per owning file**, off the
critical path. **Unchanged:** bare `python3 tools/check_ledger_tables.py` keeps its whole-ledger
default corpus, and `MALFORMED-TABLE-ROW` stays fully blocking on every host it returns.
**Transition, one-time:** every currently-open `RECORDED-ITEM` whose host this rule moves out of
corpus is **closed `OUT-OF-CORPUS`** by the next gate that reads the batch, recorded once in that
gate's own entry and re-recorded as an `OBSERVATIONS` line — no batch stays open on a host no gate
may audit.

**Rule 2 — the close-out is a write, then a VERIFICATION; never an audit.** A `RECORDED-ITEMS`
batch is closed out by its named owners' writes and then verified. Every RECORDED-ITEM is by
construction inside the closed printed non-blocking set. So a close-out **whose every record has a
documentary host** — a `book-reference/` cell or bullet, a `.lean` comment or docstring, a
`STATUS.md` cell — owes **no auditor dispatch and no audit-judge dispatch**: a form repair, verified
`FIX-CATEGORY docs-only`, cannot become a mathematical defect. It owes the **close-out
verification**, run by the **reviewer** at the unit boundary — machine commands, no judgment:
**(1)** the **`FIX-CATEGORY` verification matched to the record's own host**
(`OWNER RULING 2026-09-17b`, below); **(2)** **check 1 in full, never demoted** (boundary item 12) —
root `lake build` exit 0, `#print axioms` on the item and every helper, no `sorryAx`; **(3)** per
recorded host, the recorded test re-run to zero hits **or** Rule 3's per-host pure-deletion diff;
**(4)** every **Book cell** the close-out diff touches
(`git diff <gated sha>..HEAD -- ledger/book-reference/`) re-verified against the **printed page**,
typically 0–3 cells; **(5)** the column-assigned **four-box census** byte-identical to the
pre-close-out census, unless a Status change *was itself* the recorded item. **Graded outcome, so a
failure is not a new gate round:** a failure of **3, 4 or 5** is re-dispatched **once** to the same
owning writer — no gate, no panel; a failure of **1 or 2** escalates to the owner / the escalation
panel. **A close-out never opens a batch**, never records `RECORDED-ITEMS`, and cannot re-arm red
line 14's gate-re-pass clause. **A batch closes exactly once.** The reviewer records this as its own
**`CLOSE-OUT-VERIFICATION`** entry in the item's `ledger/audit-log/` slice — a **fourth entry type
with a fixed author**, appended, never editing another author's entry (red line 12).

**Command 1 follows the record's own host** (`OWNER RULING 2026-09-17b`, recorded in
`ledger/STATUS.md`). Command 1 read *"the four-instrument `FIX-CATEGORY docs-only` verification"*
unconditionally, and that made the rule **unsatisfiable for a record whose host is a Lean
declaration**: the gate files such a record non-blocking and defers it, while its cure lives in
**code** — delete a re-derived lemma, collapse one notion at two arities — so the batch cannot be
`docs-only` by construction and command 1 fails however correct the repair. Measured: five records
across three problems in three days, handled three inconsistent ways, one panel returning
`PANEL-UNDECIDED` because amending a governing document is not a panel's to do. So:

- **Every record documentary** → command 1 is the **four-instrument `FIX-CATEGORY docs-only`
  verification, the transitive-import-closure instrument included and mandatory**, exactly as
  before, and no auditor and no audit-judge are dispatched. **Unchanged.**
- **A record whose host is a Lean declaration** → command 1 is instead: **the writer's declared
  `FIX-CATEGORY` for that record, verified on that category's own instruments, and the gates that
  category re-runs under red line 14 run in full on the affected item before the close-out is
  verified** — a `proof` change → auditor → audit-judge → reviewer; a `signature/definition` change
  → prover → auditor → audit-judge → reviewer. That is **not** a new gate round for the batch: it is
  the ordinary loop-back for that one change, and it is what replaces the `docs-only` guarantee
  rather than waiving it.
- **A mixed batch** runs **both halves, each over its own records**, and the batch is verified only
  when both pass.

**This widens how a repair is VERIFIED — never what may be deferred.** The closed printed
non-blocking set is untouched, so nothing newly becomes a RECORDED-ITEM; the
mathematical-force boundary list still blocks; a batch still closes exactly once; and commands 2–5
are unchanged and still run in full. **The guarantee that a "minor cleanup" did not change the
mathematics is now obtained the honest way — by running the checks that change actually owes —
instead of by forbidding the repair.** Where a record's cure is rejected on its own merits (§2.3's
grow-on-demand, §3.2's *split files, not proofs*), the honest close is that finding **recorded with
its reason by the owning writer**, not a cut forced through to satisfy a command.

Its ordinary
acceptance precondition (an audit-judge `PASS` / `PASS-WITH-RECORDED-ITEMS`) is satisfied by the
**gating** round's verdict: a close-out has **no** `AUDIT-FINDINGS` / `AUDIT-VERDICT` pair of its
own and **is never sent back for one**.

**Rule 3 — load-bearing blocks; decorative is struck in the same round.** Boundary item 10's
**disposition** is decided by a **positional** test applied to where the sentence sits, **never to a
cell the audited party wrote**. **LOAD-BEARING iff striking it leaves one of these with no
remaining stated ground in its own host** — closed, numbered, exhaustive: **L1** a four-box
**Status** label on a row of the item's table; **L2** a **Book** cell's transcription (the sentence
*is* the transcription); **L3** the `UNDISCLOSED-ELECTION` disclosure or its *"does it bite here"*
clause; **L4** any `OUR-ANSWER` presence, any `RECORD-SHAPE` presence, `FROZEN <sha>`, or `F`'s
helper-`def` list; **L5** the two-entry `BOOK-ISSUE` pairing's open statement of the added
condition; **L6** a sentence inside a `/-- … -/` docstring that is **a mandated fixed-form sentence
per `_format.md`** or **transcribes a book line** — *everything else inside a docstring is
decorative by position*; **L7** the item's `STATUS.md` ***Status*** cell (the *Notes* cell is
**never** L7); **L8** the record's **only** durable statement that a load-bearing step is
**unproven / not-yet-established / whose warrant was rejected as circular**, or that a printed
hypothesis or conjunct was **dropped or weakened** in the registered statement. **Printed
tie-break:** a sentence whose L-test the judge **cannot compute positionally** is **DECORATIVE** —
without this the conservative default silently restores the status quo. **LOAD-BEARING ⇒ BLOCKING,
exactly as today** — DEFECT → its owning stage, full loop-back, full re-gate; nothing here is
released. **DECORATIVE ⇒ `STRIKE`:** the judge writes it into the mandatory **`STRIKE-LIST`**
field — *host · exact byte range · its sha256 · which L-test was applied and at what position* —
the owning writer removes those bytes and nothing else **in the same round**, the verdict word is
unchanged (`PASS`, or `PASS-WITH-RECORDED-ITEMS` if the round also carries non-blocking form
findings), **no gate re-pass is owed**, and the **reviewer** verifies execution before acceptance. A
STRIKE is *stronger* than a RECORDED-ITEM, not weaker: the false sentence is **removed in the round
that found it** rather than carried open (`PS4-P8` RI-1 stood open, unrepaired, for **nine**
consecutive rounds). **The strike operator — three iron constraints, because a deletion CAN invert a
sentence:** **(i) whole units only** — a strike removes one or more **whole sentences, whole
bullets, or whole table cells**, and a struck range that is a **proper substring of a sentence is
NOT strikeable**: it is a rewrite and it blocks (*measured 2026-09-01: deleting the four bytes
`not ` from `ledger/book-reference/Lecture08.md:36–38` inverts which gloss governs the registered
definiens, while a whole-file character-subsequence test returns clean*); **(ii) per-host
pure-deletion diff, the ONLY admissible verification** — `git diff -U0 <pre-strike>..HEAD -- <host>`
must show **every hunk pure-`-`, zero `+` lines**, each removed hunk **byte-identical to a range the
`STRIKE-LIST` printed**, a whole-file subsequence test being **not sufficient** and never the
verification; **(iii) grammatical residue** — repaired in the same change from a **closed printed
token set** (verb concord, article, terminal punctuation, list separator), which is **never**
`CURE-BY-SUBSTITUTED-PROSE`, the per-host diff showing no token outside that set; anything more is a
rewrite and blocks. **Substituting prose on a strike host is `CURE-BY-SUBSTITUTED-PROSE` and
blocks** — unchanged. **Cap:** a round's `STRIKE-LIST` is capped at **12 hosts**, the excess named
and carried as one open class. **And a `RECORDED-ITEMS` field on a `DEFECT` defers ROUTING, never
VERIFICATION:** the next pass re-gates the blocking legs in full **and** re-verifies every host the
deferred legs' repair touched, by Rule 2's commands **4 and 5**.

**The preserved core — printed so the trade is checkable.** All 13 mathematical-force boundary items
(item 10 narrowed in **disposition** only, never in detection); all eight of the judge's
blocking-by-name classes; auditor checks 1–9 in full, check 1 never skipped or demoted in any mode,
check 4's domain still *every binder unconditionally* and still never narrowed by a cell the audited
party wrote; the four-instrument `FIX-CATEGORY docs-only` verification with its
transitive-import-closure instrument; the four-box rule, `NO-BOOK-FAITHFUL`, `ORPHAN-BOOK-ISSUE`,
the two-entry `BOOK-ISSUE` discipline, `PRECEDENT-CONFLICT`, the `OUR-ANSWER` four presences,
`RECORD-SHAPE`, `FROZEN <sha>`, the authored-deliverable rule, box 3 earned only by a compiling
counterexample; `MALFORMED-TABLE-ROW`, both codes, repo-wide; truth-certification is never circular,
and the counterexample-scan obligation on an unproven load-bearing step; class closure itself — KEY
+ DOMAIN command + one disposition per host, the judge re-running the command, `CLOSURE-INCOMPLETE`
⇒ not PASS, `CLOSURE-UNREPAIRED` = the same defect for the twice-back cap — **only the corpus the
command may enumerate is bounded**; the four cures and the exclusion of substituted prose
(**strengthened**: on a decorative host, deletion is the only operator); two roles in fixed order,
fresh independent dispatches, audit before review, the orchestrator injects nothing, one standard
everywhere, and red line 12's write lanes and append-only entry authorship. **Exit test, in the
project's own idiom:** if the first **three** items run under this ruling still average **more than
two** gate rounds each, the ruling is withdrawn — read off the printed `Verdict:` lines, with no
further argument.

**THE PER-PROBLEM AUDIT GATE — the gate's unit is the BIG PROBLEM, not the sub-target**
(`OWNER RULING 2026-09-02`, recorded in `ledger/STATUS.md`). **Scope: Problem-Set problems only.**
The nine lectures are done; `notes/workflow.md`'s per-item gate for a book Claim / Lemma / Theorem
is untouched, and nothing here reaches a lecture, save the claim-pipeline counterexample check
(*One more use, on the claim pipeline*, below).

**What changes — the gate's UNIT, and nothing else.** On a Problem-Set problem:

- **The front end and every sub-target's own pipeline are unchanged.** Extractor →
  problem-triage; then per sub-target, in triage's order, **one at a time, never fanned out**
  (red line 15) — surveyor → the route triage assigned (A / B / C / D) → planner → scout →
  research-scout where the tag calls for it (§5 dial) → prover / witness-constructor. A
  sub-target's `sorry` is discharged before the next one is started, exactly as today.
- **The audit gate runs ONCE for the whole problem**, after its last sub-target's route work is
  finished: **one auditor dispatch and one audit-judge dispatch**, whose **item is the problem**
  and whose **corpus is every one of its sub-targets**. The **statement-only early pass folds
  into that one gate** and is no longer dispatched per sub-target.
- The **reviewer** likewise runs **once**, over the problem's whole code, and the
  **problem-supervisor** renders its terminal verdict once — as it already did.

**What does NOT change — printed so the trade is checkable.** Every auditor check **1–9 runs at
full depth on every sub-target of the problem, one by one**: the batching is of **dispatches**,
never of **checks**, and an auditor that reports a check "for the problem" instead of per
sub-target **has not run it** — that is `CLOSURE-INCOMPLETE` at the judge. The audit-judge still
adjudicates **every** finding in writing and renders the gate's only verdict. Class closure (KEY +
DOMAIN command + one disposition per host); the item's auditable corpus **(A)–(E)**, now computed
**per sub-target and unioned**; the four-box rule; the mathematical-force boundary list; the three
verdicts; `STRIKE-LIST` and `RECORDED-ITEMS`; the fix-category and loop-back rules; the twice-back
cap; gate freshness (red line 14); and the write lanes and append-only entry authorship (red line
12) are all **untouched**. **Auditor before audit-judge before reviewer stays fixed** (red line 13).

**A DEFECT routes its own sub-target, never the batch.** The judge's verdict names, per sustained
finding, **which sub-target** it condemns and that sub-target's owning stage; the fix-category rule
then re-runs only **that** sub-target's gates. **A clean sub-target is never re-gated because a
sibling was condemned** — batching a dispatch must never become batching a loop-back.

**Route D's freeze anchor moves, because its old anchor no longer exists.** §2.8 froze the answer
form `F` at the commit of the statement-only early-pass `AUDIT-VERDICT`. With that pass folded in,
`F` is **frozen at the commit that registers it** — the statement-smith's own commit. **The sha is
written in the immediately following commit, by the same statement-smith, as the closing half of the
same change:** a row cannot carry its own commit's sha, so the smith commits the registration, reads
that commit's sha, writes `FROZEN <sha>` into the row, and commits that. The change is not finished
until both commits land — which is what `_format.md`'s iron law *"a row without `FROZEN <sha>` is
unfinished work"* already says — and it is **not** a placeholder (durable-prose rule 3): nothing is
written about a value that does not yet exist. Everything else about the freeze is unchanged:
changing `F` after a prover has been **dispatched** on either direction is still DRIFT and still
escalates. **Not retroactive** — a row already carrying `FROZEN <sha>` under the old early-pass
anchor stands exactly as written, and re-anchoring it is not owed.

**The problem-supervisor is dispatched ONCE, at the problem's terminal boundary.** Its duties are
untouched — the solver's-eye check, the completeness clause, and the independent re-derivation are
still its own lane and still its alone — but its *cadence* follows the gate's: one dispatch per
problem, not one per sub-target. Dispatching the terminal whole-problem read four times while the
gate runs once inverts the ruling. `notes/problem-workflow.md` §3.2's completeness clause, which
already *"binds when the problem's last open sub-target reaches it"*, then always bites — the state
it was written for.

**The carve-out — the three IN-ROUTE ARTIFACT VERIFICATIONS survive, and they are a closed list.**
Three uses of the auditor / audit-judge pair are **not** gate rounds and must run **mid-route, on
the one sub-target**, because a **routing decision** depends on their answer and cannot be taken
without it: **(i)** `notes/problem-workflow.md` **§4.2 Step 0** — a prover's claimed counterexample,
nailed to a compiling artifact before the sub-target may be routed as a false statement; **(ii)**
**§7.4 case 2** — a Route-B non-existence proof, verified the same way before the pivot is taken;
**(iii)** **§8.2 / §8.4** — a Route-C claimed winning artifact, verified before the referee, whose
verdict decides **which statement gets registered at all**. Each verifies **an artifact**, renders
**no gate verdict**, opens **no `RECORDED-ITEMS` batch**, and does **not** count toward this ruling's
exit-test tally of auditor dispatches. Deferring them to the problem's one gate is not merely
wasteful but incoherent: Route C would have nothing to register, §7.4 no pivot to take, and §4.2
would leave a prover grinding on a statement already shown false — the exact waste §2.10's
immediate-escalation rule exists to stop. **This list is closed: no other mid-route auditor or
audit-judge dispatch is permitted**, and in particular no per-sub-target statement-only early pass
and no per-sub-target post-proof audit.

**How the three run — the fourth auditor mode, `IN-ROUTE ARTIFACT VERIFICATION`.** They fit none of
the three existing modes (full audit / statement-only early pass / docs-only re-audit), so the mode
is named rather than left to improvisation. Its **domain is one artifact against one claim** — *this
counterexample refutes this registered statement*; *this proof establishes this non-existence*;
*this construction wins this Route-C side — and nothing else.* It runs **check 1 in full** on the
artifact (`lake build` exit 0, `#print axioms`, no `sorryAx`, no hidden `sorry`) plus whatever the
claim itself needs, and **nothing beyond its domain**: no hypothesis table, no prose sweep, no class
closure, no four-box census, no `RECORDED-ITEMS`, no `STRIKE-LIST`, and — since it renders no gate
verdict — **no `OBSERVATIONS` routing**. The auditor reports `VERIFIED` / `NOT-VERIFIED` with the
compiling artifact; the audit-judge adjudicates that one claim and returns the same two words.
**Both write their entry** into the item's `ledger/audit-log/` slice under their own fixed authorship
(red line 12), each headed `IN-ROUTE ARTIFACT VERIFICATION` and naming the sub-target (or, on the
claim pipeline, the item) and which use it is — because the routing decision it drives is load-bearing, and §2.8's rule that
evidence must survive a fresh clone applies to it exactly as to any other gate record. A dispatch
under this mode is **legitimate**: neither role refuses it as forbidden, and neither treats it as the
problem's gate.

**One more use, on the claim pipeline, and the context line on a counterexample**
(`OWNER RULING 2026-11-15`). The same mode verifies a prover's counterexample on a book or paper item before it is
routed (`notes/workflow.md` case 2a); the closed list above governs Problem-Set problems and is
unchanged. On a counterexample (here, in use (i), or a witness against `P` in use (iii)), the
auditor also lists, from its own reading of the source, every condition printed in the result's
printed context (§2.8), and adds one line to its report: `CONTEXT: all satisfied, proved in the
artifact`, `CONTEXT: violates <condition, page>` or `CONTEXT: unsettled for <condition, page>`; if
any listed condition is violated, the line reads `violates`. The audit-judge adjudicates that line
against the source itself and returns its own. On `violates`, the witness refutes only our
registered statement: the item goes to the statement-smith, which carries that condition, box 1,
and no `BOOK-ISSUE` is filed. On `unsettled`, the item goes back to the prover under §2.8's exit
(once; then the owner).

**The cost, and the owner's own disposition of it.** A statement defect that the per-sub-target
early pass would have caught **before** proving is now caught **after**, so that sub-target's
proving effort can be lost. The owner was told this and ruled: such a finding takes the **ordinary loop-back** (statement-smith → prover → that
sub-target's gates, by the fix-category rule), and every **record-class** finding is carried as
`RECORDED-ITEMS` and closed out in **one batch** at the problem's terminal boundary, exactly as
Rule 2 of *The one-round gate* already prescribes. It is a settled trade, not a defect for any
later stage to re-raise per item.

**Exit test, in the project's own idiom:** if the first **three** problems run under this ruling
average **more than two** auditor dispatches each, or if any of them ships a sub-target the gate
did not check **by name**, the ruling is withdrawn — read off the printed `Verdict:` lines, with no
further argument.

**The durable-prose contract — the four content rules** (`OWNER RULING 2026-08-31`, on the
project's own forensic record). Measured first, because a rule is only as good as its evidence:
across the PS-completion campaign's last two items **every** defect the gate routed — fifteen
findings over five rounds on `PS4-P10`, three on `PS4-P9` — fell under boundary item 10, *a
durable sentence about what was proven, or about what the book prints, that an artifact or a
printed line refutes*. **No proof, signature, definiens, box, import or axiom print was condemned
once.** Item 10 is therefore **not narrowed** — it is the rule that catches real content errors.
What changes is the **supply**: the sentences item 10 condemns are stopped at the point of
writing, and never duplicated so they cannot be condemned twice.

1. **One transcription per item.** A book quotation, a printed coordinate, or a printed
   definition is transcribed **once**, at one named host — the ledger entry's *Book* cell. Every
   other durable place that needs it **points at that host by name** and copies no characters. A
   second transcription of the same printed text anywhere in the item is itself the defect,
   whether or not it currently matches: `PS4-P10` carried printed p. 52's convex-set parenthetical
   in nine hosts and paid for it in three separate rounds.
2. **A durable cell or docstring carries only three kinds of content, and nothing else:**
   **(a)** a book line quoted with its page; **(b)** a pointer — to a tracked host, a compiling
   artifact, or a named declaration — **that the writer resolved before writing it**; **(c)** a
   sentence this constitution or `_format.md` prints in fixed form (the `OUR-ANSWER` open
   declaration, `RECORD-SHAPE`, `FROZEN <sha>`, a four-box *Reason* that is the warrant).
   **An explanatory, comparative, or completeness sentence is not in the set** — not *"the book
   leaves this unnamed"*, not *"its whole project closure is X, Y, Z"*, not *"the book's nearest
   printed relative"*, not a description of a procedure and what it returns. If nothing in
   (a)–(c) can be written, **write nothing**: an absent explanation is never a defect, and every
   explanation is debt (class-closure rule 4 above).
3. **No placeholder, ever.** A field whose value does not yet exist is left with the fixed token
   its spec prints and **no sentence about why**. A placeholder is a durable sentence scheduled
   to become false — `PS4-P9`'s *"`FROZEN` — pinned to a commit that does not yet exist"*
   paragraph cost two rounds and was cured, correctly, by deletion.
4. **Only tracked, shipped content is an auditable host.** A scratch file, a probe, and a
   worker's handoff report are **evidence**: they are read, re-run, and cited in an `audit-log/`
   entry, and they are **never condemned hosts and never generate a finding**. They are absent
   from a fresh clone, so a defect in one reaches no reader. A gate that condemns a sentence in a
   scratch artifact or in a handoff report has left its own domain. *(This is the converse of
   §2.8's rule that a shipped `.lean` docstring may never cite a scratch path as its evidence;
   both say the same thing — only what ships is audited, and only what ships may be relied on.)*

**Scope.** These four rules govern what may be *written*; every check in
`.claude/agents/auditor.md`, the whole mathematical-force boundary list above, the class-closure
rule, and every gate verdict are untouched by *them*. A missing mandated fixed-form sentence still
blocks. **Superseded in one clause only:** this ruling's *"never what is checked"* scope line, and
its *"a record that still carries a refuted durable sentence still blocks"* sentence, are replaced
by **Rule 3** of *The one-round gate* above — detection is unchanged, the **disposition** is now
the L1–L8 positional test. **Its own exit test fired and is recorded rather than buried:** the
first full gate round after this ruling (`ledger/audit-log/ProblemSet4.md:8909`, 2026-09-01)
routed item-10 findings exactly as before, because a supply-side rule cannot reach a gate that
audits its own output. The supply rules are **kept** — they are cheap and they work on what they
reach — and the checking-side half is carried by Rule 3.

**Truth-certification is never circular (owner policy 2026-07-21).** No verdict-holding
gate — the audit-judge, the problem-supervisor, the recheck-supervisor — may certify a
load-bearing step, lemma, or statement as *true* on a warrant that **presupposes the
conclusion** it serves, however plausible (the PS4-P2 near-miss: a crux lemma was
certified "true, only difficult" on exactly such a warrant, and the lemma was in fact
false). Truth is certified only by an **independent argument** — one that stands with the
conclusion unknown — or a **compiling witness / proof artifact**. An **unproven**
load-bearing step first gets a **counterexample scan** before any disposition; when
neither certification nor refutation is in hand, the honest record is
**not-yet-established** (a standing `sorry` / `UNDECIDED` / escalation) — never "true,
just hard to prove".

**Loop-back discipline — when a gate flags a defect.** The orchestrator routes the
defect to its single owning stage and **never fixes it itself**, and **never pre-empts
a gate** by fixing something no gate has flagged. The fixing worker **declares what its
fix touched** — a *signature/definition*, a *proof body*, or *docs only* (no signature,
no proof, no `import`). The orchestrator then re-runs **only the gates that declaration
can affect**, from the fix point to the end: a signature change re-runs prover →
auditor → audit-judge → reviewer; a proof change re-runs auditor → audit-judge →
reviewer; a docs-only change re-runs the reviewer only (a change touching no signature /
proof / import cannot alter the audit verdict). **Where an ORDINARY docs defect was found BY the
audit gate**, the gate must itself re-pass before the reviewer (red line 13), and it does so
in the auditor's **docs-only re-audit mode**. **Two closes are NOT ordinary and re-run NO gate at
all** (*The one-round gate*, Rules 2 and 3): a **`RECORDED-ITEMS` close-out** is a write, then the
reviewer's five-command `CLOSE-OUT-VERIFICATION` — no auditor dispatch, no audit-judge dispatch,
and the batch closes exactly once; and a **`STRIKE-LIST` close** is a deletion the reviewer
verifies by the per-host pure-deletion diff. A brief that calls for *"the one close-out docs-only
re-audit"* is calling for a round that no longer exists: the dispatched worker reports that no
re-audit is owed and returns. The mode: the auditor first verifies the `FIX-CATEGORY
docs-only` declaration on its own instruments (comment-stripped `.lean` diff, `import` delta,
declaration-header diff, **and a diff of the item's whole transitive import closure — without
which the mode does not apply, because the other three instruments are all scoped to the item's
own file and a shared `def` tightened by another track can render the theorem vacuous with every
one of them empty**), then runs **checks 1, 2, 3, 6, 8 and 9 in full** and skips **only 4, 5 and
7**, recording each skipped one as `SKIPPED: docs-only declaration verified at <artifact + exit
code>` — never `NOT-RUN`. **Check 1 (`lake build` + `#print axioms`) is never skipped**, and
neither is check 6. A `SKIPPED` with no
verified declaration behind it is a missing artifact; a declaration that does not hold is
`SAME-CHANGE-CLAIM-FALSE` and the full check set was owed. This changes what is **re-tested
on an unchanged proof**, never what is checked on a changed one. The downstream gate **independently
re-verifies** the declaration — no bare claim is trusted. A re-run of an **integrity
gate** (the auditor, the audit-judge, or the reviewer's final acceptance) is a **fresh,
independent dispatch** — never a resumed agent asked to re-bless its own prior pass. The **same defect is routed back at
most twice**; if it still fails the orchestrator **escalates to the owner** rather than
grind. A prover **`BLOCKED`** is **never re-run warm on the same route** (that only
grinds a dead end); how it is handled turns on whether the report carries a **concrete
counterexample**. **By default a `BLOCKED` is an *ordinary* block** — the prover simply
could not close the goal — and triggers a **fresh re-approach**: a new dispatch
re-planning from scratch (planner → scout again) → a fresh prover, whose brief is
**handed every prior attempt's `BLOCKED` report verbatim** (all of them accumulated — the
third attempt sees both the first's and the second's: what was tried, why each stuck) so
the new attempt routes *around* the dead ends instead of reinventing them, its context
otherwise clean and not anchored to any failed agent's session. This runs to **at most
three attempts in all** (the first try plus up to two fresh re-approaches); only if still
`BLOCKED` after the third does the orchestrator escalate to the owner. The orchestrator
never supplies the new route itself, and the failed-attempt records it relays are the
*provers' own output*, verbatim, not orchestrator guidance (§2.9). **The one exception —
a `BLOCKED` carrying a concrete counterexample** (the prover has actually shown the
statement false) **escalates immediately, with no re-approach:** re-trying a disproven
statement is futile. It is first verified in-route by the auditor and then the audit-judge, its
witness checked against the result's printed context (§2.8; *One more use, on the claim pipeline*,
above; `OWNER RULING 2026-11-15`). A `NOT-VERIFIED` one reverts to an ordinary block; a verified
one is routed by its `CONTEXT:` line (`violates` → statement-smith, `unsettled` → prover, under
§2.8's exit), and one reading `all satisfied` is routed at once to the statement-smith (a wrong
signature) or the owner (a scope / book-faithfulness call). A mere *suspicion* that the goal is too
hard or unprovable is **not** this exception — it is an ordinary block and still gets the
three attempts; only a concrete counterexample fast-tracks. Which case it is is read
straight off the prover's `BLOCKED` report; the orchestrator makes no mathematical
judgment of its own (§2.9). At no step
of a loop-back does the orchestrator make a mathematical, faithfulness, or "safe to
skip" judgment of its own (§2.9, §7).

**Class closure — a found defect is routed as its CLASS, never as the one instance
(owner-requested change 2026-08-12, derived from the project's own 151-round forensic
record; this is the canonical statement, and the role files carry only its operative
half).** Every multi-round item in `ledger/audit-log/` was classified round by round.
Of 151 gate rounds, **45 re-found a defect that was already present, unchanged, in an
artifact an earlier round had in front of it** — and all 45 have one shape: the round ran
the **right** test, ran it on the objects **the record under audit named itself**, then
wrote a completeness sentence quantified over the **whole** artifact. `L09-C3` round 5
swept a prose block and recorded *"nothing further unaccounted for"*; round 6 found a
third false universal in that same block. So the failure is not diligence — it is a
completeness claim whose **denominator was never written down**, and which the next round
therefore could not test. Four rules follow. **Nothing about the gate weakens:** the
auditor still renders no verdict, the audit-judge still adjudicates every finding in
writing, audit still precedes review, and no orchestrator acquires a judgment.

1. **The auditor closes the class, not the instance** (`.claude/agents/auditor.md`).
   A finding whose evidence is a **test that failed at a named host** carries three
   things: a **KEY** (what was condemned), a **DOMAIN** (the *command* enumerating every
   host of that key — fixed by **where the finding sits**, never chosen by the auditor),
   and **one disposition per host the command returns**: `CONDEMNED`, or
   `CLEAR: <artifact | book line>`. *"Not this finding's object"*, *"malformed, excluded"*,
   and *"out of scope"* are **not** dispositions — each is itself a finding. **Testing** is
   capped at 12 hosts (the excess named, never silently dropped); **routing is never
   capped**. **The prose sweep is exempt from the testing cap and every prose host is
   disposed** — disposing a sentence is a read, not a compile. On the non-prose rows, where
   the cap does bind, a host **named as untested under the cap** is not an undisposed host and
   is not `CLOSURE-INCOMPLETE`; it is carried as an open leg of the same class, and the class
   is not closed until it is disposed. A finding that condemns no host — `FORK`, `NEITHER-SETTLED`,
   `SEARCH-OUTCOME` — and a round that finds nothing owe **nothing**: the cost is
   proportional to defects found, not to items audited. **Every DOMAIN is bounded by the
   item's auditable corpus (A)–(E)** (*The one-round gate*, Rule 1) — a host outside it is
   disposed `OBSERVATION: <host> · <what> · <artifact>`, which is a **complete** disposition,
   routes nothing and blocks nothing; and **no gate condemns a sentence a gate wrote**, its
   completeness apparatus excepted. **On a finding sitting in durable
   prose the DOMAIN is enumerated by POSITION, never by wording** — every assertive sentence
   of every durable prose host of the item **within that corpus** (the `.lean` file header, every section comment,
   every declaration docstring; every *Book* / *Reason* cell and every *Modeling* /
   *Instances* / *Laundering* / *Verdict* bullet of its `book-reference/` entry; its
   `STATUS.md` row) — because a `git grep` on the condemned string cannot by construction
   return a host that says the same false thing in different words. A wording-scoped or
   block-scoped prose DOMAIN is `CLOSURE-INCOMPLETE` at the judge. Measured 2026-08-20:
   PS4-P1 burned four early-pass rounds and PS6-P1(a) three full-audit rounds on successive
   sentences standing unchanged in hosts an earlier round's DOMAIN never enumerated.
2. **The judge routes the class and re-runs the command** (`.claude/agents/audit-judge.md`).
   It **re-runs the recorded DOMAIN itself**; a host the command returns that the record
   does not dispose is **`CLOSURE-INCOMPLETE` ⇒ the verdict is not PASS**. The DEFECT it
   routes **names every host**, so the repair lands in **one** change instead of one per
   round. A host recorded `CONDEMNED` whose test still fails at the next round is
   **`CLOSURE-UNREPAIRED`**, and it counts as the **same defect** for the twice-back cap
   above — so a class that keeps re-surfacing escalates instead of grinding. **This is what
   makes a completeness claim checkable**: it is no longer prose but a command plus a host
   list, and the next round recomputes it. These two are the only new finding names.
   **The cross-round input is bounded to ONE round.** The gate that renders
   `CLOSURE-UNREPAIRED` reads the item's `ledger/audit-log/` slice for the **most recent**
   round only, by range, and takes from it the **KEY** and the **condemned-host list** —
   never a prior `PASS`, `NO-DEFECT` or `CLEAR`, and never the prior round's **DOMAIN**,
   which is that round's judgment about the width of the class rather than a test. One round
   suffices because an unrepaired host is re-condemned by the round that tested its repair;
   a host reachable only further back is a record that failed to carry its open class
   forward, which is itself a finding. Reading a tracked record is not resuming an agent —
   gate freshness (red line 14) is untouched.
3. **Rewording is never a cure** (`.claude/agents/statement-smith.md`). The largest class
   in the record is not the missed defect but the **manufactured** one: **60 of the 151
   rounds exist because a gate-ordered repair authored a NEW checkably-false sentence about
   the same fact.** `L08-C3` ran six successive replacement sentences, each condemned by
   the round after it, none touching a signature, proof, import, or box. So a durable
   sentence a gate condemns is cured by exactly one of: **(i)** a book line quoted with its
   page; **(ii)** a compiling artifact; **(iii)** a pointer to the item's tracked
   `audit-log/` entry; **(iv)** **deletion**. **Substituting new prose is not in the set** —
   it re-mints the defect in a new wording, and the record's only chain-breakers are
   subtractions (`L04-C4` pass 9 ended a five-round chain by deleting the apparatus whole;
   `L09-C3` round 8 was the first round to find no new false sentence, and it applied one
   operator throughout — *delete or discharge, never restate*). §2.8 already says *"with
   none of the three, the sentence comes out"*; this is its repair half.
4. **Do not write the debt** (`.claude/agents/statement-smith.md`). `L09-C3`'s own recorded
   lesson: all five of its false sentences were **universals over a space the prose gave
   nobody a reason to bound, sitting where no compiler checked them**. A durable record
   therefore states a universal about the book or about the mathematics **only** when it is
   discharged or bounded **as it is written**; otherwise the instance is written, or
   nothing is. This is the cheapest of the four — it removes work rather than adding it.

**The honest trade, stated rather than assumed.** Replayed adversarially against the real
histories, this removes on the order of **9–13 rounds in 151 (6–9%)** and adds ~10–15% to
**defect** rounds only, ~2–3% elsewhere — close to break-even in minutes, but a clear win
in dispatches, since one round costs a smith plus a **cold** auditor plus a **cold** judge
(red line 14), so ~11 rounds removed is ~33 cold dispatches removed. It reaches **none** of
the 42 rounds that are red line 14 working as designed, none of the 4 correct opening
catches, and none of the spec-churn rounds where the evidence was in hand from round 1 and
the *licence* to use it was not. **Exit test, in the project's own idiom:** if the first
fresh gate round after a class-wide repair routes **more** legs than serial repair did on a
comparable item, the diagnosis is wrong and this rule is withdrawn — read off `git diff`
plus the printed `Verdict:` line, with no further argument.

## 3. Code structure

The directory hierarchy is grown on demand, never designed up front.

### 3.1 Structure grows on demand

Do not pre-plan a complex, multi-level directory layout. Start from the simplest structure — **a folder per lecture with one concept file inside** (§2.3) — and split out further files only when one actually warrants it: it has grown bloated, or it mixes several distinct concepts.

### 3.2 Split files, not proofs

"A file is too large (rough threshold ≈ 300 lines) — split it" means a file that has accumulated too much *different* content should be divided by concept into several files. It does **not** mean cutting a single theorem's proof in half. If one proof is itself too long, decompose it into several named sub-lemmas reassembled by the main theorem — never physically sever a proof.

### 3.3 One-way dependencies; an acyclic import graph (DAG) — non-negotiable

Dependencies between files must run one way: a more foundational file never imports a higher-level one, and the import relation must never contain a cycle (A importing B, directly or transitively, while B imports A). This is not an aesthetic preference but a structural guard against circular reasoning: an acyclic import graph rules out, at the level of the build itself, the hidden fake-proof of "prove B from A and A from B." An import cycle signals that concepts have been conflated — split them.

**No circular or anachronistic proofs — binding.** A green `lake build` alone does
**not** prove a proof is honest: two patterns compile yet are forbidden, and gate (b)
must catch **both** by tracing each proof's *actual* dependencies (§2.8: the auditor
traces and reports, the audit-judge condemns):
1. **Circular reasoning** — proving `A` from `B` while `B` depends, directly or
   transitively, on `A`. A cycle in the *proof* dependency graph is unsound; it is a
   fake proof, exactly as an import cycle is.
2. **Using a later / independent result to prove an earlier one** — even with no
   cycle, invoking a result that comes *after* the current item in the book's
   development (or one the book proves *without* it) is **unfaithful to the book**
   (§2.5, §6.1) and is forbidden. A proof may use only what the book has genuinely
   established up to that point.

### 3.4 Import narrowly — never `import Mathlib`

Import only the specific Mathlib modules a file actually needs (e.g. `import Mathlib.Order.Basic`). **Never write a bare `import Mathlib`:** it pulls in the entire library and makes builds slow and memory-hungry on this machine. This binds every file that writes Lean.

## 4. Common commands

A speed reference for this project's everyday commands:

```sh
# Build a single module — fast check after editing one file (no full rebuild)
lake build Rubinstein.Lecture01.Preferences

# Build everything
lake build

# List every remaining sorry (proof debt) across the project
lake build 2>&1 | grep "uses .sorry"
```

`sorry` warnings are expected — each marks an item of proof debt; only an `error` should make you stop and fix. The first build is slow because it compiles all of Mathlib, but the result is cached and later builds are fast. The sorry-listing command is the standard way to inventory proof debt; the auditor should use it too.

## 5. Where progress lives

Progress is **not** recorded in this file. **`ledger/STATUS.md` is the live snapshot; `ledger/STATUS-archive.md` is its history — same owner, same write rule, `grep`-only, never read end to end.** Keeping current status out of CLAUDE.md keeps permanent rules from mixing with momentary state, and keeps the document from rotting. All progress lives in one place: `ledger/STATUS.md`.

Stay clear-eyed about what that file is: it records *intent and progress*, and it may lag the actual code. The code itself — together with the `sorry` list from `lake build` — is the only source of truth for what has actually been done. When `STATUS.md` and the code disagree, the code wins. Keep progress management simple: a single `STATUS.md`, never a heavyweight scheme of one document-stuffed directory per theorem.

## 6. Collaborating with Claude / search conventions

### 6.1 Working mode: confirm each step

We do **not** use an "auto-pilot" mode — the one where, once told to "keep going until it's proved," the agent advances continuously, defaults to accepting its own recommendations, and stops asking for confirmation. The project owner personally gatekeeps every key decision — above all whether a statement is faithful to the book and whether any hypothesis has been laundered (§2.5) — so the default is to **confirm each step**: pause at each meaningful checkpoint and wait for the owner. (If this default is ever lifted, it is changed here explicitly.)

**Scope — carve-out 1 of 2: the retrospective rigor-review.** For the systematic
re-verification of already-`DONE` items (§6.8), the faithfulness / laundering judgment this
section assigns to the owner is delegated to the independent **`recheck-supervisor`** agent
— evidence-backed, adversarial, with the owner as an optional spot-checker of its recorded
trail. This carve-out is scoped **only** to that campaign; it does not relax
the confirm-each-step default for the live first-pass pipeline.

**Scope — carve-out 2 of 2: a live campaign the owner has stood down from** (`OWNER RULING
2026-08-20`, extending `OWNER RULING 2026-07-30`; recorded in `ledger/STATUS.md` (2026-08-20) and `ledger/STATUS-archive.md` (2026-07-30)). Where
the owner declares a campaign and stands down from it, the per-item human gates and every
owner election inside that campaign are carried by an **adversarial escalation panel** —
`notes/escalation-panel.md` — and **nothing blocks**: a ruling is executed immediately,
recorded in `ledger/panel-rulings.md`, and stays reversible by the owner. Unlike carve-out 1,
this one **does** reach scoping questions, by the owner's explicit extension. **What it does
not reach:** the coordinator still decides nothing (§2.9, red lines 9–11 — a delegation to a
*panel* is never a delegation to the *router*); every gate stage still runs (§2.10, red line
13); convergence is still not proof, so a converged position takes an independent refutation
pass; and no panel certifies a load-bearing step true on a warrant that presupposes it. A
change to §1 — what the project is *for* — is ruled on only **provisionally**, flagged
`OWNER-REVIEW`, and anything outside the repository is never done at all. The carve-out lives
only as long as the campaign that declared it.

One principle from that mode is adopted on its own: **be book-faithful when unsure.** When a convenient Lean idiom conflicts with the book's intended meaning and both are workable, choose the rendering that stays faithful to Rubinstein's original.

### 6.2 Read before you start

Three required reads, at two cadences.

**Rules and role — once per new session.** Before doing anything (reading code, building, proving), read the documents that fix your discipline and responsibilities. CLAUDE.md is auto-loaded, but the rest are not — they must be read actively. **Read exactly the set for your role, per the reading standard in §0 — read your own manual, not the whole pile:** the sequential **orchestrator** reads this constitution + `notes/workflow.md`; the **fleet coordinator** (main agent in parallel mode) reads it + `notes/parallel-workflow.md` (its primary manual) + `notes/workflow.md`; a **lecture-orchestrator** reads it + its role file + `notes/workflow.md` (its operating manual) + `notes/parallel-workflow.md`; a **worker subagent** reads it + its own role file in `.claude/agents/`. These are relatively stable, so reading them once at the start of a session is enough — and for the two
that arrive **already loaded** (`CLAUDE.md`, and a subagent's own role file, which is its system prompt)
"reading" means **obeying**, never re-opening: see the "Already in your context" rule in §0.

**Current progress — before every spell of work.** Before any proof work, read `STATUS.md` (the progress snapshot) to learn where things stand: overall progress, what is unfinished, which named `sorry` proof-debts remain, and any open questions. **Read it scoped, not whole** (owner ruling 2026-08-20, a token-discipline call): the file's **How to read this file** block + the **status legend** + **your own unit's section**, plus any live campaign banner it names. Its dated run-log blocks are *history* — the standing rules they produced already live in this constitution, the manuals, `ledger/book-reference/_format.md`, and the role files, which is where a rule is read from; the blocks are consulted on demand, by `grep`, never read end-to-end. This is mandatory every time, because a new session keeps no memory of the last one and the progress file is the only reliable source for "where we are and what comes next"; skipping it risks redoing finished work or missing existing TODOs and hazards. The ledger `ledger/book-reference.md` and the log `ledger/audit-log.md` are consulted and appended on demand — not read end-to-end every time. Both are split per lecture / problem set: read only `book-reference/_format.md` + the item's lecture file, and the auditor / audit-judge read and append only the item's slice under `ledger/audit-log/`.

**Lean gotchas log — once per new session.** Before starting any proof work, read `notes/lean-gotchas.md` through once, so this session already knows the Lean pitfalls the project has recorded and does not burn time re-hitting them. The log only earns its keep — only "saves time for later sessions" — if it is read before the hands-on work begins; so it is a fixed part of session startup. **It binds the roles that write Lean.** A router writes none (red line 12) and never relays a pitfall to a worker (§2.9), so a `lecture-orchestrator` / `problem-set-orchestrator` does **not** read it.

### 6.3 Searching Mathlib

Reuse of existing Mathlib results is the core of this project, so searching well is essential. Always work from the cheapest tool upward.

**Know the name or rough shape — use Lean's built-in tactics.** Inside a proof, reach first for `exact?`, `apply?`, and `rw?`: they cost nothing, see the current goal, and often hand you a usable Mathlib lemma directly. The moment a goal stalls, this is the first reflex.

**Know only what you want, not its name — use semantic search.** `#leansearch "…"` or `#moogle "…"` take a natural-language description of the result and run directly inside a `.lean` file, with no configuration.

**Key warning: "0 results ≠ doesn't exist."** Mathlib names describe *what a theorem states*, not its common or textbook name, so a search by familiar name can completely miss a result that is plainly there. Before ever concluding "Mathlib lacks this, so I must define it myself," switch to semantic search, describe *what the result says mathematically*, and confirm repeatedly that it truly cannot be found. Rubinstein's core is elementary order theory, where Mathlib's coverage is extensive (`Preorder`, `IsTotal`, `IsTrans`, …); in the large majority of cases an existing result is there to be found — never rebuild your own off the back of a single empty search.

**Search this project before Mathlib.** Before proving a new result, check whether a similar lemma has already been proven in our own files, to avoid duplicating work.

**Fallback.** When these tools fall short, grep the Mathlib source by keyword with `ripgrep`. Heavier external search tools that need extra setup are deliberately not introduced yet; revisit that only once search needs genuinely become more complex.

### 6.4 Deciding whether Mathlib truly lacks a result

When a theorem *feels* absent from Mathlib, never conclude "I must define it myself" from a failed same-name search alone. Run this procedure first:

1. **Restate the goal in Mathlib's building blocks**, not in mathematical common names: break a compound notion into the primitive pieces that actually exist in Mathlib, each of which becomes a searchable term.
2. **Decompose the goal on paper into 2–5 atomic steps.** Often the whole theorem has no ready-made form in Mathlib, yet every brick that composes it does — and assembling them yields the result.
3. **Search per brick**, starting from the zero-cost tools (§6.3).
4. **Classify the outcome into three categories, not a bare "have / don't have":**
   - **Directly supported** — same object, operation, and conclusion already in Mathlib.
   - **Assemblable** — all the needed bricks exist; the gap is only routine combination, rewriting, or finishing. Assemble them; and if a brick is general and reusable, extract it as its own lemma in the relevant file (§2.3).
   - **Genuinely absent** — neither a ready-made theorem nor enough bricks. A failed same-name match is *not* by itself enough to land here.

Because reuse is this project's core, **Assemblable is the common case** — Rubinstein's results can usually be put together from a handful of elementary order-theory lemmas. Do not jump to "genuinely absent" and rebuild from scratch.

### 6.5 Lean gotchas log

Keep `notes/lean-gotchas.md` alive. When a concrete Lean behaviour stalls the work and you spend real effort resolving it, append an entry there (symptom + fix). When you hit a sticking point in the discrete and elementary territory this project lives in — order relations, `Finset`, choice functions, `Preorder` / `PartialOrder` — check that file first: the fix may already be recorded.

### 6.6 Talk to the owner plainly

When replying to the owner in conversation, keep it **simple and short**. So:

- Lead with the one thing that matters — what happened, what you need, or what you
  decided — in a sentence or two.
- Use plain words. Avoid piling up internal jargon, long ID lists (`L02-C3`, agent
  ids), big tables, or step-by-step dumps in a chat reply.
- Say less. If detail is needed, offer it, don't force it.

This is about **conversation only** — it does not relax the precision required in
`.lean` files, ledgers, or the docs. (Repo files are written in English.)

### 6.7 Proof playbook — reusable derivation strategies

Keep `notes/proof-playbook.md` alive: worker-facing memory of the **mathematical
strategies** that carried verified items through the pipeline (division of labour with
§6.5's gotchas log — **playbook = mathematical strategy; gotchas = Lean mechanics**).
Unlike the gotchas log (written ad hoc by whoever hits a pitfall), the playbook is
distilled on a **fixed cadence by a single owner**: the dedicated **`playbook-curator`**
runs **once when a whole lecture or problem set is complete** (every item at the end of
its pipeline — ✅, a terminal `BOOK-ISSUE`, or left standing on a named `sorry` once its
attempts are spent or the owner has stopped it — and build green; `OWNER RULING
2026-11-02`, `notes/workflow.md` §6a) — never per item — and distils that unit's reusable patterns,
drawing only on **CONFIRMED** (audited + reviewed) derivations. The **orchestrator only
triggers** the curator with logistics and **never authors an entry itself**: the playbook
is method guidance the workers read, so the orchestrator writing it would be cross-lecture
coaching — the injection §2.9 forbids. Operational cadence and trigger live in
`notes/workflow.md` §6a (sequential) and `notes/parallel-workflow.md` §4/§6 (parallel);
the curator's brief is `.claude/agents/playbook-curator.md`.

The same curator, on the same cadence, also keeps `notes/construction-library.md` — the
object-level sibling of the playbook: a curated "zoo" of the reusable **objects**
(examples / counterexamples / gadgets) that construction problems exhibit (Route B,
`notes/problem-workflow.md`), read by the **witness-constructor**. The three-way division
is fixed: **playbook = mathematical strategy; construction library = reusable object;
gotchas = Lean mechanics.**

### 6.8 Retrospective rigor-review of finished work

Finished (`DONE`) items are re-verified against the book by a dedicated **review suite** —
`recheck-restater` (①, code-blind restatement of what the book claims), `recheck-signature`
(②, statement / hypotheses / instances / conclusion / laundering / vacuity / definition
drift), `recheck-proof` (③, hidden or orphaned `sorry`, circularity, anachronism, proof
gap, broken citation), `recheck-ledger` (④, record accuracy) — overseen by the
**`recheck-supervisor`** (⑤): the adversarial, evidence-bound **terminal authority** that
adjudicates the four checkers, audits their completeness, and renders the final verdict in
the owner's place, recording a reasoned trail for **optional** owner spot-check (§6.1
carve-out). Every check must carry concrete evidence (a compiling witness, a counter-model,
a `#print axioms` line, a book-line quotation); high-risk items run the checkers redundantly
(§9 of the spec). Lines run **one `recheck-orchestrator` per lecture / problem set**, which
is a router that injects nothing (§2.9). A confirmed defect **demotes** the item and it
re-enters the normal pipeline (§2.10 loop-backs) for repair, returning to `DONE` only after
a fresh clean re-review. The authoritative spec is
`notes/retrospective-review-proposal.md`; the operator entry point is
`notes/retrospective-review-runbook.md`; coverage is tracked in `ledger/retro-review.md`.
This campaign adds a re-verification layer over finished work; it changes no live-pipeline
rule.

**SUSPENDED 2026-08-20 for the duration of the PS-completion campaign** (`OWNER RULING
2026-08-20`, `ledger/STATUS.md`). No session opens a `recheck-*` line, no item's status changes
on this ground, and `ledger/retro-review.md`'s coverage rows stand as they are. Suspended, **not
cancelled** — it resumes on the owner's word; §6.1's carve-out 1 is dormant, not withdrawn.

## 7. What not to do — red lines

A red-line list of what is absolutely forbidden. Scan it and you know the boundaries, without rereading the rest of this file.

**General safety**

- **1. Never run `git push` unless the user explicitly asks for it.**
- **2. Never edit `.gitignore` on your own** — if it is genuinely necessary, tell the user first. (It excludes the book PDF, to keep that copyrighted file out of any public repository.)
- **3. Never use `axiom` or `admit`.** A genuine TODO is a `sorry`, and any non-trivial one must be lifted onto a named top-level lemma (§2.7).

**Faithfulness — the project's core**

- **4. Never add a hypothesis to a finished lemma or theorem on a whim.** The existing hypotheses are deliberately minimal; any addition needs a legitimate derivational reason. Rubinstein proves strong results from weak conditions, so silently strengthening a hypothesis is an error. **Its filing variant: a binder or instance whose ledger row transcribes no book text may never be recorded FAITHFUL** — it is box 2, 3, or 4 of §2.8's four-box rule, each with its mandatory artifact.
- **5. Never launder unproven content through a hypothesis (hypothesis laundering).** If a "hypothesis" is mathematically determined by the setup rather than a free input from the caller, restructure it into a named, `sorry`-marked theorem or derive it inside the proof — never disguise it as a premise. This is the one red line that must never be crossed. **Its filing variant: never park a load-bearing book-absent condition under LEAN-ONLY.** LEAN-ONLY is only for a condition that changes no mathematics (box 2 of §2.8's four-box rule); one whose removal makes the statement false is **BOOK-ISSUE**, handled by the two-entry discipline (the printed claim registered untouched and never `DONE`; our corrected version registered separately as a self-set target with the added condition stated openly) — "the book presupposes it" is not a licence, and doubt resolves to BOOK-ISSUE (§2.8). **Its authored-deliverable variant: never re-cut an authored deliverable to close the goal, and never file one under LEAN-ONLY or BOOK-ISSUE** (both are closed to it) — a book-silent deliverable is **`OUR-ANSWER`** under the open-declaration and freeze discipline, on **any route** (`OWNER RULING 2026-09-17`), and a printed answer form is FAITHFUL only on a compiling correspondence artifact (§2.8). **`OUR-ANSWER` on a binder, an instance or a conclusion row remains itself DRIFT** — the widening reaches the `— (definiens) —` row and nothing a caller supplies. **And never describe one situation two ways:** a classification that departs from `ledger/book-reference/_precedents.md` without amending it in the same change is **DRIFT** (§2.8). **And never call the source false over a condition it prints in the result's printed context** (§2.8 lists the places and what never counts): once the import test admits it, such a condition is box 1, never BOOK-ISSUE, and a witness shown to violate one refutes only our registered statement (§2.8, `OWNER RULING 2026-11-15`; its not-retroactive clause applies).
- **6. Never add a typeclass instance the book does not require** (e.g. `[Fintype X]`, `[LinearOrder X]`, `[DecidableEq X]`) merely to fit some Mathlib lemma. Instances are implicit hypotheses, so this silently weakens the theorem — the same faithfulness violation as 4 and 5.

**Reuse & structure**

- **7. Never declare Mathlib "missing" from a failed same-name search alone**, then define your own. First use semantic search and re-confirm, in terms of what the result says mathematically, that it truly does not exist (§6.3–§6.4). Mathlib names describe a theorem's content, not its common name: "0 hits ≠ doesn't exist."
- **8. Never let the import graph contain a cycle (circular dependency).** An acyclic import graph is the structural guard against circular reasoning (§3.3). This extends to the *proof* dependency graph: never prove `A` from `B` when `B` depends on `A` (a fake proof), and never use a later / independent result to prove an earlier one (unfaithful to the book) — gate (b) catches both (§3.3, §2.8).

**Orchestration — the coordinator injects nothing (absolute)**

- **9. The orchestrator (main agent) must never inject its own content *or guidance* into a worker's brief** — no proof, sketch, "suggested route", signature, encoding, or design, **and no coaching on *how* to do the work** (what to check, how to approach, a worked recipe). A brief carries only: the item, neutral logistics, the **verbatim** output of upstream workers, and "act per your role file." *(Full rule and why: §2.9.)*
- **10. The orchestrator must never make a mathematical, faithfulness, or scoping judgment of its own** — including never judging a proof "simple enough to skip the scout" or a statement "simple enough to skip the surveyor" (the scout runs for **every** item that has a proof, the surveyor for **every** item, §2.1). It decides only *who runs next on what item*; every such call is the owning worker's or the human's. *(§2.9.)*
- **11. The orchestrator must never alter the substance of an inter-worker handoff** — it relays each worker's output **verbatim**, adding, trimming, paraphrasing, or "improving" nothing. A "helpful hint" launders the orchestrator's (possibly *wrong*) idea through the worker's name. *(§2.9.)*

**Gates & loop-backs — process integrity (absolute)**

- **12. Only the statement-smith (registered statements / definitions) and the prover (proofs — incl. proof-internal auxiliary `def`s, i.e. unregistered data scaffolding like a constructed relation) may edit Lean or place/remove a `sorry`.** The extractor, surveyor, planner, scout, auditor, audit-judge, and reviewer — and the four problem-pipeline workers (problem-triage, witness-constructor, research-scout, problem-supervisor) — are read-only on the code (the auditor, audit-judge and reviewer use scratch evidence files only, never a repository `.lean`); the orchestrator never edits a `.lean` file (§2.10). An audit-log slice has **fixed entry authors** (auditor: `AUDIT-FINDINGS`; audit-judge: `AUDIT-VERDICT`; reviewer: `CLOSE-OUT-VERIFICATION`; on a problem set also problem-supervisor: `TERMINAL / REFEREE`; the auditor and audit-judge also each write their own `IN-ROUTE ARTIFACT VERIFICATION` entries), each owning **only its own entries** — none ever edits another's (§2.10).
- **13. Audit always precedes review; review never substitutes for audit.** Gate (b) is the only fake-proof catcher and is **two roles in fixed order**: the auditor reports artifact-backed findings and renders **no** verdict; the audit-judge adjudicates every finding and renders the gate's only verdict. The orchestrator never sends an item to the reviewer without an audit-judge **PASS** or **PASS-WITH-RECORDED-ITEMS**, and never skips either role (§2.10). **The third verdict is a computation against a closed printed list, never a discretion:** every sustained finding inside the judge's printed NON-BLOCKING set is deferred to a named owner at a named boundary and the row says so (`DONE (records open: n)`); one sustained finding outside that list ⇒ **DEFECT**, and §2.10's mathematical-force boundary list is never released (§2.10, owner ruling 2026-08-23). **And no verdict-holding gate ever certifies a load-bearing step "true" on a warrant that presupposes the conclusion it serves** — truth takes an independent argument or a compiling witness, an unproven crux gets a counterexample scan first, and failing both the honest record is "not yet established" (a standing `sorry` / `UNDECIDED`), never "true, just hard" (§2.10, owner policy 2026-07-21). **And no gate ever closes a completeness claim it cannot hand to the next round as a command:** a finding whose evidence is a test that failed at a named host is reported and routed as its **CLASS** — KEY + DOMAIN command + one disposition per host — never as the single instance the record happened to name; the judge re-runs that command, an undisposed host is `CLOSURE-INCOMPLETE` ⇒ not PASS, and a `CONDEMNED` host still failing next round is `CLOSURE-UNREPAIRED` (§2.10's class-closure rule). **And every DOMAIN is bounded by the item's printed auditable corpus (A)–(E); a gate never condemns a sentence a gate wrote (its completeness apparatus — DOMAIN command, dispositions, check-run list, `RECORDED-ITEMS`, `STRIKE-LIST` — excepted); and a condemned durable sentence blocks only where the L1–L8 positional test makes it load-bearing, a decorative one being struck in the same round under the three iron constraints on the strike operator** (§2.10, *The one-round gate*, owner ruling 2026-09-01). **And on a Problem-Set problem the gate's UNIT is the whole problem:** one auditor dispatch and one audit-judge dispatch, at the end, over every sub-target — the statement-only early pass folded in — with **checks 1–9 still run at full depth on each sub-target by name** (batching dispatches is never batching checks) and a DEFECT routing **its own sub-target, never the batch** (§2.10, *The per-problem audit gate*, owner ruling 2026-09-02). This reaches problems only; a lecture item's gate is unchanged.
- **14. On a loop-back, re-run only the gates the fix can affect** — by the fixed fix-category rule (signature → prover + auditor + audit-judge + reviewer; proof → auditor + audit-judge + reviewer; docs-only → reviewer — **but where the audit gate itself found the docs defect, the gate re-passes first, in the auditor's docs-only re-audit mode**, §2.10, **except on a `STRIKE-LIST` close, which re-runs no gate at all, and on a `RECORDED-ITEMS` close-out, which re-runs no gate for its documentary records and, for a record whose host is a Lean declaration, exactly the gates that record's own fix category names**), **with the fixing worker declaring what it touched and the downstream gate re-verifying.** **A `RECORDED-ITEMS` close-out is a write, then the reviewer's five-command close-out verification, and a batch closes exactly once** (§2.10, *The one-round gate*, Rule 2). **Its command 1 follows the record's own host** (`OWNER RULING 2026-09-17b`): a batch whose every record is **documentary** is ONE docs-only fix earning **no** gate re-pass, exactly as before; a record whose host is a **Lean declaration** has its cure in code, so the `docs-only` verification is unavailable by construction and is replaced by that record's **own declared fix category, verified on its instruments, with the gates that category names run in full** — the ordinary loop-back for that one change, never a new gate round for the batch. A mixed batch runs both halves over their own records. **A `STRIKE-LIST` close likewise re-runs no gate — the reviewer verifies it by the per-host pure-deletion diff** (Rule 3). Re-run an integrity gate (auditor / audit-judge / final review) **only as a fresh independent dispatch**, never by resuming a passed one. The orchestrator never fixes a defect itself and never pre-empts a gate. **A gate-condemned durable sentence is cured only by a book line, a compiling artifact, a tracked `audit-log/` pointer, or deletion — never by substituting new prose** (§2.10's class-closure rule 3: 60 of 151 recorded rounds exist because a repair re-minted the defect in a new wording). Same defect twice ⇒ escalate to the owner — and a `CLOSURE-UNREPAIRED` host counts as the **same** defect, so a class that keeps re-surfacing escalates instead of grinding; an **ordinary** `BLOCKED` (prover simply could not close it) ⇒ **fresh re-approach (re-plan → scout → fresh prover, the fresh brief handed *every* prior attempt's `BLOCKED` report verbatim so it routes around the dead ends; never a warm same-route retry) up to three attempts in all, then escalate**; only a `BLOCKED` **carrying a concrete counterexample** (statement shown false) ⇒ **verified in-route, its witness checked against the result's printed context, then routed by its `CONTEXT:` line or escalated immediately, no re-approach** — a mere suspicion of unprovability is not the exception (§2.10, `OWNER RULING 2026-11-15`).

**Parallel mode — one lecture / one big problem per manager, one item at a time (absolute)**

- **15. In parallel mode, a unit-orchestrator manages ONLY its own assigned scope — its lecture; for a problem-set manager, its one problem — through its own single pipeline, ONE ITEM AT A TIME — never any fan-out, and never another unit.** A **unit** is a **lecture** or a **problem set**, and each kind has **its own manager and its own manual**, never interchangeable: a **`lecture-orchestrator`** owns one lecture and runs `notes/workflow.md`; a **`problem-set-orchestrator`** owns **one big problem** of a problem set and runs `notes/problem-workflow.md` — **its scope is a single whole problem** (owner policy 2026-07-20): a fresh instance per problem, retiring at that problem's committed-clean boundary; the set's problems are run by a **succession** of such managers, serially, at most one alive at a time in the set's one worktree (the worktree, branch, and merge unit stay the **set**); even a run advancing only one sub-part is scoped to its whole problem. **Neither ever runs the other's unit** — a lecture-orchestrator handed a problem set or a problem (or a problem-set-orchestrator handed a lecture) stops and reports up rather than improvise, because it would run the wrong pipeline (the problem pipeline's front-end — problem-triage, the A/B/C/D routes, the terminal problem-supervisor — has no counterpart in the claim pipeline, and its absence would silently go unnoticed). Within a unit there is **never** more than one active worker advancing more than one item; a manager must **never** launch an extractor — or a statement-smith — for several items at once.
  - **A lecture** may be run either (i) **item-by-item through the whole pipeline** (extractor → surveyor → statement-smith → planner → scout → prover → auditor → audit-judge → reviewer, one item confirmed before the next), or (ii) in **two waves as a phase ordering** — Wave 1 states every item (extractor → surveyor → statement-smith → gate (a) → `STATED`-with-`sorry`; a Definition, having no proof, runs on through auditor → audit-judge → reviewer → ✅ already in Wave 1), then Wave 2 proves every item (planner → scout → prover → gate (b) audit (auditor → audit-judge) → reviewer → gate (c) → `DONE`), each wave in book-dependency order, **with the owner's Wave-1 review checkpoint standing between the waves** — Wave 2 starts only on the owner's go-ahead over the complete set of Wave-1 statements (`notes/workflow.md` §2b). **Two-wave is only a re-ordering of the same pipeline steps; it grants no batching and no fan-out** — inside each wave the lecture is still strictly serial, one active worker on one item at a time.
  - **A problem set** is run **one problem at a time — each problem under its own fresh `problem-set-orchestrator`, retired at the problem's boundary — and within a problem one sub-target at a time**, in triage's returned order (extractor → problem-triage → per sub-target: surveyor → Route A/B/C/D → then, **once for the whole problem after its last sub-target's route work**, auditor → audit-judge → reviewer → problem-supervisor — §2.10, *The per-problem audit gate*, owner ruling 2026-09-02). **The two-wave ordering is lecture-only and NEVER runs on a problem set** — it is structurally impossible there, not merely unhelpful: **Route C** does not fix the registered statement until the truth is decided (`notes/problem-workflow.md` §8.1 — a wave that must land every item as a `STATED` signature cannot contain a DECIDE sub-target), **Route D** discovery must run *before* the statement can be written (§9.1), the gate two-wave exists for is carried by the **audit gate's statement-only checks**, now folded into the problem's one gate (§3.2; §2.10, *The per-problem audit gate*), and the worklist itself does not exist until triage has cut **each** problem (§2 F2). A banner naming two-wave for a problem set is an error to report up, never to interpret.
  - **The only parallelism in the project is across units** — one manager per unit **at a time** (a few concurrent tracks; on a problem-set track the managers succeed one another per problem — still exactly one alive at a time), never any fan-out *within* a unit. Within a unit its workers share one file; the per-item human gates (a)/(b)/(c) — and, in a two-wave lecture run, the Wave-1 review checkpoint — are never dropped by the process, though the owner may waive them for a given run, in which case the problem pipeline's automated stand-ins carry them and are **themselves never waived** — on a problem set those stand-ins are the problem's **one** audit gate (its statement-only checks folded in, standing in for gate (a)), that same gate plus the reviewer (for gate (b)), and the problem-supervisor (for gate (c)), each dispatched once for the whole problem (§2.10, *The per-problem audit gate*, owner ruling 2026-09-02) (`notes/workflow.md` §2/§2a/§2b, `notes/problem-workflow.md` §3.2/§10, `notes/parallel-workflow.md` §10 L1).
- **16. Never rely on nested background agents chaining.** A background sub-agent that dispatches a worker *asynchronously* **yields its turn and does not auto-resume**; the worker's completion surfaces to the top (main), not to the stalled sub-agent (observed 2026-07-01: lecture-orchestrators stalled after every dispatch, needing manual nudges). Ensure each item's pipeline **completes without depending on a background sub-agent resuming itself** — the sub-agent dispatches its workers *synchronously* (one whole item per run), or, if the harness forces async, the fleet coordinator drives the leaf workers directly (flat), one item at a time per lecture. **Verify the mechanism on one item before scaling** (`notes/parallel-workflow.md` §10).
