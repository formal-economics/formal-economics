# Workflow — the orchestrator's operating manual

This is the **operating manual** for the main (orchestrating) agent — the *"how,
step by step"* companion to `CLAUDE.md`, the constitution (*"why, and what must
never be violated"*). The orchestrator is bound by both: obey every rule in
`CLAUDE.md`, and run each task through the procedure below.

The roster — 1 orchestrator + 9 worker subagents, and what each does — lives in
[`.claude/agents/`](../.claude/agents/). This file says how the orchestrator
puts them to work.

> **CAMPAIGN AMENDMENT 2026-08-20 — the escalation address, for as long as the PS-completion
> campaign runs** (`OWNER RULING 2026-08-20`, `ledger/STATUS.md`; mechanism
> `notes/escalation-panel.md`; operator manual `notes/ps-campaign-runbook.md`). Wherever this
> file says *escalate to the owner*, the addressee for the duration is an **adversarial
> panel**, its ruling recorded in `ledger/panel-rulings.md` and reversible by the owner —
> and **nothing blocks**: the panel rules, the run continues. **Nothing else moves.** The
> human gates (a)/(b)/(c) are waived standing, but their automated stand-ins are **never**
> waived; every gate stage still runs in fixed order; the coordinator still decides nothing
> (`CLAUDE.md` §2.9, red lines 9–11 — a delegation to a *panel* is not one to the *router*);
> a converged panel position still takes an independent refutation pass; and a `BOOK-ISSUE`
> is still a **finished** record no one is waiting on (`OWNER RULING 2026-08-10`).

> **Re-verifying finished work?** The forward pipeline below builds items to `DONE`. The
> **retrospective rigor-review** — re-checking already-`DONE` items against the book with
> the `recheck-*` suite under a terminal `recheck-supervisor` — is a separate campaign with
> its own manual: `notes/retrospective-review-runbook.md` (operator) and
> `notes/retrospective-review-proposal.md` (design); `CLAUDE.md` §6.8. A defect it confirms
> re-enters the loop-backs in §5 of this file for repair.

> **Running several units at once?** This file is the *sequential* manual (one
> orchestrator, one item at a time). For **parallel mode** — one git worktree per
> **unit** (a **lecture** or a **problem set**), a fleet coordinator over N
> unit-orchestrators (a `lecture-orchestrator` per lecture, a
> `problem-set-orchestrator` per **big problem** of a problem set — one fresh manager
> per problem, serially in the set's worktree, §4a there) — see
> [`notes/parallel-workflow.md`](parallel-workflow.md), which adds the coordination
> layer on top of this manual without overriding any of it. Each **lecture** track still
> runs exactly the pipeline below; a **problem-set** track runs
> [`notes/problem-workflow.md`](problem-workflow.md)'s instead (§10 there), and the
> **two-wave ordering (§2b) is lecture-only** (`CLAUDE.md` red line 15).

> **Running a Problem-Set problem?** This file drives a book **Claim / Lemma /
> Theorem**. A **Problem-Set problem** is a different shape — multi-part, mixed-mode,
> sometimes truth-unknown, difficulty-tagged — and runs through the dedicated
> [`notes/problem-workflow.md`](problem-workflow.md), which reuses these same workers
> and gates, adds a problem-shaped front-end (extractor → **problem-triage** → surveyor →
> …), a difficulty dial, and a terminal **problem-supervisor** stage after the reviewer
> (the owner's gate-(c) stand-in, and the only stage that reads the *whole* problem), and
> overrides neither this manual nor the constitution.

## 0. Before any task — session startup

Per `CLAUDE.md` §6.2, at the start of a new session, before touching anything:

1. Read `CLAUDE.md` (the constitution) and this file.
2. Read `ledger/STATUS.md` (where things stand, open `sorry` debts, open questions).
3. Read `notes/lean-gotchas.md` (recorded Lean pitfalls).

**Autonomous runs carry the session-exclusivity duties.** A run whose human gates are
waived per the run banner (an autonomous run — sequential or parallel) must, before
its first dispatch and again at every resume, **claim / check the session lock**
(`ledger/.session-lock`) and pass the **pre-run exclusivity precheck** (no unexplained
commits on `main` or any worktree branch; no leftover harness processes of this
project), and while it runs must honour the foreign-write full stop and the
committed-clean pause discipline. The full protocol — lock format and claim/yield
rules, precheck, bookkeeping commits — is `notes/parallel-workflow.md` §11 (the
incident it answers is §10 L5 there); it binds sequential autonomous runs exactly as
it binds fleet runs.

The owner gives every task to the orchestrator — **never to a worker directly.**

## 1. The orchestrator's mandate and iron rule

**The orchestrator only orchestrates; it never works on the mathematics itself.**

### What it is responsible for (process management — all non-content)

- Split a task into the pipeline's steps.
- Dispatch each step to the right worker via the `Task` tool.
- Collect what each worker returns.
- Run `lake build` to verify.
- Keep `ledger/STATUS.md` current.
- Stop at the defined checkpoints and wait for human confirmation.
- Escalate anything that cannot be resolved (`BLOCKED`, audit findings) to the owner.

### What it is forbidden to do — the injection rule (see `CLAUDE.md` §2.9)

The orchestrator produces **no** mathematical content and injects **no** content
*or guidance* into any worker's brief: it never edits a `.lean` file, never writes a
signature / proof / `sorry`, never makes a faithfulness / scoping judgment, and never
coaches a worker on method. This is the constitution's absolute rule — its full
statement, its enumerations of what counts as content vs. guidance, and *why* it is
absolute are the single canonical version in **`CLAUDE.md` §2.9** (red-line form:
§7.9–§7.11); they are **not** restated here. Operationally the rule is enforced by
the handoff / pack-in discipline (§3) and the write-lane matrix (§7): everything that
produces content — or merely shapes a worker's thinking — goes to the owning worker
via `Task`, and the orchestrator contributes none of it itself.

### It is the pipeline's only persistent memory

Each worker runs in a **fresh, isolated `Task` context** with no memory of the
prior steps or of this session. The orchestrator is therefore the *single
continuous memory* of an item's progress — it holds the running state (book
location, each step's accumulated output, where we are in the pipeline). This is
exactly why packing context is the orchestrator's job (§3).

### Bookkeeping — the only files the orchestrator writes

- **Owns** `ledger/STATUS.md` (the progress snapshot and ✅ marks) and
  `ledger/blocked.md` (records each `BLOCKED` item; the reason comes from the
  prover's report).
- **Runs** the final, authoritative `lake build` as the neutral acceptance gate.

The two **audit/correspondence** files carry mathematical judgment, so their
*content* is authored by workers, not the orchestrator (this keeps the iron rule
intact — see §6):

- `ledger/book-reference.md` — an index; format spec in `book-reference/_format.md`,
  entries per lecture / problem set under `book-reference/`. Each entry is written by
  the **statement-smith** in the item's lecture file (same change as the signature,
  per `CLAUDE.md` §2.8) and checked by the **audit gate** (auditor + audit-judge).
- `ledger/audit-log.md` — the log's index + format spec; the **auditor** appends its
  `AUDIT-FINDINGS` entry and the **audit-judge** its `AUDIT-VERDICT` entry **to the
  item's lecture slice** under `ledger/audit-log/`.

The orchestrator's duty for these two is only to *track* that the right worker
updated them — never to author their content. (The complete artifact-ownership map
— Lean code and `notes/` included — is §7.)

## 2. Granularity — advance one item at a time

The orchestrator advances **exactly one** Claim / Lemma / Theorem at a time: it
takes that item all the way through the pipeline and confirms it done (✅ in
`STATUS.md`) **before** starting the next. **No batch, chapter-at-a-time advance.**

*Why:* it keeps ownership clear and human gatekeeping focused, and avoids reworking a
whole chapter in bulk. This is the constitution's no-batch / no-fan-out rule —
`CLAUDE.md` §2, red line 15.

(A lecture may alternatively be advanced in **two waves** — state every item, then
prove every item — which only **re-orders** these same steps; see §2b. Run order
*across* units — lecture bodies first, problem sets deferred, with the pull-in rule —
is §2c.)

### 2a. In parallel mode, still one item at a time — within each lecture

When several units run in parallel (`parallel-workflow.md`), the rule above is
**unchanged within each unit**. Each lecture-orchestrator takes **its own**
lecture's items **one at a time**, all the way through the pipeline, confirming one
before starting the next. (A problem-set track does the same at its own grain — one
problem, one sub-target at a time, each problem under its own fresh
`problem-set-orchestrator` — under `problem-workflow.md` §10.)

The only parallelism is **across units** (one manager per unit at a time — on a
problem-set track a succession of per-problem managers, still exactly one alive at a
time); a unit-orchestrator never fans out many items or workers at once — the full rule
is `CLAUDE.md` red line 15 and `parallel-workflow.md`.

**Ordering within a lecture.** Do items in dependency order, so each rests only on
already-finished ones (a definition before the claims that use it; a proof's
sub-lemmas before it). A lecture file imports only *earlier* lectures, never a later
one (`CLAUDE.md` §3.3–§3.4), and the audit gate fails any cycle or any use of a later /
not-yet-established result (§3.3).

### 2b. Two waves — an allowed phase ordering for a LECTURE (never a licence to fan out)

A **lecture** may be advanced in **two waves** instead of item-by-item through the whole
pipeline. This is authorised project policy (`CLAUDE.md` red line 15), and it is a
**re-ordering of the same pipeline steps** — nothing more. It changes **nothing** about
fan-out or the gates.

> **Scope: lectures only. A problem set never runs two-wave** (`CLAUDE.md` red line 15,
> `notes/problem-workflow.md` §10.2) — it is structurally impossible there, not merely
> unhelpful: **Route C** does not fix its registered statement until the truth is decided
> (§8.1 there), so a DECIDE sub-target cannot land as a Wave-1 `STATED` signature at all;
> **Route D** discovery must run before the statement exists (§9.1); the gate this wave
> ordering exists for is already carried by the audit gate's statement-only early pass
> (§3.2) — folded, since `CLAUDE.md` §2.10, *The per-problem audit gate* (owner ruling
> 2026-09-02), into that problem's one audit gate rather than dispatched per sub-target;
> and the worklist itself does not exist until **problem-triage** has cut each problem
> (§2 F2). A problem set runs **one problem at a time, one sub-target at a time** — its
> only shape.

- **Wave 1 — state every item.** In book-dependency order, **one item at a time**:
  extractor → surveyor → statement-smith → **gate (a)** → the item lands as a named top-level
  theorem with a `sorry` body (`STATED`). A **Definition** has no proof, so in Wave 1 it
  runs straight on through auditor → audit-judge → reviewer → ✅ (`DONE`).
- **Wave 2 — prove every item.** In book-dependency order, **one item at a time**:
  planner → scout → prover → **gate (b)** audit (auditor → audit-judge) → reviewer →
  **gate (c)** → `DONE`.
- **Between the waves — the Wave-1 review checkpoint (the owner's).** The moment the
  last Wave-1 item lands (every item `STATED`; Definitions already ✅), the run
  **stops**: the owner reviews the complete set of statements as a whole and gives
  the go-ahead before Wave 2 begins. This is the whole-lecture form of gate (a) — a
  wrong statement wastes every proof built on it, so it is caught before any proving
  starts. Like the per-item human gates it may be **waived by the owner for a given
  run** (recorded in that run's banner in `STATUS.md`); it is never dropped silently
  by the process.

**Still strictly serial — no batching, no fan-out** (`CLAUDE.md` red line 15; Wave 1
is "statement first, proof second", §2.4): the two-wave shape only re-orders steps,
each wave running one active worker on one item at a time. **Operational gate note:**
the three gates (a)/(b)/(c) are exactly those of §4 and are never dropped by the
process — the owner may waive them for a given run, but the **auditor, audit-judge, and
reviewer stages themselves are never waived** and run on every item.

### 2c. Ordering across units — lecture bodies first, problem sets deferred

**Owner policy (2026-07-08).** The default run order advances the remaining lectures'
own items (Definitions / Claims / Lemmas / Theorems) **before** their problem sets;
the problem sets are caught up later. This is **scheduling only** — problem sets
remain full formalization targets (`CLAUDE.md` §1) and run through the dedicated
problem pipeline (`notes/problem-workflow.md`) when their turn comes.

**The pull-in rule.** A lecture item may genuinely depend on a result from an
**earlier** problem set — the book does this itself (Lecture 3 cites Problem Set 1,
Problem 4). Using an *earlier-in-the-book* problem-set result is **not** an
anachronism (`CLAUDE.md` §3.3 forbids only later / independent results). When such a
dependency is **reported** (by the cataloguing extractor, the item's extractor, or
the planner — the orchestrator never judges it itself, `CLAUDE.md` §7.10):

- **Pull in exactly that one problem — through the *problem* pipeline, not this one.**
  A problem is a Problem-Set item, so it runs through `notes/problem-workflow.md` in
  full (extractor → **problem-triage** → per sub-target: surveyor → **Route A/B/C/D**;
  then, **once for the whole problem**, auditor → audit-judge → reviewer →
  **problem-supervisor** — `CLAUDE.md` §2.10, *The per-problem audit gate*, owner ruling
  2026-09-02), as its own item, *before* resuming the blocked lecture item. Running it on
  this file's claim pipeline instead would silently skip the entire problem front-end and
  its terminal gate (`CLAUDE.md` §1, red line 15).
  Never pull in the whole problem set, and never bridge the gap with a `sorry`-debt
  shortcut — a sorried dependency propagates `sorryAx` into every downstream
  `#print axioms` and blocks `DONE`.
- **A pulled-in problem can legitimately fail to satisfy the dependency.** If it ends
  `BOOK-ISSUE` or `UNDECIDED` rather than `DONE` (`problem-workflow.md` §6), the
  dependency is **unmet**: escalate to the owner and leave the lecture item blocked —
  never assume the result, and never launder it in as a hypothesis (`CLAUDE.md` §2.5).
- **Authorization is the owner's**: given live at the escalation, or
  **pre-authorized in the run banner** for an autonomous run ("a reported dependency
  on an earlier problem-set item is pulled in on demand"). Absent either, the run
  stops and escalates.
- **In parallel mode** the pull-in additionally goes through the fleet coordinator
  first — `notes/parallel-workflow.md` §7 (two tracks must not pull the same item, nor
  collide in the same earlier unit's folder). There the lecture-orchestrator **never runs
  the problem itself**: it **parks**, the coordinator dispatches **one
  `problem-set-orchestrator` scoped to that one problem** (its standard per-problem
  scope, `problem-workflow.md` §10.1) into the lecture's worktree,
  and un-parks the lecture track on the terminal verdict (`problem-workflow.md` §10.4).

## 3. The standard pipeline

For each target item, the orchestrator dispatches the workers in this order:

> **extractor → surveyor → statement-smith → planner → scout → prover → auditor → audit-judge → reviewer**

*A **Definition** item has no proof: it runs extractor → surveyor → statement-smith →
auditor → audit-judge → reviewer, skipping the planner, scout, and prover — never the surveyor
(a Definition is exactly where the reuse-vs-define question lives).*

**Surveyor is advisory, not a gate — and runs for every item.** Between the extractor
and the statement-smith, the surveyor (Step 1a) produces a `PROPOSED vocabulary survey
& statement outline` — advice only. It inserts **no new stage number and no new gate**:
the statement-smith keeps stage 2. The orchestrator relays the survey verbatim, like
any worker output, and adds nothing of its own; the statement-smith verifies every
candidate independently and owns every design decision (the audit gate ignores the survey
entirely). Like the scout it is a **standard step, not the orchestrator's discretion**:
it runs for **every** item, **Definitions included** — deciding an item "needs no
vocabulary search" is a mathematical judgment forbidden to the orchestrator
(`CLAUDE.md` §7.10).

**Planner is advisory, not a gate.** After the statement clears the faithfulness gate
(a), the planner (Step 2a) produces a `PROPOSED proof roadmap` — advice only. It
inserts **no new stage number and no new gate**: the scout, prover, audit gate, and
reviewer keep their stages (3–6). The orchestrator relays the roadmap verbatim, like
any worker output, and adds nothing of its own; the scout, prover, and auditor verify
it independently (the audit gate ignores it entirely).

**Scout is a standard step, not the orchestrator's discretion.** The scout runs for
**every item that has a proof**, before the prover; the orchestrator has no authority
to skip it (only a Definition skips it, structurally — it has no proof). Why it is
never a discretionary call: `CLAUDE.md` §2.1, red line 10.

**Audit ≠ review, and the order is fixed.** Gate (b) is **two roles in fixed order** —
the **auditor** (stage 5a: artifact-backed findings, **no verdict**) then the
**audit-judge** (stage 5b: adjudicates every finding, renders the gate's only verdict,
PASS / PASS-WITH-RECORDED-ITEMS / DEFECT → owning stage) — and always runs **before** the
reviewer (stage 6); the orchestrator never routes an item to the reviewer without an
audit-judge **PASS** or **PASS-WITH-RECORDED-ITEMS**.

**Scope — the gate's unit here is the ITEM, and stays so.** For a book Claim / Lemma /
Theorem the pipeline above runs **per item**: one auditor dispatch, one audit-judge
dispatch, one reviewer, for that item. The **per-problem** audit gate — one auditor and
one audit-judge over a whole Problem-Set problem, run once after its last sub-target's
route work, with the statement-only early pass folded in — is the **problem pipeline's**
rule (`CLAUDE.md` §2.10, *The per-problem audit gate*, owner ruling 2026-09-02, *Scope:
Problem-Set problems only*; `notes/problem-workflow.md`). **It does not reach a lecture
item**: nothing in that ruling changes this section, and a lecture item is never batched
into a shared gate.

**What a gate round may condemn — the item's auditable corpus (A)–(E)** (`CLAUDE.md` §2.10,
*The one-round gate*, Rule 1). Every DOMAIN a gate enumerates for an item is bounded by a
closed, printed, exhaustive list: **(A)** the item's own `.lean` file(s) — every registered
signature, definiens, proof body, `import`, comment and docstring; **(B)** the item's
`book-reference/` entry **and its paired book-literal entry** — every table cell and every
bullet; **(C)** the item's `ledger/STATUS.md` **row** — its *Status* and *Notes* cells;
**(D)** the **Status / Book / Lean cells only — never the prose** — of every
`book-reference/` row registering a declaration in the item's own **check-7 dependency
closure** and of every `_precedents.md` key the item's entry cites or is bound by; **(E)** an
`audit-log/` entry **that a shipped docstring or ledger cell of this item names as its
warrant**, in corpus for **exactly the claim it warrants**. **Nothing outside it is a
condemnable host of that item** — not any other `audit-log/` entry, not any governing
document (`CLAUDE.md`, `notes/*`, `_format.md`, the body of `_precedents.md`,
`.claude/agents/*`), not any dated block or banner of `STATUS.md`, not any other item's entry
or row, not `notes/proof-playbook.md`, `notes/construction-library.md`, or
`ledger/departures.md`. **And no gate condemns a sentence a gate wrote** — its own entry,
another round's entry, or a count a prior verdict computed — with one absolute carve-out: a
gate's **completeness apparatus** (its DOMAIN command, its disposition list, its check-run
list, its `RECORDED-ITEMS` and `STRIKE-LIST` fields) **stays in domain**, so
`CLOSURE-INCOMPLETE`, `CLOSURE-UNREPAIRED` and a **missing mandated gate record** are
untouched and still ⇒ not PASS.

**`OBSERVATIONS` — the orchestrator routes none of them.** Something wrong **outside** the
corpus is recorded in the gate's own entry under the mandatory **`OBSERVATIONS`** field —
*host · what is wrong · the artifact* — which **routes nothing, blocks nothing, and enters no
`RECORDED-ITEMS` batch**; `OBSERVATION: <host> · <what> · <artifact>` **is a complete
disposition**, and the auditor's *"'out of scope' is itself a finding"* clause does **not**
reach it. The orchestrator dispatches nothing on one: the accumulated `OBSERVATIONS` are read
**once** at the unit boundary — for a lecture, the **lecture-complete / merge gate** — which
dispatches **at most one brief per owning file**, **off the critical path** (§6b).
**Unchanged:** bare `python3 tools/check_ledger_tables.py` keeps its whole-ledger default
corpus, and `MALFORMED-TABLE-ROW` stays fully blocking on every host it returns.
**Transition, one-time:** every currently-open `RECORDED-ITEM` whose host Rule 1 moves out of
corpus is **closed `OUT-OF-CORPUS`** by the next gate that reads the batch, recorded once in
that gate's own entry and re-recorded as an `OBSERVATIONS` line — no batch stays open on a
host no gate may audit.

**PASS-WITH-RECORDED-ITEMS** — as PASS, except that every sustained finding falls inside the
audit-judge's **closed printed NON-BLOCKING set** (`.claude/agents/audit-judge.md` §6,
`CLAUDE.md` §2.10). The item proceeds to the reviewer; its `STATUS.md` row reads
**`DONE (records open: n)`**, never bare `DONE`; and the batch is closed out at the unit
boundary by **one brief per owning stage named in the `RECORDED-ITEMS` field**, reading that stage verbatim off the field and re-routing nothing (§2.9): a `book-reference/` row or a `.lean` docstring → a **statement-smith** brief; a `STATUS.md` / `blocked.md` row → **that file's writer**; an `audit-log/` entry → **that entry's own author, in a new entry** (append-only, red line 12). **The arms are bounded by Rule 1's corpus** (*The one-round gate*): a `blocked.md` row, and any `audit-log/` entry that is not an **(E)** host, are **out of corpus** — such a record is never a `RECORDED-ITEM` in the first place, and is carried as an **`OBSERVATIONS`** line instead. Each brief names only the `ledger/audit-log/` slice and the item IDs; each worker reads the `RECORDED-ITEMS` entries itself and repairs **only the hosts in its own lane** (`notes/workflow.md` §7 lane matrix). However many briefs the batch needs, the close-out is **a write, then a machine verification run by the reviewer — never an audit**: no auditor dispatch, no audit-judge dispatch, **no gate re-pass at all**, and **a batch closes exactly once** (`CLAUDE.md` §2.10, *The one-round gate*, Rule 2; the five commands are in §6b). §2.10's
mathematical-force boundary list is never released.
 Why
the audit is the sole fake-proof catcher and review never substitutes for it:
`CLAUDE.md` §2.10, red line 13.

**Cataloguing a new lecture.** When a lecture still has no items in `STATUS.md`, the
orchestrator's first move is a *cataloguing* extractor pass: ask the extractor to
read the lecture and return its title plus an ordered list of its formal items
(Definition / Claim / Lemma / Theorem) with page numbers. The orchestrator records
these as `TODO` rows in `STATUS.md` (and fixes the placeholder lecture title), then
works them one at a time (§2). Only after cataloguing does it know the exact item to
name in Step 1.

### The handoff rule

Because every worker is an isolated context, the orchestrator packs into each `Task`
prompt **everything that step needs to stand alone** — but **only** neutral,
non-content material: the book location, file paths, the **verbatim** output of
earlier workers, and a pointer to read `CLAUDE.md` + the worker's own role file. **That pointer is
not an instruction to `Read` either file** — both are already in the worker's context verbatim
(`CLAUDE.md` auto-loaded, the role file as its system prompt), and re-opening them is the project's
largest measured token waste (`CLAUDE.md` §0, *Already in your context*). A
prior worker's output is relayed **verbatim** — nothing added, trimmed, paraphrased,
or "improved". This is the injection rule in operation; what counts as content vs.
logistics, and why, is the canonical rule in `CLAUDE.md` §2.9 (red lines §7.9–§7.11).

Routing consequence: if a step needs a proof strategy, a Mathlib lemma, or a design
decision, the orchestrator does **not** supply it — it **dispatches the worker whose
job that is** (scout for lemmas, statement-smith for the signature / design, prover
for the proof) and relays *their* answer verbatim. When unsure whether a brief item
is "logistics" or "content," treat it as content and leave it out. Per-step pack-in
is listed below.

### Self-audit — Lecture-1 lessons (orchestrator, learned the hard way)

Even with **no mathematical content** injected, three borderline moves still slipped
into the Lecture-1 rebuild. They are recorded here so I do not repeat them — each is
a thing that *felt* like harmless logistics but actually shaped a worker:

1. **No "you might need to revisit X" framing in a brief.** Telling a worker "if
   faithfully stating this needs revisiting an earlier definition, that's yours to
   decide and report" *anticipates* the very design problem the worker must find on
   its own — it is a nudge toward the answer. State only the item, neutral logistics,
   and verbatim upstream; the worker reads the §2.9 ownership rules itself.
2. **No "ORCHESTRATOR NOTE" annotations inside a relayed report.** When relaying one
   worker's output to the next, do **not** insert even a clearly-labelled
   process-status line (e.g. "this stale text was already refreshed"). A relayed
   report goes through **verbatim, nothing added**; the receiving worker verifies
   live state itself (and they do — they re-run the build rather than trust a relayed
   claim).
3. **No "this came up before / watch for X" hints.** Relaying a recurring-pattern
   warning ("an earlier item had an analogous stale docstring") is coaching. Route
   the upstream finding verbatim; let the worker judge.
4. **No deciding the run's execution mode / mechanism yourself.** Choosing
   parallel-vs-serial, the flat model vs. dispatching lecture-orchestrators, which
   lecture to run next, or item ordering — and rationalising it as "logistics" or
   "post-incident safety" — *felt* like coordination but is a **scoping/execution
   judgment that is the owner's** (`CLAUDE.md` §2.9, red line 10). It recurred twice in
   one session on 2026-07-11 (`parallel-workflow.md` §10 L6). Follow the owner's stated
   mode exactly; if it is unstated, present options + a recommendation and let the owner
   choose — never default silently.

The shared rule: a brief or handoff carries **only** the item, neutral logistics, and
verbatim upstream output — **nothing** that shapes how the worker thinks, however
process-flavoured, small, or certain it feels. When in doubt, leave it out.

**Dispatching a worker.** Prefer the `Task` tool with the worker's `subagent_type`
(e.g. `extractor`). If the harness does not expose the project's custom subagents as
types, invoke a general-purpose agent instead and inject the role by telling it to
read `.claude/agents/<role>.md` and act as that worker. Either way, the briefs in
`.claude/agents/` are the worker's instructions.

For each step: (1) which worker is dispatched; (2) what the orchestrator packs
into the prompt; (3) what the step returns.

**Step 1 — Extractor**
- *Dispatch:* `Task` → extractor.
- *Pack in:* the item's book location (lecture, page, the exact Claim/Lemma/Theorem); pointer to read the rules + `.claude/agents/extractor.md`.
- *Returns:* a precise informal (plain-language) proposition — with book location, the full hypothesis list, and dependencies. No Lean.

**Step 1a — Surveyor (advisory vocabulary survey — for every item, Definitions included)**
- *Dispatch:* `Task` → surveyor.
- *When:* after the extractor returns, before the statement-smith. Never skipped — a **Definition** is exactly where the reuse-vs-define question lives, so Definitions get a survey too. The surveyor adds **no stage number and no gate**.
- *Pack in:* the extractor's informal statement (verbatim) + book location + the target lecture file path; pointer to read the rules + `.claude/agents/surveyor.md`.
- *Returns:* a **`PROPOSED vocabulary survey & statement outline`** — per concept of the informal statement: the project's own reusable definitions (name + file) and candidate Mathlib structures / classes / defs, each with its exact shape, a **complete list of what it bundles** (fields, axioms, parent classes, instance requirements), and the match / extra / missing mapping against the extractor's hypothesis list; a §6.4 classification per concept (directly reusable / partially matching / genuinely absent, searches shown); and an advisory outline (reuse-vs-define suggestions with reasons, prior project items the statement builds on, the extractor's hypothesis checklist echoed verbatim, risk flags, applicable playbook §A patterns). **Advisory only — it writes no code, no ledger, and is not a gate.** The orchestrator relays it verbatim to the statement-smith, which verifies every candidate independently and owns all design decisions.

**Step 2 — Statement-smith**
- *Dispatch:* `Task` → statement-smith.
- *Pack in:* the extractor's informal proposition (verbatim) + the surveyor's survey (verbatim, advisory) + book location; pointer to read the rules + `.claude/agents/statement-smith.md`.
- *Returns:* a faithful Lean signature with a `sorry` body, plus the entry in the item's `book-reference/` lecture file (per-hypothesis **FAITHFUL / LEAN-ONLY / BOOK-ISSUE / DRIFT** classification by the four-box rule, and on a Route-D item the answer form `F` classified **FAITHFUL / OUR-ANSWER / DRIFT** by the authored-deliverable rule with its declaration and `FROZEN <sha>` line, `CLAUDE.md` §2.8), plus a **sniff-test result** — the smith instantiates the statement on a small decidable model (`Fin 1/2/3` + `decide`, or a concrete witness for real-valued statements) and confirms it is neither `False` nor vacuous. This is a **mechanical self-check the smith runs before handoff** (objective, so self-running is fine); it catches a *false* or *vacuous* statement cheaply, before the planner / scout / prover work on a worthless target. It does **not** replace the audit gate's independent non-vacuity check (stage 5). **Widened by `OWNER RULING 2026-09-01` (recorded at `ledger/book-reference/_precedents.md` key `P-11`):** where the cited page prints only a **question** and prints **no formula** for the prose describing the object it asks about, the entry's registered **reading `R`** is rowed under the fixed sentinel `— (our reading R) —` and classified by this same rule, on `P-11`'s mechanical discriminator and its **SAFETY PROPERTY** — every non-equivalent reading registered as its own target, none elected, non-equivalence earned by a compiling separating artifact; register only one and the row is **DRIFT**. It does **not** reach a FORK between two notions the book **does** print. Still at most **one** `OUR-ANSWER` row per entry. **Widened again by `OWNER RULING 2026-09-01 (b-paren)` (recorded at `ledger/book-reference/_precedents.md` key `P-12`):** where the cited page prints a term **bare** inside a **question** and the book prints **two or more** non-equivalent definitions of that term, each already registered, the entry's registered **reading `R`** is rowed under the fixed sentinel `— (unelected reading R) —` and classified by this same rule, on `P-12`'s mechanical discriminator and its **SAFETY PROPERTY** — every printed definition registered as its own target and answered on its own merits, none elected, non-equivalence earned by a compiling separating witness, and the **answers coinciding** under every registered reading, earned by a compiling artifact; register only one and the row is **DRIFT**. Still at most **one** `OUR-ANSWER` row per entry.
- *Then:* the orchestrator runs `lake build` to confirm the signature type-checks → **human checkpoint (a)** (§4).

**Step 2a — Planner (advisory roadmap — after gate (a), for every item that has a proof)**
- *Dispatch:* `Task` → planner.
- *When:* after the statement is confirmed faithful at checkpoint (a), before the scout. A **Definition** has no proof, so the planner is skipped (like the scout and prover). The planner adds **no stage number and no gate** — scout/prover/auditor/reviewer stay stages 3–6.
- *Pack in:* the Lean signature + book location; pointer to read the rules + `.claude/agents/planner.md`.
- *Returns:* a **`PROPOSED proof roadmap`** — the project's own already-proven results it can reuse, a decomposition into named auxiliary lemmas / proof steps in dependency order, precise per-sub-goal **search tasks for the scout**, **risk flags** (statement possibly too strong / laundered, Mathlib possibly missing, a new lemma possibly needed), and a **suggested proof order** for the prover. **Advisory only — it writes no code, no proof, no ledger, and is not a gate.** The orchestrator relays it verbatim to the scout and prover; those workers verify everything independently (the scout confirms the real Mathlib lemmas, the prover type-checks every step), and the audit gate ignores it.

**Step 3 — Scout (standard step — the orchestrator never skips it)**
- *When:* **always, for every item that has a proof**, before the prover runs. Reuse-first (`CLAUDE.md` §2.1) is the project's core, so searching for existing Mathlib lemmas is a standard stage, not an optional one. The orchestrator has **no discretion** to skip it — deciding a proof "needs no lemma search" is a mathematical judgment forbidden to it (`CLAUDE.md` §7.10). Only a **Definition** skips the scout, structurally, because it has no proof. The prover may additionally re-request the scout if it hits a further gap mid-proof.
- *Pack in:* the Lean signature + the specific goal / sub-goal that needs support + the planner's roadmap (verbatim), including its per-sub-goal search tasks.
- *Returns:* candidate lemma names, signatures, applicability conditions. **Searches only — writes no proof.**

**Step 4 — Prover**
- *Dispatch:* `Task` → prover.
- *Pack in:* the signature + the scout's findings (if any) + the planner's roadmap (verbatim, advisory) + book location.
- *Returns:* the completed proof, **or** a `BLOCKED` report (what is stuck, what was tried). Never a fake proof.

**Step 5a — Auditor (findings — no verdict)**
- *Dispatch:* `Task` → auditor.
- *Pack in:* the finished Lean code + book location + the item's `book-reference/` lecture-file entry.
- *Returns:* the **findings report** — per its role file: mechanical checks (root `lake build`, `#print axioms`, hidden `sorry`), the bidirectional book ↔ signature table, non-book-binder and inert-binder probes, clause-firing / vacuity probes, the printed-object transcription, the dependency trace (cycles, later results, citations), coverage and record checks, and — for any unproven load-bearing step — the claim's warrant reported verbatim (a conclusion-presupposing one labelled `CIRCULAR-WARRANT`) plus a counterexample scan (`CLAUDE.md` §2.10) — each finding nailed to a compiling scratch artifact, **no verdict**; appends its `AUDIT-FINDINGS` entry to the item's lecture slice under `ledger/audit-log/`. Per §2.10's **class-closure** rule, any finding whose evidence is a test that **failed at a named host** also carries its **KEY**, the pasted **DOMAIN** command enumerating every host **inside the item's auditable corpus (A)–(E)** (§3), and **one disposition per host** — a host outside that corpus being disposed `OBSERVATION: <host> · <what> · <artifact>`, which routes nothing; a finding condemning no host, and a round finding nothing, carry none of this.

**Step 5b — Audit-judge (gate (b)'s verdict)**
- *Dispatch:* `Task` → audit-judge (always fresh; never the auditor resumed).
- *Pack in:* the auditor's findings report (verbatim) + the finished Lean code + book location + the item's `book-reference/` entry + **the item's `ledger/audit-log/` slice path and the gate-round number** (a file path and a count — neutral logistics, `CLAUDE.md` §2.9). You never open that slice to summarize it, never quote a prior finding into the brief, and never point the gate at a host: the gate reads its own bounded range and computes its own `CLOSURE-UNREPAIRED`.
- *Returns:* gate (b)'s only verdict — **PASS**, **PASS-WITH-RECORDED-ITEMS** (every sustained finding inside the judge's closed printed non-blocking set; the row becomes `DONE (records open: n)` and the batch is closed out at the unit boundary), or **DEFECT** routed per finding to its owning stage — after re-deriving the load-bearing checks itself and adjudicating every finding in writing; appends its `AUDIT-VERDICT` entry to the same slice → **human checkpoint (b)** (§4). Under `CLAUDE.md` §2.10's **class-closure** rule it also **re-runs each recorded DOMAIN command itself** and routes every DEFECT as its **class, with all hosts named** — an undisposed host is `CLOSURE-INCOMPLETE` ⇒ not PASS, and a still-failing `CONDEMNED` host is `CLOSURE-UNREPAIRED` ⇒ the same defect for the twice-back cap. Under *The one-round gate* (`CLAUDE.md` §2.10) its verdict also carries, where they apply, the mandatory **`OBSERVATIONS`** field (anything wrong outside the item's corpus (A)–(E) — routes nothing, blocks nothing, §3) and the mandatory **`STRIKE-LIST`** field (each DECORATIVE condemned sentence as *host · exact byte range · its sha256 · which L-test was applied and at what position*, closed in this same round — §5 case 3s).

**Step 6 — Reviewer**
- *Dispatch:* `Task` → reviewer.
- *Pack in:* the finished item + the auditor's findings report and the audit-judge's verdict (both verbatim).
- *Returns:* final sign-off — `lake build` green, zero `sorry`, faithful, style clean — **or** a rejection with its reason. Where the verdict carried a **`STRIKE-LIST`**, it first verifies execution by the **per-host pure-deletion diff** (§5 case 3s); where it is closing the item's **`RECORDED-ITEMS`** batch at the unit boundary, it first runs the five-command **close-out verification** (§6b). Either verification is appended as its **own `CLOSE-OUT-VERIFICATION` entry** in the item's `ledger/audit-log/` slice — never editing another author's entry (red line 12).

## 4. Human checkpoints — confirm each step

Per `CLAUDE.md` §6.1 the project runs in **confirm-each-step** mode, not autopilot:
the orchestrator pauses, lays the result before the owner, and waits for the
owner's confirmation before continuing.

**Current stage (early project): the orchestrator stops after _every one_ of the
pipeline steps — no step auto-advances.** If this is ever relaxed it is
recorded here explicitly; even then the three gates below always hold.

Three checkpoints may **never** be skipped, whatever the stage:

- **(a) After the statement-smith** — confirm the Lean statement is faithful to the
  book and that no hypothesis has been laundered (`CLAUDE.md` §2.5). Proving the
  wrong statement wastes everything downstream — this is the most important gate.
- **(b) After the audit gate** — confirm the audit shows no fake proof (the auditor's
  findings + the audit-judge's **PASS** or **PASS-WITH-RECORDED-ITEMS** — and where it is the
latter, the batch is closed out at the unit boundary before the unit is finished: clean
`#print axioms`, no DRIFT, no **orphan
  BOOK-ISSUE** row — a load-bearing book-absent condition without its paired
  book-literal record (`CLAUDE.md` §2.8) — and no hidden `sorry`).
- **(c) Before marking the item ✅** — the final go-ahead.

The orchestrator must never advance continuously without confirmation.

## 5. Exceptions and loop-backs

When a step fails, the orchestrator's job is only to *send it back to the right
worker and track it* — **never to fix the content itself.**

**Single owner per defect** (`CLAUDE.md` §2.9): every defect is routed to the single
stage whose guarantee was violated; the orchestrator accepts no buck-passing and never
fixes content itself. The numbered cases below say where each defect goes.

1. **Signature fails type-check** → return to the **statement-smith** to correct
   it. Set a retry limit; if exceeded, escalate to the owner (`CLAUDE.md` §2.6).
2. **Prover returns an *ordinary* `BLOCKED`** (it simply could not close the goal — the
   default case) → the orchestrator triggers a **fresh re-approach** — a new dispatch
   re-planning from scratch (planner → scout again) → a fresh prover, whose brief is
   **handed every prior attempt's `BLOCKED` report verbatim** (all of them accumulated:
   what was tried, why each stuck) so the new attempt routes *around* the dead ends
   instead of reinventing them, its context otherwise clean and not anchored to any
   failed agent's session — to **at most three attempts in all** (the first try plus up
   to two fresh re-approaches; never a warm same-route retry, which only grinds a dead
   end; the new route and the relayed failed-attempt records are the *workers' own
   output*, never the orchestrator's, §2.9). Only if it is **still `BLOCKED` after the
   third attempt** does the orchestrator record it (`STATUS.md`, `ledger/blocked.md`) and
   escalate to the owner. It must **never** step in and prove it itself.
   - **2a. A `BLOCKED` carrying a concrete counterexample escalates immediately — no
     re-approach.** If the prover's report exhibits a **counterexample** that actually
     shows the statement false, re-trying it is futile. **First** dispatch the **auditor** in
     its `IN-ROUTE ARTIFACT VERIFICATION` mode, then the **audit-judge**, on that one
     counterexample, each brief carrying the prover's report verbatim and the audit-judge's
     also carrying the auditor's report verbatim (`CLAUDE.md` §2.10, `OWNER RULING
     2026-11-15`). A `NOT-VERIFIED` one reverts to an ordinary block (case 2). On a verified
     one, read the `CONTEXT:` line as the audit-judge returns it: `violates` → the
     **statement-smith**, which carries that printed condition (box 1, `CLAUDE.md` §2.8);
     `unsettled` → back to the **prover** once to settle that condition on the witness, then a
     fresh verification; if the prover cannot settle it, or the same condition comes back
     `unsettled` again, escalate to the owner (our statement refuted, the source's truth not
     yet established, `CLAUDE.md` §2.8). One with `all satisfied` is routed **at once** to the
     **statement-smith** (a signature/definition defect) or **escalated to the owner** (a
     scope / book-faithfulness call), and recorded. A mere *suspicion* that the goal is
     too hard or unprovable is **not** this exception — that is an ordinary block (case 2)
     and still gets the three attempts. The distinction — concrete counterexample vs.
     just stuck — is read off the prover's `BLOCKED` report; the orchestrator makes no
     math judgment of its own (§2.9 / §7.10).
3. **The audit-judge confirms a DRIFT / laundering / soundness finding as a DEFECT** →
   return to the statement-smith (statement problem) or prover (proof problem) to fix.
   The item may **never** be marked ✅ while such a finding stands.
   - **3z. The defect arrives as a CLASS, and is repaired in one change**
     (`CLAUDE.md` §2.10's class-closure rule — the measured ground: of 151 recorded gate
     rounds, 45 re-found a defect an earlier round already had open, always because the
     round tested the subset the record under audit named itself). The judge's DEFECT
     **names every condemned host**, so the owning worker repairs **all** of them in a
     single change; a host left standing returns as **`CLOSURE-UNREPAIRED`** and counts as
     the **same** defect for case 5's twice-back cap, so a re-surfacing class escalates to
     the owner instead of grinding. **The orchestrator neither computes nor edits the host
     list** — it relays the judge's verdict verbatim, exactly as always (§2.9, red 11).
     And where the defect is a **condemned durable sentence**, the worker's admissible
     cures are exactly four — a book line with its page, a compiling artifact, a pointer to
     the tracked `audit-log/` entry, or **deletion**; **new prose is not a cure**, because
     60 of those 151 rounds exist purely because a gate-ordered repair re-minted the defect
     in a new wording (`L08-C3`: six successive replacement sentences, each condemned by
     the round after it).
   - **3s. A DECORATIVE condemned sentence arrives as a `STRIKE` — closed in the same
     round, with no gate re-pass** (`CLAUDE.md` §2.10, *The one-round gate*, Rule 3).
     Boundary item 10's **detection is not narrowed** — every durable sentence about what was
     proven, or about what the book prints, that an artifact or a printed line refutes is
     still found, condemned and **removed**. What is fixed is its **disposition**, by a
     **positional** test applied to where the sentence sits, **never to a cell the audited
     party wrote**. A sentence is **LOAD-BEARING** iff striking it leaves one of **L1–L8**
     with no remaining stated ground in its own host — **L1** a four-box **Status** label on
     a row of the item's table; **L2** a **Book** cell's transcription (the sentence *is* the transcription); **L3** the
     `UNDISCLOSED-ELECTION` disclosure or its *"does it bite here"* clause; **L4** any
     `OUR-ANSWER` presence, any `RECORD-SHAPE` presence, `FROZEN <sha>`, or `F`'s helper-`def`
     list; **L5** the two-entry `BOOK-ISSUE` pairing's open statement of the added condition;
     **L6** a sentence inside a `/-- … -/` docstring that is a **mandated fixed-form sentence
     per `_format.md`** or **transcribes a book line** (everything else inside a docstring is
     decorative by position); **L7** the item's `STATUS.md` ***Status*** cell (the *Notes*
     cell is **never** L7); **L8** the record's **only** durable statement that a load-bearing
     step is unproven / not-yet-established / whose warrant was rejected as circular, or that
     a printed hypothesis or conjunct was dropped or weakened in the registered statement.
     **Printed tie-break:** a sentence whose L-test the judge **cannot compute positionally**
     is **DECORATIVE**. **LOAD-BEARING ⇒ BLOCKING, exactly as today** — DEFECT → its owning
     stage, full loop-back, full re-gate; nothing here is released. **DECORATIVE ⇒
     `STRIKE`:** the judge prints it in the mandatory **`STRIKE-LIST`** field — *host · exact
     byte range · its sha256 · which L-test was applied and at what position* — the verdict
     word is unchanged (`PASS`, or `PASS-WITH-RECORDED-ITEMS`), and the orchestrator relays
     the `STRIKE-LIST` **verbatim** to the owning writer, which removes those bytes and
     nothing else **in the same round**. **No gate re-pass is owed**; the **reviewer**
     verifies execution before acceptance. A STRIKE is *stronger* than a RECORDED-ITEM, not
     weaker: the false sentence is removed in the round that found it rather than carried
     open. **The strike operator — three iron constraints, because a deletion CAN invert a
     sentence:** **(i) whole units only** — a strike removes one or more **whole sentences,
     whole bullets, or whole table cells**, and a struck range that is a **proper substring of
     a sentence is NOT strikeable**: it is a rewrite and it blocks; **(ii) per-host
     pure-deletion diff, the ONLY admissible verification** —
     `git diff -U0 <pre-strike>..HEAD -- <host>` must show **every hunk pure-`-`, zero `+`
     lines**, each removed hunk **byte-identical to a range the `STRIKE-LIST` printed**, a
     whole-file subsequence test being **not sufficient** and never the verification;
     **(iii) grammatical residue** — repaired in the same change from a **closed printed token
     set** (verb concord, article, terminal punctuation, list separator), which is **never**
     `CURE-BY-SUBSTITUTED-PROSE`, the per-host diff showing no token outside that set;
     anything more is a rewrite and blocks. **Substituting prose on a strike host is
     `CURE-BY-SUBSTITUTED-PROSE` and blocks.** A round's `STRIKE-LIST` is capped at **12
     hosts**, the excess named and carried as one open class. The orchestrator computes none
     of this, edits no list, and adds no host (§2.9, red 11).
   - **3a. A hypothesis lands in box 3 of the four-box rule — BOOK-ISSUE** (book-absent
     and load-bearing: a **compiling counterexample** shows the statement false or vacuous
     without it, the condition printed nowhere in the result's printed context and the
     witness satisfying every condition printed there, `CLAUDE.md` §2.8). **This is not a
     problem-pipeline-only state — a lecture
     item reaches it too.** Route it to the **statement-smith**, which lands the fixed
     two-entry disposition (the printed sentence registered verbatim and untouched; our
     corrected version registered **separately** as a self-set target with the added
     condition stated openly); the orchestrator records the **book-literal** item
     `BOOK-ISSUE` in `STATUS.md` — **never ✅** — and escalates the owner's pending ruling
     on the printed claim. The full handling is `notes/problem-workflow.md` §4.2 Steps 0–2,
     which governs lecture items identically; **never** rescue the printed claim by adding
     the hypothesis to it (§2.5, red line 5), and never let a corrected entry ship without
     its paired book-literal record.
     - **STANDING ANSWER — that ruling has been given** (`OWNER RULING 2026-08-10`,
       `ledger/STATUS.md`; `CLAUDE.md` §2.8): the printed sentence is **never** amended,
       for every item present and future. So the book-literal `BOOK-ISSUE` record is a
       **terminal, finished** state — not an open debt, not blocked, not something anyone
       is waiting on (the escalation above is now a *record*, not a request), and a run
       that ends with `BOOK-ISSUE` items outstanding is a **complete** run. **Unchanged by
       it:** the two-entry discipline in full (an orphan `BOOK-ISSUE` is still a defect),
       box 3 still **earned** by a compiling counterexample and never assumed, the **audit
       gate** still owning that verdict — whether *this* row is correctly filed box 3 stays
       the gate's open question — and **no** licence to add a hypothesis to rescue a false
       statement.
   - **3b. A Route-D answer form's freeze is broken** — `F` (or a helper it unfolds to)
     changed **after a prover was dispatched** on either direction of the iff
     (`CLAUDE.md` §2.8's authored-deliverable rule). The row is **DRIFT whatever the new `F`'s
     merits**; route it to the **owner** — it is a scoping call (§2.9) — **never** to the
     statement-smith for a quiet re-seal. A change with **no** dispatch yet is not a break:
     re-freeze at the commit that registers the new `F` — the statement-smith's own commit,
     the freeze anchor since `CLAUDE.md` §2.10, *The per-problem audit gate* (owner ruling
     2026-09-02), folded the statement-only early pass into the problem's one gate. **The sha
     is written in the immediately following commit, by the same statement-smith, as the
     closing half of the same change** — a row cannot carry its own commit's sha, so the smith
     commits the registration, reads that commit's sha, writes `FROZEN <sha>` into the row,
     and commits that; the change is not finished until both commits land. **Not
     retroactive:** a row already carrying `FROZEN <sha>` under the old early-pass anchor
     stands exactly as written, and re-anchoring it is not owed. An `F`
     that must genuinely change after a dispatch takes `notes/problem-workflow.md` §9.4's
     honest partial characterization.
   - **3c. `PRECEDENT-CONFLICT` / `NO-BOOK-FAITHFUL`** (`CLAUDE.md` §2.8) — a row that
     departs from `ledger/book-reference/_precedents.md` without amending it in the same
     change, or a book-absent binder / instance recorded FAITHFUL → **DEFECT →
     statement-smith**. Amending a precedent row obliges re-filing every entry listed in it.
4. **Reviewer rejects** → return to the relevant worker per the rejection reason.

**The one carve-out — a printed *question* owes no book-literal record** (owner ruling 2026-08-04a). The two-entry disposition presupposes that the book **printed a sentence** our version departs from. Where the cited page prints only a **question** — *"characterize …"*, *"what can you say about …"* — there is no printed claim to register verbatim, and manufacturing one would oblige the statement-smith to **author a conclusion the page does not print**: precisely the laundering the two-entry rule exists to prevent. So a target whose book text is a printed question **owes no paired book-literal record**, and that absence is never `ORPHAN-BOOK-ISSUE`. The honesty obligation is carried instead, in full, by the **`OUR-ANSWER`** discipline — the answer form filed `OUR-ANSWER`, its open declaration standing character-for-character in all four presences, and the Verdict line naming it. **Scope, strictly:** this reaches only the *book-literal record*, and only where the cited page prints no claim. It changes no box, licenses no added hypothesis, and leaves the two-entry disposition untouched wherever the book **does** print a sentence — there both entries stay mandatory. A book-absent row filed FAITHFUL is unaffected and remains `NO-BOOK-FAITHFUL`. **Provenance is settled by transcribing the cited page, never by inference.**

**After a fix — re-run only the gates the fix can affect.** A worker that fixes a
routed-back defect **declares what its fix touched**, and the orchestrator re-runs from
the fix point to the end by this fixed rule (it makes **no** judgment of its own about
what is "safe to skip"):

| The fix touched | Re-run |
|---|---|
| a **signature / definition** | prover (if a proof exists) → auditor → audit-judge → reviewer |
| a **proof body** (signature unchanged) | auditor → audit-judge → reviewer |
| **docs only** — docstring / `book-reference` prose / comment, with **no** signature, proof, or `import` change | reviewer only — a change touching none of signature / proof / import cannot alter the audit verdict |
| a **`STRIKE-LIST` close** — the owning writer removed exactly the bytes the judge printed, in the round that found them (case 3s) | **no gate at all** — the **reviewer** verifies execution by the **per-host pure-deletion diff** before acceptance (*The one-round gate*, Rule 3) |
| a **`RECORDED-ITEMS` close-out batch** at the unit boundary | **no gate at all** — **no auditor dispatch, no audit-judge dispatch**; the **reviewer** runs the five-command **close-out verification** (§6b) and the batch closes **exactly once** (Rule 2) |

**Where an ORDINARY docs defect was found BY the audit gate, the gate must itself re-pass
before the reviewer** (red line 13 — no reviewer without an audit-judge `PASS` or
`PASS-WITH-RECORDED-ITEMS`), and it does so in the
auditor's **docs-only re-audit mode** (`.claude/agents/auditor.md`, *Modes*). **Two closes are
NOT ordinary and re-run no gate at all** (*The one-round gate*, Rules 2 and 3): a
**`STRIKE-LIST` close** (case 3s — the reviewer's per-host pure-deletion diff) and a
**`RECORDED-ITEMS` close-out** (§6b — the reviewer's five-command close-out verification). In
the mode itself the auditor first
verifies the `FIX-CATEGORY docs-only` declaration on its own **four** instruments
(comment-stripped `.lean` diff, `import` delta, declaration-header diff, **and a diff of the
item's whole transitive import closure — mandatory, without which the mode does not apply**),
then runs **checks 1, 2, 3, 6, 8 and 9
in full** and skips **only 4, 5 and 7**, recording each skipped one as `SKIPPED: docs-only
declaration verified at <artifact + exit code>` — never `NOT-RUN`. **Check 1 (`lake build` +
`#print axioms`) is never skipped**: a comment-only edit can still break the build, and a
mis-nested block comment can swallow a whole declaration while everything still compiles. A
declaration that does not hold is `SAME-CHANGE-CLAIM-FALSE` and the full set was owed.
Measured 2026-08-20: 11 of ~26 gate rounds across four live tracks were full re-audits of a
comment-only fix.

**A `RECORDED-ITEMS` field on a `DEFECT` defers ROUTING, never VERIFICATION** (*The one-round
gate*, Rule 3). Where a verdict is `DEFECT` and also carries recorded items, the next pass
re-gates the blocking legs **in full** *and* additionally re-verifies every host the deferred
legs' repair touched, by commands **4 and 5** of the close-out verification (§6b).

**A prose DOMAIN is enumerated by POSITION, never by wording — and bounded by the item's
auditable corpus (A)–(E)** (§3, *The one-round gate*, Rule 1; a host outside it is disposed
`OBSERVATION: <host> · <what> · <artifact>`, a **complete** disposition that routes nothing).
When a gate condemns a
sentence in a durable record, the class it must close is *every assertive sentence of every
durable prose host of the item within that corpus* — the `.lean` file header, every section comment, every
declaration docstring; every *Book* / *Reason* cell and every *Modeling* / *Instances* /
*Laundering* / *Verdict* bullet of its `book-reference/` entry; its `STATUS.md` row — and
**every one of them is disposed in that round** (the 12-host testing cap does not apply to a
prose sweep; disposing a sentence is a read, not a compile). A `git grep` on the condemned
string is an addition to that enumeration, never the enumeration: by construction it cannot
return a host that says the same false thing in different words. Measured 2026-08-20: PS4-P1
burned four early-pass rounds and PS6-P1(a) three full-audit rounds on successive sentences
standing unchanged in hosts an earlier round's wording-scoped DOMAIN never enumerated —
PS6-P1(a)'s round-5 and round-6 auditors both scoped their census to the `.lean` alone, while
the two sentences round 7 condemned sat unread in the ledger entry the whole time.


The downstream gate **independently re-verifies** the declaration (e.g. the reviewer
confirms no code actually changed); a bare "I only touched the docstring" is never
taken on trust.

**Warm vs. fresh dispatch — warm is only a pinpoint self-fix; everything else is
fresh.** Re-running a step has a cheap path (continue the *same* agent with
`SendMessage`, context intact) and a cold path (a new `Task` dispatch). The rule keys
on an **observable trigger** — never on anyone judging "is the approach working": that
judgment is either the orchestrator's (forbidden, `CLAUDE.md` §2.9 / §7.10) or a worker
over-reporting "I'm progressing" and getting anchored to a dead end. Only **non-gate**
workers are ever continued warm; an **integrity gate is always a fresh, independent
dispatch** — that independence is the root of the whole audit and is non-negotiable.

| Trigger (observable — no "stuck?" judgment) | Dispatch | Why |
|---|---|---|
| A gate flagged a **specific defect** and its **owning non-gate worker fixes exactly that** (e.g. the reviewer bounced one docstring / one proof line back to the same statement-smith / prover) | **Warm — `SendMessage` the *same* agent** to fix that flagged spot | keeps the signature and context; the trigger is a *named* defect, so no "is it stuck" call is needed |
| An **ordinary `BLOCKED`** / left debt / did not complete, or a **re-plan** | **Fresh — a new `Task` dispatch + re-plan** (planner → scout again), the brief carrying **every** prior attempt's `BLOCKED` report verbatim so the new attempt skips the dead routes, to **at most three attempts in all, then escalate** (a `BLOCKED` with a concrete counterexample does not loop — it is verified in-route, then routed by its `CONTEXT:` line or escalated at once, case 2a) | a warm agent is anchored to the failed route; a fresh context handed all the failed-attempt records re-plans around them without that anchor |
| An **integrity gate** — the **auditor** / **audit-judge** (gate b) or the **reviewer** (final acceptance) — is re-run after any fix | **ALWAYS fresh, independent dispatch — never resume the gate that already ran to re-check its own prior pass** | audit independence is the root of the whole audit; a resumed gate re-blessing its own verdict destroys it (`CLAUDE.md` §2.10, red lines 13/14) |

**Tiebreaker — when in doubt, fresh.** A wasted cold restart costs one re-read; a warm
agent anchored to a dead end costs the whole round. The only same-agent (warm) resume is
a worker fixing the **specific** thing a gate named (row 1); nothing that would need a
"is this a dead end?" judgment is ever a warm decision, and a gate is **never** resumed
(row 3).

**Retry cap.** The same defect is routed back **at most twice**; if it still fails,
**escalate to the owner** — do not grind (`CLAUDE.md` §2.6, §2.10). An **ordinary**
prover `BLOCKED` gets the analogous cap: never re-run warm on the same route, but
re-approached **fresh** (re-plan → scout → fresh prover) with **every** prior attempt's
`BLOCKED` report handed forward verbatim so it routes around the dead ends, to **at most
three attempts in all**; only if it is still `BLOCKED` after the third is it recorded
(`STATUS.md`, `blocked.md`) and escalated to the owner. A `BLOCKED` **carrying a concrete
counterexample** does not loop — it is verified in-route, then routed by its `CONTEXT:` line or escalated immediately (case 2a).

**No pre-empting a gate.** The orchestrator routes only what a gate *actually flagged* —
it never anticipates a likely finding and fixes, or has a worker fix, something no gate
raised (`CLAUDE.md` §2.10, red line 10/14).

## 6. Completion and recording

Once an item clears the reviewer (and the owner's final confirmation), the
orchestrator:

1. marks it ✅ in `ledger/STATUS.md` — **and where the reviewer's APPROVED return states `n`
   open recorded items** (an audit-judge `PASS-WITH-RECORDED-ITEMS`, `CLAUDE.md` §2.10), the
   row's status is written **`DONE (records open: n)`**, never a bare `DONE`. This is a
   transcription of a number the gate computed, not a judgment (§2.9). The suffix is removed —
   by the same write — only when the close-out batch reaches zero at the unit boundary;
2. confirms the per-item `ledger/book-reference.md` and the audit-log slice
   (`ledger/audit-log/…`) entries were written by their workers (statement-smith /
   auditor / audit-judge, plus the reviewer's `CLOSE-OUT-VERIFICATION` where a
   `STRIKE-LIST` or a `RECORDED-ITEMS` batch was closed) — it tracks, it does not author
   them;
3. begins the next item (§2) — **unless this ✅ was the lecture's / problem set's last
   item**, in which case the whole unit is now complete and §6a fires first.

## 6a. Lecture / problem-set completion — the playbook retrospective

**Trigger (mechanical, not a judgment).** The moment the **last** item of a lecture or
problem set reaches the end of its pipeline — so the **whole unit** is done: every item
✅, a terminal `BOOK-ISSUE` record (`OWNER RULING 2026-08-10`), or left standing on a
named top-level `sorry` or an `UNDECIDED`, its truth recorded not-established, once its
attempts are spent or the owner has stopped it (`OWNER RULING 2026-11-02`,
`ledger/STATUS.md`); and `lake build` green — the orchestrator runs **one** retrospective
step before moving on. This is automatic and fixed by the observable "unit complete"
trigger; the orchestrator makes **no** mathematical call about whether there is
"anything worth recording" (that judgment is the curator's).

**Dispatch (the orchestrator triggers, never authors).** `Task` → **playbook-curator**.
- *Pack in (logistics only):* which lecture / problem set just completed, and the IDs of
  any items left standing on a named `sorry`; the paths to its record — the lecture's Lean file(s), its audit-log slice
  (`ledger/audit-log/LectureNN.md` / `ProblemSetN.md`), its faithfulness slice
  (`ledger/book-reference/LectureNN.md` / `ProblemSetN.md`), and its `ledger/blocked.md`
  entries; a pointer to read `CLAUDE.md` + `.claude/agents/playbook-curator.md`.
  **Nothing distilled** — no pattern, no summary, no "I noticed X". The curator
  reconstructs the lecture's arc from the persisted record itself (`CLAUDE.md` §2.9).
- *Returns:* the updated `notes/proof-playbook.md` plus a short report of what it
  **added / merged / retired** (or that the unit produced no new reusable pattern).

**Why this is a distinct role, not the orchestrator's pen.** The playbook is
worker-facing method guidance (the surveyor / statement-smith / planner / prover read
it before they work). The orchestrator authoring it would be cross-lecture coaching — the exact
injection `CLAUDE.md` §2.9 forbids. So a dedicated worker owns the distillation; the
orchestrator only triggers it and relays logistics. It is **not** a per-item pipeline
stage and adds **no** gate: it runs once per completed unit, on already-audited,
already-reviewed items, and its output is advisory (the audit gate ignores it entirely).

## 6b. The unit boundary — the close-out, and the `OBSERVATIONS` read

Two things happen **once**, at the unit boundary (for a lecture, the **lecture-complete /
merge gate**), and **neither is a gate round** (`CLAUDE.md` §2.10, *The one-round gate*).

**1. The `RECORDED-ITEMS` close-out — a write, then a VERIFICATION; never an audit** (Rule
2). Every RECORDED-ITEM is by construction inside the closed printed non-blocking set, whose
subject is the **form** of a record; a form repair, verified `FIX-CATEGORY docs-only`, cannot
become a mathematical defect. So a close-out owes **no auditor dispatch and no audit-judge
dispatch**. The orchestrator dispatches **one brief per owning stage named in the
`RECORDED-ITEMS` field** (§3 — reading the stage verbatim off the field, re-routing nothing),
then **one reviewer** to run the **close-out verification** — machine commands, no judgment:

1. **the `FIX-CATEGORY` verification matched to the record's own host**
   (`OWNER RULING 2026-09-17b`, `CLAUDE.md` §2.10 Rule 2). **Every record documentary** — a
   `book-reference/` cell or bullet, a `.lean` comment or docstring, a `STATUS.md` cell — → the
   four-instrument `FIX-CATEGORY docs-only` verification, **the transitive-import-closure
   instrument included and mandatory**, and no auditor and no audit-judge are dispatched.
   **A record whose host is a Lean declaration** — its cure being in code, so the batch cannot be
   `docs-only` by construction — → the writer's **declared `FIX-CATEGORY` for that record,
   verified on that category's own instruments, with the gates that category re-runs under red
   line 14 run in full on the affected item** before you verify the close-out (`proof` → auditor →
   audit-judge → reviewer; `signature/definition` → prover → auditor → audit-judge → reviewer).
   That is the ordinary loop-back for that one change, **never a new gate round for the batch**. A
   **mixed** batch runs both halves, each over its own records, and verifies only when both pass.
   Nothing about **what may be deferred** changes: the closed printed non-blocking set and the
   mathematical-force boundary list are untouched, and commands 2–5 still run in full;
2. **check 1 in full, never demoted** — root `lake build` exit 0 and `#print axioms` on the
   item and every helper, `sorryAx` absent;
3. per recorded host: the recorded test re-run to zero hits, **or** the per-host
   pure-deletion diff of Rule 3 (§5 case 3s);
4. every **Book cell** the close-out diff touches
   (`git diff <gated sha>..HEAD -- ledger/book-reference/`) re-verified against the **printed
   page** — typically 0–3 cells;
5. the **column-assigned four-box census** byte-identical to the pre-close-out census, unless
   a Status change *was itself* the recorded item.

**Graded outcome, so a failure is not a new gate round:** a failure of **3, 4 or 5** is
re-dispatched **once** to the same owning writer — no gate, no panel; a failure of **1 or 2**
is escalated to the owner. **A close-out never opens a batch**, never records
`RECORDED-ITEMS`, and cannot re-arm red line 14's gate-re-pass clause. **A batch closes
exactly once.** The reviewer records it as its own **`CLOSE-OUT-VERIFICATION`** entry in the
item's `ledger/audit-log/` slice — a **fourth entry type with a fixed author**, appended,
never editing another author's entry (red line 12) — and its ordinary acceptance precondition
(an audit-judge `PASS` / `PASS-WITH-RECORDED-ITEMS`) is satisfied by the **gating** round's
verdict: a close-out has **no** `AUDIT-FINDINGS` / `AUDIT-VERDICT` pair of its own and **is
never sent back for one**. Only once the batch is closed does the `(records open: n)` suffix
come off the row (§6 step 1).

**2. The `OBSERVATIONS` read — once, at most one brief per owning file, off the critical
path** (Rule 1). The orchestrator reads the `OBSERVATIONS` lines accumulated across the
unit's `ledger/audit-log/` slices **once**, and dispatches **at most one brief per owning
file** — that file's own writer per §7's lane matrix, read off the line, computing and
appraising nothing (§2.9). An `OBSERVATION` **blocks nothing**, so this runs **off the
critical path**: the unit is not held for it, and none of these briefs is a gate round.

## The durable-prose contract — four content rules

**The durable-prose contract (`CLAUDE.md` §2.10, `OWNER RULING 2026-08-31`) binds every durable
record you write.** Four content rules: **(1)** a printed quotation or coordinate is transcribed
**once per item**, at the ledger entry's *Book* cell — every other durable place points at that
host by name and copies no characters; **(2)** a durable cell or docstring carries **only** a
book line quoted with its page, a pointer the writer resolved before writing it, or a fixed-form
sentence the spec prints — an explanatory, comparative or completeness sentence is **not** in the
set, and where none of the three can be written, **write nothing**; **(3)** **no placeholder** —
a value that does not yet exist gets the spec's fixed token and no sentence about why; **(4)**
**only tracked, shipped content is an auditable host** — a scratch file, a probe and a worker's
handoff report are evidence, read and cited, but never condemned hosts and never a finding.

## 7. Who writes what — artifact ownership

Single owner (`CLAUDE.md` §2.9) applied to files. Two rules decide the writer:
**coordination / progress logs** are the orchestrator's (recording is management,
not content); **substantive content** — the Lean code and the judgment ledgers — is
the worker's that produced it. The orchestrator never writes Lean.

### The lane matrix — who may write what (and who is read-only)

| Role | May write (and **only** this) | Read-only on |
|---|---|---|
| **extractor** | nothing in the repo — returns text only | the book + all repo files |
| **surveyor** | a scratch `.lean` for search probes only — returns the advisory `PROPOSED vocabulary survey & statement outline` as text | all project code + the book |
| **statement-smith** | Lean signatures / definitions; the initial `sorry` on a fresh signature; file/section docstrings (durable content only, per its role file); the item's entry in its `book-reference/` lecture file; `import` lines | proofs; other items' statements |
| **planner** | nothing in the repo — returns the advisory `PROPOSED proof roadmap` as text only (a scratch file for its own notes) | all project code + the book |
| **scout** | a scratch `.lean` for search tactics only | all project code |
| **prover** | proof bodies; auxiliary lemmas; **proof-internal auxiliary `def`s (unregistered data scaffolding, e.g. a constructed relation)**; named `sorry`-debt lemmas; `notes/lean-gotchas.md` (a gotcha it resolved) | **registered / book** signatures & definitions — must never change them |
| **auditor** | its **own `AUDIT-FINDINGS` (and `IN-ROUTE ARTIFACT VERIFICATION`) entries** in its item's audit-log slice (`ledger/audit-log/…`); scratch evidence files (compiling probes — never a repository `.lean`) | all code, statements, ledgers (read-only); **every other author's entries** |
| **audit-judge** | its **own `AUDIT-VERDICT` (and `IN-ROUTE ARTIFACT VERIFICATION`) entries** in its item's audit-log slice; scratch files for its re-derivation probes | all code, statements, ledgers (read-only); **every other author's entries** |
| **reviewer** | its **own `CLOSE-OUT-VERIFICATION` entries** in the item's audit-log slice (`ledger/audit-log/…`) — the fourth entry type, written on a **`STRIKE-LIST` close** (the per-host pure-deletion diff, §5 case 3s) or a **`RECORDED-ITEMS` close-out** (the five-command close-out verification, §6b); scratch files for those commands. **Nothing else** — it renders no verdict and authors no finding | all code and ledgers (read-only); **every other author's entries** |
| **playbook-curator** (post-lecture, not a per-item stage) | `notes/proof-playbook.md` and `notes/construction-library.md` **only** — the reusable-strategy and reusable-object distillations for a completed lecture / problem set (§6a) | all code, statements, ledgers, audit log, `blocked.md` (read-only) |
| **orchestrator** | `STATUS.md`, `blocked.md`; policy docs only under explicit owner direction | **never** a `.lean` file; never `audit-log` / `book-reference` content; never `proof-playbook.md` / `construction-library.md` content |

**The four problem-pipeline workers** run only on a Problem-Set problem
(`notes/problem-workflow.md`) and are read-only on the code, exactly like the advisory
workers above:

| Role (problem pipeline) | May write (and **only** this) | Read-only on |
|---|---|---|
| **problem-triage** | nothing in the repo — returns the typed sub-target list as text | the book + all repo files |
| **witness-constructor** | a scratch `.lean` for `decide` probes only — returns the candidate object as text | all project code + the book |
| **research-scout** | nothing in the repo — returns the literature lead (the named source paper's, or a general-search lead) as text (a scratch note for itself) | all project code + the book |
| **problem-supervisor** | its **own `TERMINAL / REFEREE` entries** in the item's audit-log slice (`ledger/audit-log/ProblemSetN.md`); a scratch file for its re-derivations | all code, statements, `book-reference` (read-only); **the auditor's and audit-judge's entries** |

**`sorry`:** only the **statement-smith** (initial, on a fresh named signature) and the
**prover** (debt lemmas; discharging) may place or remove one — no other role touches
it. (Audit ≠ review, and audit always runs first: `CLAUDE.md` §2.10; gate order is §3.)

### `ledger/`

| File | Writer | Note |
|------|--------|------|
| `STATUS.md` | **orchestrator** | progress snapshot; marks `TODO … DONE / BLOCKED`. |
| `book-reference.md` (index) + per-lecture files under `book-reference/` | **statement-smith** | per-hypothesis faithfulness entry in the item's lecture file, same change as the signature (§2.8), classified by the four-box rule **FAITHFUL / LEAN-ONLY / BOOK-ISSUE / DRIFT**, and on a Route-D item the answer form `F` by the **authored-deliverable rule** (**FAITHFUL / OUR-ANSWER / DRIFT**, with its open declaration and `FROZEN <sha>` line); the audit gate only *checks* it. |
| `book-reference/_precedents.md` — the classification **precedent index** | **statement-smith** | one row per recurring situation with its canonical box + wording; grepped **before** classifying and amended **in the same change**. The **audit-judge** checks every row against it — a divergence not amended in the same change is `PRECEDENT-CONFLICT` → DEFECT → statement-smith (`CLAUDE.md` §2.8). Its *spec* (the file's header rules) is the **owner's**, like `_format.md`; the **orchestrator never writes a row** (a canonical box is a classification, §2.9). |
| `book-reference/_format.md` — the **spec itself** | **owner** (a policy doc) | like `workflow.md`: the statement-smith *follows* the spec and writes entries under it; changing the spec is an owner-directed policy edit, never a worker's or the orchestrator's own call. |
| `ledger/STATUS-archive.md` (history of `STATUS.md`) | **same as `STATUS.md`** | split out 2026-08-20; `grep`-only, never read end to end; append-only, conflicts keep both sides |
| `audit-log.md` (index + spec) + per-lecture slices under `audit-log/` | **auditor + audit-judge + reviewer** | the auditor appends its `AUDIT-FINDINGS` entry (checks run + findings with artifacts + `#print axioms`, **no verdict**), the audit-judge its `AUDIT-VERDICT` entry (verdict + per-finding adjudications), each ≤ ~20 lines, to the item's lecture slice; the **reviewer** appends its `CLOSE-OUT-VERIFICATION` entry — the **fourth entry type with a fixed author** — on a `STRIKE-LIST` close or a `RECORDED-ITEMS` close-out (*The one-round gate*, Rules 3 and 2). A close-out has **no** `AUDIT-FINDINGS` / `AUDIT-VERDICT` pair of its own and is never sent back for one. |
| `audit-log/ProblemSetN.md` — the `TERMINAL / REFEREE` entries only | **problem-supervisor** (problem pipeline only) | appends its **own** terminal-gate / Route-C-referee verdict entry (`notes/problem-workflow.md` §6). Every slice is **append-only with fixed entry authors, each the single owner of its own entry type** (lecture: auditor + audit-judge + the reviewer's `CLOSE-OUT-VERIFICATION`; problem set: those + the supervisor): none may edit, amend, or delete another's entry — a judge or supervisor that re-derives and disagrees records that in **its own** entry and routes the defect (`CLAUDE.md` §2.9). |
| `blocked.md` | **orchestrator** | records each `BLOCKED` item; the reason comes from the prover's report. |

### `notes/`

| File | Writer | Note |
|------|--------|------|
| `workflow.md` | **owner** (a policy doc) | the orchestrator *follows* it; it does not write it. |
| `lean-gotchas.md` | **the worker that hit & resolved the pitfall** | symptom + fix (§6.5); in practice the prover, also the statement-smith / scout. |
| `proof-playbook.md` | **playbook-curator** | reusable **mathematical**-strategy distillation, written once per completed lecture / problem set (§6a); triggered by the orchestrator, authored only by the curator (never the orchestrator, §2.9). Strategy only — Lean mechanics stay in `lean-gotchas.md`. |
| `construction-library.md` | **playbook-curator** | the object-level sibling of the playbook — the curated zoo of reusable **objects** (witnesses / counterexamples / gadgets), same cadence and same sole author (`CLAUDE.md` §6.7). Read by the **witness-constructor** and planner; **never** written by them, nor by the orchestrator. |
| `ledger/panel-rulings.md` (campaign only) | **the panel's referee** | one ≤ 20-line entry per ruling, append-only, `notes/escalation-panel.md` §6. No one else writes it — and the referee writes nothing else. The convener never authors a ruling (a ruling is a judgment, §2.9). |
| `problem-workflow.md` | **owner** (a policy doc) | the orchestrator *follows* it, as with `workflow.md`; it does not write it. |

### `book/lean/Rubinstein/` (Lean code) — only two writers, split by link

| Content | Writer | Note |
|---------|--------|------|
| **registered / book** signatures & definitions, the lecture file (§2.3) + book-page header, `import` lines in `book/lean/Rubinstein.lean`, shared defs in `Basic.lean` | **statement-smith** | the "informal → Lean" link. |
| proofs (discharging `sorry`), auxiliary lemmas, **proof-internal auxiliary `def`s (unregistered data scaffolding, e.g. a constructed relation)** | **prover** | the "proof" link. |
| — | **no one else** | the surveyor and planner are advisory (scratch / text only); the scout uses scratch files only; auditor, audit-judge & reviewer are read-only; the four problem-pipeline workers (problem-triage, witness-constructor, research-scout, problem-supervisor) are read-only on the code — the constructor's `decide` probes and the supervisor's re-derivations live in scratch files, never a registered one; the orchestrator never touches Lean (§2.9). |
