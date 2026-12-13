# Problem-workflow — the problem-solving pipeline manual

This is the **operating manual for Problem-Set problems** — the dedicated companion
to `notes/workflow.md`. `workflow.md` drives a book **Claim / Lemma / Theorem** (one
proposition asserted true, to be proven). This file drives a **Problem-Set problem**,
which is a different kind of object and needs a different front-end.

> **This file sits on top of the constitution and the sequential manual; it overrides
> neither.** `CLAUDE.md` (the constitution — the injection rule §2.9, the gate /
> loop-back discipline §2.10, hypothesis discipline §2.5, the §7 red lines) and
> `notes/workflow.md` (the handoff rule, the write-lane matrix, the loop-backs) bind
> the problem pipeline **in full**. This manual only re-shapes the front-end and adds
> problem-specific routing; it **removes no discipline and no gate**. Where anything
> here seems to conflict with `CLAUDE.md`, the constitution wins.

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

> **Status of this manual: Routes A, B, C, and D — all live.** This version specifies
> **Route A (the prove path, §3)**, **Route B (construct a witness / counterexample, §7)**,
> **Route C (decide an unknown-truth question, §8)**, and **Route D (characterize, §9)**
> completely. Every mode triage can assign now has a route to run.

> **Who runs this manual.** In **sequential mode**, the main agent (the orchestrator).
> In **parallel mode** (`notes/parallel-workflow.md`), a **`problem-set-orchestrator`** —
> scoped to **one big problem** (owner policy 2026-07-20: one fresh manager per problem,
> the set's problems run by a succession of them, serially, in the set's git worktree —
> §10.1) — and **never** a `lecture-orchestrator`,
> whose unit and manual are the lecture's (`CLAUDE.md` red line 15). The parallel-mode
> specifics of a problem-set track are **§10** of this file (and §4a there). Everywhere
> below, "the orchestrator" means whichever of the two is running this manual; every rule
> binds both identically.

## 0. Why problems need their own manual

A book **Claim / Lemma / Theorem** is a *single proposition the book asserts is true*.
The claim pipeline (`workflow.md`) assumes exactly that: the statement is fixed and
true, and the only job is to prove it.

A **Problem-Set problem is not that.** It is:

- **multi-part** — sub-parts (a) / (b) / (c) / … , each a different *kind* of task;
- **mixed-mode** — one sub-part asks to *prove*, another to *give an example*, another
  to *decide whether something is true*, another is pure discussion with no proposition
  at all;
- **possibly truth-unknown** — "prove or disprove", "is it true that …", "does there
  exist …": the book does **not** tell you the answer, so you cannot even write the
  target statement until you have resolved which way it goes;
- **difficulty-tagged** — the book prints a difficulty on every problem
  (`Easy` / `Standard` / `Moderately difficult` / `Difficult` / `Fun`), and the
  hardest ones are distilled research results (the book names the source paper). This
  is a *fact to use*, not something to re-judge.

So the problem pipeline **keeps the same workers and the same gates** as the claim
pipeline, but adds a **front-end** that reads the problem, cuts it into typed
sub-targets, and routes each sub-target to the path that fits its mode.

## 1. The shape of a problem — six modes, four routes, one drop-out

Triage (§2) tags each sub-target with one **mode**; each mode is solved on one **route**:

| Mode (how the book asks) | Route (how we solve) |
|---|---|
| **PROVE** — "Show that P" (P asserted true) | **Route A — prove** (§3) |
| **DISPROVE / COUNTEREXAMPLE** — "Show Q is false" / "give an example where Q fails" | **Route B — construct a witness** (§7) |
| **CONSTRUCT / WITNESS** — "give an example of X such that P(X)" | **Route B — construct a witness** (§7) |
| **DECIDE** — "prove or disprove" / "is it true that…" / "does there exist…" (truth **unknown**) | **Route C — dual-attack resolution** (§8), which then collapses into A or B |
| **CHARACTERIZE** — "characterize all X such that P" / "the only rules that … are …" | **Route D — characterize** (§9) |
| **NON-FORMAL** — "discuss", "Fun", interpretive — no proposition | **drop out** — N/A with a recorded reason (§2) |

Route B merges DISPROVE and CONSTRUCT because they are the same machine: *find a
concrete object with a property, then verify it*. Route C is a *resolution* step, not a
final route: once the dual attack decides the truth, the sub-target becomes an ordinary
PROVE (Route A) or a witness (Route B). **This version implements all four routes** —
Route D (§9) is a hard "prove an iff" that mostly reuses Route A.

**What actually distinguishes A from B — it is the *object*, not "prove vs. refute".**
Most existence / example problems are *proved* (often the witness is exhibited and
verified; sometimes existence is shown non-constructively) — genuine "exhibit a
counterexample that refutes a claim" is the minority. So the A/B line is **not**
prove-vs-disprove. It is: **Route A produces an argument; Route B produces or is built
around an object** (the witness). Three concrete consequences follow, and they are
Route B's whole character:
- **different reused capital** — A reuses *lemmas* (Mathlib + our theorems); B reuses
  *objects* (the construction library, `notes/construction-library.md`);
- **inverted failure** — when A is stuck it is just stuck; when B cannot build the
  object, that failure can flip into a **positive** result, "no such object exists"
  (§7, the non-existence pivot);
- **different verification** — A's output is a proof to follow; B's is a compact,
  self-contained **witness** to check (the audit gate verifies the object is genuine and
  non-degenerate, not a long argument).

## 2. The front-end — runs for every problem, before any route

The front-end is fixed and runs in order. It makes **no** route-specific commitments
until triage has typed each sub-target.

**Step F1 — Extractor (reads the whole problem).**
- *Dispatch:* `Task` → extractor. *Pack in:* the problem's book location; pointer to
  read `CLAUDE.md` + `.claude/agents/extractor.md`.
- The extractor reads the **entire** problem (all sub-parts and the setup it introduces)
  and restates, faithfully and in plain math, *what the book actually asks* in each
  sub-part — the **reference baseline** every later gate is measured against.
- It also **transcribes the book's printed difficulty tag verbatim** (e.g.
  "Difficult. Based on Kannai and Peleg (1984)"). This is a *fact read off the page*,
  not a judgment — there is **no** independent difficulty appraiser (owner decision).

**Step F2 — Triage (cuts the problem into typed sub-targets).**
- *Dispatch:* `Task` → problem-triage. *Pack in:* the extractor's output (verbatim) +
  book location; pointer to read `CLAUDE.md` + `.claude/agents/problem-triage.md`.
- *Returns:* an ordered list of **sub-targets**, each with its **mode** (§1), the exact
  informal statement of what must be established, its dependencies, and — for a
  **NON-FORMAL** sub-part — an **N/A ruling with a stated reason** (why it carries no
  proposition). Triage decides *how the problem is cut and typed*; it makes **no** Lean
  and no proof. Its typing is the single call that decides which route each sub-target
  takes.
- The orchestrator records one `STATUS.md` row for the whole problem, tracking each
  sub-target's status in the Notes; a NON-FORMAL sub-part is recorded `N/A (reason)`.

**Then, per sub-target, in the order triage returns them:** run the **surveyor**
(vocabulary survey — always, exactly as in `workflow.md` §3 Step 1a; never skipped),
then branch to the route triage assigned — **PROVE** → **Route A (§3)**; **CONSTRUCT** or
**DISPROVE** → **Route B (§7)**; **DECIDE** → **Route C (§8)**; **CHARACTERIZE** → **Route
D (§9)**; **NON-FORMAL** → dropped out at triage with its recorded reason. Sub-targets are
worked **one at a time**, never fanned out (`CLAUDE.md` §7 red line 15). A sub-target's
`sorry` is discharged before the next one is started.

**Then, once, after the last sub-target's route work is finished — the problem's one audit
gate** (`CLAUDE.md` §2.10, *The per-problem audit gate*, owner ruling 2026-09-02; **scope:
Problem Sets only**). The gate's **unit is the big problem, not the sub-target**: **one
auditor dispatch and one audit-judge dispatch**, whose **item is the problem** and whose
**corpus is every one of its sub-targets**. The **statement-only early pass folds into that
one gate** and is no longer dispatched per sub-target. The **reviewer** likewise runs
**once**, over the problem's whole code, and the **problem-supervisor** renders its terminal
verdict once. **The batching is of dispatches, never of checks** — what each of those stages
owes, check by check and sub-target by sub-target, is §3.1 Step A7. **The one carve-out is a
closed list of three in-route artifact verifications** (§4.2 Step 0 · §7.4 case 2 · §8.2 /
§8.4), which are **not** gate rounds and still run mid-route on the one sub-target — §3.3.

**The difficulty tag drives a fixed firepower table (§5), not a judgment.** The
orchestrator maps the extractor's transcribed tag to an attack profile by *table
lookup only* — exactly as it applies the fixed structural rule "a Definition skips the
planner." Choosing firepower is **never** the orchestrator's judgment (`CLAUDE.md`
§7 red line 10); the table is a pre-fixed policy, and BLOCKED-driven escalation (§5)
absorbs a mis-tagged problem.

### 2a. The route tag travels with the item (how a reused worker knows which route it is in)

The same workers (statement-smith, planner, prover, auditor, audit-judge, witness-constructor) serve
**every** route but behave differently by route — so each must know which route it is
currently working. The mechanism, and why it does not breach the injection rule:

- **Triage sets the tag** (Step F2). The mode / route of each sub-target is triage's
  factual determination — a **worker's** mathematical judgment, not the orchestrator's.
- **The orchestrator relays the tag verbatim, as neutral logistics,** in every
  downstream brief — exactly like the book page number. Telling a worker "this sub-target
  is a CONSTRUCT / Route-B target" is relaying a *fact triage decided*, not injecting
  content or coaching method (`CLAUDE.md` §2.9); the orchestrator never decides or
  changes the route itself.
- **Each reused worker's role file carries its per-route behaviour** ("in Route A do …;
  in Route B do …"). The worker reads the tag in its brief and applies the matching
  behaviour; its *method* still comes solely from its own role file (§2.9).
- **The tag selects behaviour; it never overrides the facts.** An adversarial worker (the
  auditor especially) uses the tag only to pick which checklist to run — it still
  re-derives what the item actually is from the book and the code, and never trusts the
  tag as evidence. This same mechanism will carry Routes C / D when they land.

### 2b. The shared front-end probe (witness-constructor, light, every problem)

After the statement is written, on **every** problem, a light **witness-constructor**
probe runs (`.claude/agents/witness-constructor.md`):
- on an **existence / CONSTRUCT** target it looks for the witness on small models (real
  work — it may already find the example);
- on a **PROVE** target (Route A) it does a cheap small-model **counterexample scan** — a
  **safety net** whose *expected, good* outcome is "found nothing → no small
  counterexample, proceed". A counterexample it *does* find is caught **before** any
  proving effort (the §4.2 handling);
- on a **DECIDE** target (Route C) the same small-model scan is not a safety net but a
  **real early try**: the question's answer is unknown, so a hit is evidence toward `¬P`
  and hands the `¬P`-line its opening candidate (§8.2); finding nothing is a lead for the
  `P`-line, not a verdict;
- on a **CHARACTERIZE** target (Route D) it probes small models of `P` — the same examples
  that expose `F`'s pattern if the book withheld `F` (§9.1), and a check that `P` is not
  vacuous if it gave one.

**Every route, always.** This probe is light and bounded, and it never certifies anything
— the smith's own sniff-test already probes, and this adds an **independent** pass. What
it finds is a candidate, never a result (`.claude/agents/witness-constructor.md`).

### 2c. The literature lead (research-scout, `Moderately difficult` / `Difficult` problems)

Many of the hardest exercises are distilled research results, and the book often **names
the source paper** (e.g. "Based on Kannai and Peleg (1984)"). The **research-scout**
(`.claude/agents/research-scout.md`) fetches the relevant idea from the literature: with
a book-named paper it locates and reads **that paper**; with none it runs a **general
literature search** for the technique / construction / characterization the problem
distills (an honest "no useful lead" is an acceptable report, not a defect). It is the
**literature analog** of the scout (Mathlib) and witness-constructor (objects): read-only
(web + reading), advisory, writes no Lean.

**Trigger — a fixed table lookup, never a judgment (owner decision 2026-07-15; widened
by owner decision 2026-07-18).** The research-scout is dispatched when the book's printed
difficulty tag is **`Moderately difficult` or `Difficult`** (§5) — one fact read off the
page, so the orchestrator applies the rule mechanically (`CLAUDE.md` §7 red line 10). The
**source-paper citation** the extractor captured (§2, Step F1) no longer gates dispatch;
it selects the **mode**: citation present ⇒ fetch that paper; none ⇒ general literature
search. An `Easy`- or `Standard`-tagged problem does **not** get a research-scout on
attempt 1 — if it turns out to need one, the ordinary-BLOCKED re-approach climbs a
firepower rung and pulls it in (§4.1 / §5), which is exactly how a mis-tagged difficulty
is absorbed.

**Position — immediately after the planner (owner decision, 2026-07-15).** The
research-scout runs **after the planner and before the scout / witness-constructor (deep)
/ prover**, so its lead reaches every worker that consumes it. The **planner therefore
does not receive the lead** — it plans from the statement, and the paper's technique
arrives afterwards, as a search result the downstream workers use. It fetches **per
route**:

| Route | What research-scout fetches | Feeds |
|---|---|---|
| **A** (prove) | the paper's **proof technique** for the hard proof | scout, prover |
| **B** (construct / disprove) | the paper's **example / construction** (often the very witness) | witness-constructor (deep), prover |
| **C** (decide) | the paper's **resolution** — which way it goes, and *how* | both dialogue lines (§8), each after its own line's planner |
| **D** (characterize) | the paper's **form `F`** + the **impossibility technique** | hard direction (§9.3); **and discovery (§9.1) — the one pre-planner exception, below** |

In general-search mode (no book-named paper) it fetches the **same kind of idea per
route** from the closest relevant literature it can find.

**The one exception to "after the planner" — Route D discovery (§9.1).** When the book
does **not** state the characterizing form `F`, `F` must be known *before* the statement
`∀ X, P X ↔ F X` can be written at all — so there is no statement to plan from yet, and
the discovery step dispatches the research-scout **before** the statement-smith. This is
mechanically forced by the shape of Route D, not a discretionary reordering; everywhere
else the after-the-planner rule holds without exception.

**The named source paper is *not* anachronistic** — the book itself cites it as this
problem's source, so it is the sanctioned exception to §3.3 (which forbids only a *later /
independent* result). **A general-search lead (no book-named paper) carries no such
sanction:** it is method-inspiration only — a lead that stands on a later / independent
*result's* content is flagged, never used (§3.3). **But everything fetched is a lead, not gospel:** the prover
re-derives the technique in Lean (only Mathlib and our own results may be *cited*), and the
paper's extra scope / hypotheses must never leak into our statement — faithfulness stays
the smith's and the audit gate's.

## 3. Route A — the prove path (full specification)

**Precondition:** triage typed this sub-target **PROVE** (the book asserts the
proposition true; the job is to prove it). Route A is the one route that legitimately
**reuses the claim pipeline's proving machinery** — "prove a proposition the book says
is true" is exactly what `workflow.md` already does. Its problem-specific additions are
three: a cleaner pre-typed input, a **difficulty dial (§5)**, and the **per-problem audit
gate** (`CLAUDE.md` §2.10, *The per-problem audit gate*, owner ruling 2026-09-02) — one gate
for the whole problem, into which the statement-only pass that stands in for the owner's
gate (a) is folded (Step A7).

### 3.1 The Route-A sequence

```
[per sub-target, one at a time, in triage's order (§2)]
surveyor → statement-smith → [witness-constructor probe (§2b)]
        → planner → [research-scout — if the tag is `Moderately difficult` / `Difficult` (§2c)]
        → scout → prover
[once, after the last sub-target's route work — the problem's one gate]
auditor (full — every sub-target of the problem, by name) → audit-judge → reviewer
        → problem-supervisor (terminal gate (c), §3.2) → DONE
```

Every step is the worker of the same name from `.claude/agents/`, dispatched exactly
per `workflow.md` §3 (the handoff rule — verbatim upstream output, neutral logistics
only, no injected content or guidance). Only the **one audit gate** invocation (auditor
findings → audit-judge verdict), the **research-scout** (§2c), the
**problem-supervisor** terminal gate (§3.2), and the difficulty dial are new; each is
detailed below.

**Step A1 — Surveyor.** As `workflow.md` §3 Step 1a — vocabulary survey for stating the
sub-target. Advisory; never skipped.

**Step A2 — Statement-smith.** As `workflow.md` §3 Step 2 — writes the faithful Lean
signature (`sorry` body) of the sub-target's proposition + the `book-reference/` entry,
and runs its own sniff-test. **Faithfulness is checked against the *problem's own
setup*** (a problem introduces its own conditions — "let S satisfy the following six
properties"), not only the lecture's standing assumptions.

**Step A3 — The statement-only early pass: FOLDED into the problem's one audit gate
(Step A7).** *No gate is dispatched here* (`CLAUDE.md` §2.10, *The per-problem audit gate*,
owner ruling 2026-09-02). The statement-only checks this step used to run per sub-target are
run by the problem's **one** audit gate, over **every** sub-target, after the last
sub-target's route work (Step A7); the **witness-constructor probe (§2b)** still runs here,
after the statement is written.
- *What it costs, and the owner's own disposition of it:* a statement defect the
  per-sub-target early pass would have caught **before** proving is now caught **after**, so
  that sub-target's proving effort can be lost. Such a finding takes the **ordinary
  loop-back** (statement-smith → prover → that sub-target's gates, by §4's fix-category
  chain), and every **record-class** finding is carried as `RECORDED-ITEMS` and closed out in
  **one batch** at the problem's terminal boundary (§6), exactly as Rule 2 of *The one-round
  gate* already prescribes. **It is a settled trade, not a defect for any later stage to
  re-raise per item.**
- *The owner's gate (a) is still carried automatically*, by those folded statement-only
  checks at Step A7 (§3.2). The owner may still spot-check.
- *A defect in the statement* still routes to the statement-smith (a signature defect) or, if
  the informal statement itself is wrong, to the extractor — per §4.

**Step A4 — Planner.** As `workflow.md` §3 Step 2a — advisory `PROPOSED proof roadmap`.
Runs at the firepower the difficulty table sets (§5). It plans from the statement; it does
**not** receive the research-scout's lead, which arrives after it (§2c).

**Step A4a — Research-scout (conditional).** Dispatched when the book's printed tag is
**`Moderately difficult` or `Difficult`** (§2c — a mechanical table lookup on one fact,
never a judgment; owner decision 2026-07-18). With a book-named **source-paper citation**
it fetches that paper's **proof technique** as a book-sanctioned lead (not an anachronism,
§3.3); with none it runs a **general literature search** (a method-inspiration lead only,
§2c) — either way feeding the scout and prover. On an `Easy`/`Standard` problem this step
is simply absent (reachable only via the BLOCKED firepower climb, §4.1 / §5).

**Step A5 — Scout.** As `workflow.md` §3 Step 3 — Mathlib / project lemma search for the
proof. Always runs (never the orchestrator's discretion).

**Step A6 — Prover.** As `workflow.md` §3 Step 4 — discharges the `sorry`, reusing
Mathlib first; returns a complete proof **or** a `BLOCKED` report. On the prove path a
`BLOCKED` **carrying a concrete counterexample** triggers the §4.2 counterexample
handling (the prover has, in effect, found the statement to be false); an **ordinary**
`BLOCKED` triggers the difficulty-scaled re-approach (§4.1 / §5).

**Step A7 — The problem's one audit gate (stage 5, gate b, with the statement-only pass
folded in).** It runs **once**, after the last sub-target's route work is finished: **one
auditor dispatch and one audit-judge dispatch**, whose **item is the problem** and whose
**corpus is every one of its sub-targets** (`CLAUDE.md` §2.10, *The per-problem audit gate*,
owner ruling 2026-09-02). Both are fresh, independent dispatches (red line 14).
- *Checks:* as `workflow.md` §3 Steps 5a–5b — the auditor's full findings pass on the
  finished proofs (`#print axioms`, hidden `sorry`, the book ↔ signature table, cycle /
  anachronism trace, clause firing / vacuity, plus the problem-class checks its role file
  carries: the problem's own setup as the reference, witness clause-firing, cross-Problem-Set
  citation direction, flagging a dropped sub-part) — together with the statement-mode checks
  the folded early pass carries (the bidirectional book ↔ signature table, non-book binders,
  clause firing / vacuity, coverage, records) — then the audit-judge's verdict on those
  findings. **Every check 1–9 runs at full depth on every sub-target of the problem, one by
  one: the batching is of dispatches, never of checks, and an auditor that reports a check
  "for the problem" instead of per sub-target has not run it — that is `CLOSURE-INCOMPLETE`
  at the judge.**
- *Records:* the auditor appends its `AUDIT-FINDINGS` entry, the judge its `AUDIT-VERDICT`
  entry. **The audit is never skipped and always precedes the reviewer** (`CLAUDE.md` §2.10,
  red line 13).
- *Verdicts:* the three are unchanged, the third (**PASS-WITH-RECORDED-ITEMS**) included —
  any batch it opens is closed out at the **problem-supervisor's terminal boundary for this
  problem**, never left to lapse; that close-out is **a write, then the reviewer's
  five-command close-out verification — never an audit**, and the batch closes **exactly
  once** (§6).
- *A DEFECT routes its own sub-target, never the batch.* The judge's verdict names, per
  sustained finding, **which sub-target** it condemns and that sub-target's owning stage; the
  loop-back then runs on **that** sub-target alone (§4).
- *Class closure applies* (`CLAUDE.md` §2.10): a finding whose evidence is a test that
  **failed at a named host** carries its KEY + pasted DOMAIN command + one disposition per
  host, the command bounded by the **auditable corpus (A)–(E)**, computed **per sub-target
  and unioned** (§3.3 — a host outside it is disposed `OBSERVATION: <host> · <what> ·
  <artifact>`, which routes nothing); the judge **re-runs the command** (an undisposed host
  is `CLOSURE-INCOMPLETE` ⇒ not PASS) and routes the DEFECT as the **class, all hosts
  named**, so the smith repairs them in one change. A `CONDEMNED` host still failing at the
  next round is `CLOSURE-UNREPAIRED` — the **same** defect for §4's retry cap. And a
  condemned durable sentence is cured only by a book line with its page, a compiling
  artifact, a tracked `audit-log/` pointer, or **deletion** — **never by rewording it**
  (60 of 151 recorded rounds exist because a repair re-minted the defect in new prose).

**Step A8 — Reviewer.** As `workflow.md` §3 Step 6 — acceptance of the code (build green,
zero `sorry`, faithful, library-grade). It likewise runs **once**, over the problem's whole
code.

**Step A9 — Problem-supervisor, terminal gate (c).** The owner's stand-in for the final
gate, on **every** problem route (§3.2), rendering its terminal verdict **once**. It
re-derives the load-bearing checks itself and
runs the **solver's-eye check** that is its alone — *did we actually answer the problem the
book set?* (`.claude/agents/problem-supervisor.md`, Job B). `CLEAN` → `DONE`; `DEFECT` →
the owning stage. **The item is never marked `DONE` without it.**

### 3.2 The human gates, and the three terminal stages (every route)

The three human gates (a) after the statement, (b) after the audit, (c) before ✅ are
**present in the pipeline** exactly as in `workflow.md` §4, but the owner has elected
**not** to exercise them for the problem campaign (§6.1 of the constitution allows the
owner to waive a gate for a given run; recorded in the run banner). Their integrity is
carried automatically by: the **problem's one audit gate** — the folded statement-only
checks standing in for gate (a), the full audit for gate (b), both at Step A7 — the
**reviewer**, and the **problem-supervisor** (gate c). **The
auditor, audit-judge, and reviewer stages themselves are never waived** (as in every
prior run).

**The three terminal stages check different things — the overlap is deliberate, the
ownership is not shared.** Each owns a distinct question, and only the last of the three
reads the problem as a *problem*:

| Stage | Its question | Scope |
|---|---|---|
| **audit gate — auditor + audit-judge** (gate b, the statement-only pass folded in) | *Is this a real, faithful proof of **this** statement?* — the auditor surfaces artifact-backed findings (`#print axioms`, hidden `sorry`, hypothesis table, laundering, cycle / anachronism, clause firing, the witness); the audit-judge adjudicates them and renders the verdict | **the whole problem** — one dispatch each, with checks 1–9 run at full depth on **every sub-target, by name** (Step A7) |
| **reviewer** | *Is this code fit to keep?* — build green, zero `sorry`, findings resolved, library-grade naming / placement / reuse | **the problem's whole code**, once |
| **problem-supervisor** (gate c) | *Did we actually answer the problem the book set?* — plus an independent re-derivation of the load-bearing checks above | **the whole problem**, all sub-targets |

The **problem-supervisor** (`.claude/agents/problem-supervisor.md`, introduced with Route
C, §8) is the **terminal authority standing fully in the owner's place** on **every**
route: it re-derives the load-bearing checks itself and renders the owner's final gate-(c)
verdict (CLEAN → `DONE` / DEFECT → owning stage), never rubber-stamping. Any finding it
cannot resolve is escalated to the owner, never waved through.

**Its own lane — the solver's-eye check (nobody else runs it).** The auditor, audit-judge,
and reviewer ask their question **of each sub-target's statement and code**, sub-target by
sub-target — even though the problem's gate is now one dispatch (Step A7); all
can pass while the *problem* goes unanswered. So the supervisor alone reads the **whole problem** as a
solver would and asks what no per-sub-target check can: *does our Lean corpus constitute an
answer to what the book asked?* — every formalizable sub-target reached `DONE` / `N/A`-with-
a-real-reason / `BOOK-ISSUE` / `UNDECIDED` with none silently dropped; the statement we
proved answers the **question asked**, not an easier neighbouring one; a CONSTRUCT target
actually establishes the book's `∃` (by either route — §7.3 leaves constructive vs
non-constructive to the planner, and the supervisor never second-guesses that call); a
DECIDE target actually renders a direction; a CHARACTERIZE target actually delivers `F`.
**This is why the third stage exists** and why re-deriving
what the audit gate already derived is not waste: a terminal judge that took the audit on
trust would be a rubber stamp, and the owner is not pressing this gate themselves
(§6.1 carve-out). Full duty list: `.claude/agents/problem-supervisor.md`, Job B.

**When it is dispatched, and when the completeness clause bites.** The supervisor is
dispatched **once**, at the problem's terminal boundary — after the problem's one audit gate
and the reviewer (Steps A7 / A8) — **its duties untouched and its cadence following the
gate's: one dispatch per problem, never one per sub-target** (`CLAUDE.md` §2.10, *The
per-problem audit gate*, owner ruling 2026-09-02 — dispatching the terminal whole-problem read
once per sub-target while the gate runs once inverts the ruling). Its brief is the
**whole problem** (the book location of the problem entire, triage's full sub-target list,
and the `STATUS.md` row), which is what lets it run the solver's-eye check at all. So:

- on **every** sub-target it checks that *this* sub-target answers what the book asked of it;
- **completeness across sub-targets binds at that verdict** — every one must carry a final
  state (`DONE` / `N/A`-with-a-real-reason / `BOOK-ISSUE` / `UNDECIDED`), and a sub-part the
  book asks for that appears on no list is a `DEFECT` routed to problem-triage. Under the
  one-dispatch cadence this clause **always** bites, that being the state it was written for:
  the supervisor is reached only when the problem's last open sub-target has;
- on a **loop-back** it re-runs as the fresh terminal stage of the condemned **sub-target's**
  chain (§4), a clean sibling never being re-gated (Step A7).

The **problem's** `STATUS.md` row reaches its final state only after that last
verdict.

### 3.3 What a gate round may condemn — the corpus (A)–(E), and `OBSERVATIONS`

Every gate invocation on this pipeline — the problem's **one** audit gate (Step A7; the same
one gate on Routes B / C / D, §7.2 / §8.2 / §9.0) and the **three in-route artifact
verifications**, which are **not gate rounds** and are a **closed list** — §4.2 Step 0 (a
claimed counterexample) · §7.4 case 2 (a Route-B non-existence proof) · §8.2 / §8.4 (a Route-C
claimed winning artifact, verified before the referee) — each running **mid-route, on the one
sub-target**, because a **routing decision** depends on its answer, each verifying **an
artifact**, rendering **no gate verdict**, opening **no `RECORDED-ITEMS` batch**, and counting
**not** toward the ruling's exit-test tally of auditor dispatches (`CLAUDE.md` §2.10, *The
per-problem audit gate*, owner ruling 2026-09-02) — enumerates its DOMAIN inside a
**closed, printed, exhaustive** list (`CLAUDE.md` §2.10, *The one-round gate*, Rule 1).
**Nothing outside it is a condemnable host of that item** — and on this pipeline the list is
computed **per sub-target and unioned** (`CLAUDE.md` §2.10, *The per-problem audit gate*,
owner ruling 2026-09-02): each of (A)–(E) is read for **each** sub-target of the problem, and
the gate's corpus is their union.

- **(A)** the item's own `.lean` file(s) — every registered signature, definiens, proof body,
  `import`, comment and docstring;
- **(B)** the item's `book-reference/ProblemSetN.md` entry **and its paired book-literal
  entry** — every table cell and every bullet;
- **(C)** the problem's `ledger/STATUS.md` **row** — its *Status* and *Notes* cells;
- **(D)** the **Status / Book / Lean cells only — never the prose** — of every
  `book-reference/` row registering a declaration in the item's own **check-7 dependency
  closure**, and of every `ledger/book-reference/_precedents.md` key the item's entry cites or
  is bound by;
- **(E)** an `audit-log/` entry **that a shipped docstring or ledger cell of this item names
  as its warrant** (cure (iii)) — in corpus for **exactly the claim it warrants**: the pointer must resolve and the
  cited entry must contain the asserted fact.

**Outside every item's audit domain, and never routed by an item's gate:** any other
`audit-log/` entry; any governing document (`CLAUDE.md`, `notes/*` — this manual included —
`ledger/book-reference/_format.md`, the body of `_precedents.md`, `.claude/agents/*`); any
dated block or banner of `ledger/STATUS.md`; any other problem's entry or row;
`notes/proof-playbook.md`; `notes/construction-library.md`; `ledger/departures.md`. **And no
gate condemns a sentence a gate wrote** — its own entry, another round's entry, or a count a
prior verdict computed — **carve-out, absolute:** a gate's **completeness apparatus** (its
DOMAIN command, its disposition list, its check-run list, its `RECORDED-ITEMS` and
`STRIKE-LIST` fields) **stays in domain**, so `CLOSURE-INCOMPLETE`, `CLOSURE-UNREPAIRED` and a
**missing mandated gate record** are untouched and still ⇒ not PASS (red line 13).

**`OBSERVATIONS` — recorded, never routed.** Something wrong **outside** the corpus is
recorded in the gate's own entry under the mandatory **`OBSERVATIONS`** field — *host · what
is wrong · the artifact* — which **routes nothing, blocks nothing, and enters no
`RECORDED-ITEMS` batch**. `OBSERVATION: <host> · <what> · <artifact>` **is a complete
disposition**: the auditor's *"'out of scope' is itself a finding"* clause does **not** reach
it. On this pipeline the unit boundary is the **problem-supervisor's `TERMINAL` entry for the
problem**, which reads the accumulated `OBSERVATIONS` **once** and dispatches **at most one
brief per owning file**, off the critical path (§6). The manager dispatches nothing on an
`OBSERVATION` of its own and appraises none (`CLAUDE.md` §2.9).

**Unchanged:** bare `python3 tools/check_ledger_tables.py` keeps its whole-ledger default
corpus, and `MALFORMED-TABLE-ROW` stays fully blocking on every host it returns.
**Transition, one-time:** every currently-open `RECORDED-ITEM` whose host Rule 1 moves out of
corpus is **closed `OUT-OF-CORPUS`** by the next gate that reads the batch, recorded once in
that gate's own entry and re-recorded as an `OBSERVATIONS` line — no batch stays open on a host
no gate may audit.

## 4. Loop-backs on Route A

Route A inherits **the whole of `CLAUDE.md` §2.10 and `workflow.md` §5 verbatim**:
single owner per defect; the orchestrator routes and never fixes; re-run only the gates
the fix can affect; the same defect routed back **at most twice**, then escalate;
an integrity gate is **always a fresh, independent dispatch**, never a resumed
self-blessing. It also inherits §2.10's **class-closure** rule verbatim: every gate DEFECT
arrives as a **class with all its hosts named** and is repaired in **one** change; a host
left standing is `CLOSURE-UNREPAIRED` and counts as the **same** defect for the twice-back
cap; and a condemned durable sentence is cured only by a book line with its page, a
compiling artifact, a tracked `audit-log/` pointer, or **deletion** — never by rewording.

**The fix-category chains, with the problem pipeline's terminal stage appended.** Because
gate (c) here is the **problem-supervisor** (§3.2) rather than the owner, every chain that
ends in acceptance ends at **it** — a fix it never saw cannot carry its verdict:

| The fix touched | Re-run, in order |
|---|---|
| a **signature / definition** | prover → auditor → audit-judge → reviewer → **problem-supervisor** |
| a **proof body** | auditor → audit-judge → reviewer → **problem-supervisor** |
| **docs only** (no signature, no proof, no `import`) | reviewer → **problem-supervisor** |
| a **`STRIKE-LIST` close** — the owning writer removed exactly the bytes the judge printed, in the round that found them (§4.3) | **no gate at all** — the **reviewer** verifies execution by the **per-host pure-deletion diff**, then → **problem-supervisor** |
| a **`RECORDED-ITEMS` close-out batch** at the terminal boundary | **no gate at all** — **no auditor dispatch, no audit-judge dispatch**; the **reviewer** runs the five-command **close-out verification** (§6) and the batch closes **exactly once** |

**A DEFECT routes its own sub-target, never the batch** (`CLAUDE.md` §2.10, *The per-problem
audit gate*, owner ruling 2026-09-02). The problem's one gate (§3.1 Step A7) is one dispatch
over every sub-target, but its verdict names, per sustained finding, **which sub-target** it
condemns and that sub-target's owning stage; the chains above then re-run only **that**
sub-target's gates. **A clean sub-target is never re-gated because a sibling was condemned**
— batching a dispatch must never become batching a loop-back.

**Where an ORDINARY docs defect was found BY the audit gate, the gate must itself re-pass
before the reviewer** (red line 13 — no reviewer without an audit-judge `PASS` or
`PASS-WITH-RECORDED-ITEMS`), and it does so in the
auditor's **docs-only re-audit mode** (`.claude/agents/auditor.md`, *Modes*). **Two closes are
NOT ordinary and re-run no gate at all** (*The one-round gate*, Rules 3 and 2): a
**`STRIKE-LIST` close** (§4.3 — the reviewer's per-host pure-deletion diff) and a
**`RECORDED-ITEMS` close-out** (§6 — the reviewer's five-command close-out verification). In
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

**A prose DOMAIN is enumerated by POSITION, never by wording — and bounded by the item's
auditable corpus (A)–(E)** (§3.3; a host outside it is disposed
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


**A `RECORDED-ITEMS` field on a `DEFECT` defers ROUTING, never VERIFICATION** (*The one-round
gate*, Rule 3). Where a verdict is `DEFECT` and also carries recorded items, the next pass
re-gates the blocking legs **in full** *and* additionally re-verifies every host the deferred
legs' repair touched, by commands **4 and 5** of the close-out verification (§6).

The supervisor's re-run is a **fresh, independent dispatch** that re-derives from scratch
(`CLAUDE.md` §2.10) — never the same instance resumed to re-bless a verdict it already
gave. Its **solver's-eye check** re-runs with it: a repair can silently narrow an answer,
and only that check would catch it. Two cases get a problem-specific sharpening below.

### 4.1 Ordinary BLOCKED — the difficulty-scaled re-approach

An **ordinary** `BLOCKED` (the prover simply could not close the goal — no
counterexample) triggers the standard fresh re-approach of `CLAUDE.md` §2.10: re-plan
(planner → scout again) → a fresh prover, whose brief is handed **every** prior
attempt's `BLOCKED` report verbatim so it routes around the dead ends, to **at most
three attempts in all**, then escalate. On the problem pipeline each re-approach also
**climbs one firepower rung** (§5) — this is the mechanical realization of the "a
mis-tagged difficulty is absorbed by the loop-back" rule (§5). The orchestrator
reads only the observable event ("BLOCKED happened") and the fixed rule ("climb one
rung, hand all prior reports forward"); it makes **no** judgment that the goal is
"harder than tagged" (`CLAUDE.md` §7 red line 10).

### 4.2 A counterexample on the prove path — the statement is false

The prove path assumes the book's proposition is true. If the prover instead reports a
`BLOCKED` **carrying a concrete counterexample**, the proposition *as we stated it* is
false. This is `CLAUDE.md` §2.10 **case 2a** (a counterexample escalates immediately,
**no re-approach**), specialized to Route A. Handle it in three steps, and honour the
one absolute rule:

> **Never add a hypothesis to rescue a false statement.** Strengthening a hypothesis to
> make a proof go through is the project's first red line (`CLAUDE.md` §2.5 / §7 red
> line 5). A false statement is **never** faked into `DONE`.

**Step 0 — do not trust the claimed counterexample; the audit gate nails it down first.**
A claimed counterexample is itself a mathematical claim ("this concrete X makes the
statement false") and is trusted no more than a claimed proof. It is routed to the
**audit gate**: the **auditor** adversarially nails it to a **compiling artifact** — a
proof of `¬S` on the concrete witness, or `decide` on a finite model (the same evidence
standard a proof gets) — and the **audit-judge** renders the *verified / not verified*
call on that artifact. If it cannot be nailed down and verified, it is **not** a
counterexample (the prover may have misread the statement) → the block reverts to an
**ordinary** BLOCKED (§4.1). Only a **verified** counterexample whose `CONTEXT:` line reads
`all satisfied` proceeds to Step 1. Its report also carries the `CONTEXT:` line, as the audit-judge returns it (`CLAUDE.md` §2.10,
`OWNER RULING 2026-11-15`). On `violates`, the witness breaks a condition the book prints in the
result's printed context (`CLAUDE.md` §2.8), so it refutes only our statement, never the book:
it is routed to the statement-smith, which carries that condition (box 1). On `unsettled`, it
goes back to the prover once to settle that condition on the witness, then a fresh verification;
if the prover cannot settle it, or the same condition comes back `unsettled` again, it escalates
to the owner (our statement refuted, the book's truth not yet established, `CLAUDE.md` §2.8).
**Why this dispatch is permitted under the per-problem gate:** it is the **first of the three
in-route artifact verifications**, a **closed list** (`CLAUDE.md` §2.10, *The per-problem audit
gate*, owner ruling 2026-09-02; §3.3). The auditor / audit-judge pair runs **mid-route, on this
one sub-target**, because a **routing decision** — Step 1's, and whether the sub-target may be
routed as a false statement at all — cannot be taken without the answer; deferring it to the
problem's one gate would leave a prover grinding on a statement already shown false, the exact
waste `CLAUDE.md` §2.10's immediate-escalation rule exists to stop. It verifies **an
artifact**, renders **no gate verdict**, opens **no `RECORDED-ITEMS` batch**, and does not
count toward the ruling's exit-test tally of auditor dispatches; the problem's one gate (§3.1
Step A7) still runs once, over every sub-target, after the last sub-target's route work.

**Step 1 — a verified counterexample ⇒ our Lean statement S is false. Two cases, read
straight off the evidence** (the orchestrator makes no math judgment — it routes what
the report says, `CLAUDE.md` §2.9 / §7):
- **Translation bug (the common case — our error, not the book's).** The book's
  proposition is true; we rendered it wrong (dropped a condition, stated it too widely).
  Locate the break by comparing against the extractor's baseline: **Lean signature ≠
  informal statement → route to the statement-smith**; **informal statement ≠ book →
  route to the extractor**. Fix the statement and **re-derive** (a signature fix re-runs
  prover → auditor → audit-judge → reviewer → problem-supervisor, per §4's chain table). This is *fixing
  our own bug*, not changing the book.
- **The book's proposition is false under faithful translation.** The verified
  counterexample also violates the book's own claim (not merely our rendering) — either
  the book left an **implicit hypothesis** unstated or it is a genuine **erratum**
  → **Step 2**.

**Step 2 — a genuine book-falseness becomes a `BOOK-ISSUE`, never a laundered `DONE`.**
The disposition is **fixed and mechanical — two entries, never one** (`CLAUDE.md` §2.8's
four-box rule, box 3; this is now the standard
handling, not a one-off):
- **(i) The book's printed sentence stays registered verbatim and untouched**, recorded
  `BOOK-ISSUE` in `STATUS.md` (see §6) with the **verified counterexample** and, if one
  exists, the **implicit hypothesis that would rescue the claim** — recorded as a
  *candidate*, **never applied to this entry**. Whether the **printed claim itself** is
  amended (restoring the book's presumed intent) is a faithfulness judgment on changing
  the book's statement — the highest-stakes call there is — and stays **reserved for the
  owner**. This is precisely the use the retained-but-unpressed human gate is kept for.
  This item stays `BOOK-ISSUE` until the owner rules; it is **never** promoted to `DONE`
  by the pipeline inventing a hypothesis.
  - **STANDING ANSWER — the owner has ruled, standingly, and this question is closed**
    (`OWNER RULING 2026-08-10`, recorded in full in `ledger/STATUS.md` — or, for a block predating the 2026-08-20 campaign, in `ledger/STATUS-archive.md`; `CLAUDE.md` §2.8).
    The one question this Step reserves to the owner — *whether the **printed claim
    itself** is amended* — is answered **for every item, present and future: NO.** The
    printed sentence is never rewritten to what we believe Rubinstein meant, and our
    separately registered corrected version **is** the project's answer and the whole
    remedy required. So this item is not waiting on anybody: a book-literal `BOOK-ISSUE`
    is a **terminal, correct, finished** state — not an open debt, not `BLOCKED`, never to
    be routed to a worker, re-escalated, or counted unfinished on this ground — and **a
    run that ends with `BOOK-ISSUE` items outstanding is a COMPLETE run**. **It widens
    nothing else:** the two-entry discipline of Steps 2(i)/(ii) stands in full (a
    corrected target without its paired book-literal record is still
    `ORPHAN-BOOK-ISSUE`, still a defect); a `BOOK-ISSUE` is still **earned, never
    assumed** — box 3 still demands its compiling counterexample (Step 0); the **audit
    gate still owns that verdict**, so whether a *given* item's `BOOK-ISSUE` is correctly
    filed remains an open classification question for the gate, not a printed-claim
    question for the owner; and it licenses **no** hypothesis added to rescue a false
    statement (`CLAUDE.md` §2.5, red line 5).
- **(ii) Our corrected version is registered separately as a self-set target**
  (`CLAUDE.md` §1) — a *different* item, never presented as the book's printed claim. Its
  added condition is classified **BOOK-ISSUE** in its own `book-reference` row (reason
  mandatory: the counterexample artifact + the paired book-literal entry's ID) and stated
  openly in its docstring and its `STATUS.md` note. That entry may reach `DONE` on its own
  merits. **It never ships alone:** a corrected target with no paired book-literal record
  is a silent rescue of a false book claim — laundering (`CLAUDE.md` §2.5, §7 red line 5).
- The terminal integrity (the full audit gate, and the **problem-supervisor**, §8) may confirm *that
  the counterexample is real and the faithful translation is genuinely false*, and that the
  two entries are both present and correctly labelled — it has **no** authority to add a
  hypothesis to make the printed statement true.

**The other way in — the same disposition.** A `BOOK-ISSUE` is not reached only from a
prover's counterexample on the prove path. Any **book-absent, load-bearing** hypothesis —
one whose removal a **compiling counterexample** shows makes the statement false or
vacuous, the condition printed nowhere in the result's printed context and the witness
satisfying every condition printed there (`CLAUDE.md` §2.8) — is box 3 of the four-box rule
wherever it surfaces (the statement-smith writing
the entry, the audit gate's non-book-binder probe, a retrospective re-check), and takes
**exactly** the two-entry disposition above. `LEAN-ONLY` is never available for it, and
"the book presupposes it anyway" is not a licence (`CLAUDE.md` §2.8). **This binds lecture
items identically** — the state is no longer problem-pipeline-only (`notes/workflow.md`
§5 case 3a). **The answer form `F` is never a way in** — box 3 is closed to it (§9.2).

**The one carve-out — a printed *question* owes no book-literal record** (owner ruling 2026-08-04a). The two-entry disposition presupposes that the book **printed a sentence** our version departs from. Where the cited page prints only a **question** — *"characterize …"*, *"what can you say about …"* — there is no printed claim to register verbatim, and manufacturing one would oblige the statement-smith to **author a conclusion the page does not print**: precisely the laundering the two-entry rule exists to prevent. So a target whose book text is a printed question **owes no paired book-literal record**, and that absence is never `ORPHAN-BOOK-ISSUE`. The honesty obligation is carried instead, in full, by the **`OUR-ANSWER`** discipline — the answer form filed `OUR-ANSWER`, its open declaration standing character-for-character in all four presences, and the Verdict line naming it. **Scope, strictly:** this reaches only the *book-literal record*, and only where the cited page prints no claim. It changes no box, licenses no added hypothesis, and leaves the two-entry disposition untouched wherever the book **does** print a sentence — there both entries stay mandatory. A book-absent row filed FAITHFUL is unaffected and remains `NO-BOOK-FAITHFUL`. **Provenance is settled by transcribing the cited page, never by inference.** **Widened by `OWNER RULING 2026-09-01` (recorded at `ledger/book-reference/_precedents.md` key `P-11`):** where the cited page prints only a **question** and prints **no formula** for the prose describing the object it asks about, the entry's registered **reading `R`** is rowed under the fixed sentinel `— (our reading R) —` and classified by this same rule, on `P-11`'s mechanical discriminator and its **SAFETY PROPERTY** — every non-equivalent reading registered as its own target, none elected, non-equivalence earned by a compiling separating artifact; register only one and the row is **DRIFT**. It does **not** reach a FORK between two notions the book **does** print. Still at most **one** `OUR-ANSWER` row per entry. **Widened again by `OWNER RULING 2026-09-01 (b-paren)` (recorded at `ledger/book-reference/_precedents.md` key `P-12`):** where the cited page prints a term **bare** inside a **question** and the book prints **two or more** non-equivalent definitions of that term, each already registered, the entry's registered **reading `R`** is rowed under the fixed sentinel `— (unelected reading R) —` and classified by this same rule, on `P-12`'s mechanical discriminator and its **SAFETY PROPERTY** — every printed definition registered as its own target and answered on its own merits, none elected, non-equivalence earned by a compiling separating witness, and the **answers coinciding** under every registered reading, earned by a compiling artifact; register only one and the row is **DRIFT**. Still at most **one** `OUR-ANSWER` row per entry.

**Step 3 — zero retries.** Unlike an ordinary BLOCKED, a verified counterexample gets
**no** re-approach — re-trying a disproven statement is futile. It goes straight to
Step 1 routing (once its `CONTEXT:` line reads `all satisfied`, Step 0).

**Why this is a valuable outcome, not a failure.** Catching the translation-bug case is
the hardest possible guard against "proving the wrong object." And the
discipline of reporting "false / undecided" honestly rather than faking a green build is
the *only* thing that will be trustworthy when the pipeline is eventually pointed at a
genuine open problem (the L04-C12 escalation — an honest BLOCKED with a written-up
analysis — is the model).

### 4.3 A DECORATIVE condemned sentence — the `STRIKE`, closed in the same round

`CLAUDE.md` §2.10, *The one-round gate*, Rule 3, applies on every route of this pipeline, at
the problem's one gate invocation (§3.1 Step A7). Boundary item 10's
**detection is not narrowed** — every durable sentence about what was proven, or about what
the book prints, that an artifact or a printed line refutes is still found, condemned and
**removed**. What is fixed is its **disposition**, by a **positional** test applied to where
the sentence sits, **never to a cell the audited party wrote**.

A sentence is **LOAD-BEARING** iff striking it leaves one of **L1–L8** with no remaining stated
ground in its own host — **L1** a four-box **Status** label on a row of the item's table;
**L2** a **Book** cell's transcription (the sentence *is* the transcription); **L3** the `UNDISCLOSED-ELECTION` disclosure or its
*"does it bite here"* clause; **L4** any `OUR-ANSWER` presence, any `RECORD-SHAPE` presence,
`FROZEN <sha>`, or `F`'s helper-`def` list (§9.2); **L5** the two-entry `BOOK-ISSUE` pairing's
open statement of the added condition (§4.2); **L6** a sentence inside a `/-- … -/` docstring
that is a **mandated fixed-form sentence per `_format.md`** or **transcribes a book line**
(everything else inside a docstring is decorative by position); **L7** the problem's
`STATUS.md` ***Status*** cell (the *Notes* cell is **never** L7); **L8** the record's **only**
durable statement that a load-bearing step is unproven / not-yet-established / whose warrant
was rejected as circular, or that a printed hypothesis or conjunct was dropped or weakened in
the registered statement. **Printed tie-break:** a sentence whose L-test the judge **cannot
compute positionally** is **DECORATIVE**.

**LOAD-BEARING ⇒ BLOCKING, exactly as today** — DEFECT → its owning stage, full loop-back,
full re-gate; nothing here is released. **DECORATIVE ⇒ `STRIKE`:** the judge prints it in the
mandatory **`STRIKE-LIST`** field — *host · exact byte range · its sha256 · which L-test was
applied and at what position* — the verdict word is unchanged (`PASS`, or
`PASS-WITH-RECORDED-ITEMS`), and the manager relays the `STRIKE-LIST` **verbatim** to the
owning writer, which removes those bytes and nothing else **in the same round**. **No gate
re-pass is owed**; the **reviewer** verifies execution before acceptance, and the
problem-supervisor still runs as gate (c). A STRIKE is *stronger* than a RECORDED-ITEM, not
weaker: the false sentence is removed in the round that found it rather than carried open.

**The strike operator — three iron constraints, because a deletion CAN invert a sentence:**
**(i) whole units only** — a strike removes one or more **whole sentences, whole bullets, or
whole table cells**, and a struck range that is a **proper substring of a sentence is NOT
strikeable**: it is a rewrite and it blocks; **(ii) per-host pure-deletion diff, the ONLY
admissible verification** — `git diff -U0 <pre-strike>..HEAD -- <host>` must show **every hunk
pure-`-`, zero `+` lines**, each removed hunk **byte-identical to a range the `STRIKE-LIST`
printed**, a whole-file subsequence test being **not sufficient** and never the verification;
**(iii) grammatical residue** — repaired in the same change from a **closed printed token set**
(verb concord, article, terminal punctuation, list separator), which is **never**
`CURE-BY-SUBSTITUTED-PROSE`, the per-host diff showing no token outside that set; anything more
is a rewrite and blocks. **Substituting prose on a strike host is `CURE-BY-SUBSTITUTED-PROSE`
and blocks.** A round's `STRIKE-LIST` is capped at **12 hosts**, the excess named and carried
as one open class. The manager computes none of this, edits no list, and adds no host
(`CLAUDE.md` §2.9, red line 11).

## 5. Difficulty → firepower (the dial)

The difficulty is the **book's own printed tag**, transcribed by the extractor (§2 F1).
There is **no** independent appraiser. A **fixed firepower table** maps the tag to an
**attack profile**; the orchestrator applies it by table lookup — a mechanical
structural rule, never a judgment (`CLAUDE.md` §7 red line 10).

**The §2.10 three-attempt cap is unchanged for every difficulty.** Difficulty does
**not** change *how many* attempts an ordinary BLOCKED gets (always ≤ 3, then escalate);
it changes the **firepower profile** across those attempts and what is **front-loaded**.

| Book tag | Front-loaded firepower (attempt 1) | Escalation across BLOCKED re-approaches (§4.1) |
|---|---|---|
| **Easy** | base pipeline; single prover pass | up to three attempts (§2.10), each handed all prior reports, then escalate |
| **Standard** | base pipeline; planner does a real decomposition | up to three attempts (§2.10), each handed all prior reports, then escalate |
| **Moderately difficult** | base pipeline; planner does a real decomposition **+ research-scout** after the planner (§2c; the named source paper's technique, or a general literature search when the book names none) | up to three attempts (§2.10), each handed all prior reports, then escalate |
| **Difficult** (usually paper-attributed) | base pipeline **+ research-scout** after the planner (§2c; the named source paper's technique, or a general literature search when the book names none) **+ open a LaTeX scratch analysis** (think the mathematics through before Lean, as for L04-C12 / L06) | up to three attempts (§2.10), each adding deeper firepower, then escalate; **parallel multi-approach proving *within one sub-target* is available only if the owner lifts red line 15** for problems (still **open** — Route C needs no parallelism, its dialogue is serial; the owner's call) |

**Every tier gets the same three attempts.** The `≤ 3`-attempts-then-escalate cap of
`CLAUDE.md` §2.10 is a **constitutional rule this manual cannot relax or tighten**; the
tag changes only the *firepower* inside those attempts and what is front-loaded, never
their number.

**Two different "parallel" questions — do not conflate them.** *Within* one sub-target,
multi-approach proving is **forbidden** (red line 15) and is the open decision above.
*Across* units, running this whole problem set concurrently with other lectures /
problem sets is **settled and available**: one `problem-set-orchestrator` per **big
problem** — a succession of them per set, serially, in the set's worktree (§10.1). The
second grants nothing to the first — a problem-set track is still strictly serial inside
itself.

**Route B scales the construction, not just the proof.** On a Route B target the same
tag scales the **witness-constructor's** search (`.claude/agents/witness-constructor.md`):
Easy → small-model brute force; Standard → the zoo + designed constructions; Moderately
difficult / Difficult → research-scout (§2c) for the source paper's example (or a general
literature search when the book names none), and at Difficult also a LaTeX scratch to see
why it works.

**A mis-tagged difficulty is absorbed, not fatal.**
- **Under-estimate** (a "Standard" that is actually brutal): each ordinary BLOCKED
  mechanically **climbs one firepower rung** (§4.1) — the next re-approach pulls in the
  research-scout (§2c: the named paper when the book cites one, a general literature
  search otherwise), then the LaTeX scratch — so the pipeline self-corrects upward without anyone
  judging "this is harder than tagged." The climb adds firepower **within** the same three
  attempts; it never buys a fourth.
- **Over-estimate** (a "Difficult" that is actually easy): attempt 1 simply succeeds and
  the extra front-loaded firepower goes unused — harmless.
- The orchestrator's only inputs are the **observable** BLOCKED event and the **fixed**
  climb rule; it never appraises difficulty itself.

**Fun** is not a firepower tier — a `Fun` problem is almost always NON-FORMAL and drops
out at triage (§2) with an N/A reason. If a `Fun` problem does carry a real proposition,
triage types that sub-target normally and it takes the tag of its mathematical content.

## 6. Recording — STATUS, ledger, completion

**STATUS states.** The problem pipeline uses the `STATUS.md` legend plus two new states:

- `BOOK-ISSUE` — a **verified** counterexample shows the book's proposition false under
  faithful translation (§4.2 Step 2) — whether found by the prover on the prove path or by
  the four-box rule's box 3 on a book-absent load-bearing hypothesis (`CLAUDE.md` §2.8).
  The **book-literal** item is recorded with the counterexample and any candidate rescuing
  hypothesis, and **waits for the owner's ruling**. It is **not** `DONE`, **not** `BLOCKED`
  (it is not that we could not proceed — it is that proceeding honestly requires an owner
  faithfulness call), and it is **never** silently promoted. Our **corrected self-set
  target**, registered separately (§4.2 Step 2 (ii)), is its own `STATUS.md` row and may
  reach `DONE`; the two are never merged, and the corrected one never ships without the
  book-literal record beside it.
  **STANDING ANSWER — that ruling has been given** (`OWNER RULING 2026-08-10`,
  `ledger/STATUS.md`; `CLAUDE.md` §2.8; §4.2 Step 2(i) above): the printed sentence is
  **never** amended, for every item present and future, so `BOOK-ISSUE` is a **terminal,
  finished** state rather than a pending one — nothing is waiting on the owner, no session
  routes it onward or counts it unfinished on this ground, and a run ending with
  `BOOK-ISSUE` items outstanding is a **complete** run. **Unchanged by it:** the two-entry
  discipline in full (an orphan `BOOK-ISSUE` is still a defect), box 3 still **earned** by
  a compiling counterexample and never assumed, the **audit gate** still owning that
  verdict (whether a given row is correctly filed stays the gate's open question), and
  **no** licence to add a hypothesis to rescue a false statement. `UNDECIDED`, below, is
  **not** covered by the ruling and does still escalate.
- `UNDECIDED` — a **Route C** or **Route D** target that could not be **fully** resolved
  once its attempts are exhausted (**the §2.10 three-attempt cap — the *only* budget this
  pipeline has**; §8.3, §9.1): for **C** (§8), each of the two lines spent its three
  attempts and the dialogue proved neither `P` nor `¬P`; for **D** (§9), the full
  characterization iff could not be closed within three attempts and only a **partial
  characterization** (e.g. under an extra condition, or one direction) was reached. The
  problem-supervisor records it with the **refined conjecture / partial map** and every
  obstruction, and it is **escalated to the owner**. Like `BOOK-ISSUE` it is never faked
  into `DONE` — an honest "we could not fully resolve this" (the L04-C12 model) is a
  first-class outcome, not a failure.

**`OUR-ANSWER` adds no state.** An item carrying an authored deliverable the book does not
print is `DONE` like any other once the pipeline passes — **no new `STATUS.md` state and no
owner election** (owner ruling 2026-07-27, `CLAUDE.md` §2.8). What it adds is a *record*
obligation: the canonical declaration sentence stands verbatim in that row's Notes.

**And it is not Route-D-only** (`OWNER RULING 2026-09-17`, `CLAUDE.md` §2.8 *the
authored-deliverable rule*). Where a sub-target's own cited page prints an **instruction to
supply an object** — *"define …"*, *"suggest …"*, *"formulate …"*, *"state …"* — and prints
**no definiens, criterion or content** for it, that object's `— (definiens) —` row is
**`OUR-ANSWER`**, not DRIFT, on **whatever route triage assigned** — Route B included. The
disclosure discipline, the closure of boxes 2 and 3, and the freeze all travel with the
label; `OUR-ANSWER` on a binder, an instance or a conclusion row is still itself DRIFT; and
where the page **does** print a description or a criterion, the row is instead box 1
FAITHFUL on the transcription with the rendering election disclosed.

**One row per problem; sub-targets tracked in Notes.** A multi-part problem gets one
`STATUS.md` row; each sub-target's outcome (`DONE` / `N/A (reason)` / `BOOK-ISSUE` /
`UNDECIDED` / an open route) is tracked in that row's Notes. **Every formalizable
sub-target must reach `DONE`, `N/A`-with-a-real-reason, `BOOK-ISSUE`, or `UNDECIDED`** — a
silently dropped sub-part **fails** the problem.

**Who owns that completeness check — the problem-supervisor, alone (§3.2).** It is the only
stage that asks the **solver's-eye** question; the audit gate and the reviewer ask theirs of
each sub-target's statement and code (§3.2's stage table) and cannot own a cross-sub-target
guarantee — single owner, `CLAUDE.md` §2.9: a
check owned by two stages is owned by neither. It certifies completeness at its
**one terminal verdict** on the problem (§3.2). The auditor still **flags back** a
dropped sub-part it happens to notice while auditing (never silently ignoring
one, §2.9), but the guarantee is the supervisor's.

**Ledger ownership — as `workflow.md` §7, plus the supervisor's own entry and the reviewer's
`CLOSE-OUT-VERIFICATION`.**
`book-reference/ProblemSetN.md` is written by the statement-smith (same change as the
signature, §2.8) and checked by the audit gate; `STATUS.md` and `blocked.md` are the
orchestrator's. The orchestrator authors none of the ledger content (`CLAUDE.md` §2.9,
`workflow.md` §7).

`audit-log/ProblemSetN.md` is an **append-only file with four entry authors, each the
single owner of its own entry type** — single ownership is per *entry*, never shared over
one entry (`CLAUDE.md` §2.9):

| Entry type | Author | Heading |
|---|---|---|
| the audit findings of an item | **auditor** (stage 5a — no verdict) | `### YYYY-MM-DD — AUDIT-FINDINGS of <ID> …` |
| the audit verdict of an item | **audit-judge** (stage 5b, gate b) | `### YYYY-MM-DD — AUDIT-VERDICT of <ID> …` |
| the terminal / referee verdict | **problem-supervisor** (gate (c) / Route C referee) | `### YYYY-MM-DD — TERMINAL / REFEREE of <ID> …` |
| the close-out verification of a `STRIKE-LIST` or a `RECORDED-ITEMS` batch | **reviewer** (*The one-round gate*, Rules 3 and 2 — machine commands, **no verdict and no finding**) | `### YYYY-MM-DD — CLOSE-OUT-VERIFICATION of <ID> …` |

None may write, edit, or amend another's entry: the audit-judge and the supervisor
**re-derive** the checks they rely on and record their own conclusions in their **own**
entries — never revising an earlier entry to match (`workflow.md` §7's lane matrix names
all four). The reviewer's `CLOSE-OUT-VERIFICATION` is the **fourth entry type with a fixed
author**; a close-out has **no** `AUDIT-FINDINGS` / `AUDIT-VERDICT` pair of its own and **is
never sent back for one**.

**The terminal boundary — the `RECORDED-ITEMS` close-out, and the `OBSERVATIONS` read.** Two
things happen **once** per problem, at the **problem-supervisor's `TERMINAL` boundary**, and
**neither is a gate round** (`CLAUDE.md` §2.10, *The one-round gate*).

**1. The close-out — a write, then a VERIFICATION; never an audit** (Rule 2). Every
RECORDED-ITEM is by construction inside the closed printed non-blocking set, whose subject is
the **form** of a record; a form repair, verified `FIX-CATEGORY docs-only`, cannot become a
mathematical defect. So a close-out owes **no auditor dispatch and no audit-judge dispatch**.
The manager dispatches **one brief per owning stage named in the `RECORDED-ITEMS` field**
(reading the stage verbatim off the field, re-routing nothing — `CLAUDE.md` §2.9), then **one
reviewer** to run the **close-out verification** — machine commands, no judgment:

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
   pure-deletion diff of Rule 3 (§4.3);
4. every **Book cell** the close-out diff touches
   (`git diff <gated sha>..HEAD -- ledger/book-reference/`) re-verified against the **printed
   page** — typically 0–3 cells;
5. the **column-assigned four-box census** byte-identical to the pre-close-out census, unless
   a Status change *was itself* the recorded item.

**Graded outcome, so a failure is not a new gate round:** a failure of **3, 4 or 5** is
re-dispatched **once** to the same owning writer — no gate, no panel; a failure of **1 or 2**
is escalated to the owner (for the duration of the campaign, the panel — §0's banner). **A
close-out never opens a batch**, never records `RECORDED-ITEMS`, and cannot re-arm red line
14's gate-re-pass clause. **A batch closes exactly once.** The reviewer records it as its own
**`CLOSE-OUT-VERIFICATION`** entry in `audit-log/ProblemSetN.md`, appended, never editing
another author's entry (red line 12); its ordinary acceptance precondition (an audit-judge
`PASS` / `PASS-WITH-RECORDED-ITEMS`) is satisfied by the **gating** round's verdict. Only once
the batch is closed does the `(records open: n)` suffix come off the problem's row.

**2. The `OBSERVATIONS` read — once, at most one brief per owning file, off the critical
path** (Rule 1, §3.3). The `OBSERVATIONS` lines accumulated across the problem's gate entries
are read **once** at this boundary, and **at most one brief per owning file** is dispatched —
that file's own writer per `workflow.md` §7's lane matrix, read off the line, with nothing
computed or appraised (`CLAUDE.md` §2.9). An `OBSERVATION` **blocks nothing**, so this runs
**off the critical path**: the problem is not held for it, and none of these briefs is a gate
round.

**Completion + the playbook retrospective.** When the last item of a problem set reaches
the end of its pipeline (`workflow.md` §6a's unit-complete trigger), the **playbook-curator** is triggered
exactly per `workflow.md` §6a — one retrospective per completed problem set, authored
only by the curator. In sequential mode the orchestrator triggers it; in parallel mode
set completion is the **fleet coordinator's** mechanical roll-up and the coordinator
triggers the curator on `main` after the merge (§10.3, `notes/parallel-workflow.md` §4
Phase 4) — a per-problem manager, retired at its own problem's boundary, never does.

**Ordering across units.** Unchanged from `workflow.md` §2c: lecture bodies run before
their problem sets by default, with the pull-in rule for a genuine earlier-problem-set
dependency. A problem set now runs through **this** manual rather than the claim
pipeline.

## 7. Route B — construct a witness / counterexample (full specification)

**Precondition:** triage typed this sub-target **CONSTRUCT** ("give an example of X such
that P(X)") or **DISPROVE** ("show Q is false" / "give an example where Q fails"). Both
collapse to one machine — *identify a concrete object, then verify it* — because a
disproof of a universal is just a witness with the opposite property. Route B reuses
**Route A's whole spine** (the same workers and gates); its character is the **object**,
not a new set of stages (§1: A produces an argument, B produces / is built around an
object). It adds exactly one worker — the read-only **witness-constructor** — and one
escape hatch (§7.4).

### 7.1 The registered statement is the book's existential

The statement-smith writes the sub-target faithfully as the book's **existential**:
`∃ x, P x` for "give an example", `∃ x, ¬Q x` for a counterexample. **The witness is not
named in the registered statement** — the book asks for "an example" (existence), not
"this specific one", so naming it would over-specify. The concrete object lives inside
the *proof* (as the prover's proof-internal `def`), never in the signature (§2.5 — do
not strengthen the statement). Everything the smith does is otherwise as in Route A,
including the `book-reference/` entry and the sniff-test.

### 7.2 The Route-B sequence

```
[per sub-target, one at a time, in triage's order (§2)]
surveyor → statement-smith (∃ statement) → [witness-constructor probe (§2b)]
  → planner (decides constructive vs non-constructive, §7.3)
  → [research-scout — if the tag is `Moderately difficult` / `Difficult` (§2c)]
  → [witness-constructor (deep), if constructive] → scout → prover
[once, after the last sub-target's route work — the problem's one gate (§3.1 Step A7)]
auditor (full — every sub-target of the problem, by name) → audit-judge → reviewer
  → problem-supervisor (terminal gate (c), §3.2) → DONE
```

Steps not named below are exactly Route A's (§3). The two Route-B-specific points are
the planner's strategy call (§7.3) and the witness-constructor's deep search — the
object analog of the scout, read-only, feeding the prover:

- **witness-constructor (deep, on demand):** when the planner's roadmap calls for a
  concrete witness, the constructor does the real object-search — **the zoo first**
  (`notes/construction-library.md`), then small-model brute force, then difficulty-scaled
  design (research-scout (§2c) at `Moderately difficult` / `Difficult` firepower — the
  source paper's example, or a literature lead when the book names none). It
  reports a **candidate object + why it works**; it writes no Lean.
- **prover:** writes the candidate as a proof-internal `def` and proves `∃ x, P x` by
  `⟨candidate, …⟩`. If the candidate does not work, that is an **ordinary BLOCKED** →
  the constructor is re-approached for a fresh candidate (§4.1 discipline).
- **the problem's one gate (Step A7), on a Route-B sub-target:** the auditor's clause-firing
  probes report exactly which of the
  book's conditions the object meets and every unfired clause; the audit-judge renders
  whether the witness is **genuine and non-degenerate** (satisfies exactly the book's
  conditions, not a trivial/vacuous object that dodges them) and the existential matches
  the book.

### 7.3 Constructive vs non-constructive — the planner's call

An existence statement can be discharged two ways, and **the planner decides which**
(a proof-strategy call it owns, `CLAUDE.md` §2.9 — not triage's, not the orchestrator's):

- **Non-constructive** — prove `∃ x, P x` directly, exhibiting *no* particular object
  (a counting / pigeonhole argument, a contradiction, an existing existence theorem).
  This is **ordinary proving** — planner → scout → prover — and the witness-constructor is
  **not** invoked. The project allows this: `Classical.choice` is an accepted axiom.
- **Constructive** — exhibit a concrete object and verify it. The planner hands the
  **witness-constructor** a search task (pointing it at the zoo), and the prover verifies
  the returned candidate.

Neither is "more faithful": both discharge the book's `∃`. Most example problems are in
fact *proved* (constructively or not); "exhibit a counterexample that refutes a claim" is
the minority (§1). The planner picks by what is cleanest for this target.

### 7.4 The non-existence pivot — Route B's escape hatch

Route B's failure mode is inverted from Route A's (§1): failing to build the object can
become a **positive** result. Apply the same **our-error-first, book-false-last** order
as §4.2:

1. **Cannot construct / cannot prove `∃` (no non-existence proof yet)** → an *ordinary*
   block: **re-plan (planner first)**, and if constructive, the constructor tries another
   candidate; up to the §4.1 three-attempt cap, then escalate. (Most common — usually we
   just have not found the right object or route yet.)
2. **We can actually prove non-existence** (`¬∃ x, P x` — verified by the audit gate exactly
   as a counterexample is, §4.2 Step 0) → the object provably does not exist. **That
   verification is the second of the three in-route artifact verifications the per-problem
   gate permits**, a **closed list** (`CLAUDE.md` §2.10, *The per-problem audit gate*, owner
   ruling 2026-09-02; §3.3): the auditor / audit-judge pair runs **mid-route, on this one
   sub-target**, because the **pivot** below is a routing decision that cannot be taken
   without its answer; it verifies **an artifact**, renders **no gate verdict**, opens **no
   `RECORDED-ITEMS` batch**, and does not count toward the ruling's exit-test tally of auditor
   dispatches. Then, as in §4.2, decide *whose error* by comparing against the extractor's
   baseline:
   - **our statement was wrong** (we rendered the book's `∃` too strongly / with a wrong
     condition) → re-scope: **surveyor first** → smith → re-derive (fixing our bug, not
     the book);
   - **the book asserted the example exists but it genuinely does not** → `BOOK-ISSUE`,
     recorded with the non-existence proof, **awaiting the owner's ruling** — never
     laundered into a `DONE`, and never rescued by weakening the object's required
     conditions (§2.5). **(Standing answer: `OWNER RULING 2026-08-10`, `ledger/STATUS.md`
     — the printed sentence is never amended, so this record is terminal and finished, not
     a pending debt; §6's `BOOK-ISSUE` entry carries the full statement, including what the
     ruling leaves untouched: the two-entry discipline, the earned-by-counterexample
     requirement, the gate's ownership of the verdict, and the ban on rescuing
     hypotheses.)**

A proven non-existence for a problem that only *asked* whether the object exists (a
DECIDE mis-typed as CONSTRUCT) is a legitimate **DISPROVED** result, not a `BOOK-ISSUE` —
re-route it to **Route C (§8)**, which owns unknown-truth questions and adjudicates the
verdict through the problem-supervisor.

## 8. Route C — decide an unknown-truth question (full specification)

**Precondition:** triage typed this sub-target **DECIDE** ("prove or disprove", "is it
true that…", "does there exist…", "must it be the case…") — the book does **not** tell
you whether it holds. Route C's job is to **decide the truth**, then finish it as an
ordinary Route A or B.

### 8.1 The framing — two turn-based Route A's, on `P` and `¬P`

Route C is not a new machine, and not "a prove species vs. a refute species". Refuting
`P` **is** proving `¬P` — a proof task. So Route C runs **two Route-A lines turn-based**:
one attacking `P`, one attacking `¬P` (a counterexample is just how you prove `¬P` when it
is existential; the witness-constructor is the tool that line uses, §7). For the concrete
book problems this handles, exactly one of `P` / `¬P` is true; the two lines race **and
dialogue** until one is verified — or, honestly, neither.

Route C **inverts the front-end**: the direction is unknown, so the *registered* statement
is not fixed until the truth is decided. The statement-smith writes the **proposition
under investigation `P`** early (`¬P` is its negation) for the two lines to attack; only
the resolved direction is registered, after the referee's verdict (§8.5).

### 8.2 The Route-C sequence

```
extractor → triage (DECIDE) → surveyor → statement-smith (writes the proposition P)
  → [witness-constructor probe (§2b — on a DECIDE target it is a real early try at a
       counterexample: a hit resolves the question outright, toward ¬P)]
  → [engine: two Route-A lines, turn-based]
       P-line:  planner → [research-scout, §2c] → scout → prover   (tries to prove P)
       ¬P-line: planner → [research-scout, §2c] → scout → prover   (tries to prove ¬P;
                                                witness-constructor as its tool, §7)
       each turn's BLOCKED report is relayed to the other line as its next input (§8.3);
       each line runs to its own §2.10 three-attempt cap (§8.3)
  → audit gate verifies a claimed winning artifact (auditor findings → audit-judge verdict)
  → problem-supervisor referees (§8.4): PROVED / DISPROVED / UNDECIDED
  → collapse: PROVED → Route A tail; DISPROVED → Route B tail; UNDECIDED → escalate (§8.5)
     (either tail's route work joins the problem's one gate — §3.1 Step A7 — and ends at
      the problem-supervisor's terminal gate (c), §3.2)
```

Every worker is the same as A / B; the two genuinely new things are the **dialogue**
(§8.3) and the **referee** (§8.4).

**The mid-route audit-gate verification in that sequence is the third of the three in-route
artifact verifications the per-problem gate permits**, and the list is **closed at three**
(`CLAUDE.md` §2.10, *The per-problem audit gate*, owner ruling 2026-09-02; §3.3 — §4.2 Step 0 ·
§7.4 case 2 · this one). The auditor / audit-judge pair runs **mid-route, on this one
sub-target**, before the referee, because its answer decides **which statement gets registered
at all** (§8.5) — with it deferred to the problem's one gate, Route C would have nothing to
register. It verifies **an artifact**, renders **no gate verdict**, opens **no
`RECORDED-ITEMS` batch**, and does not count toward the ruling's exit-test tally of auditor
dispatches; the problem's **one** gate (§3.1 Step A7) still runs once, over every sub-target,
after the last sub-target's route work. **No other mid-route auditor or audit-judge dispatch is
permitted** — in particular no per-sub-target statement-only early pass and no per-sub-target
post-proof audit.

### 8.3 The dialogue — cross-fed obstructions (relay, not injection)

The two lines are **not** independent races; each side's dead end is the other's clue
(proofs and refutations co-evolve). Concretely: the `P`-line's `BLOCKED` report ("stuck at
the case *x* unbounded") is **relayed verbatim** to the `¬P`-line as its next search input
("look for a counterexample where *x* is unbounded"); the `¬P`-line's failure pattern
("every candidate I build satisfies `Y`") is relayed to the `P`-line ("`Y` may be *why* P
holds — try proving via `Y`"). This is **exactly the `CLAUDE.md` §2.10 / `workflow.md` §5
loop-back mechanism — relaying a worker's report verbatim — applied *across* the two lines**
instead of within one. The orchestrator relays; it **never synthesizes the clue** (§2.9) —
each line's worker reads the other's report and draws its own conclusion. Turn-taking makes
the engine **serial** — a `BLOCKED` on Route C is not a dead end but the fuel that aims the
next turn — so **red line 15 is untouched** (no within-item parallelism is needed).

**When the dialogue stops — the three-attempt cap, and nothing else (owner decision,
2026-07-15).** Route C has **no separate round budget**; it runs on the ordinary
`CLAUDE.md` §2.10 rule, applied per line:

- **Each line gets three attempts in all** — its first prover pass plus up to two fresh
  re-approaches (re-plan → scout → fresh prover, each handed **every** prior `BLOCKED`
  report of **both** lines verbatim, §4.1). One line's turn is one attempt of that line.
- **The engine stops the moment either line wins** — a verified artifact goes to the
  audit gate and then the referee (§8.4), whatever the other line's attempts remain.
- **Both lines exhausted (3 + 3) and neither won ⇒ the dialogue is over.** The
  problem-supervisor referees on what exists and renders **UNDECIDED** with the refined
  conjecture (§8.4), escalated to the owner (§8.5). There is **no fourth attempt** and no
  extension: a `BLOCKED` three times means stop, exactly as on every other route.
- The orchestrator counts attempts — an **observable** event — and nothing else; it never
  judges that "one more round might do it" (`CLAUDE.md` §7 red line 10).

### 8.4 The referee — the problem-supervisor

When a line produces a claimed artifact, the **audit gate** verifies it (the auditor
nails it to compiling evidence — a proof: `#print axioms`, no hidden `sorry`; a
counterexample / non-existence: a compiling `¬P`, no weakened condition — and the
audit-judge renders the verdict, §4.2 Step 0, its `CONTEXT:` line included on a witness against
`P`: on `violates`, the statement-smith re-registers `P` carrying that printed condition and the
decide route re-runs; on `unsettled`, it goes back to the `¬P` line's prover under Step 0's exit). That is the **in-route artifact verification**
§8.2 licenses — one of the closed three, mid-route on this one sub-target, no gate verdict and
no `RECORDED-ITEMS` batch. Then the **problem-supervisor**
(`.claude/agents/problem-supervisor.md`) referees and renders the truth-verdict — always
re-deriving the artifact itself, never on the line's word:
- **PROVED** — a verified proof of `P` → collapse to Route A (§8.5).
- **DISPROVED** — a verified proof of `¬P` (counterexample / non-existence) → collapse to
  Route B (§8.5).
- **UNDECIDED** — both lines spent their three attempts (§8.3) and neither resolved it →
  recorded with a **refined conjecture** (what `P` holds *under*, where `¬P` bites — the
  boundary the dialogue mapped), escalated to the owner. Never faked into `DONE`.
- **The impossibility check (a soundness alarm).** `P` and `¬P` cannot both be verified —
  if both lines present artifacts the supervisor can re-derive, at least one is fake or
  hides a smuggled hypothesis / bad axiom. That is a **DEFECT** routed back to the prover;
  two "wins" is **never** a pass.

The truth-verdict obeys the **no-circular-warrant rule** (`CLAUDE.md` §2.10, owner policy
2026-07-21): neither a direction nor any crux lemma feeding one is ever certified *true*
on a warrant that presupposes the conclusion it serves — an **independent argument** or a
**compiling artifact**, an unproven crux **counterexample-scanned** first, or the honest
**UNDECIDED** — never "true, just hard to prove".

The problem-supervisor is also the **terminal gate (c)** for every route (§3.2) — the
owner's stand-in for final acceptance.

### 8.5 Collapse and recording

- **PROVED** → the statement-smith registers `P` (the true direction); the already-found
  proof discharges it; the normal Route A tail — the problem's one gate (auditor full →
  audit-judge, §3.1 Step A7) → reviewer → supervisor — finishes it `DONE`.
- **DISPROVED** → the smith registers `¬P` / `∃` counterexample; the found artifact
  discharges it; the Route B tail finishes it `DONE`.
- **UNDECIDED** → recorded `UNDECIDED` (§6) with the refined conjecture, escalated. This
  honest outcome — never a faked resolution — is precisely what makes the engine
  trustworthy when it is eventually pointed at a genuine **open problem**: Route C **is**
  that open-problem engine, run first on questions whose answer the book withholds but for
  which a resolution exists.

## 9. Route D — characterize (full specification)

**Precondition:** triage typed this sub-target **CHARACTERIZE** ("characterize all `X`
such that `P`", "the only … that satisfy … are …", "find necessary and sufficient
conditions for `P`"). The answer is a **class**: describe *all and only* the objects
satisfying the conditions, and prove it.

**Route D is mostly reuse — it is a hard "prove an iff".** Characterizing is proving a
biconditional `∀ X, P X ↔ F X`, where `F` is the characterizing form (e.g. "is a
dictatorship", "is a weighted average"). Once `F` is known, this is **two Route-A proofs**.
Route D adds only three things: getting `F` (§9.1), gating `F`'s faithfulness (§9.2), and
the distinctive **hard direction** (§9.3). It introduces **no new worker** — it reuses the
extractor, witness-constructor, research-scout, planner, scout, prover, auditor,
audit-judge, and problem-supervisor.

### 9.0 The Route-D sequence

```
[per sub-target, one at a time, in triage's order (§2)]
surveyor
  → [discovery — ONLY if the book does not state F (§9.1; rare):
       witness-constructor (examples exposing the pattern)
       + [research-scout, §2c — the one pre-planner dispatch, since F must exist
          before the statement can be written]
       → a candidate F, advisory]
  → statement-smith (writes the iff ∀ X, P X ↔ F X; F faithful, §9.2 — and the commit that
     registers F FREEZES it, its sha written into the row in the immediately following
     commit by the same smith, both halves of one change, §9.2)
  → [witness-constructor probe (§2b)]
  → planner (splits the iff into two Route-A plans, §9.3)
  → [research-scout, §2c — if the tag is `Moderately difficult` / `Difficult`; when discovery
     already ran it above, this is a *fresh request* for what discovery did not need:
     the paper's impossibility / uniqueness technique for the hard direction (§9.3)]
  → [two Route-A lines, one per direction, run one at a time (red line 15)]
       easy direction F → P:  scout → prover
       hard direction P → F:  scout → prover      (the impossibility argument; the weight)
[once, after the last sub-target's route work — the problem's one gate (§3.1 Step A7)]
auditor (full — every sub-target of the problem, by name; on this one both directions, F's
     provenance transcription, the correspondence-or-separation artifact, the four presences
     and the freeze diff — no verdict) → audit-judge
  → reviewer → problem-supervisor (terminal gate (c), §3.2) → DONE
```

Each direction is an ordinary Route A and carries its **own** §2.10 three-attempt cap; if
the hard direction exhausts them, §9.4's partial characterization is the honest output.
**The two directions run serially, never in parallel** — a Route-D item is one item, and
red line 15 forbids fan-out within it.

### 9.1 Getting the characterizing form `F`
- **The book usually gives `F`** — these are distilled research results (Arrow, and the
  paper-attributed "characterize the … rules" problems). Then the **extractor** extracts
  the full iff `P ↔ F` from the book, `F` and all; **no discovery is needed**, and the item
  is simply a hard Route A of that iff.
- **If the book does not state `F`** (rare), a bounded **discovery** runs first, reusing
  existing workers: the **witness-constructor** builds examples satisfying `P` to expose
  their common pattern; when the tag is `Moderately difficult` / `Difficult` the
  **research-scout** (§2c) fetches the paper's `F` (or hunts the literature for candidate
  forms when the book names none) — **this is the one dispatch that
  precedes the planner**, because `F` must be in hand before the iff can be written at all
  (§2c, the stated exception). A candidate `F` is conjectured from that evidence.
  Discovery is **advisory** — it only *proposes* `F`; the statement-smith and the audit
  gate check its faithfulness (§9.2). **A discovered `F` is never presented as the book's
  answer** — it ships under `OUR-ANSWER`'s open declaration (`CLAUDE.md` §2.8), and it
  reaches `DONE` on the pipeline's verdict like any other item (owner ruling 2026-07-27). Discovery runs to the same **three attempts** as any other stage
  (§2.10 — the pipeline's only budget); if no `F` is found by the third, the item is
  escalated with the **partial characterization** gathered (§9.4).

### 9.2 `F`'s faithfulness — the authored-deliverable rule
A characterize problem has **two** faithfulness surfaces, not one: (i) the conditions `P`
(as always), and (ii) **the answer `F`**. The four-box rule classifies *hypotheses*, so `F`
— a conclusion component — is classified by its own **authored-deliverable rule** (`CLAUDE.md` §2.8,
owner ruling 2026-07-27; spec in `ledger/book-reference/_format.md`). The essentials, which
that rule owns and this manual only points to:

- `F` is rowed in the entry's table under the fixed sentinel `— (answer form F) —`, and
  **boxes 2 and 3 are closed to it**: LEAN-ONLY on an answer form is laundering's filing
  variant, and BOOK-ISSUE is a falsity claim about a *printed* sentence, which a book-silent
  `F` does not have.
- **The book prints the answer form** → **FAITHFUL by correspondence, never by citation**:
  the audit gate holds a compiling `F_book ↔ F_Lean`, or a compiling separating witness.
  **A reshaped `F` is the characterize-form of laundering** (§2.5) and is DRIFT.
- **The book prints only the question** — or, on any route, **only an instruction to supply
  the object and no content for it** (`OWNER RULING 2026-09-17`) → **`OUR-ANSWER`**, under
  the open declaration — the printed question or instruction quoted verbatim in the Book
  cell, and the canonical sentence for that shape
  character-for-character in the row's Reason, the registering declaration's docstring, and
  the `STATUS.md` note. **Such an item reaches `DONE` on the pipeline's own verdict** (audit gate → reviewer
  → problem-supervisor), with **no per-item owner election**.
- **`F` is frozen at the commit that registers it** — the statement-smith's own commit — and
  the row records `FROZEN <sha>` of that commit, helpers named (`CLAUDE.md` §2.10, *The
  per-problem audit gate*, owner ruling 2026-09-02: the anchor moved when the statement-only
  early pass folded into the problem's one gate, §3.1 Step A3). **The sha is written in the
  immediately following commit, by the same statement-smith, as the closing half of the same
  change:** a row cannot carry its own commit's sha, so the smith commits the registration,
  reads that commit's sha, writes `FROZEN <sha>` into the row, and commits that. **The change
  is not finished until both commits land** — which is what `ledger/book-reference/_format.md`'s
  iron law **No unfrozen `F`** already says — and it is **not**
  a placeholder (the durable-prose contract's rule 3): nothing is written about a value that
  does not yet exist. **Not retroactive** — a row already carrying `FROZEN <sha>` under the old
  early-pass anchor stands exactly as written, and re-anchoring it is not owed. Everything else
  about the
  freeze is unchanged: changing `F` after a prover has been **dispatched** on either direction
  is DRIFT
  whatever the new `F`'s merits, and escalates to the **owner** (`workflow.md` §5 case 3b).
  An ordinary `BLOCKED` **is** a dispatch. This is the control that stops "could not prove
  it, so re-cut the answer"; §9.4's honest partial characterization is the legitimate exit.

The **statement-smith** writes the row, its declaration and its freeze line; the
**audit-judge** computes its status; the **problem-supervisor** renders no status on `F` —
its lane is the solver's-eye check (§3.2).

### 9.3 The iff = two Route A's (the hard direction is the point)
The statement-smith writes `∀ X, P X ↔ F X`; the planner splits it into two Route-A proofs:
- **Easy direction `F → P`:** every object of the form `F` satisfies the conditions —
  usually a direct check (ordinary Route A).
- **Hard direction `P → F`:** *only* objects of form `F` satisfy the conditions — the
  "nothing else works" **uniqueness / impossibility** argument (the Arrow shape). This
  carries the weight, and is where **Difficult** firepower (LaTeX scratch, the source
  paper's technique) goes.
Each direction is an ordinary Route A; the audit gate and problem-supervisor accept them
exactly as for any proof (nothing about the iff relaxes their bar).

### 9.4 Partial characterization — the honest output
If the full iff cannot be closed within a direction's three attempts (§2.10, §9.0), do
**not** fake it. The problem-supervisor may
certify a **partial characterization** — `P ↔ F` proven *under an extra condition*, or one
direction only, or `F` characterizing a sub-class — recorded `UNDECIDED` (§6) with the
partial map, and **escalated to the owner**. As on Route C, an honest partial result is a
first-class outcome, **never** a faked `DONE`, and never rescued by reshaping `F` (§9.2).

Route D is the pipeline's capstone: it fuses discovery (§9.1), construction (the
witness-constructor), proof (two Route A's), and the distinctive impossibility argument
(§9.3) — the closest the pipeline comes to producing a publishable characterization, and the
tier where the paper-attributed hardest problems live.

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

## 10. Running a problem set in parallel mode

Several **units** may run at once — a unit is a **lecture** or a **problem set** — each in
its own git worktree, under a fleet coordinator. That coordination layer is
`notes/parallel-workflow.md`; it **sits on top of this manual and overrides nothing in
it**. This section says only what a problem set's participation in it amounts to; the
coordinator's side is §4a there.

### 10.1 One problem set = one track; one problem = one `problem-set-orchestrator`

- **The manager kind is fixed by the unit kind, mechanically.** A problem set's problems
  are owned by **`problem-set-orchestrator`s**
  (`.claude/agents/problem-set-orchestrator.md`), which run **this manual**. A lecture is
  owned by a `lecture-orchestrator`, which runs
  `workflow.md`. **Neither kind ever runs the other's unit** (`CLAUDE.md` red line 15): a
  lecture-orchestrator pointed at a problem set would run the **claim** pipeline —
  no problem-triage, no route typing, no terminal problem-supervisor — and the omission
  would not announce itself, because the output would still build and still look like a
  finished item. A manager handed the wrong unit kind **stops and reports up**.
- **The manager's scope is one big problem (owner policy 2026-07-20).** Each problem is
  run by its **own, fresh `problem-set-orchestrator`**, dispatched by the coordinator at
  the problem's start and **retired at the problem's committed-clean boundary** (every
  sub-target at its final state, every supervisor verdict in, the problem's bookkeeping
  commit made — `notes/parallel-workflow.md` §4a / §11.4). The set's problems run through
  a **succession** of such managers, in the catalogue's order, **at most one alive at a
  time** in the set's worktree; a run advancing only one **sub-part** (a pilot) is still
  scoped to its whole problem, and a session resumed mid-problem gets a fresh manager for
  the same problem. Why: a set-scoped manager's context accumulates every problem's
  history and loop-backs — overload breeds mistakes and every wake-up re-pays that
  history; the manager is a pure router, so a fresh instance rebuilds all it needs from
  disk (`STATUS.md`, the ledgers, the commits) and loses nothing.
- **Read-only vs. writing.** Unlike the retrospective review's lines (`CLAUDE.md` §6.8),
  a problem-set track **writes** — Lean, `book-reference/ProblemSetN.md`,
  `audit-log/ProblemSetN.md`. So it takes a **worktree**: branch `problemset/N` in
  `../rubinstein-wt-PSN`, created by `tools/wt_add.sh PSN`
  (`notes/parallel-workflow.md` §3). The worktree, branch, and merge unit stay the
  **set** — the successive per-problem managers share them serially. Physical separation
  on disk — not "different subagents" — is what keeps two tracks from clobbering one
  file.
- **Everything in this manual is unchanged inside the track.** The front-end (§2), the
  four routes (§3 / §7 / §8 / §9), the difficulty dial (§5), the loop-backs (§4), the
  three terminal stages (§3.2), and the recording rules (§6) apply verbatim. Parallel
  mode changes the track's *scope and location*, never its pipeline.

### 10.2 The track's shape — one problem, one sub-target, and never two-wave

A problem-set track advances **one problem at a time — each problem under its own fresh
manager (§10.1)** — and within a problem **one sub-target at a time** in triage's
returned order (§2). This is its **only** shape.

**The two-wave phase ordering (`workflow.md` §2b) is a LECTURE-only shape and never runs
on a problem set** (`CLAUDE.md` red line 15). This is not a preference — it is
structurally impossible here, for four independent reasons, each already fixed by this
manual:

1. **Route C has no Wave-1 statement to land.** §8.1: the direction is unknown, so **the
   registered statement is not fixed until the truth is decided** — only the resolved
   direction is registered, *after* the referee's verdict (§8.5). Wave 1 is defined as
   "every item lands as a named top-level theorem with a `sorry` body (`STATED`)"; a
   DECIDE sub-target cannot satisfy that until the *proving* engine has run.
2. **Route D discovery precedes the statement.** §9.1: when the book does not state the
   characterizing form `F`, the witness-constructor and research-scout must run **before**
   the iff `∀ X, P X ↔ F X` can be written at all — Wave-2-shaped work that Wave 1 would
   have to contain.
3. **The gate two-wave exists for is already carried, per problem.** Two-wave's whole
   point is the owner's **Wave-1 review checkpoint** between the waves — the whole-unit
   form of gate (a) (`workflow.md` §2b). On this pipeline gate (a) is carried by the
   **statement-only checks folded into the problem's one audit gate** (§3.2 / Step A7;
   `CLAUDE.md` §2.10, *The per-problem audit gate*, owner ruling 2026-09-02), run **per
   problem** — a finer grain than a whole-set wave ever could be.
4. **The worklist does not exist until triage has run.** §2 F2: a problem's sub-targets
   are cut and typed by **problem-triage**, per problem. "State every item first" has no
   referent before that — and triage runs inside the track, per problem, not at
   catalogue time.

A run banner naming two-wave for a problem set is an **error**: the track reports it up
and does not interpret it.

### 10.3 What crosses the track boundary

- **Up to the coordinator (reports, never decisions):** per-problem and per-sub-target
  status (the coordinator owns `STATUS.md` — **one row per problem**, §6); any `BLOCKED`
  surviving three attempts, with the prover's reason **verbatim**; a **`BOOK-ISSUE`**;
  an **`UNDECIDED`**; a cross-unit dependency; a checkpoint the banner has not waived;
  and "**problem** complete" — the manager's own problem at its final states, its
  supervisor verdicts in, `lake build` green in the worktree, zero `sorry` — so the
  coordinator can make the problem's bookkeeping commit, retire this manager, and
  dispatch the next problem's fresh one. **Set completion is the coordinator's mechanical roll-up** (every
  catalogued problem at a final state), on which it merges and triggers the
  **playbook-curator** on `main` (§6, `workflow.md` §6a). The track never merges and
  never dispatches the curator.
- **Down from the coordinator (logistics only):** which **problem** the manager owns
  (its set and number — §10.1), the absolute
  worktree path, the session-lock path, and the **catalogue verbatim** — the ordered
  problem list, the manager's own problem identified, with each problem's **printed
  difficulty tag** and any **source-paper
  citation** (the tag mechanically decides the research-scout, §2c, and sets the
  firepower, §5; the citation, when present, gives that scout the paper to fetch).
  **Never** a route, a mode, a difficulty appraisal, or any mathematics
  (`CLAUDE.md` §2.9, `notes/parallel-workflow.md` §1 / §4a).
- **Ledger slices stay per-unit, so tracks never collide:** the statement-smith writes
  `book-reference/ProblemSetN.md`; the **auditor**, the **audit-judge**, the
  **problem-supervisor**, and the **reviewer** (its `CLOSE-OUT-VERIFICATION` entry, §6)
  each append **their own entry type** to
  `audit-log/ProblemSetN.md` (§6) — four authors, one file, serialized by the track's
  own one-sub-target-at-a-time rule, and **none ever edits another's entry**. The
  coordinator merges the files whole and edits none.
- **`BOOK-ISSUE` / `UNDECIDED` reach the owner whatever the banner waives.** They are
  legitimate final states, never `DONE`, and the coordinator neither promotes them nor
  buys the track a fourth attempt (§4.2, §6, `notes/parallel-workflow.md` §5 / §7).
  **For a `BOOK-ISSUE` that reporting is now a *record*, not a request** (`OWNER RULING
  2026-08-10`, `ledger/STATUS.md`; §4.2 Step 2(i), §6): the printed sentence is never
  amended, so the state is **terminal and finished** — nothing is pending, and a run
  ending with `BOOK-ISSUE` items outstanding is **complete**. The two-entry discipline,
  box 3's earned-by-compiling-counterexample requirement, the audit gate's ownership of
  that verdict, and the ban on rescuing hypotheses are all **unchanged**; `UNDECIDED` is
  untouched by the ruling and still genuinely escalates.

### 10.4 The pull-in hand-off (a lecture track needs one of our problems)

A **lecture** item may genuinely depend on an **earlier** problem-set item
(`workflow.md` §2c). The lecture-orchestrator **never runs that problem itself** — it is
not its unit and this is not its manual (red line 15). Instead the coordinator drives a
**serial hand-off inside the lecture's own worktree**: the lecture track **parks**; **one
`problem-set-orchestrator`, scoped to exactly that one problem** (its standard scope,
§10.1), runs it through this manual in full (front-end → route → auditor → audit-judge
→ reviewer → problem-supervisor);
on the terminal verdict the lecture track **un-parks** and resumes. The two managers are never
active in that worktree at once. Exactly **one problem**, never a whole set, and never a
`sorry`-debt shortcut. If the pulled-in problem ends `BOOK-ISSUE` / `UNDECIDED` rather
than `DONE`, the dependency is **unmet**: it escalates to the owner and the blocked
lecture item stays blocked (`notes/parallel-workflow.md` §7).
