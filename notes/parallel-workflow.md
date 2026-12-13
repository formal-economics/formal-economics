# Parallel workflow — the fleet coordinator's operating manual

This is the operating manual for **parallel mode**, in which several **units** are
formalized **at the same time**, each in its own git worktree. A **unit** is a
**lecture** or a **problem set**. It is a companion to `notes/workflow.md` and
`notes/problem-workflow.md` (the two sequential operating manuals) and is authored as a
policy document under the owner's explicit direction.

> **This file sits on top of the constitution and the sequential manuals; it overrides
> neither.** `CLAUDE.md` (the constitution) binds **every track in full**. A track's
> **pipeline manual is fixed by its unit kind**: a **lecture** track runs
> `notes/workflow.md` (the pipeline, handoff rule, checkpoints, loop-backs); a
> **problem-set** track runs `notes/problem-workflow.md` (the problem front-end, the
> A/B/C/D routes, the difficulty dial, the terminal problem-supervisor), which itself
> sits on `workflow.md`'s shared spine. Parallel mode only adds a coordination layer
> that runs several tracks concurrently and merges their results. **It removes no
> discipline and no gate.** Where anything here seems to conflict with `CLAUDE.md`, the
> constitution wins.

> **One unit kind, one manager, one manual — never crossed** (`CLAUDE.md` red line 15).
> A **`lecture-orchestrator`** owns a lecture; a **`problem-set-orchestrator`** owns
> **one big problem** of a problem set (one fresh manager per problem — §4a). Handing
> either the other's unit makes it run the **wrong pipeline** —
> silently, and with plausible-looking output — so a manager handed the wrong unit kind
> **stops and reports up**. The problem-set track's specifics are consolidated in
> **§4a**.

> **Retrospective rigor-review runs its own lines.** The re-verification of already-`DONE`
> items uses one `recheck-orchestrator` per lecture (a line), governed by
> `notes/retrospective-review-runbook.md` + `notes/retrospective-review-proposal.md`
> (`CLAUDE.md` §6.8). Its checking phase is read-only, so lines run concurrently without
> worktrees; only a confirmed-defect **repair** takes a worktree and obeys this file's
> one-item-at-a-time rule.

> **CAMPAIGN BANNER — PS-completion, live from 2026-08-20 (`OWNER RULING 2026-08-20`).**
> While this campaign runs, **several sessions are live at once**. A campaign session is a **fleet coordinator with one or
> two problem-set tracks**, named in its own launch prompt; it owns those sets and no others,
> and it **never writes `main`** (merging is a separate later session). This file stays its
> primary manual, with `notes/ps-campaign-runbook.md` as the operator layer on top. Two
> amendments this campaign makes here are stated where they bite: the **per-checkout session
> lock** (§11.1 — a global single-coordinator lock would deadlock honest sessions against each
> other) and the **standing gate waiver + escalation panel** (§5).

## 0. Two modes, and when to use each

- **Sequential mode** (`workflow.md` for a lecture, `problem-workflow.md` for a problem
  set) — the default. One orchestrator, one item at a time, in the main checkout. Use it
  for a single unit, or whenever parallel overhead is not worth it.
- **Campaign session mode** (`notes/ps-campaign-runbook.md`, live 2026-08-20) — parallel mode
  bounded to the sets one session was given: a coordinator with **one or two** problem-set
  tracks, each in its own worktree, no `main` writes, merging deferred to a separate session.
  Several such sessions run concurrently on disjoint sets. Use it while the PS-completion
  campaign is live.
- **Parallel mode** (this file) — several **units** advanced concurrently, one git
  worktree per unit. Use it to raise throughput once more than one unit is ready to run
  **independently** (see §4, Phase 1).

Parallel mode is a strict superset of the discipline in sequential mode: each track *is*
its unit's sequential pipeline, unchanged.

## 1. Topology and the coordination roles

```
        fleet coordinator  (the main agent — a pure router)
        ├── worktree ../rubinstein-wt-L03  ─ lecture-orchestrator      ─ [8 workers, per item]
        ├── worktree ../rubinstein-wt-L04  ─ lecture-orchestrator      ─ [8 workers, per item]
        └── worktree ../rubinstein-wt-PS3  ─ problem-set-orchestrator  ─ [8 workers + the 4
                                                                          problem workers;
                                                                          route work per
                                                                          sub-target, the
                                                                          audit gate and
                                                                          reviewer once per
                                                                          problem — §4a]

new roles vs. sequential mode:  fleet coordinator (1)
                                + lecture-orchestrator (one per active lecture)
                                + problem-set-orchestrator (one per active problem —
                                    fresh per big problem, serially within the set's track)
new workers:                    0   — the 9 workers, and the 4 problem-pipeline workers,
                                    are unchanged and unit-agnostic
```

- **Fleet coordinator** — the **main agent** in parallel mode. Governed by `CLAUDE.md` +
  **this file** (its primary manual) + `workflow.md` / `problem-workflow.md` (the
  pipelines its tracks run). It has no role file of its own (like the sequential
  orchestrator). Its whole job is *coordination*: catalogue, spin up and monitor
  worktrees, relay checkpoints to the owner, merge completed branches, keep `STATUS.md` /
  `blocked.md`. It writes **no** mathematics and makes **no** mathematical / faithfulness
  / scoping judgment.
- **Lecture-orchestrator** — a dispatched subagent (`.claude/agents/lecture-orchestrator.md`)
  that owns **one lecture in one worktree** and runs `workflow.md`'s standard pipeline on
  that lecture's items.
- **Problem-set-orchestrator** — a dispatched subagent
  (`.claude/agents/problem-set-orchestrator.md`) scoped to **one big problem** (owner
  policy 2026-07-20): it runs `problem-workflow.md`'s problem pipeline on exactly **one
  problem** of its problem set — one sub-target at a time — inside the **set's**
  worktree, then reports up and **retires**. A problem-set track is staffed by a
  **succession** of these managers, one fresh instance per problem, at most one alive at
  a time (§4a).

Both unit-orchestrators are orchestrators scoped to one unit and **inherit every
orchestrator rule verbatim**. **Their units are not interchangeable** (`CLAUDE.md` red
line 15): the coordinator picks the manager **by the unit kind**, mechanically, and a
manager handed the wrong kind stops and reports up.

**The iron rule binds all three, doubled.** Everything `workflow.md` §1 and `CLAUDE.md`
§2.9 / §7.9–§7.11 forbid the orchestrator — injecting a proof, a proof sketch, a
"suggested route", a signature, a design or faithfulness / scoping judgment;
paraphrasing a handoff — is forbidden to the fleet coordinator **and** to each
unit-orchestrator. The coordinator additionally must not inject content into a
unit-orchestrator's brief: it passes only which unit (on a problem-set track, which
**problem** of it — §4a), the worktree path, the catalogue
**verbatim**, the session-lock path, and pointers to the rules. On a problem-set track
this bites in two extra places: the coordinator never assigns a **route / mode** (that is
**problem-triage**'s factual determination, `problem-workflow.md` §2a) and never appraises
**difficulty** (that is the **book's printed tag**, transcribed by the extractor, §5
there).

## 2. What is parallel, what stays serial — the isolation model

The parallel unit is a **lecture** or a **problem set** (distinct files, distinct
concepts). Within a unit, work stays **serial** (one item at a time — `CLAUDE.md` §2 —
because items share a file and a dependency chain; on a problem-set track the serial
grain is one **problem** at a time and, within it, one **sub-target** at a time,
`problem-workflow.md` §2). Four independent mechanisms keep concurrent tracks from
interfering:

| Interference to prevent | What prevents it |
|---|---|
| Thinking / memory cross-contamination | each worker runs in a **fresh, isolated context** (a separate subagent instance) |
| Two units editing the same `.lean` file | **different worktrees = different directories on disk** — the load-bearing guarantee, *not* "different subagents" |
| A unit colliding with itself | within a unit, **one item at a time**, serial pipeline (`CLAUDE.md` §2; a problem set: one problem, one sub-target at a time) |
| Shared ledgers (`STATUS.md`, `audit-log.md`, …) clashing | the **fleet coordinator serializes** all shared-file writes and merges (§6) |

The crucial point, stated once: **what stops two provers from clobbering one file is
that they work in two different directories, not that they are two different agents.**
Two agents pointed at the same directory would still collide; one worker pointed at an
isolated worktree cannot.

**A lecture and its own problem set are two different units** and, if both are active,
two different tracks in two different worktrees — never one manager doing both (red line
15). They are rarely independent, though: the default run order (`workflow.md` §2c) puts
a lecture's body **before** its problem set, so they normally belong to **different
waves** (§4, Phase 1) rather than running side by side. That ordering call is the
**owner's**, never the coordinator's.

## 3. The worktree mechanism

- **One worktree per active unit**, branched off `main`, named by the **unit id**:

  | Unit | Unit id | Branch | Worktree | Create / remove |
  |---|---|---|---|---|
  | Lecture NN | `LNN` (bare `NN` also accepted) | `lecture/NN` | `../rubinstein-wt-LNN` | `tools/wt_add.sh L04` · `tools/wt_remove.sh L04` |
  | Problem Set N | `PSN` | `problemset/N` | `../rubinstein-wt-PSN` | `tools/wt_add.sh PS3` · `tools/wt_remove.sh PS3` |

  The tools take the **unit id** and derive the branch and path from it, so the two kinds
  can never collide on disk or on a branch name. Bare `NN` stays valid for a lecture
  (backward compatibility with earlier runs); there is **no** bare form for a problem set
  — a problem set is always `PSN`.
- **A problem-set worktree is per set, not per problem.** The successive per-problem
  `problem-set-orchestrator`s of one set (§4a) all work in the set's **one** worktree,
  on its one branch, **serially** — the worktree, branch, and merge unit stay the
  **problem set**; only the manager's scope is per problem.
- **Shared Mathlib cache.** `.lake/packages` (~7 GB, identical across worktrees at the
  same Mathlib rev) is **symlinked** from the main checkout, so a new track does **not**
  re-download or recompile Mathlib. Each worktree keeps its **own** `.lake/build` for
  our small Rubinstein library. (The symlinked cache is read-only in practice; if a
  build ever tries to *write* into it, stop and flag it — that would couple the tracks.)
- **The gitignored book PDF** (`book/rubinstein.pdf`) is symlinked into each worktree
  by `wt_add.sh`, because a fresh worktree lacks it and the extractor / statement-smith
  need it.
- **Absolute paths enforce isolation.** Every worker a unit-orchestrator dispatches
  is handed **absolute paths into its worktree**, and every `lake build` runs inside
  that worktree. Isolation is thus enforced by the paths + physically separate
  directories, independent of any harness behaviour.

## 4. The coordination cycle (the fleet coordinator's loop)

**Phase 0 — Catalogue (prerequisite; safe; needs no worktree).**
For each un-catalogued unit, dispatch the **extractor in catalogue mode** (read-only) —
the mode is fixed by the unit kind, and both return facts read off the page:
- **a lecture** → its title + ordered item list (Definition / Claim / Lemma / Theorem) +
  page numbers + **cross-lecture dependencies**;
- **a problem set** → its ordered problem list + page numbers + each problem's
  **printed difficulty tag, transcribed verbatim** + any **source-paper citation** on its
  own line + reported dependencies (`.claude/agents/extractor.md`). The tag and the
  citation are load-bearing logistics downstream: the tag decides **mechanically**
  whether a **research-scout** is dispatched (`problem-workflow.md` §2c) and sets the
  firepower profile (§5 there); the citation, when present, gives that scout the paper
  to fetch. The coordinator relays both **verbatim** and **appraises neither**.

These runs are read-only and embarrassingly parallel. The coordinator records the items
as `TODO` rows in `STATUS.md` (a problem set: **one row per problem** —
`problem-workflow.md` §6). The coordinator **does not judge dependencies** — the
extractor reports them; the owner confirms them. **Cataloguing is not triage:** a
problem's sub-targets are cut and typed by **problem-triage**, per problem, inside the
track (§4a) — never at catalogue time, and never by the coordinator.

**Phase 1 — Wave selection (the OWNER's judgment, never the coordinator's).**
From the dependency DAG, the **owner** selects a *wave*: a set of **units** that do
**not** depend on one another's **unmerged** output (e.g. units that build only on
already-merged material). A wave may mix lectures and problem sets. Choosing the wave —
including whether a lecture and its own problem set may run side by side, against the
default "lecture body first" order (`workflow.md` §2c) — is a scoping / mathematical
judgment and is **forbidden to the coordinator** (`CLAUDE.md` §7.10). The coordinator
only presents the DAG (relayed **verbatim** from the extractor) and asks the owner to
choose.

**Phase 2 — Spin up.**
For each unit in the wave: run `tools/wt_add.sh <unit-id>` (§3), then dispatch **one**
unit-orchestrator — **the manager is fixed by the unit kind, mechanically, never a
choice**:

| Unit | Manager | Its operating manual |
|---|---|---|
| a **lecture** | `lecture-orchestrator` | `notes/workflow.md` |
| a **problem set** | `problem-set-orchestrator` | `notes/problem-workflow.md` |

Its brief contains **only**: which unit (on a problem-set track, **which problem** of it
— §4a), the absolute worktree path, that unit's catalogue (**verbatim** — for a problem
set, the tags and citations included, the manager's own problem identified), the
**absolute path of the session lock** (§11.1), and pointers to `CLAUDE.md` / its
operating manual / `parallel-workflow.md` / its role file. **Nothing mathematical** — and
on a problem-set track, no route, no mode, and no difficulty appraisal (§1).

**On a problem-set track the dispatch is per problem** (§4a): Phase 2 dispatches the
`problem-set-orchestrator` for the set's **first** problem only; each subsequent problem
gets its own **fresh** orchestrator, dispatched at the previous problem's
committed-clean boundary, in the catalogue's order (the book's printed order unless the
owner directs otherwise — the coordinator sequences mechanically and judges nothing).

**Phase 3 — Run (concurrent).**
Each unit-orchestrator runs **its unit's** pipeline on its items, pausing at the
mandatory human checkpoints. Tracks run concurrently (dispatch the unit-orchestrators in
the background). The **three checkpoints always route to the single human owner** (§5),
relayed by the coordinator **verbatim**.

*One item at a time, within each track.* A track **never** fans out many items or many
workers at once — the only parallelism is the *tracks themselves* (one manager per unit
at a time; on a problem-set track a succession of per-problem managers, still exactly
one alive at a time). Items are done in dependency order; the audit gate fails any cycle or use of a later
result (§6, `CLAUDE.md` §3.3).

- **A lecture track** (`workflow.md` §2/§2a/§2b) advances **its own** lecture **one item
  at a time** through the full pipeline (extractor → surveyor → statement-smith →
  planner → scout → prover → auditor → audit-judge → reviewer), confirming one before the next. It runs
  in one of **two authorised shapes** — **item-by-item**, or the **two-wave phase
  ordering** (`workflow.md` §2b, `CLAUDE.md` red line 15: Wave 1 states every item, then,
  after the owner's **Wave-1 review checkpoint** over the complete set of statements,
  Wave 2 proves every item; both waves in book-dependency order and both **strictly
  serial**). Which shape a run uses is the **owner's** choice, recorded in the run banner
  in `STATUS.md` — never the coordinator's or a track's.
- **A problem-set track** (`problem-workflow.md`, and §4a below) advances **one problem
  at a time — each problem under its own fresh `problem-set-orchestrator` (§4a)** — and,
  within a problem, **one sub-target at a time** in triage's returned order. It has
  **exactly one shape**: **two-wave never applies to it** (`CLAUDE.md` red
  line 15 — Route C does not fix its registered statement until the truth is decided,
  Route D discovery precedes the statement, and the worklist does not exist until triage
  has cut each problem). There is no shape choice to record in the banner, and a banner
  naming two-wave for a problem set is an **error the track reports up**, never
  interprets. **The per-sub-target grain is the route work; the audit gate's unit is the
  whole problem** (`CLAUDE.md` §2.10, *The per-problem audit gate*, owner ruling
  2026-09-02) — see §4a.

A reported dependency on an **earlier problem-set** item follows the pull-in rule
(`workflow.md` §2c) via the coordinator (§7).

**Phase 4 — Merge (coordinator only; strictly serial).**
When a unit completes, the coordinator merges — **one branch at a time**. A lecture is
complete when its `lecture-orchestrator` reports it so; a problem set is complete when
its **last** problem's orchestrator has reported and the catalogue shows **every**
problem at a final state — a **mechanical roll-up** the coordinator reads off
`STATUS.md` / the catalogue, never a judgment. What "complete" means is the unit's own
definition below, **re-verified by the authoritative build** — never taken on a
track's word:
- **a lecture** — every item reviewer-approved, `lake build` green in its worktree, zero
  `sorry`;
- **a problem set** — every problem's every formalizable sub-target at `DONE` /
  `N/A`-with-a-real-reason / `BOOK-ISSUE` / `UNDECIDED`, **every one carrying the
  problem-supervisor's terminal verdict**, `lake build` green in its worktree, zero
  `sorry` (`problem-workflow.md` §6). A `BOOK-ISSUE` or `UNDECIDED` is a **legitimate
  final state that still awaits the owner's ruling** — the coordinator merges the honest
  record and escalates the ruling; it **never** promotes either to `DONE`.
  **STANDING ANSWER, for `BOOK-ISSUE` only** (`OWNER RULING 2026-08-10`,
  `ledger/STATUS.md`; `CLAUDE.md` §2.8): the printed sentence is **never** amended, so a
  `BOOK-ISSUE` awaits **nothing** — it is a **terminal, finished** state, the coordinator
  merges the honest record with no ruling to escalate, and **a unit (or a run) that ends
  with `BOOK-ISSUE` items outstanding is COMPLETE**, not unfinished. `UNDECIDED` is
  untouched and does still await the owner. **Unchanged by the ruling:** the two-entry
  discipline (an orphan `BOOK-ISSUE` is still a defect), box 3 still **earned** by a
  compiling counterexample, the **audit gate** still owning that verdict, and **no**
  licence to add a hypothesis to rescue a false statement.

**Step 0 — the unit boundary: the close-out and the `OBSERVATIONS` read. Neither is a gate
round** (`CLAUDE.md` §2.10, *The one-round gate*; `workflow.md` §6b, `problem-workflow.md`
§3.3 / §6). Both are run **inside the unit's worktree by the unit-orchestrator** — for a
lecture at the **lecture-complete / merge gate**, for a problem set at each problem's
**problem-supervisor `TERMINAL` boundary** — never by the coordinator, which dispatches
nothing on either and appraises neither (`CLAUDE.md` §2.9, red 11):

- **The `RECORDED-ITEMS` close-out is a write, then a VERIFICATION — never an audit** (Rule
  2). It owes **no auditor dispatch and no audit-judge dispatch**: one brief per owning stage
  named in the `RECORDED-ITEMS` field, then **one reviewer** running the five-command
  **close-out verification**, recorded as the reviewer's own **`CLOSE-OUT-VERIFICATION`**
  entry in the unit's `ledger/audit-log/` slice. **A batch closes exactly once**, and a
  failure of command **3, 4 or 5** is re-dispatched **once** to the same owning writer — no
  gate, no panel; a failure of **1 or 2** escalates (§5's addressee). A unit does not merge
  with a batch still open: every row's `(records open: n)` suffix must be gone (§5 (b)).
- **The `OBSERVATIONS` read happens once, off the critical path** (Rule 1). The
  `OBSERVATIONS` lines accumulated across the unit's gate entries — things wrong **outside**
  the item's auditable corpus (A)–(E), which **route nothing and block nothing** — are read
  **once** at this boundary, and **at most one brief per owning file** is dispatched, to that
  file's own writer per `workflow.md` §7's lane matrix. **Merge is never held for one**, and
  none of these briefs is a gate round. An `OBSERVATION` naming a **governing document**
  (`CLAUDE.md`, `notes/*`, `.claude/agents/*`, `_format.md`) is reported up to the owner /
  the panel, since no worker owns those files.

1. `git merge <branch>` into `main` (`lecture/NN` or `problemset/N`, §3);
2. resolve only mechanical shared-file conflicts per §6 (never editing mathematical
   substance);
3. run the **authoritative `lake build` on `main`** — the neutral acceptance gate;
4. update `STATUS.md`;
5. **playbook retrospective (on `main`, serialized).** The merged unit is now a
   *completed unit*, so the coordinator dispatches **one** `playbook-curator` on `main`
   for that unit (`workflow.md` §6a) — logistics only (which lecture / problem set, its
   file paths), **nothing distilled** (`CLAUDE.md` §2.9); the curator writes
   `notes/proof-playbook.md` and, for the objects a problem set produced,
   `notes/construction-library.md` (`CLAUDE.md` §6.7). **On `main`, not in a worktree,
   and one at a time**: because both are single *curated* files (stable numbering, dedup,
   a cap), two concurrent curators would clash — so unlike the per-unit audit-log /
   book-reference slices, this distillation is **serialized through `main` after merge**,
   like `Basic.lean` (§6). *(A unit that ends with an open `BOOK-ISSUE` / `UNDECIDED` is
   not "every item ✅", so its curator run waits on the owner's ruling — the curator draws
   only on confirmed derivations, `CLAUDE.md` §6.7.)*
   *(**Standing answer for the `BOOK-ISSUE` half** — `OWNER RULING 2026-08-10`,
   `ledger/STATUS.md`: the printed sentence is never amended, so a `BOOK-ISSUE` is
   **terminal** and there is no ruling left to wait on — such a unit is not held
   incomplete on that ground and its curator run is not held up by it.)*
   *(**Standing answer for the not-established half** — `OWNER RULING 2026-11-02`,
   `ledger/STATUS.md`: an item left standing on a named `sorry` or an `UNDECIDED`, once its
   attempts are spent or the owner has stopped it, is at the end of its pipeline, so it no
   longer holds the unit incomplete either (`workflow.md` §6a). Either way the curator still
   draws only on **confirmed** derivations, so neither a `BOOK-ISSUE` item's nor a standing
   item's own content is distilled.)*
6. `tools/wt_remove.sh <unit-id>` and delete the merged branch.
Only then merge the next completed unit. Never merge two branches "at once".

**Phase 5 — Repeat.** With `main` advanced, previously-blocked dependents may now be
independent; the owner selects the next wave (Phase 1).

## 4a. The problem-set track — what differs from a lecture track

Everything in §1–§4 applies to a problem-set track unchanged **except** the points
below. This section is the single consolidated statement of the difference; it adds no
rule that `problem-workflow.md` does not already own, and where the two seem to differ,
**`problem-workflow.md` wins** (it is that track's operating manual).

| | Lecture track | Problem-set track |
|---|---|---|
| **Manager** | `lecture-orchestrator` (one per lecture) | `problem-set-orchestrator` — **one fresh per big problem**, retiring at the problem's boundary (a succession per set; at most one alive at a time) |
| **Operating manual** | `notes/workflow.md` | `notes/problem-workflow.md` (on `workflow.md`'s spine) |
| **Unit id / branch / worktree** | `LNN` · `lecture/NN` · `../rubinstein-wt-LNN` | `PSN` · `problemset/N` · `../rubinstein-wt-PSN` |
| **Catalogue (Phase 0)** | title + ordered items + pages + deps | ordered problems + pages + **printed difficulty tag** + **source-paper citation** + deps |
| **Workers** | the 9 | the 9 **+ problem-triage, witness-constructor, research-scout, problem-supervisor** |
| **Run shape** | item-by-item **or** two-wave (owner's, in the banner) | **one problem at a time, one sub-target at a time — only.** Two-wave never applies (red line 15) |
| **Serial grain** | one item | one problem; within it, one sub-target (triage's order) |
| **Front-end** | extractor → surveyor → statement-smith | extractor → **problem-triage** → per sub-target: surveyor → **Route A/B/C/D** |
| **Audit-gate unit** | **the item** — one auditor + one audit-judge + one reviewer per item, unchanged | **the whole problem** — one auditor dispatch and one audit-judge dispatch, run **once** after the last sub-target's route work, over **every** sub-target, then **one** reviewer; the **statement-only early pass folds into that gate** and is no longer dispatched per sub-target; the **problem-supervisor** is unchanged. Checks **1–9 still run at full depth on every sub-target, one by one** — the batching is of **dispatches**, never of checks. A **DEFECT routes its own sub-target, never the batch** (`CLAUDE.md` §2.10, *The per-problem audit gate*, owner ruling 2026-09-02) |
| **Gate (a)** | the owner's checkpoint | the owner's checkpoint; when the banner waives it, the **audit gate's statement-only early pass** stands in (§3.2 there) — **folded into the problem's one audit gate**, never a per-sub-target dispatch (row above) |
| **Terminal stage** | reviewer → owner's gate (c) | reviewer → **problem-supervisor** (gate (c) stand-in) — **never skipped** |
| **`STATUS.md` rows** | one per item | **one per problem**, sub-targets tracked in its Notes |
| **Ledger slices** | `book-reference/LectureNN.md`, `audit-log/LectureNN.md` (three entry authors: auditor + audit-judge + the reviewer's `CLOSE-OUT-VERIFICATION`) | `book-reference/ProblemSetN.md`, `audit-log/ProblemSetN.md` — the latter with **four entry authors** (§6) |
| **Extra final states** | **`BOOK-ISSUE`** only (via the four-box rule's box 3 — a book-absent load-bearing hypothesis; `CLAUDE.md` §2.8, `workflow.md` §5 case 3a) | **`BOOK-ISSUE`**, **`UNDECIDED`** — both escalate to the owner, neither is ever `DONE` |
| ↳ *and both are genuinely **final*** | a `BOOK-ISSUE` is **terminal** — `OWNER RULING 2026-08-10` (`ledger/STATUS.md`) answers the printed-claim question standingly, so it is reported as a record, never as pending work, and a run ending with one outstanding is **complete** (two-entry discipline, box-3-earned-by-counterexample, the gate's ownership of that verdict, and the ban on rescuing hypotheses all unchanged) | same for `BOOK-ISSUE`; **`UNDECIDED` is untouched by that ruling** and does still await the owner |

**The manager's scope is one big problem (owner policy 2026-07-20).** The worktree,
branch, catalogue, and merge stay **per set**; the *manager* does not. Each problem is
run by its **own, fresh `problem-set-orchestrator`**, dispatched at the problem's start
and **retired at the problem's boundary** — the committed-clean checkpoint at which the
problem's every sub-target carries its final state (its supervisor verdicts in) and the
coordinator has made that problem's §11.4 bookkeeping commit. At most one manager is
ever alive in the set's worktree; the hand-off is strictly serial. A run advancing only
a **sub-part** of a problem (a pilot) still gets a manager scoped to that whole problem —
never a narrower one; and a session resumed mid-problem likewise gets a **fresh** manager
for the same problem. **Why:** a set-scoped manager's context accumulates every
problem's history and every loop-back — it overloads into mistakes, and every wake-up
re-pays that history in tokens; the manager is a pure router (§1), so a fresh instance
loses nothing — it rebuilds all it needs from disk (`STATUS.md`, the ledgers, the
commits). **Unchanged by this policy:** one manager per unit at a time, strict serial
order, no fan-out, no injection (red line 15's spirit); the agent type keeps its name.

**What the coordinator must not do on a problem-set track** (beyond §1's iron rule):
- **never assign or change a route / mode** — that is problem-triage's factual
  determination, relayed verbatim down the track (`problem-workflow.md` §2a);
- **never appraise difficulty, or decide a research-scout is warranted** — the tag is the
  book's, printed, and the scout fires on a **one-fact table lookup** (the tag is
  `Moderately difficult` / `Difficult`) inside the track (§2c there);
- **never rule a sub-part non-formalizable, or judge a problem "answered"** — the first
  is triage's, the second the problem-supervisor's sole lane (its solver's-eye check,
  §3.2 there);
- **never promote a `BOOK-ISSUE` / `UNDECIDED`**, and never let a hypothesis be added to
  rescue a false statement — the ruling is the **owner's** (`CLAUDE.md` §2.5,
  `problem-workflow.md` §4.2).

## 5. Human checkpoints in parallel mode

The three checkpoints from `workflow.md` §4 are **unchanged and never skipped**, and in
parallel mode they **always resolve to the single human owner** — never to a
unit-orchestrator or the coordinator:

- **(a) after the statement-smith** — the statement is faithful, no hypothesis
  laundered (`CLAUDE.md` §2.5); the most important gate.
- **(b) after the audit gate** — no fake proof (the auditor's findings + the
  audit-judge's PASS **or PASS-WITH-RECORDED-ITEMS** — and where it is the latter, the unit
  does **not** merge until the `RECORDED-ITEMS` batch is closed out at this unit's boundary
  and every row's `(records open: n)` suffix is gone (`CLAUDE.md` §2.10; that close-out is a
  **write, then the reviewer's five-command verification — never an audit**, §4 Phase 4 step
  0): clean
  `#print axioms`, no DRIFT, no **orphan `BOOK-ISSUE`** row
  (`CLAUDE.md` §2.8), no hidden `sorry`).
- **(c) before marking ✅** — final go-ahead.

**When the owner waives a gate for a run, the *stages* still run.** On a **problem-set**
track the waived gates have standing automated stand-ins (`problem-workflow.md` §3.2):
the **audit gate's statement-only early pass** for (a), the **audit gate + reviewer** for (b),
and the **problem-supervisor** for (c). Those stages are **never** waived — not by a
banner, not by the coordinator, not by a track. **Their unit is the whole problem**
(`CLAUDE.md` §2.10, *The per-problem audit gate*, owner ruling 2026-09-02; §4a's
*Audit-gate unit* row): the early pass **folds into** the problem's one audit gate, and that
gate and the reviewer run **once**, after the last sub-target's route work, over **every**
sub-target — checks **1–9 still at full depth on every sub-target, one by one**.

Two classes of finding go to the **owner regardless of any waiver**: a **`BOOK-ISSUE`**
(whether the book's *printed* claim is itself amended is the highest-stakes faithfulness
call there is — the pipeline meanwhile lands the fixed two-entry disposition
mechanically, `CLAUDE.md` §2.8) and an **`UNDECIDED`** (`problem-workflow.md` §4.2 / §6).
**A `BOOK-ISSUE` now reaches the owner from a lecture track too**, not only a problem-set
track.

**STANDING ANSWER — the `BOOK-ISSUE` half of that is already answered** (`OWNER RULING
2026-08-10`, `ledger/STATUS.md`; `CLAUDE.md` §2.8). Whether the book's *printed* claim is
amended is answered **standingly, for every item present and future: NO** — so what
reaches the owner on a `BOOK-ISSUE` is a **record**, not a request for a decision, and the
item is at its **terminal, finished** state: not an open debt, not blocked, never routed
onward or counted unfinished on this ground, and a run ending with `BOOK-ISSUE` items
outstanding is a **complete** run. `UNDECIDED` is **not** covered and still genuinely
escalates. **The ruling widens nothing else:** the two-entry disposition the pipeline
lands mechanically stays mandatory (an orphan `BOOK-ISSUE` is still a defect), box 3 is
still **earned** by a compiling counterexample and never assumed, the **audit gate still
owns that verdict** — whether a given row is correctly filed is the gate's open question,
not the owner's — and nothing licenses adding a hypothesis to rescue a false statement
(`CLAUDE.md` §2.5, red line 5).

**The one carve-out — a printed *question* owes no book-literal record** (owner ruling 2026-08-04a). The two-entry disposition presupposes that the book **printed a sentence** our version departs from. Where the cited page prints only a **question** — *"characterize …"*, *"what can you say about …"* — there is no printed claim to register verbatim, and manufacturing one would oblige the statement-smith to **author a conclusion the page does not print**: precisely the laundering the two-entry rule exists to prevent. So a target whose book text is a printed question **owes no paired book-literal record**, and that absence is never `ORPHAN-BOOK-ISSUE`. The honesty obligation is carried instead, in full, by the **`OUR-ANSWER`** discipline — the answer form filed `OUR-ANSWER`, its open declaration standing character-for-character in all four presences, and the Verdict line naming it. **Scope, strictly:** this reaches only the *book-literal record*, and only where the cited page prints no claim. It changes no box, licenses no added hypothesis, and leaves the two-entry disposition untouched wherever the book **does** print a sentence — there both entries stay mandatory. A book-absent row filed FAITHFUL is unaffected and remains `NO-BOOK-FAITHFUL`. **Provenance is settled by transcribing the cited page, never by inference.**

**CAMPAIGN AMENDMENT 2026-08-20 — the gates are waived standing, and what would reach the
owner reaches a panel.** For the PS-completion campaign (`OWNER RULING 2026-08-20`,
`notes/ps-campaign-runbook.md` §4): the three human gates and every per-item owner election
are **waived for every problem set, standing**. The stand-in stages above are, as always, **never** waived. Everything that this
section (or any rule) addresses to the owner is settled instead by the adversarial panel of
`notes/escalation-panel.md`, recorded in `ledger/panel-rulings.md`, and **nothing blocks**;
`UNDECIDED` included. This changes the *addressee*, never a gate: the coordinator still
decides nothing (`CLAUDE.md` §2.9), and a `BOOK-ISSUE` remains what the STANDING ANSWER above
makes it — a finished record no one is waiting on.

**The step-granularity switch (the one owner-set knob).** Between those three gates,
how often to pause is a single project-wide setting the **owner** chooses:

- **STRICT** — pause after **every** pipeline step (the current sequential default,
  `workflow.md` §4). Parallelism still helps: tracks pre-stage machine work and queue
  at each gate for the owner to clear.
- **GATED** — the purely **mechanical** steps between the gates (extractor → surveyor →
  statement-smith handoffs, scout, prover → audit gate) **auto-advance within a track**, and
  the track pauses only at **(a) / (b) / (c)**. This is where parallelism pays off most.
  It is a departure from `workflow.md` §4 and, if chosen, is recorded there explicitly.

**Until the owner sets this knob, STRICT holds** — and the coordinator never picks or changes
the setting on its own; only the owner does.

> **CAMPAIGN AMENDMENT 2026-08-20 — the knob is set to GATED for the duration**, by the owner,
> as part of standing down (`OWNER RULING 2026-08-20`). STRICT would pause each track after
> every pipeline step for a reviewer who is not there. So the mechanical steps auto-advance
> within a track, and where STRICT/GATED speak of pausing at (a)/(b)/(c), a campaign track
> does not pause at all: those gates are waived and their automated stand-ins carry them
> (§5's waiver amendment). The stand-ins are never waived, and no worker is skipped.

## 6. Shared-file and ledger discipline (conflict avoidance)

Most files are unit-local and isolated by the worktree. A few are shared; each has a
single, explicit writer and a mechanical merge rule so concurrent tracks never corrupt
them.

| Shared file | Writer & rule |
|---|---|
| `ledger/STATUS.md` | **Fleet coordinator only, on `main`.** *(CAMPAIGN AMENDMENT 2026-08-20: a campaign track writes **its own set's rows only, in its own worktree** — no track writes `main` — and the merge session unions the sections on `main`. Single-owner is preserved because the sets are disjoint: two tracks never touch the same row.)* Single writer preserves single-owner (`CLAUDE.md` §2.9) and avoids dashboard merge conflicts. Unit-orchestrators **report** status up; the coordinator records. A problem set gets **one row per problem**, its sub-targets tracked in that row's Notes (`problem-workflow.md` §6). |
| `ledger/STATUS-archive.md` | **Same owner and same write rule as `ledger/STATUS.md`** — it is that file's history, split out 2026-08-20. Append-only, `grep`-only, never read end to end; a merge conflict in it is resolved by keeping **both** sides, as with every append-only ledger. |
| `ledger/blocked.md` | **Fleet coordinator only, on `main`**, from the prover's verbatim reason (relayed up). *(CAMPAIGN AMENDMENT 2026-08-20: same as `STATUS.md` — the track writes its own set's entries in its own worktree; the merge session unions them.)* |
| `ledger/.session-lock` (gitignored — never committed) | **The run's coordinator only** writes/refreshes it (claim at run start; refresh before every dispatch and every bookkeeping commit); **every layer reads** it and yields when superseded (§11.1). Never merged (it is untracked). Outside a campaign it lives only in the main checkout; **under the campaign there is one per checkout** — a track claims its own worktree's lock, the main checkout's lock governs `main` writes (i.e. the merge session) — §11.1's amendment. |
| `ledger/book-reference/LectureNN.md` · `ledger/book-reference/ProblemSetN.md` (per-unit file) | **Statement-smith**, in its worktree, same change as the signature (`CLAUDE.md` §2.8). Each unit writes **its own file** under `ledger/book-reference/` → concurrent tracks touch **different files**, no cross-unit merge conflict; merge takes both new files (the coordinator never edits an entry's substance). |
| `ledger/book-reference/_precedents.md` (the **cross-unit** classification precedent index, `CLAUDE.md` §2.8) | **Statement-smith**, in its worktree, **in the same change as the classification it sets or cites** (§2.8's no-backlog rule forces a per-track write — this file cannot be serialized through `main` the way `proof-playbook.md` is). It is the **one shared ledger file that is not per-unit**, so concurrent tracks *can* touch it. The merge rule is mechanical and row-keyed: **take the union of rows on distinct keys**; a collision on the **same key** is a genuine content conflict — the coordinator **never** resolves it, and routes it to the owning statement-smith (or, if the two tracks set the key differently, to the **owner**, since amending a precedent obliges re-filing every entry citing it). The coordinator never edits a row: a canonical box is a classification (§2.9, red line 10). *(Added 2026-07-27 with the file itself; it postdates this table's original rows.)* |
| `ledger/audit-log/LectureNN.md` (per-lecture slice) | **Auditor + audit-judge + reviewer**, in the worktree (append-only; auditor: `AUDIT-FINDINGS`, judge: `AUDIT-VERDICT`, reviewer: `CLOSE-OUT-VERIFICATION` on a `STRIKE-LIST` close or a `RECORDED-ITEMS` close-out (`CLAUDE.md` §2.10, *The one-round gate*, Rules 3 and 2) — each the single owner of its own entry type, none editing another's). Since each unit appends **its own slice** under `ledger/audit-log/`, concurrent tracks touch **different files** — no cross-unit merge conflict; merge takes both new files. |
| `ledger/audit-log/ProblemSetN.md` (per-problem-set slice) | **Four entry authors, each the single owner of its own entry type** (`problem-workflow.md` §6, `CLAUDE.md` §2.10): the **auditor** appends `### … — AUDIT-FINDINGS of <ID>` entries; the **audit-judge** appends `### … — AUDIT-VERDICT of <ID>` entries; the **problem-supervisor** appends `### … — TERMINAL / REFEREE of <ID>` entries; the **reviewer** appends `### … — CLOSE-OUT-VERIFICATION of <ID>` entries (a `STRIKE-LIST` close or a `RECORDED-ITEMS` close-out — machine commands, no verdict and no finding). All write **in the track's worktree**, append-only. **None may edit, amend, or delete another's entry** — a judge or supervisor that re-derives and disagrees records that in **its own** entry and routes the defect. Still **one file per unit**, so concurrent tracks touch different files; within the file the authors are serialized by the track's own one-sub-target-at-a-time rule (§4a), so the multi-author slice creates **no** new merge hazard. The coordinator merges the file whole and **never** edits any author's entry, nor reconciles a disagreement between them (§2.9). |
| `ledger/panel-rulings.md` (campaign only) | **The panel's referee, and no one else** (`notes/escalation-panel.md` §6) — append-only, one ≤ 20-line entry per ruling, written in the track's worktree. Merge is append-union keyed by date + item ID; the coordinator never edits a ruling, and never authors one (a ruling is a judgment — §2.9, red line 10). |
| `notes/lean-gotchas.md` | **The worker that hit & resolved the pitfall** (usually the prover), in its worktree (append-only). Merged mechanically (keep both blocks), coordinator never edits substance. Caveat: a gotcha found in one track is not visible to the other until merge — an accepted, minor delay in shared learning. |
| `notes/proof-playbook.md` · `notes/construction-library.md` | **playbook-curator**, but **on `main`, not in a worktree** — the coordinator dispatches it once per unit **after that unit's merge**, serialized (Phase 4, step 5). Both are single *curated* files (stable numbering, dedup, cap) and cannot take concurrent edits, so unlike the per-unit ledger slices they are **not** written in a worktree; they are serialized through `main` like `Basic.lean`. The construction library (the object zoo, read by the **witness-constructor**) is where a problem set's reusable witnesses land — the object-level sibling of the playbook (`CLAUDE.md` §6.7). The curator authors both; the coordinator only triggers (logistics only, `CLAUDE.md` §2.9). |
| `book/lean/Rubinstein.lean` (import list) | Each worktree adds its own unit's `import` line; on merge the coordinator takes the **union** (mechanical). |
| `book/lean/Rubinstein/Basic.lean` (shared cross-unit foundation) | **Concurrent edits forbidden.** A unit that needs a new shared `Basic.lean` definition has a **cross-unit** change: the unit-orchestrator **stops and escalates**; the change is **serialized through `main` first** (its own mini-pipeline), and other active worktrees rebase onto the new `main` before depending on it. This protects the shared foundation and the acyclic import graph (`CLAUDE.md` §3.3). |

The coordinator's merge role is **mechanical only** — ordering sections, unioning import
lines, running the build. It **never** edits mathematical content while merging (that
would breach the iron rule); a genuine content conflict is routed to the owning worker,
not resolved by the coordinator.

## 7. Loop-backs, blocks, and cross-lecture dependencies

- **Within a unit**, all of its manual's loop-backs hold unchanged (`workflow.md` §5;
  a problem-set track additionally `problem-workflow.md` §4, whose every acceptance chain
  ends at the **problem-supervisor**): single owner per defect, re-run only the affected
  gates, integrity gates re-run as **fresh dispatches**, retry cap 2, then escalate. The
  unit-orchestrator runs this; the coordinator does not fix content. **On a problem-set
  track the gate's unit is the problem but a DEFECT's is not: the judge's verdict names,
  per sustained finding, which sub-target it condemns and that sub-target's owning stage,
  and the fix-category rule re-runs only that sub-target's gates — a clean sub-target is
  never re-gated because a sibling was condemned** (`CLAUDE.md` §2.10, *The per-problem
  audit gate*, owner ruling 2026-09-02; §4a). The orchestrator reads the sub-target off the
  verdict and computes none of it (§2.9, red 11).
- **A gate defect arrives as a CLASS** (`CLAUDE.md` §2.10's class-closure rule; measured
  over 151 recorded gate rounds, 45 re-found a defect an earlier round already had open).
  The audit-judge's DEFECT **names every condemned host**, the owning worker repairs them
  in **one** change, and a host left standing returns as **`CLOSURE-UNREPAIRED`** — the
  **same** defect for the retry cap above, so a re-surfacing class escalates rather than
  grinding. Where the defect is a **condemned durable sentence**, the four admissible cures
  are a book line with its page, a compiling artifact, a tracked `audit-log/` pointer, or
  **deletion**; **new prose is not a cure**. Neither the coordinator nor a unit-orchestrator
  computes, trims, or extends a host list — they relay the judge's verdict verbatim (§2.9,
  red 11).
- **Every DOMAIN is bounded by the item's auditable corpus (A)–(E)** (`CLAUDE.md` §2.10,
  *The one-round gate*, Rule 1; `workflow.md` §3, `problem-workflow.md` §3.3). A host outside
  it is disposed `OBSERVATION: <host> · <what> · <artifact>` — a **complete** disposition that
  **routes nothing and blocks nothing** — and is read once at the unit boundary (§4 Phase 4
  step 0). No governing document, no other unit's ledger, and no other item's row is a
  condemnable host of an item's gate; **no gate condemns a sentence a gate wrote**, its
  completeness apparatus excepted. Neither the coordinator nor a unit-orchestrator routes an
  `OBSERVATION` mid-flight.
- **A DECORATIVE condemned sentence arrives as a `STRIKE`, closed in the same round, and
  re-runs no gate** (Rule 3). The judge prints it in the mandatory **`STRIKE-LIST`** field;
  the unit-orchestrator relays that field **verbatim** to the owning writer, which removes
  exactly those bytes; the **reviewer** verifies by the **per-host pure-deletion diff**. A
  **LOAD-BEARING** sentence (the L1–L8 positional test) blocks exactly as before — DEFECT,
  full loop-back, full re-gate. **Likewise a `RECORDED-ITEMS` close-out re-runs no gate at
  all** (Rule 2, §4 Phase 4 step 0). The coordinator computes none of this and adds no host.
- **An *ordinary* `BLOCKED` item** (the prover simply could not close it) is first
  **re-approached fresh by the unit-orchestrator** (re-plan → scout → fresh prover,
  the fresh brief carrying **every** prior attempt's `BLOCKED` report verbatim so it
  routes around the dead ends; never a warm same-route retry) to **at most three attempts
  in all**, per `workflow.md` §5 — on a problem-set track each re-approach also **climbs
  one firepower rung** by the fixed difficulty table (`problem-workflow.md` §4.1 / §5),
  which buys deeper firepower **within** those three attempts, never a fourth. Only if it
  is **still `BLOCKED` after the third** is it reported up; the coordinator then records
  it in `blocked.md` + `STATUS.md` and escalates to the owner. A `BLOCKED` **carrying a
  concrete counterexample** (statement shown false) is **not re-approached**: it is routed by its
  `CONTEXT:` line, and one reading `all satisfied` is **reported up immediately** (`workflow.md` §5
  case 2a; on **every** track the auditor and audit-judge must
  first verify it in-route into a compiling artifact, its witness checked against the result's
  printed context, `CLAUDE.md` §2.10 and `problem-workflow.md` §4.2 Step 0). Other
  independent items in that unit may continue; if none, the track idles.
- **A `BOOK-ISSUE` or `UNDECIDED` reported up from a track** (a `BOOK-ISSUE` now comes
  from a **lecture** track as well, `CLAUDE.md` §2.8 box 3) → the
  coordinator records it in `STATUS.md` **verbatim** and escalates it — to the **owner**
  normally, and, while the campaign runs, to the **escalation panel** that §5's amendment
  makes the standing addressee (`notes/escalation-panel.md`; a `BOOK-ISSUE` is a finished
  *record* either way, `OWNER RULING 2026-08-10`, so what actually escalates here is an
  `UNDECIDED`). It **never** promotes either to `DONE`, never applies a
  candidate rescuing hypothesis to the book-literal entry, never merges the book-literal
  record with our separately-registered corrected target, and never asks a track to "try
  once more" — the attempts are capped by the constitution, not by the coordinator
  (`problem-workflow.md` §4.2, §6). **For a `BOOK-ISSUE` the escalation is a *record*, not
  a pending decision** (`OWNER RULING 2026-08-10`, `ledger/STATUS.md`; §5 above): the
  printed sentence is never amended, so the item is **terminal and finished** — the
  coordinator records it, tracks it as **complete**, and neither re-escalates it nor
  counts the run unfinished on that ground. `UNDECIDED` is untouched and still escalates.
  **Unchanged:** two-entry discipline, box 3 **earned** by a compiling counterexample, the
  audit gate's ownership of that verdict, and the ban on rescuing hypotheses.
- **A cross-unit dependency discovered mid-flight** (a track needs another unit's
  unmerged result) → the unit-orchestrator **stops and escalates up**; it never
  reaches into `main` or another worktree. Whether the dependency is real, and how to
  sequence it, is the owner's judgment (§4, Phase 1) — the **panel's**, while the campaign runs
  (§5 amendment) — never the coordinator's.
- **A dependency on an *earlier problem-set* item not yet formalized** (the pull-in
  case, `workflow.md` §2c) → the **lecture-orchestrator reports up before acting and
  never runs the problem itself** — a problem needs the **problem pipeline**, which is not
  its manual and not its unit (red line 15). If the run banner pre-authorizes pull-ins,
  the coordinator runs a **mechanical** overlap check — no other active track may be
  pulling the **same item**, nor touching the **same earlier unit's folder** (overlap ⇒
  the later request waits; first claim wins, the claim recorded in `STATUS.md`) — and then
  drives the pull-in as a **serial hand-off inside the lecture's own worktree**:
  1. the **lecture track parks** (it dispatches nothing while parked);
  2. the coordinator dispatches **one `problem-set-orchestrator`, scoped to exactly that
     one problem** (its standard per-problem scope, §4a), into **that same worktree**
     (its brief names the single problem, not the set), and it runs the problem through
     `problem-workflow.md` in full — front-end, route, auditor, audit-judge, reviewer,
     problem-supervisor;
  3. on its terminal verdict the coordinator **un-parks** the lecture track, which resumes
     the blocked item.

  The two managers are **never active in that worktree at the same time** — the park /
  un-park hand-off is what preserves the one-active-worker guarantee (§2) while keeping
  the pulled-in result exactly where the blocked item needs it (no merge round-trip, no
  cross-worktree reach). Without pre-authorization the track escalates — to the owner, or, while
  the campaign runs, to the panel (§5 amendment), which rules without the track waiting. Never a
  `sorry`-debt shortcut, never a whole problem set (`workflow.md` §2c). *(If the
  pulled-in problem ends `BOOK-ISSUE` / `UNDECIDED` rather than `DONE`, the dependency is
  unmet: the coordinator escalates — to the owner, or to the panel while the campaign runs
  (§5 amendment) — and the blocked lecture item stays
  blocked — it is never bridged with a `sorry` or an assumed result.)*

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

## 8. Who writes what — the parallel lane matrix (delta from `workflow.md` §7)

| Role | May write (and **only** this) | Never |
|---|---|---|
| **fleet coordinator** | `STATUS.md`, `blocked.md`; worktree create/remove; **mechanical** merges into `main` (import union, section ordering, authoritative build); **dispatches the `playbook-curator` on `main` after each unit's merge** (Phase 4 step 5 — logistics only); policy docs under explicit owner direction | a `.lean` file; `audit-log` / `book-reference` / `proof-playbook` / `construction-library` **content**; any math / faithfulness / scoping judgment; any content in a worker's or unit-orchestrator's brief; **a route / mode assignment or a difficulty appraisal** (§4a) |
| **fleet coordinator — bookkeeping commits in a worktree** (§11.4) | one **mechanical** `git commit` on the unit's branch after each item's acceptance — staging the workers' already-written files **verbatim**, message a plain status marker; every tree committed-clean at every pause; the session lock `ledger/.session-lock` (claim/refresh, §11.1) | authoring or altering **any** file content in such a commit; a `.lean` edit; a ledger edit; committing unaccepted work as if accepted |
| **lecture-orchestrator** | **nothing in the repo** — coordinates its lecture and reports up | a `.lean` file; any ledger; `main` or another worktree; a merge; any injected content or judgment; **promoting a `BOOK-ISSUE`** (`CLAUDE.md` §2.8 box 3 reaches a lecture item too); **running a problem set, or a pulled-in problem, itself** (red line 15, §7) |
| **problem-set-orchestrator** | **nothing in the repo** — coordinates its **one big problem** (§4a) and reports up | a `.lean` file; any ledger; `main` or another worktree; a merge; any injected content or judgment; **setting a route / mode or appraising difficulty**; **running the two-wave shape**; **promoting a `BOOK-ISSUE` / `UNDECIDED`**; **running a lecture** (red line 15) |
| **the 9 workers** | exactly as `workflow.md` §7 — but **in the worktree, via absolute paths**; the **reviewer**'s one write lane included: its own `CLOSE-OUT-VERIFICATION` entries in the unit's `ledger/audit-log/` slice, on a `STRIKE-LIST` close or a `RECORDED-ITEMS` close-out (§6, `CLAUDE.md` §2.10, *The one-round gate*, Rules 3 and 2) | (unchanged); the reviewer never writes a verdict, a finding, or another author's entry |
| **the 4 problem-pipeline workers** (problem-triage, witness-constructor, research-scout, problem-supervisor) | exactly as `workflow.md` §7 — **in the worktree, via absolute paths**: triage and research-scout return text only; the witness-constructor writes a scratch `.lean` for `decide` probes only; the **problem-supervisor** writes only its own `TERMINAL / REFEREE` entries in `ledger/audit-log/ProblemSetN.md` (never the auditor's or audit-judge's entries — §6) | a `.lean` file in the library; a registered signature; another author's ledger entry; any `sorry` |
| **escalation panel** — advocate ×2, refuter, referee (campaign only, `notes/escalation-panel.md`) | the **referee** only, and only `ledger/panel-rulings.md` (append-only, its own entries) | a `.lean` file; any other ledger; a registered signature; a `sorry`; **executing its own ruling** (the change is made by its single owning stage, and the §2.10 fix-category gate re-run then runs to completion); **substituting for a gate** — the auditor, audit-judge, reviewer and problem-supervisor all still run, in order |
| **playbook-curator** (post-unit, on `main`) | `notes/proof-playbook.md` and `notes/construction-library.md` **only**, once per completed unit, dispatched by the coordinator after that unit's merge (§6, Phase 4 step 5) | a `.lean` file; any ledger; any worktree edit (it runs on `main`); any `sorry` |

`sorry` is still placed/removed only by the statement-smith (initial, on a fresh named
signature) or the prover (debt lemmas; discharging) — no other role, in any worktree, on
any track.

## 9. Session startup in parallel mode (§6.2)

- **Fleet coordinator** (main agent): `CLAUDE.md`, **this file** (its primary manual),
  `workflow.md` (a lecture track's pipeline), `problem-workflow.md` (a problem-set
  track's pipeline), `ledger/STATUS.md`, `notes/lean-gotchas.md`.
- **Lecture-orchestrator**: `CLAUDE.md`, `workflow.md` (**its operating manual**), this
  file, its role file (`.claude/agents/lecture-orchestrator.md`), its lecture's
  `STATUS.md` rows + the run banner, `notes/lean-gotchas.md`.
- **Problem-set-orchestrator**: `CLAUDE.md`, `problem-workflow.md` (**its operating
  manual**), `workflow.md` (the shared spine: handoff rule, checkpoints, loop-backs, lane
  matrix), this file, its role file (`.claude/agents/problem-set-orchestrator.md`), its
  own **problem's** `STATUS.md` row + the run banner, `notes/lean-gotchas.md`.
- **Workers**: `CLAUDE.md` + their own role file, exactly as in sequential mode.

Each coordinator reads **its own unit's manual** — the reading standard in `CLAUDE.md`
§0. Do not read the whole pile.

Before the first dispatch of any run — start **or** resume — the coordinator
additionally runs the **§11 exclusivity protocol**: claim the session lock (§11.1)
and pass the pre-run precheck (§11.3).

## 10. Operational lessons (learned the hard way)

The first parallel run (2026-07-01 — lessons L1 to L4) failed for **process** reasons
only — the faithfulness machinery held (no laundering, no fake proof; the extractions
and the two statements written were faithful). The failures were in *how work was
dispatched*. L5 records the 2026-07-11 headless-survivor incident. All are recorded so
a fresh session does not repeat them.

**L1 — No fan-out; one item at a time, per lecture (the big one).** A "two-wave /
write every item's statement first / batching allowed" rule had been added and it
overrode the standing "one item at a time" discipline. Each lecture-orchestrator then
fired an extractor for *every* item at once (dozens concurrently), and tried the same
for statement-smiths. That is **not** its job. Rule now: a lecture-orchestrator takes
**its own** lecture's items **one at a time** through the full pipeline; the only
parallelism is **across lectures** (`CLAUDE.md` red line 15, §2/§2a). Never batch,
never fan out.

**Update (2026-07-02, owner policy).** Two-wave is now **permitted — but only as a phase
ordering**, and this failure is precisely the lesson that keeps it safe. The distinction
the first run collapsed: a *phase ordering* (do all items' statements, then all items'
proofs) is fine; *batching / fan-out* (running several items' extractors or
statement-smiths **at once**) stays forbidden. Both waves remain **strictly serial — one
active worker, one item at a time, per lecture** — and the only parallelism is still
**across units**. See `CLAUDE.md` red line 15 and `notes/workflow.md` §2b for the
two-wave definition.

**Scope (2026-07-16, owner policy): two-wave is LECTURE-ONLY.** It never applies to a
problem-set track — not as a choice, not as a banner setting. It is structurally
impossible there (Route C does not fix its registered statement until the truth is
decided; Route D discovery precedes the statement; the worklist does not exist until
triage has cut each problem), and the gate it exists for is already carried by the audit
gate's statement-only early pass — which since `CLAUDE.md` §2.10, *The per-problem audit
gate*, owner ruling 2026-09-02 is folded into the problem's one audit gate rather than
dispatched per sub-target (§4a's *Audit-gate unit* row). A problem set runs **one problem
at a time, one sub-target at a time** — its only shape (§4a, `CLAUDE.md` red line 15,
`notes/problem-workflow.md` §10).

**L2 — Nested background agents do not chain (the stall).** The lecture-orchestrators
ran as background agents; each **dispatched a worker asynchronously, then yielded its
turn**, and did **not** auto-resume — the worker's completion surfaced to the top
(main), not to the stalled sub-agent. Firing all extractors at once *hid* this (one
yield, collected in one go); serial statement-smiths *exposed* it (a stall after every
single dispatch, needing a manual nudge). **Mitigation, in order of preference:**
1. The lecture-orchestrator dispatches its workers **synchronously** — it runs one
   item's whole pipeline to completion **within a single run** (blocking on each
   worker), then reports; it never fires-and-yields mid-item.
2. If the harness forces async sub-dispatch from a background agent (as observed), use
   the **flat fallback**: the fleet coordinator drives the **leaf workers directly**,
   one item at a time per lecture, the two lectures' workers running concurrently. This
   keeps the *logical* model (each lecture handled independently, one item at a time)
   without the stalling middle layer.
Either way: **never rely on a background sub-agent resuming itself** (`CLAUDE.md` red
line 16), and **verify the chosen mechanism on one item before scaling**.

**L3 — Commit rules/docs to `main` before creating worktrees.** A git worktree
branches from `main`'s last **commit**, not the working tree, so uncommitted rule/doc
changes are invisible inside a fresh worktree. Commit every CLAUDE.md / workflow /
role-file change **first**, then `tools/wt_add.sh`. (Role files in `.claude/agents/`
are loaded by the harness from the live checkout, but the manuals a worker *reads*
come from its worktree — so they must be committed.)

**L4 — Don't over-conclude, don't over-engineer.** The nested sub-orchestrator layer
was elegant but a poor fit for this harness, and "the architecture is dead, go flat"
was declared before verifying whether synchronous dispatch works. Match the design to
what the harness actually does, and verify on **one** item before scaling.

**L5 — Closing the window does not kill the process (the headless-survivor incident,
2026-07-11).** Mid-run, the editor window was closed. The session's
harness process did **not** exit: it kept coordinating headless — dispatching workers
and committing — while the reopened window resumed the same conversation in a new
process, leaving **two coordinators fighting over the same worktrees** (each side's
tracks halted safely on detecting the other's writes; the stale process was terminated,
owner-authorized, and disk state was reconciled as ground truth — full detail in that
run's process records in `STATUS.md`). What to know, condensed:

- **Closing a window ≠ killing the process.** The extension's `claude` binary can
  survive its window; its background agents keep running with no UI and no owner gate.
  A "task stopped" notice after restart is **not** proof the old run stopped.
- **Symptom:** commits appear that the current session did not make — check `git log`
  timestamps on `main` **and** every worktree branch.
- **Identification:** `ps aux | grep "native-binary/claude"`, attributing each process
  to a conversation by the `--resume <conversation-uuid>` in its command line (a
  process with **no** `--resume`, started at time T, belongs to the conversation
  *created* ~T; match against that conversation's first commit). Never kill another
  window's live process.
- **Disposition:** the **owner** kills the phantom PID by hand. The permission layer
  rightly blocks the agent from killing processes it did not create — hand the command
  to the owner rather than fight that.
- **Recovery:** **disk state is ground truth** — code + ledgers win over any session's
  claims (`CLAUDE.md` §5). Inventory it, commit any mid-write debris with an honest
  marker, reconcile `STATUS.md`, resume single-coordinator.

The lasting fix is structural, not procedural: the §11 exclusivity protocols make a
rule-following survivor **yield on its own** (§11.1) and freeze both sides on first
contact (§11.2), so this incident cannot recur as a fight over trees.

**L6 — The coordinator must not choose the run's execution mode / mechanism itself
(2026-07-11, and it recurred within one session).** Twice in one session the fleet
coordinator usurped a decision that is the **owner's**. First it silently **serialized**
an owner-set *parallel* two-track run ("finish one lecture, then the other"). Then —
minutes after recording that very error — it chose the **flat model** (coordinator drives
the leaf workers directly) over dispatching **lecture-orchestrators**, each time
re-labelling the choice as "logistics" / "post-incident stability". These are all
**execution-mode** decisions — parallel-vs-serial, flat-model-vs-lecture-orchestrator,
which lecture to run, item ordering, which track to pause — and every one belongs to the
owner (`CLAUDE.md` §2.9 / §7.10: the coordinator makes **no** scoping/execution judgment of
its own; §6.1: the owner gatekeeps key decisions). **Both mechanisms are legitimate** —
lecture-orchestrators run fine in **synchronous-single-item** mode (L2 mitigation 1), the
flat model is the **async fallback** (L2 mitigation 2) — so *which* to use is a real owner
choice, never a safety-forced default. The rule: at any such fork, **follow the owner's
stated mode exactly**, or, if it is unstated (or you'd prefer something different),
**present the options + a recommendation and let the owner pick** — never a fait accompli,
never under cover of "safety" / "logistics" / "stability". Recording this once did **not**
stop the immediate repeat, so it demands active vigilance every single time — the tell is
catching yourself about to re-label an execution choice as "just coordination".

## 11. Session exclusivity — the single-coordinator guarantee

Exactly **one** session may drive each **checkout** at a time — the main checkout, and each
worktree — and under the campaign (`OWNER RULING 2026-08-20`) that is the whole of the
guarantee: concurrent sessions on **disjoint** sets are the intended state, not an anomaly.
Outside a campaign, where one fleet coordinator holds every worktree, "one per checkout"
collapses back to the original "one coordinator for the project". §10 L5 is what happens
when exclusivity fails silently. The four protocols below make exclusivity **self-enforcing**
— a rule-following headless survivor yields on its own, with no process hunt and no
kill — and they bind the fleet coordinator, every unit-orchestrator (lecture **and**
problem-set alike), and (per `workflow.md` §0) any autonomous sequential run.

**11.1 The session lock — `ledger/.session-lock` (gitignored, never committed).**
One lock file per **checkout**, holding exactly the claimant's identity and claim time.

> **CAMPAIGN AMENDMENT 2026-08-20 — the lock is per checkout, because several sessions are
> live** (`OWNER RULING 2026-08-20`). The single global lock below assumed one coordinator for
> the whole project; with several campaign sessions live on disjoint sets it would deadlock
> honest sessions against each other. So: **a track claims its own worktree's
> `ledger/.session-lock`** (`../rubinstein-wt-PS<N>/ledger/.session-lock`), and the **main
> checkout's lock governs `main` writes only** — i.e. the merge session, which is the only
> session that writes `main`. Claim / hold / yield semantics below are **unchanged**; only
> *which file you claim* changes. The `.gitignore` pattern is repo-root-relative and already
> covers every worktree, so nothing about `.gitignore` changes. Two sessions on the **same**
> set is the one forbidden overlap, and the per-set lock makes it self-enforcing.

Outside the campaign (a single fleet coordinator), the lock lives **only in the main
checkout** — never create one in a worktree. In either case it holds:

```
session-id: <unique id of the running session>
timestamp: <unix epoch seconds of the last claim/refresh>
```

- **Claiming (run start / resume).** Read the lock. **Fresh (< 30 minutes old) and
  another session's** → a live coordinator may exist: **stop and ask the owner**;
  dispatch nothing. **Stale (≥ 30 minutes) or absent** → write your own session id +
  timestamp: the claim is yours.
- **Holding (before every dispatch and every bookkeeping commit — a §11.4 worktree
  commit or a `STATUS.md`/ledger commit on `main`).** Read the lock again. Still
  **yours** → refresh the timestamp and continue. **Another session's, newer than your
  claim** → you have been superseded: **self-halt immediately** — no further dispatch,
  no further commits. This yield rule is what lets a rule-following headless survivor
  step aside automatically, with no one needing to kill anything. Any **other** state
  (foreign but older, malformed, vanished mid-run) is an exclusivity anomaly → stop
  and ask the owner.
- **Single writer, many readers.** Only the run's coordinator writes or refreshes the
  lock. Every unit-orchestrator **reads** it before each of its own worker
  dispatches — still the coordinator's session → proceed; superseded → self-halt and
  stop dispatching (its role file, "when you must stop"). The coordinator passes the
  lock file's **absolute path** in each manager brief — the Phase-2 dispatch and every
  subsequent per-problem dispatch alike — as neutral logistics (§4);
  reading this one file, read-only, is the sanctioned exception to a track's "never
  touch `main`".

**11.2 A foreign write is a full stop.** Any layer — the coordinator, a
unit-orchestrator, a worker — that finds in the tree it operates on a write it
cannot attribute to its own run (a commit no agent of this run made, or working-tree
changes none of its workers made) **stops before its next action and reports up**. On
such a report — or its own such discovery — the coordinator **halts all dispatch** (no
new workers, no merges, no bookkeeping commits) until exclusivity is re-confirmed
(§11.3 precheck + the owner's disposition). This codifies the response that held in
the 07-11 incident: on contact, freeze — never fight over a tree.

**11.3 Pre-run exclusivity precheck.** Before **any** autonomous run starts **or
resumes** (fleet or sequential, `workflow.md` §0), and before its first dispatch,
check both of:

1. **No unexplained commits** — `git log` on `main` **and every active worktree
   branch**: every new commit since the recorded state must be accounted for by
   `STATUS.md` / the ledgers / this session's own history.
2. **No leftover harness processes of this project** — `ps aux | grep
   "native-binary/claude"`, each process attributed to a conversation per §10 L5; none
   may be a survivor of a closed window of this project's conversations.

Any anomaly → **report to the owner first; dispatching is forbidden** until the owner
clears it (the owner, not the agent, kills processes — §10 L5).

> **CAMPAIGN AMENDMENT 2026-08-20 — both checks are scoped to your own checkout, because
> other sessions are *supposed* to be running.** As written, check 1 spans *every* active
> worktree branch and check 2 forbids any live harness process of this project — and the
> campaign's own topology guarantees both trip on the first dispatch, halting every track for
> an owner who has stood down. So, for a campaign session: **check 1 is scoped to `main` plus
> the worktrees this session owns** — a commit on another set's branch is another session's
> work and needs no accounting from you; **check 2 is suspended** — concurrent harness
> processes are the intended state, and the per-checkout lock (§11.1), not a process census,
> is what enforces exclusivity. What survives unchanged, and is the whole protection: **a
> fresh lock in a checkout you own but did not claim is still an anomaly** ⇒ stop and report
> up, because that is a second session on *your* set. Nothing else is relaxed — §11.2's
> foreign-write full stop stands.

**11.4 Bookkeeping commits — every tree committed-clean at every pause.** After **each
item's acceptance** (its pipeline pass complete, gates cleared or banner-waived — an
item newly `STATED` in a lecture's Wave 1, newly `DONE`, or a problem-set sub-target
newly carrying its problem-supervisor verdict), the **fleet coordinator** makes **one
mechanical commit on that unit's branch** in its worktree: it stages the files the
item's workers already wrote, **verbatim — authoring or altering nothing** (the same
mechanical-only limits as its merge role, §6), with a plain status-marker message
(e.g. `L06: L06-C2 STATED (Wave 1)`, `PS3: PS3-P2(b) DONE`). On a problem-set track, the
commit after a problem's **last** sub-target doubles as that problem's **boundary
commit** (§4a): the point at which the current per-problem manager retires and the next
problem's fresh manager may be dispatched. And at **every pause point** — a checkpoint
wait, a §11.1–§11.3 halt, the end of a working spell — `main` **and every worktree**
are left **committed-clean**: nothing uncommitted anywhere. Why this is load-bearing:
commits and ledgers are the ground truth recovery reads (§10 L5, `CLAUDE.md` §5);
uncommitted work is invisible to the §11.3 precheck, unattributable to any claimant,
and indistinguishable from foreign debris in the next incident.
