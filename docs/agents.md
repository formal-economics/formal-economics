# FormalEcon, the agent system

The library was produced by FormalEcon, the multi-agent system that the accompanying paper describes. A definition
or a result passes through three stages: stating, proving and checking. A problem is
first cut into parts, and each part takes a route by what it asks. Every step except the
coordinator's is done by a fresh agent with one job; the one exception the rules allow is
a worker resumed to fix the defect a check named in its own output (`notes/workflow.md`
§5). Only the statement writer and the prover write Lean; the other agents report. The
coordinator decides which agent works next and passes on earlier output word for word,
adding nothing of its own.

| Agent in the paper | Role file in `.claude/agents/` | Works in |
|---|---|---|
| reader | `extractor.md` | both pipelines |
| definition finder | `surveyor.md` | both pipelines |
| statement writer | `statement-smith.md` | both pipelines |
| planner | `planner.md` | both pipelines |
| lemma finder | `scout.md` | both pipelines |
| prover | `prover.md` | both pipelines |
| auditor | `auditor.md` | both pipelines |
| judge | `audit-judge.md` | both pipelines |
| maintainer | `reviewer.md` (checks naming and placement; does not move code) | both pipelines |
| splitter | `problem-triage.md` | problem solving |
| example builder | `witness-constructor.md` | problem solving |
| literature searcher | `research-scout.md` | problem solving |
| supervisor | `problem-supervisor.md` | problem solving |
| coordinator | none: the main session, which follows `CLAUDE.md` and the manuals | both pipelines |

Role files with no counterpart in the paper:

- `lecture-orchestrator.md` and `problem-set-orchestrator.md`: coordinators for one
  lecture, or one problem, when several run at once (`notes/parallel-workflow.md`).
- `playbook-curator.md`: keeps the memory files `notes/proof-playbook.md` and
  `notes/construction-library.md`.
- the six `recheck-*.md` files: a suite for reviewing items again after they were
  accepted, suspended since 2026-08-20 (`CLAUDE.md` §6.8). The documents that specify it
  are not part of this release.

**Where the rules are.** `CLAUDE.md` binds every agent, and each role file holds one
agent's instructions. The manuals fix the steps and their order: `notes/workflow.md` for a
definition or a result, `notes/problem-workflow.md` for a problem,
`notes/parallel-workflow.md` for several units at once, and `notes/escalation-panel.md`
for questions that the rules do not let a single agent settle. The escalation panel and
the gate waivers in the banners headed `CAMPAIGN AMENDMENT 2026-08-20` apply only while a
campaign the owner has declared is in force (`CLAUDE.md` §6.1, second carve-out); the
working repository's `ledger/STATUS.md` records that declaration, and outside a campaign
these questions go to the owner. `ledger/book-reference/_format.md` fixes the records. The
files are laid out for Claude Code, which loads `CLAUDE.md` into every session and uses
each role file as one agent's instructions.

**These are the rules as they stand at this release.** Most items were produced under
earlier versions, and some records do not follow the rules as they now stand; where a rule
says so, records filed before it stand as filed (`CLAUDE.md` §2.8, *Not retroactive*).
They name these sources and this repository's paths, and they refer to development records
that are not part of this release. In your own copy, the coordinator writes
`ledger/STATUS.md` as the rules say; the header of the released file describes only this
snapshot. The memory files in `notes/` (`lean-gotchas.md`, `proof-playbook.md`,
`construction-library.md`) are shipped as templates; `lean-gotchas.md` keeps two of its
entries, numbered 36 and 39, as examples. Entry references such as `playbook A5` name
entries of the working files.

## Running the agents

The agents run in Claude Code. A session started at the root of a clone of this repository
is the coordinator: it follows `notes/workflow.md` and dispatches the agents of
`.claude/agents/` one at a time. The rules call the person who answers at its checkpoints
the owner; in your copy, that is you.

1. **Install** Claude Code, poppler (`pdftotext`, `pdftoppm`), ripgrep (`rg`) and
   `python3`, clone the repository, and build it as in [Quick start](../README.md#quick-start).
2. **Add the source.** Save its PDF where `book/README.md`, `papers/README.md` or
   `exams/README.md` says, for example
   `papers/pdf/richter-rubinstein-2019-convex-preferences.pdf`.
3. **Ask for one item** that `ledger/STATUS.md` does not list yet. Start Claude Code at the
   root of the repository (`claude`; the test run of this release used
   `--permission-mode auto`, in which the agents ran their commands without asking) and
   name the item and its page, for example:

   > Please formalize Definition 2 of Richter and Rubinstein (2019), the Λ-maxmin
   > representation on printed p. 1174, with the repository's agents. The PDF is at
   > papers/pdf/richter-rubinstein-2019-convex-preferences.pdf.

4. **Answer at the checkpoints.** The coordinator stops for your answer at the three
   checkpoints of `notes/workflow.md` §4; in the test run it stopped nowhere else. For a
   definition it runs the extractor, the surveyor and the statement-smith, then shows the
   Lean statement with the choices its record discloses: compare them with the page, and
   answer "go ahead" or say what is wrong. The second checkpoint follows the auditor and the
   audit-judge, the third the reviewer; after your last answer it marks the item done. A
   result also passes the planner, the scout and the prover after the first checkpoint.
   When a check finds a defect, the coordinator sends it back to the agent that owns it and
   runs the check again before the next checkpoint.
5. **Find the results**: the Lean file in the source's folder (here
   `papers/lean/Papers/RichterRubinstein2019/`, imported from `papers/lean/Papers.lean`),
   the item's record in `ledger/paper-reference/RichterRubinstein2019.md`, the audit
   entries in `ledger/audit-log/RichterRubinstein2019.md`, and the item's row in
   `ledger/STATUS.md`, which the coordinator adds after your last answer. In the test run,
   the change was committed only when the last answer asked for it.

No role file names a model, so every agent runs on the session's model. In the test run,
with `--model opus --effort max`, the definition above took about two hours from the
request to the commit. Without the interactive interface,
`claude -p "<request>" --permission-mode auto` runs the same request; each checkpoint then
ends the command, and `claude -p --continue "<answer>" --permission-mode auto` answers it.

**A source of your own.** *Adding a paper* in `papers/README.md`, *Adding a collection* in
`exams/README.md` and *Adding a textbook* in `book/README.md` list what a new source needs.
`CLAUDE.md` §1 says what the project formalizes, and §2.3 where the files go. Then ask for
one item as in step 3.

## How the library grows

A new source arrives as a new folder with its records: a textbook as its own Lake library
under `book/lean/<Book>/`, next to `Rubinstein`; a paper under `papers/lean/Papers/`; a
collection of problems under `exams/lean/Exams/`. Its records go under `ledger/`, and its
items into `ledger/STATUS.md`. `Papers` and `Exams` may import `Rubinstein`, never the
reverse. This repository is generated from the project's working repository by a script,
and its files are not edited by hand.
