# Formal Economics

*Economic theory, machine-checked.*

Formal Economics is a library of economic theory written in Lean 4 on top of Mathlib. It
formalizes the definitions and results of Lectures 1–9 of Ariel Rubinstein's *Lecture
Notes in Microeconomic Theory: The Economic Agent* and of four research papers, and the
questions of the six problem sets of MIT 14.121, a first-year doctoral course in
microeconomic theory. Each formalized definition, result and answer comes with an
assumption record that matches each of its hypotheses to the words of its source.

The repository contains:

- **the library**: three Lean libraries, `Rubinstein` (the textbook), `Papers` and `Exams`;
- **the records**: an assumption record for each definition, result and answer, and a
  status table of all items;
- **the system**: the rules and agent instructions of the multi-agent system that
  produced the library, described in the accompanying paper ([Running the agents](#running-the-agents)
  says how to start it on one item).

## Quick start

Install [elan](https://github.com/leanprover/elan), the Lean version manager. It installs
the Lean version named in `lean-toolchain` the first time you run `lake` in the
repository.

```sh
git clone https://github.com/formal-economics/formal-economics.git
cd formal-economics
lake exe cache get    # download Mathlib's compiled files
lake build            # build Rubinstein, Papers and Exams
```

`lake build Rubinstein` builds one library, and `lake build Rubinstein.Lecture02.Utility`
one module. Each declaration that uses `sorry` causes a warning (see
[About `sorry`](#about-sorry)); the build also prints linter warnings (unused variables,
long lines).

**Depending on the library.** Use this repository's `lean-toolchain` in your Lake project
and add to its `lakefile.toml`:

```toml
[[require]]
name = "FormalEconomics"
git = "https://github.com/formal-economics/formal-economics"
rev = "main"
```

Then run `lake update FormalEconomics` and `lake exe cache get`. For example:

```lean
import Rubinstein.Lecture02.Utility

open Rubinstein.Lecture01 Rubinstein.Lecture02

-- Lecture 2, p. 14: on a finite set, every preference relation has a utility
-- representation whose values are natural numbers.
example {X : Type} [Finite X] (w : WeakPreference X) :
    ∃ N : X → ℕ, Represents w (fun x => (N x : ℝ)) :=
  WeakPreference.exists_natValued_representation w
```

`WeakPreference X` is the textbook's preference relation on `X` (Lecture 1);
`Represents w U` says that `U : X → ℝ` represents it (Lecture 2).

## Map of the repository

| Path | What it holds |
|---|---|
| `book/lean/Rubinstein/` | Lean library `Rubinstein`: the textbook, one folder per lecture (`Lecture01` … `Lecture09`); root file `book/lean/Rubinstein.lean` |
| `book/README.md` | the textbook, the version the records cite, and where to put your own copy |
| `papers/lean/Papers/` | Lean library `Papers`: one folder per paper; root file `papers/lean/Papers.lean` |
| `papers/README.md` | the four papers and where to obtain them |
| `exams/lean/Exams/MIT14121/` | Lean library `Exams`: MIT 14.121, Problem Sets 1–6; root file `exams/lean/Exams.lean` |
| `exams/README.md` | the MIT problem sheets and where to obtain them |
| `exams/pdf/` | `mit-14121/SOURCES.txt`, the address of each problem sheet, and `fetch.sh`, which downloads the sheets |
| `ledger/book-reference/`, `ledger/paper-reference/`, `ledger/exam-reference/` | the assumption records, one file per lecture, paper or problem set |
| `ledger/book-reference/_format.md` | the format of a record and the meaning of each status |
| `ledger/book-reference/_precedents.md`, `_printings.md` | the index of classification precedents, shipped without its rows, and the printing register |
| `ledger/STATUS.md` | one row per item: ID, kind, source reference, Lean location, status |
| `CLAUDE.md` | the rules every agent works under |
| `.claude/agents/` | the instructions of each agent, one file per agent |
| `notes/` | the pipeline manuals, and the agents' memory files, shipped as templates |
| `tools/check_ledger_tables.py` | a check of the tables in the records; `--census ledger/*-reference/[A-Z]*.md` counts the statuses of the records |
| `tools/wt_add.sh`, `tools/wt_remove.sh` | create and remove the git worktree of one unit when several run at once (`notes/parallel-workflow.md`) |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | the build: Lean 4 with Mathlib, package `FormalEconomics` |
| `.github/workflows/lean_action_ci.yml` | builds the three libraries on every push and pull request |

## How to read a result

Start from the item's row in `ledger/STATUS.md`: its place in the source, its Lean
declaration and its status. `DONE` means finished, with no `sorry`, and accepted after the
checks; the legend at the top of that file lists the other statuses. An ID names its
source: `L02-C2` is in Lecture 2, `MIT3-P2` is Question 2 of MIT Problem Set 3, and
`H79-…`, `KT79-…`, `KG11-…` and `RR19-…` belong to the four papers.

Then read three things together:

1. **The Lean statement**, in the file that the row names.
2. **Its docstring**, which names its place in the source and, in most files, the item and
   its record.
3. **Its assumption record**, under the heading `### <ID> — <Lean name>` (for an MIT
   question, the ID with a sub-target suffix, such as `MIT3-P2-T1`) in the record file of
   its source (`ledger/book-reference/Lecture02.md` for `L02-C2`). It has one row
   for each hypothesis of the Lean statement, instances included, and one for the
   conclusion. A row quotes the source, names the Lean hypothesis and gives a status, with
   a reason where the status needs one. In the records of the papers and the problem
   sets, "book" means the paper or the problem sheet.

Three of the five rows of entry `L02-C2`, the theorem used above (cells shortened, reasons
left out):

| Book hypothesis | Lean hypothesis | Status |
|---|---|---|
| `X` a **finite** set | `[Finite X]` | FAITHFUL |
| `≿` a preference relation on `X` | `(w : WeakPreference X)` | FAITHFUL |
| — (conclusion) — an ℕ-valued utility representation **exists** | `∃ N : X → ℕ, Represents w (fun x => (N x : ℝ))` | FAITHFUL |

The paper that describes the system names each status in words; the records print a
label:

| Paper | Record | Meaning |
|---|---|---|
| as printed | `FAITHFUL` | The source prints it, in the result itself or in its context, such as the setup of the model or a definition the result uses. |
| Lean-only | `LEAN-ONLY` | It is needed only to write the statement in Lean, and it changes nothing in the mathematics. |
| shown needed | `BOOK-ISSUE` | The result's own statement does not carry it, and the row's reason says why the statement needs it under the reading in the record: in most rows, a counterexample to the statement without it. In the record of a statement kept as printed, the label instead marks the printed clause at issue. |
| ours | `OUR-ANSWER` | The source asks for an object and does not define it, so the project defines it. The record and the docstring say that the definition is ours. |
| (a fault) | `DRIFT` | None of the above. The statement is rewritten, and an item with such a row is not counted as finished. |

Where a word of the source can be read in more than one way, the record says which
reading the statement takes. Records filed before the rule on a result's printed context
(`CLAUDE.md` §2.8) may still mark `BOOK-ISSUE` a condition that the source states in the
model's setup. In the records, `⟨unset⟩` marks a precedent key with no canonical wording
yet, and `⟨pending first gate⟩` stands where the pointer to a gate's record is not filled in
yet.

**When a result does not hold as printed** (under the reading in its record), the library
keeps two statements. One is the statement as printed: its item has the status
`BOOK-ISSUE` in `ledger/STATUS.md`, and where the record names a Lean declaration for it,
that declaration carries `sorry`. The other is a companion statement, in most cases the
printed statement with a condition added (L04-C4's keeps the printed claim and replaces the
printed example); its record marks what it adds `BOOK-ISSUE`, and its row in
`ledger/STATUS.md` reads `DONE` once it is proved. The records and docstrings call the two a
book-literal record and a self-set target.

The record of a statement kept as printed gives the ground: a counterexample, or the
finding that the printed sentence determines no predicate. For most of the textbook's
items the counterexample is also a Lean theorem in this release, usually with a row of its
own in `ledger/STATUS.md` (`…-refute`); the module of `L04-C4-refute` is not part of this
release. For the four papers and the MIT problem sets it is stated in the record. Theorem
names containing `_is_false` or `refuted`, and the files `…Refutation(s).lean`, prove that a
statement as its record reads it fails on an example. The `ms_`, `gs_` and `djl_` theorems
concern Lecture 9's one-sentence summaries of three cited theorems as their records read
them, not the cited papers.

In the records, docstrings and rule files, the working words *false*, *falsity*,
*refuted*, *defective*, *corrected version*, the label `BOOK-ISSUE` and wording of the same
kind describe a statement under the reading its record states. They make no claim about
the source beyond that reading.

**Records owed re-filing.** `CLAUDE.md` §2.8 says where a condition counts as printed for a
result: in its own statement or in its printed context, which that section lists. The rule
is not retroactive. The records listed in the header of `ledger/STATUS.md` were filed before
it and are owed a re-filing under it. In them a row may mark `BOOK-ISSUE` a condition that
the source states in the result's context, and a record's counterexample may break a
condition that the source states there. Until they are re-filed, their `BOOK-ISSUE` rows
concern the statement as the record reads it, not the source.

## What is formalized

Definitions and results that the source states:

| Source | Lean | Definitions | Results | Proved as printed | Proved with an added condition | Open |
|---|---|---|---|---|---|---|
| Rubinstein, *Lecture Notes in Microeconomic Theory*, Lectures 1–9 | `Rubinstein` | 54 | 66 | 58 | 7 | 1 |
| Richter and Rubinstein (2019), "Convex preferences: A new definition" | `Papers.RichterRubinstein2019` | 1 | 1 | 1 | 0 | 0 |
| Kamenica and Gentzkow (2011), "Bayesian Persuasion" | `Papers.KamenicaGentzkow2011` | 18 | 14 | 12 | 2 | 0 |
| Kahneman and Tversky (1979), "Prospect Theory" | `Papers.KahnemanTversky1979` | 6 | 20 | 11 | 9 | 0 |
| Holmström (1979), "Moral Hazard and Observability" | `Papers.Holmstrom1979` | 1 | 9 | 1 | 4 | 4 |

Questions that the source poses:

| Source | Lean | Problems | Parts | Answered | of which stated precisely | Discussion only |
|---|---|---|---|---|---|---|
| MIT 14.121 *Microeconomic Theory I*, Problem Sets 1–6 | `Exams.MIT14121` | 22 | 53 | 50 | 6 | 3 |

*Proved with an added condition*: under the reading in its record, the result does not
hold as printed, and every companion statement is proved: in most cases the printed
statement with a condition added (for L04-C4, the printed claim with another example).
*Open*: not proved yet. The four open items of Holmström (1979) are results whose
companion statement is stated and not proved yet (`H79-P3`, `H79-R1`, `H79-R3`, `H79-R4`).
*Stated precisely*: the answer adds to the claim of the part a
condition that the sheet does not state, shows with an example, under the reading in its
record, that the condition is needed, and proves the claim with it. *Discussion only*: the
part states nothing to prove. In all, the three libraries
hold 2,123 theorems and 743 definitions; most of the theorems are lemmas used in proofs.

Counts are one per item ID without a suffix (`-book`, `-refute`, `-companion`, `-interior`,
`-twoinputs`, `-pref`, …, or a part in parentheses), except that L09-C3(MS), (GS) and (DJL)
count as results; the example L02-EX1 and the self-set target RR19-S1 are not counted. The
kinds Definition, Definitions, Condition and Assumption count as definitions, and every
other kind counts as a result. Two textbook items also keep a book-literal record but are
not results in the table: L06-C10, example 6 of the definition L06-D8, and the definition
L04-D15, whose range clause the 2025
printing lacks.

The accompanying paper reports these items in a table. Its totals also cover the textbook's problem sets
and an examination, which this release does not contain.

### About `sorry`

14 declarations in this release use `sorry`. 9 of them register a printed statement
as its record reads it, next to a companion statement; they carry `sorry` by design.
The other 5 belong to items that are still open. Do not use either kind as a lemma. The
items are listed in `ledger/STATUS.md`: a statement kept as printed has the status
`BOOK-ISSUE`, and an open item the status `STATED` or `PARTIAL`. To check a theorem
before you rely on it, run `#print axioms` on it: `sorryAx` in the output means
that it depends on a `sorry`.

| Declaration | File | Kind |
|---|---|---|
| `Rubinstein.Lecture04.isConvex1_iff_psiConvex_book` | `book/lean/Rubinstein/Lecture04/PsiConvexityInterior.lean` | statement kept as printed |
| `Rubinstein.Lecture01.WeakPreference.riskAverse_iff_concaveOn_book` | `book/lean/Rubinstein/Lecture08/RiskAversion.lean` | statement kept as printed |
| `Rubinstein.Lecture09.exists_nondictatorial_SWF_of_card_two_book` | `book/lean/Rubinstein/Lecture09/Independence.lean` | statement kept as printed |
| `Exams.MIT14121.PS5.deadweightLoss_measures_deriv_book` | `exams/lean/Exams/MIT14121/DeadweightLossSign.lean` | statement kept as printed |
| `Exams.MIT14121.PS3.isElasticityOfSubstitution_cesUtility_book` | `exams/lean/Exams/MIT14121/ElasticityOfSubstitution.lean` | statement kept as printed |
| `Exams.MIT14121.PS2.expectedFine_lt_meterCost_of_bothGroupsNonempty` | `exams/lean/Exams/MIT14121/FeedingPopulation.lean` | statement kept as printed |
| `Exams.MIT14121.PS5.exists_ne_areSubstitutes_book` | `exams/lean/Exams/MIT14121/SubstitutesExistence.lean` | statement kept as printed |
| `Papers.Holmstrom1979.SignalModel.exists_dichotomousContract_of_valuable` | `papers/lean/Papers/Holmstrom1979/DichotomousContract.lean` | statement as the record reads it (re-filing owed) |
| `Papers.Holmstrom1979.SignalModel.valuable_given_iff_informative_given` | `papers/lean/Papers/Holmstrom1979/ValueOfAdditionalSignal.lean` | statement kept as printed |
| `Rubinstein.Lecture04.aux_residue_nonorigin_witness` | `book/lean/Rubinstein/Lecture04/Differentiability.lean` | open |
| `Papers.Holmstrom1979.SignalModel.aux_r4_ce_integrable_residual_unconfined` | `papers/lean/Papers/Holmstrom1979/AdditionalSignalCertaintyEquivalent.lean` | open |
| `Papers.Holmstrom1979.SignalModel.aux_gen_ce_integrable_residual_unconfined` | `papers/lean/Papers/Holmstrom1979/CertaintyEquivalentRule.lean` | open |
| `Papers.Holmstrom1979.SignalModel.exists_dichotomousContract_of_valuable_of_riskAverse_of_concave` | `papers/lean/Papers/Holmstrom1979/DichotomousContract.lean` | open |
| `Papers.Holmstrom1979.GeneralSignalModel.valuable_of_informative` | `papers/lean/Papers/Holmstrom1979/NonseparableValueOfInformation.lean` | open |

## The agent system

The library was produced by the multi-agent system that the accompanying paper describes. A definition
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
   `python3`, clone the repository, and build it as in [Quick start](#quick-start).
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

## What is not included

This release does not contain the project's work on the textbook's problem sets (the
author provides solutions to instructors only). A few lecture results also settle a
problem-set question, and a few definitions that a problem introduces are in the lecture
modules. Records, docstrings and rule documents also name declarations of the problem-set
modules, which are not part of this release. Nor does the release contain
the qualifying examination that the paper reports on (it is not ours to distribute), the
source PDFs, the pipeline's run history, the operator manual of the textbook problem-set
campaign (`notes/ps-campaign-runbook.md`), or the run banners of the working
`ledger/STATUS.md`.

Commit hashes, precedent keys (`P-…`; the precedent index ships empty), and pointers into
`ledger/audit-log/`, `ledger/panel-rulings.md` and `ledger/book-reference/ProblemSet*.md`,
or to notes and rulings "recorded in `ledger/STATUS.md`", refer to the project's working
records, which are not part of this repository. This holds for the records, the Lean
docstrings and the instructions alike. Files the agents create as they run (audit-log
slices, `blocked.md`, `panel-rulings.md`, `ledger/.session-lock`, `scratchpad/`) are
created on first use.

## Citation

If you use this library or the system, please cite the accompanying paper (reference to be added).

## Licence

Apache License 2.0; see [`LICENSE`](LICENSE). Quotations from the sources, in the records
and docstrings, remain under the terms of their original publication.

## Links

- Website: <https://formal-economics.github.io>
- Paper: to be added
