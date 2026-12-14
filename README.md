<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/img/banner-dark.svg">
    <img src="docs/img/banner-light.svg" alt="Formal Economics. Economic theory, machine-checked. A Lean 4 library, its assumption records, and FormalEcon, the agents that built them." width="100%">
  </picture>
</p>

<p align="center">
  <a href="#quick-start"><img src="https://img.shields.io/badge/Quick%20start-2F5BFF?style=for-the-badge" alt="Quick start" height="34"></a>&nbsp;
  <a href="#use-the-library-in-your-own-project"><img src="https://img.shields.io/badge/Use%20the%20library-0B0E14?style=for-the-badge" alt="Use the library" height="34"></a>&nbsp;
  <a href="#run-formalecon-on-an-item-of-your-own"><img src="https://img.shields.io/badge/Run%20the%20agents-0B0E14?style=for-the-badge" alt="Run the agents" height="34"></a>&nbsp;
  <a href="https://formal-economics.github.io"><img src="https://img.shields.io/badge/Website-FF5A36?style=for-the-badge" alt="Website" height="34"></a>
</p>

<p align="center">
  <a href="https://github.com/formal-economics/formal-economics/actions/workflows/lean_action_ci.yml"><img src="https://github.com/formal-economics/formal-economics/actions/workflows/lean_action_ci.yml/badge.svg" alt="build"></a>
  <img src="https://img.shields.io/badge/Lean-4.31.0-2F5BFF" alt="Lean 4.31.0">
  <img src="https://img.shields.io/badge/built%20on-Mathlib-2F5BFF" alt="built on Mathlib">
  <a href="LICENSE"><img src="https://img.shields.io/badge/license-Apache%202.0-0B0E14" alt="Apache 2.0"></a>
</p>

**Formal Economics** is a Lean 4 library of economic theory, built on Mathlib. It covers
Lectures 1–9 of Ariel Rubinstein's *Lecture Notes in Microeconomic Theory: The Economic
Agent*, four research papers, and the six problem sets of MIT 14.121, a first-year
doctoral course in microeconomic theory. Each definition, result and answer comes with an
assumption record that matches each of its hypotheses to the words of its source.

The library was produced by **FormalEcon**, a multi-agent system described in the
accompanying paper. Lean checks every statement and every proof.

<table>
<tr>
<td width="33%" valign="top"><b>The library</b><br>Three Lean libraries: <code>Rubinstein</code> (the textbook), <code>Papers</code> and <code>Exams</code>.</td>
<td width="33%" valign="top"><b>The records</b><br>An assumption record for each definition, result and answer, and a status table of all items.</td>
<td width="33%" valign="top"><b>FormalEcon</b><br>The rules, the manuals and the instructions of each agent, so that you can run the system on an item of your own.</td>
</tr>
</table>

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

<details>
<summary>Map of the repository</summary>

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
| `docs/` | [how to read a result](docs/reading-a-result.md), [the agent system](docs/agents.md), and the figures of this page |

</details>

## Use the library in your own project

Use this repository's `lean-toolchain` in your Lake project and add to its `lakefile.toml`:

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

## How FormalEcon works

FormalEcon takes what a source asserts or asks and returns Lean statements, proofs and
records. It has two pipelines, one for results and one for problems, and both end in the
same checking stage.

<p align="center">
  <img src="docs/img/overview.svg" alt="The two pipelines of FormalEcon, the checking stage, Lean, and the library" width="840">
</p>

**Results.** A definition or a result passes through three stages: stating, proving and checking. Each
agent has one job. Only the statement writer and the prover write Lean; the other agents
report. The coordinator decides which agent works next and passes on earlier output word
for word.

<p align="center">
  <img src="docs/img/verify.svg" alt="The verification pipeline: nine agents in three stages, stating, proving and checking" width="840">
</p>

**Problems.** A problem is first cut into parts, and each part takes a route by what it asks: prove,
construct or disprove, decide, or characterize. The whole problem is checked once at the
end.

<p align="center">
  <img src="docs/img/problem.svg" alt="The problem pipeline: a problem is cut into parts, each part takes the route for its kind, and the whole problem is checked once at the end" width="840">
</p>

## Run FormalEcon on an item of your own

The agents run in Claude Code.

1. Install Claude Code, poppler, ripgrep and `python3`, and build the repository as in
   [Quick start](#quick-start).
2. Save the source's PDF where `book/README.md`, `papers/README.md` or `exams/README.md`
   says.
3. Start `claude` at the root of the repository and name the item and its page, for example:

   > Please formalize Definition 2 of Richter and Rubinstein (2019), the Λ-maxmin
   > representation on printed p. 1174, with the repository's agents. The PDF is at
   > papers/pdf/richter-rubinstein-2019-convex-preferences.pdf.

4. Answer at the three checkpoints. At the first, the coordinator shows the Lean statement
   and the choices its record discloses: compare them with the page.
5. Find the Lean file, the record and the item's row in `ledger/STATUS.md`.

[The agent system](docs/agents.md) lists the agents, the manuals and every step of a run.

## A result, as printed and in Lean

Arrow's theorem, from Lecture 9. The hypothesis `hX` renders the printed |X| ≥ 3 without
assuming that X is finite.

<p align="center">
  <img src="docs/img/arrow.svg" alt="Arrow's theorem as the textbook prints it and as the library states it" width="840">
</p>

To read any item, start from its row in `ledger/STATUS.md`, then read its Lean statement,
its docstring and its assumption record together. The record has one row for each
hypothesis and one for the conclusion; each row quotes the source and gives a status.
[How to read a result](docs/reading-a-result.md) explains the statuses and what the
library keeps when a result does not hold as printed.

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

In all, the three libraries hold 2,116 theorems and 742 definitions; most of the theorems
are lemmas used in proofs.

- *Proved with an added condition*: under the reading in its record, the result does not
  hold as printed, and every companion statement is proved: in most cases the printed
  statement with a condition added (for L04-C4, the printed claim with another example).
- *Open*: not proved yet. The four open items of Holmström (1979) are results whose
  companion statement is stated and not proved yet (`H79-P3`, `H79-R1`, `H79-R3`, `H79-R4`).
- *Stated precisely*: the answer adds to the claim of the part a condition that the sheet
  does not state, shows with an example, under the reading in its record, that the
  condition is needed, and proves the claim with it.
- *Discussion only*: the part states nothing to prove.

The library as a graph, from the paper: a line means that one item uses another. The
figure shows the whole library; this release does not contain the problem-set modules or
the examination.

<p align="center">
  <img src="docs/img/library.svg" alt="The library as a graph: definitions, theorems and problems by lecture, with a line for each use" width="840">
</p>

<details>
<summary>How the items are counted</summary>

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

</details>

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

## What is not included

This release does not contain the project's work on the textbook's problem sets (the
author provides solutions to instructors only), the qualifying examination that the paper
reports on (it is not ours to distribute), or the source PDFs.

<details>
<summary>More on what is left out, and on pointers that lead outside this repository</summary>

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

</details>

## Citation

If you use the library or FormalEcon, please cite the accompanying paper (reference to be added).

## Licence

Apache License 2.0; see [`LICENSE`](LICENSE). Quotations from the sources, in the records
and docstrings, remain under the terms of their original publication.

## Links

- Website: <https://formal-economics.github.io>
