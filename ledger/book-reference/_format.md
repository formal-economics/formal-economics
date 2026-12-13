# book-reference — format spec & example entry

This is the **format spec** for the faithfulness ledger. The ledger itself — the
**single source of truth** for auditing faithfulness — is a line-by-line
correspondence between each Lean main theorem and the hypotheses of the original
result in Rubinstein, split into **one file per lecture / problem set** alongside
this one (`Lecture01.md`, …). Its job is to make *hypothesis
laundering* (see CLAUDE.md §2.5) impossible to hide — every hypothesis a Lean
signature declares (typeclass instances included) is recorded in the per-lecture
file and classified against the book. When working an item, read this spec + that
item's lecture file only.

## Scope: what gets registered

- **Main theorems** — any formally stated Definition / Claim / Lemma / Theorem in
  the book, plus any principal formalization target we set ourselves.
  **Registration is mandatory.**
- **Auxiliary / internal lemmas** — steps introduced only to prove a main theorem.
  **Not registered here** (registering them would bloat the ledger). Their nature
  is recorded only as an inline code comment.

## Entry format

Each entry is **slim**: the per-hypothesis table is the core; surrounding prose is
kept to what the table cannot carry. An entry has exactly these parts.

1. **Heading** — `### <ID> — <Lean name>` (e.g. `### L01-C1 — Rubinstein.Lecture01.Preferences.strict_trans_indiff`).
   **The one exception — an *unrenderable* book-literal record (a printing-damage record).**
   A book-literal record (the two-entry discipline's book-side half, `CLAUDE.md` §2.8)
   normally names a Lean declaration — the printed sentence stated and left `sorry`. But where the sentence **as the project's own copy prints it**
   determines no predicate — a blank quantifier range, a dangling clause, a lost condition:
   damage in the ink, never a modeling dispute — no declaration can carry it: every
   candidate declaration elects a completion the page does not make, and filing that
   election under the book's ID is the silent fix (`CLAUDE.md` §2.5, §7 red line 5). Such an
   entry takes the heading `### <ID> — (no Lean declaration: the sentence as printed
   determines no predicate)`, its *Lean* cells read `none`, and its Reason states **what is
   missing and how that was established** (a page render, a prior printing, a compiling
   artifact). **Attaching a Lean declaration to such a record is the defect, not the
   omission** — elected or recovered content belongs, openly, to the paired entry, never to
   the record of the damaged ink. Four limits bind:
   - **"Unrenderable" is a fact about this copy's ink, never about the content.** Content
     recovered from an owner-ruled box-1 source (an earlier intact printing — owner ruling
     2026-07-30) is rendered in the **paired** entry, and the recovery does not retire this
     record (that ruling's half 2). Whether a recovered-content case keeps a paired
     book-literal record or a defect note on the FAITHFUL row is the statement-smith's
     election, checked by the audit gate (the ruling assigns it so).
   - **A grammatically complete sentence is outside this exception**, however contested its
     faithful rendering — that is FORK / DRIFT territory under the ordinary rules.
   - **This block fixes shape only; it assigns no status.** The record's row is classified
     by the audit gate under `CLAUDE.md` §2.8 like any other, and the item stays under the
     two-entry discipline's book-literal machinery (never `DONE`, awaiting the owner on the
     printed text — **answered standingly by `OWNER RULING 2026-08-10`, `ledger/STATUS.md`:
     the printed text is never amended, so that record is terminal and finished, not
     pending. The *shape* question in the next sentence is a different, still-open
     question and is untouched by that ruling**). The recorded mismatch between §2.8's box-3 artifact sentence (a
     compiling counterexample) and a blank — which is no false sentence — is **open and
     reserved to the owner**; an entry filed under this shape states that mismatch plainly
     rather than stretching either text.
   - **The establishment evidence certifies the missingness fact only** — what the page
     prints and what is gone — and may never be cited as a falsity counterexample.
   *(Adjudicated 2026-07-30 by the owner-delegated adversarial panel on "whether the
   unrenderable book-literal record form stands", replacing the provisional
   coordinator-recorded text of 2026-07-28 (`2a3289b`); the panel verdict is recorded in
   `STATUS.md`'s run banner.)*
   For an item rendered as several Lean declarations, the heading names the principal
   one and a **Lean names** bullet lists the rest.
2. **Identity line(s)** — `**Book:**` (lecture, page, book numbering) · `**Type:**`
   (Definition / Claim / Lemma / Theorem — the durable kind only; **no** `sorry`/proof
   status) · `**Statement:**` (one-sentence paraphrase of the book's result).
   - The `**Statement:**` field is **omitted** where the entry's cited page prints **no
     claim** and **no assertion is yet registered** under the entry — the Route-C
     proposition under investigation, its `**Type:**` clause recording *"not yet resolved
     … with no side taken"* — **provided** the printed question stands verbatim with its
     page both in the `— (conclusion) —` row and in the declaration docstring. Where an
     assertion **is** registered — a resolved direction, a Route-D answer form, a
     corrected self-set target — the field is written as prescribed above.
     (`ledger/panel-rulings.md`, 2026-08-21, `PS7-P1(a)-T2`.)
3. **Modeling note** (only when a non-trivial encoding/design call was made) — **one
   line** naming the decision and pointing to the code docstring, which holds the full
   rationale. Do **not** re-argue it here; the ledger references, it does not duplicate.
   Omit this part entirely when there is no judgment call.
4. **Hypothesis table** — the core. One row per **Lean** hypothesis, **including every
   typeclass instance constraint** (`[Fintype X]`, `[LinearOrder X]`, `[DecidableEq X]`,
   …; instances are implicit hypotheses and the easiest silent weakening). Columns:

   | Book hypothesis | Lean hypothesis | Status | Reason |

   - *Book hypothesis* — the matching book premise (or `—` if none).
   - *Lean hypothesis* — the literal Lean binder / field / instance.
   - *Status* — exactly one of **FAITHFUL** / **LEAN-ONLY** / **OUR-ANSWER** /
     **BOOK-ISSUE** / **DRIFT**, decided by the four-box rule below — never case by case.
     **`OUR-ANSWER` is decided by the authored-deliverable rule and is legal on a row
     registering an object the cited page printed an instruction to supply and rendered
     nowhere** — a Route-D answer form, or a `— (definiens) —` row on **any route**
     (`OWNER RULING 2026-09-17`). On a **binder, an instance or a conclusion** row it is
     itself DRIFT. Where the printed instruction fixes a **number**, one such row per
     authored object; otherwise at most one per entry. **Widened by `OWNER RULING 2026-09-01` (recorded at `ledger/book-reference/_precedents.md` key `P-11`):** where the cited page prints only a **question** and prints **no formula** for the prose describing the object it asks about, the entry's registered **reading `R`** is rowed under the fixed sentinel `— (our reading R) —` and classified by this same rule, on `P-11`'s mechanical discriminator and its **SAFETY PROPERTY** — every non-equivalent reading registered as its own target, none elected, non-equivalence earned by a compiling separating artifact; register only one and the row is **DRIFT**. It does **not** reach a FORK between two notions the book **does** print. Still at most **one** `OUR-ANSWER` row per entry. **Widened again by `OWNER RULING 2026-09-01 (b-paren)` (recorded at `ledger/book-reference/_precedents.md` key `P-12`):** where the cited page prints a term **bare** inside a **question** and the book prints **two or more** non-equivalent definitions of that term, each already registered, the entry's registered **reading `R`** is rowed under the fixed sentinel `— (unelected reading R) —` and classified by this same rule, on `P-12`'s mechanical discriminator and its **SAFETY PROPERTY** — every printed definition registered as its own target and answered on its own merits, none elected, non-equivalence earned by a compiling separating witness, and the **answers coinciding** under every registered reading, earned by a compiling artifact; register only one and the row is **DRIFT**. Still at most **one** `OUR-ANSWER` row per entry.
   - *Reason* — required on **LEAN-ONLY**, **OUR-ANSWER**, **BOOK-ISSUE**, and **DRIFT**
     rows (why it changes no mathematics / the canonical declaration sentence + the
     `FROZEN <sha>` line / which counterexample makes it load-bearing and where the
     paired book-literal record lives / why it is drift); `—` allowed on a
     plainly-FAITHFUL row.
   - **Pipes.** Every literal `|` in any of the four cells is written `\|`, code spans
     included (the pipe rule, in *Iron laws* below). `python3 tools/check_ledger_tables.py`
     must exit 0 on the slice in the same change.

   For a theorem, the **conclusion** is shown as a final `— (conclusion) —` row so the
   reader sees it is in the conclusion, not laundered into the hypotheses.

   On a **Route-D** item the registered answer form `F` additionally gets its own row
   under the fixed sentinel `— (answer form F) —`. **No other row's shape changes.**
**Items 5, 6 and 7 are ONE LINE each, and this is enforced, not aspirational.** A trailing
clause appended to one of these bullets is durable prose sitting where no compiler checks it,
and it is a measured defect source: `PS6-P1(a)`'s **Laundering** bullet had grown to four
lines, and its tail — *"and structurally none is possible: …"* — was round 7's condemned host
`[A1]`, standing unchanged since before round 4 passed the statement. If the fact will not fit
on the line, it is not a bullet: it belongs in the row's *Reason*, in a docstring with its
warrant, or nowhere.

5. **Instances** — one line: the exhaustive list of typeclass instances on the carrier,
   or `none`. (Lets the audit gate/script confirm the table's instance rows are complete.)
6. **Laundering check** — one line: confirm nothing meant to be *proven* sits among the
   hypotheses (for a Definition: that it has no conclusion to launder).
7. **Verdict** — one line: the **faithfulness outcome only** (`all FAITHFUL` / lists
   any LEAN-ONLY / **names every OUR-ANSWER row, with its count and shape, in the canonical wording** **or, under `OWNER RULING 2026-09-01` / key `P-11`, the `— (our reading R) —` row in its canonical wording** **And, under `OWNER RULING 2026-09-01 (b-paren)` / key `P-12`, likewise a `— (unelected reading R) —` row, where the cited page prints a term bare inside a question and the book prints two or more non-equivalent definitions of it, all registered, none elected, and the answers coinciding.**
   / **names any BOOK-ISSUE row with its paired book-literal entry ID — or, where the printed-question carve-out applies (owner ruling 2026-08-04a), states in its place that no paired entry is owed, the cited page printing only a question** /
   **flags any DRIFT**). It records **no transient proof-status** — no
   `sorry` / build / `#print axioms` state. That status is not persisted in the ledger;
   it lives where it self-refreshes or is written by its proper owner: `STATUS.md`, the
   live `lake build`, and the per-lecture audit log (`audit-log/…`).

### Status — the four-box rule (owner policy 2026-07-27; `CLAUDE.md` §2.8)

**Apply the four tests in order and take the first that fires. This is mechanical — it
replaces every case-by-case judgment about which label a hypothesis "deserves."**

| # | Test on the Lean hypothesis | Status |
|---|---|---|
| 1 | **The book prints it**, in the result's printed context as `CLAUDE.md` §2.8 defines it (or it is a faithful domain / well-definedness side condition the dependency already carries) ⟨**OPEN FORK — OWNER INPUT OWED**: this parenthetical exists here but **not** in `CLAUDE.md` §2.8 box 1, and the divergence is the demonstrable generator of a 10-row split in the corpus (6 rows filed FAITHFUL on this clause, 4 filed LEAN-ONLY on the same situation). Until the owner rules which text stands, **do not** rely on the parenthetical to create a *new* FAITHFUL row: file the situation under precedent key `P-1` in `_precedents.md` and follow whatever box that row already carries. Recorded 2026-07-27. A side condition printed in the result's printed context is box 1 once its import test admits it (`CLAUDE.md` §2.8, `OWNER RULING 2026-11-15`); the fork stays open only for one printed nowhere there.⟩ | **FAITHFUL** |
| 2 | **Without it the statement cannot be written in Lean at all** — typing, decidability, universes, partial functions | **LEAN-ONLY** |
| 3 | **Without it the theorem is false or vacuous**, the condition printed nowhere in the result's printed context — so the book's printed sentence is defective | **BOOK-ISSUE** |
| 4 | Anything else (added / dropped / strengthened, an extra instance, a condition that merely eases the proof) | **DRIFT** |

- **FAITHFUL** — box 1. Reason optional, except on a condition printed in the result's printed
  context but not in its own statement: there the *Reason* names the import artifact (the printed
  proof step with its page, or the compiling counterexample), or the key that carries it without
  one (`P-107`) (`CLAUDE.md` §2.8).
- **LEAN-ONLY** — box 2, and **strictly limited to conditions that change no mathematical
  content**. **Reason mandatory:** why no mathematics changes. A condition whose removal
  makes the statement **false** is **never** LEAN-ONLY, however good the reason —
  *"the book presupposes it anyway"* included. **Any doubt about content-neutrality
  resolves to BOOK-ISSUE, never LEAN-ONLY.**
- **BOOK-ISSUE** — box 3: book-absent **and** load-bearing. *Book-absent* means printed nowhere
  in the result's printed context (`CLAUDE.md` §2.8, `OWNER RULING 2026-11-15`); a condition
  printed there is box 1 once its import test admits it. The *Reason* of a box-3 row carries the
  fixed clause `printed nowhere in the result's printed context (pages read: ⟨pages⟩)`, and on the
  falsity arm the counterexample's artifact also proves that the witness satisfies every
  condition printed there. Because box 3 is a **falsity
  claim**, it is earned exactly as `CLAUDE.md` §2.10 requires — a **compiling
  counterexample** (the statement without the condition shown false / vacuous), never
  prose. **Reason mandatory:** the counterexample artifact + the ID of the paired
  book-literal entry. Its **fixed disposition is two entries, never one**:
  1. the book's printed sentence stays registered **verbatim and untouched**, its item
     recorded `BOOK-ISSUE` in `STATUS.md` — **never `DONE`**, awaiting the owner's
     ruling on the printed claim (`notes/problem-workflow.md` §4.2). **That ruling has
     been given, standingly** (`OWNER RULING 2026-08-10`, `ledger/STATUS.md`;
     `CLAUDE.md` §2.8): the printed sentence is **never** amended, for every item present
     and future, so this record is at its **terminal, finished** state — not a pending
     debt, not awaiting anyone, and a run ending with such items outstanding is
     **complete**. **It changes nothing in this spec:** both entries stay mandatory (an
     orphan is still `ORPHAN-BOOK-ISSUE`), box 3 stays a falsity claim **earned** by a
     compiling counterexample, the audit gate still owns that verdict — whether a given
     row is correctly filed box 3 stays the gate's question — and no hypothesis may be
     added to rescue the printed claim;
  2. **our corrected version is registered separately as a self-set target**, its added
     condition **stated openly** in this row, in the code docstring, and in `STATUS.md`.
     That entry may reach `DONE`; it is faithful to *our* target, never presented as the
     book's printed claim.
  **A BOOK-ISSUE row never stands alone.** A corrected entry with no paired book-literal
  record means the book's false claim was silently "fixed" — laundering (`CLAUDE.md`
  §2.5, §7 red line 5).
- **DRIFT** — box 4. **A red alert: a main theorem carrying any DRIFT must never be
  marked done.** **Reason mandatory.**

### Status on an authored deliverable — the authored-deliverable rule (`CLAUDE.md` §2.8)

The four boxes classify **hypotheses**. Further rows are classified by this rule: those
registering an object the **cited page printed an instruction to supply and rendered
nowhere**. **Two shapes, and no third** (`OWNER RULING 2026-09-17`): **(1)** on a
triage-typed **CHARACTERIZE** (Route D) item, the **answer form `F`** — the single `def`
the entry's Lean-names bullet registers as `F` — rowed under `— (answer form F) —`;
**(2)** on **any route**, a **`— (definiens) —`** row registering an object a printed
instruction on the item's own cited page (*"define / suggest / formulate / state …"*)
demands and renders nowhere.

**Boxes 2 and 3 are closed to an authored deliverable, always.** LEAN-ONLY on one is
laundering's filing variant (the authored object *is* the mathematical content);
BOOK-ISSUE is a falsity claim about a **printed sentence**, which a book-silent
deliverable does not have — and an `F`-side box 3 would turn the very object blocking the
hard direction into a licence to *enlarge* the answer. So the row takes one of exactly
three labels, decided by **transcribing the cited page**:

| # | Test on the registered object | Status |
|---|---|---|
| 1 | *(shape 1 only)* The cited page **prints the answer form**, and the audit gate holds a **compiling `F_book ↔ F_Lean`** (`F_book` an independent rendering of the printed sentence) | **FAITHFUL** — by correspondence, never by citation |
| 2 | The cited page **prints only the question** ("characterize …", "what can you say about …") **or only the instruction to supply the object** ("define / suggest / formulate / state …"), rendering no definiens, criterion or content for it | **OUR-ANSWER** |
| 3 | A **compiling separating witness** survives between the printed form and ours; or an `OUR-ANSWER` row is missing any of its four presences; or the freeze is broken | **DRIFT** |

*(Test 1 cannot fire on shape 2 — the page's printing no content is shape 2's trigger — so
a shape-2 row is **always `OUR-ANSWER`**. Where the page **does** print a description or a
criterion, the deliverable renders printed text and the row is **box 1 FAITHFUL on the
transcription, with the rendering election disclosed** — not this rule's situation at all;
see `_precedents.md` `P-15`, `P-23`, `P-25`, `P-27`.)*

*(Neither artifact compiling on a printed `F` is a **FORK** finding, adjudicated as any
FORK — never a FAITHFUL rendered on prose.)*

- **OUR-ANSWER** — box 2 of this rule. It is **not** FAITHFUL (there is no book sentence to
  be faithful to) and **not** DRIFT (nothing was reshaped). **An `OUR-ANSWER` item reaches
  `DONE` on the pipeline's own verdict** — audit gate → reviewer → problem-supervisor —
  with **no per-item owner election** (owner ruling 2026-07-27). **Reason mandatory**, and
  its disposition is fixed: **the open declaration, one sentence, three places.** The
  *Book hypothesis* cell carries the book's printed **question** (shape 1) or printed
  **instruction** (shape 2) quoted verbatim with its page; and **the sentence the shape
  picks** stands **character-for-character** in this row's *Reason*, in the **registering
  declaration's docstring**, and in the item's `STATUS.md` note. It is never paraphrased
  and never blended:

  > `ANSWER-FORM: OURS — the book prints only the question; F is ours, not Rubinstein's.`

  > `ANSWER-FORM: OURS — the book prints only the instruction to supply it; this object is ours, not Rubinstein's.`

  On an entry whose source is not the Rubinstein book, the sentence ends `not the source's.` in place of `not Rubinstein's.`; an entry filed earlier with `not Rubinstein's.` stands as filed until it is re-filed.

  The entry's **Verdict** line names the count and the shape — *"one **OUR-ANSWER** row
  (the Route-D answer form, openly ours; the book prints only the question)"*, or
  *"⟨n⟩ **OUR-ANSWER** row(s) (the authored deliverable(s), openly ours; the book prints
  only the instruction to supply them)"* — **never "all rows FAITHFUL"**. Any
  one of the four presences missing ⇒ the row is **DRIFT**.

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
- **The freeze — mandatory on every `OUR-ANSWER` row, both shapes, both provenances.** The
  authored deliverable is frozen at **the
  commit that registers it** — the statement-smith's own commit; the row records
  `FROZEN <sha>` of that commit, **together with the unregistered helper `def`s it unfolds
  to**. The old anchor — the commit of the audit gate's statement-only early-pass
  `AUDIT-VERDICT` — no longer exists: on a Problem Set that pass folds into the one
  per-problem gate (`CLAUDE.md` §2.10, *The per-problem audit gate*, owner ruling
  2026-09-02). **The sha is written in the immediately following commit, by the same
  statement-smith, as the closing half of the same change:** a row cannot carry its own
  commit's sha, so the smith commits the registration, reads that commit's sha, writes
  `FROZEN <sha>` into the row, and commits that. The change is **not finished until both
  commits land** — which is precisely what the iron law *"No unfrozen `F`"* below already
  says; no new law is added here. It is **not** a placeholder under durable-prose rule 3
  (`CLAUDE.md` §2.10), because nothing is written about a value that does not yet exist.
  **Not retroactive:** a row already carrying `FROZEN <sha>` under the **old** early-pass
  anchor stands **exactly as written** — re-anchoring it is **not owed**, and no gate
  condemns it on this ground. **Everything else about the freeze is unchanged.** Changing
  `F` — its own body or any named helper — **after a prover has been dispatched** on either
  direction is **DRIFT** whatever the new `F`'s merits, and escalates to the **owner** (a
  scoping call), never to a quiet re-seal. Dispatch is read off the audit-log slice,
  `blocked.md`, and `STATUS.md` — **never** off whether a `sorry` was removed; an ordinary
  `BLOCKED` **is** a dispatch. A change with no dispatch yet is not a break: re-freeze at
  the commit that registers the new `F`.

## Iron laws

- **No backlog.** A main theorem's ledger entry is written/updated in the *same*
  change as its signature. A lagging ledger is unfinished work.
- **No unclassified hypothesis.** Every Lean hypothesis — instances included, however
  harmless (`continuous`, `finite`, `strict`, `decidable`, …) — has a row and a status.
  An unregistered or unclassified hypothesis is never acceptable.
- **No orphan BOOK-ISSUE.** A BOOK-ISSUE row obliges the paired **book-literal entry**,
  named in the row and registered `BOOK-ISSUE` (never `DONE`). A corrected target without
  it is a silent rescue of a false book claim. **Exception — the printed-question carve-out
  (owner ruling 2026-08-04a, stated in full at the end of this file):** where the cited page
  prints only a **question** and no claim, there is no printed sentence to register, the
  paired entry is **not owed**, and its absence is **never** `ORPHAN-BOOK-ISSUE`. The
  honesty obligation is carried by the `OUR-ANSWER` discipline instead. This is the **only**
  exception; provenance is settled by transcribing the cited page, never by inference.
- **No case-by-case status.** The four-box rule decides the label; a row whose Reason
  argues *why this one deserves a gentler label* is itself the defect the rule replaced.
- **No book-absent FAITHFUL binder.** A row whose *Lean* cell is a **binder or a typeclass
  instance** and whose *Book* cell carries no transcribed book text (`—`, "no book
  premise", "book-absent") may **never** be FAITHFUL — it is box 2, 3, or 4, each with its
  mandatory artifact. Finding: `NO-BOOK-FAITHFUL` → DEFECT → statement-smith.
- **No mis-scoped `OUR-ANSWER`.** `OUR-ANSWER` is legal on a row registering an **authored
  deliverable** — an object the cited page printed an instruction to supply and rendered
  nowhere: a registered Route-D answer form, or a `— (definiens) —` row on **any route**
  (`OWNER RULING 2026-09-17`) — and nowhere else. On a **binder, an instance or a
  conclusion** row it is itself DRIFT. Where the printed instruction fixes a **number**,
  one such row per authored object; otherwise at most **one** per entry. Where the page
  prints a description, a criterion or a definiens for the deliverable, the row is not this
  rule's situation: it is box 1 **FAITHFUL on the transcription, election disclosed**. **Widened by `OWNER RULING 2026-09-01` (`ledger/book-reference/_precedents.md` key `P-11`):** it is legal also on the `— (our reading R) —` row of an entry whose cited page prints only a **question** and **no formula** for the prose describing the object it asks about, on `P-11`'s mechanical discriminator and its **SAFETY PROPERTY** — every non-equivalent reading registered as its own target, none elected, non-equivalence earned by a compiling separating artifact; register only one and the row is **DRIFT**. It does **not** reach a FORK between two notions the book **does** print. Still at most **one** `OUR-ANSWER` row per entry. **Widened again by `OWNER RULING 2026-09-01 (b-paren)` (recorded at `ledger/book-reference/_precedents.md` key `P-12`):** where the cited page prints a term **bare** inside a **question** and the book prints **two or more** non-equivalent definitions of that term, each already registered, the entry's registered **reading `R`** is rowed under the fixed sentinel `— (unelected reading R) —` and classified by this same rule, on `P-12`'s mechanical discriminator and its **SAFETY PROPERTY** — every printed definition registered as its own target and answered on its own merits, none elected, non-equivalence earned by a compiling separating witness, and the **answers coinciding** under every registered reading, earned by a compiling artifact; register only one and the row is **DRIFT**. Still at most **one** `OUR-ANSWER` row per entry.
- **No unfrozen authored deliverable.** An `OUR-ANSWER` row without its `FROZEN <sha>` line and the helper
  `def`s `F` unfolds to is unfinished work.
- **No second description.** Before classifying a book-absent condition or a recurring
  modeling situation, grep `_precedents.md`. Listed ⇒ use the listed box and the listed
  wording, citing the key; deviating is **DRIFT**. Not listed ⇒ add the row **in the same
  change**, naming this entry as the setter. The audit-judge checks every row against the
  index; a divergence not amended in the same change is `PRECEDENT-CONFLICT` → DEFECT →
  statement-smith. Amending a precedent row obliges re-filing **every** entry listed in it
  — a standard can be changed, never forked.
- **No unescaped pipe in a cell — the pipe rule** (owner ruling 2026-08-20, closing the
  `MALFORMED-TABLE-ROW` class escalated 2026-08-13). Write every literal `|` inside a table
  cell as **`\|`**, **code spans included**: GitHub-flavored Markdown splits a row on pipes
  *before* it parses inline code, so `` `{x \| P x}` `` is the only correct way to write a
  set-builder in a cell. An unescaped content pipe shifts every later cell, and the *Status*
  label is then read out of the wrong column — a correctness defect in the faithfulness
  record, not cosmetics (two censuses of the same corpus once disagreed by ten rows at
  exactly the shifted columns). **The check is column-assigned, never count-based:**
  `python3 tools/check_ledger_tables.py` locates the header's `Status` index and reads the
  cell there. A count-only check is **not** admissible — escaping the *delimiter* pipe
  restores the cell count while leaving the label in the wrong cell, and 19 rows were once
  "cured" exactly that way. Finding: `MALFORMED-TABLE-ROW` → DEFECT → statement-smith; that
  command is the class's DOMAIN — **with no arguments**, which is what makes it a DOMAIN: the
  script's own default corpus is the whole ledger (`STATUS.md`, `blocked.md`, `retro-review.md`,
  `departures.md`, `panel-rulings.md`, `book-reference*`, `audit-log*`). **This bare string is
  canonical**; every other document quotes it rather than a locally-scoped variant, so the
  audit-judge's mandated re-run computes the same host list wherever it read the rule. **Pass the script no flag it does not
  know:** an unknown flag exits **2** and the census did **not** run — never read a 2 as clean.
  **This class is never a `RECORDED-ITEM` (`CLAUDE.md` §2.10) — both codes, every host, fully
  blocking.**
  **Routing follows the host, since the corpora have different write-lanes:** a condemned host
  under `ledger/book-reference/` → **statement-smith**; in `ledger/STATUS.md` / `blocked.md` →
  that file's writer (the coordinator, or the campaign track for its own set's rows); inside an
  `ledger/audit-log/` entry → **that entry's own author**, who records the repair in a **new**
  entry, the slice being append-only and no author ever editing another's (red line 12).
- **No figure as a warrant — the `FIGURE-ROW` rule** (landed 2026-08-20 from `OWNER RULING
  2026-08-02`'s finding, which had lived only in a dated `STATUS.md` block). **A printed figure
  is never the book text a *Book hypothesis* cell transcribes, and no row may be FAITHFUL on
  one.** Measured, not asserted: across Fig 4.2 (both panels), 4.3 and 4.4, **every** legend
  drops the quantifier range its own prose prints and two of the four change the relation
  symbol; Fig 4.4's legend and its printed sentence compile as **logically independent in both
  directions**, Fig 4.3's legend as **strictly weaker** — and the same figure once stood on
  `main` as the affirmative ground for two **contradictory** shipped readings of one lecture.
  **Trigger the gate checks — `FIGURE-ROW` → DEFECT → statement-smith:** a figure named in a
  *Book* cell, in the *Reason* clause a Status rests on, or as a docstring's stated ground —
  except as (a) part of a verbatim quotation of printed prose, (b) a locator, (c) a naming aid,
  or (d) an explicitly labelled recorded divergence. Grep plus one cell read; no mathematical
  judgment.

---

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

**Superseded in one clause only** (`OWNER RULING 2026-09-01`, *The one-round gate*, `CLAUDE.md`
§2.10): the 2026-08-31 ruling's *"a record that still carries a refuted durable sentence still
blocks"* sentence is replaced by the **L1–L8 positional test** below. **Detection is unchanged** —
every refuted durable sentence is still found, condemned and **removed**; only its **disposition**
is now positional.

### Which hosts of your entry are auditable — the item's auditable corpus, closed, printed and exhaustive

Every DOMAIN a gate enumerates for an item is bounded by this list, and **nothing outside it is a
condemnable host of that item**: **(A)** the item's own `.lean` file(s) — every registered
signature, definiens, proof body, `import`, comment and docstring; **(B)** the item's
`book-reference/` entry **and its paired book-literal entry** — **every table cell and every
bullet**; **(C)** the item's `ledger/STATUS.md` **row** — its *Status* and *Notes* cells;
**(D)** the **Status / Book / Lean cells only — never the prose** — of (i) every `book-reference/`
row registering a declaration in the item's own **check-7 dependency closure** and (ii) every
`_precedents.md` key the item's entry **cites or is bound by** (typically 0–3); **(E)** an
`audit-log/` entry **that a shipped docstring or ledger cell of this item names as its warrant**
(cure (iii)) — in corpus for **exactly the claim it warrants**: the pointer must resolve and
the cited entry must contain the asserted fact.

**On a Problem-Set problem the gate's item is the whole problem** (`CLAUDE.md` §2.10, *The
per-problem audit gate*, owner ruling 2026-09-02), so this list is computed **per sub-target
and unioned**. Nothing else about it changes.

**Outside every item's audit domain, and never routed by an item's gate:** any other `audit-log/`
entry; any governing document (`CLAUDE.md`, `notes/*`, **this file**, the body of
`_precedents.md`, `.claude/agents/*`); any dated block or banner of `STATUS.md`; any other item's
entry or row; `notes/proof-playbook.md`; `notes/construction-library.md`; `ledger/departures.md`.
Something wrong out there is recorded by the gate as an **`OBSERVATIONS`** line —
`OBSERVATION: <host> · <what> · <artifact>` — which routes nothing and blocks nothing, so it is
never a repair you are briefed for. **Unchanged:** bare `python3 tools/check_ledger_tables.py`
keeps its whole-ledger default corpus, and `MALFORMED-TABLE-ROW` stays fully blocking on every
host it returns.

### The disposition of a condemned durable sentence — the L1–L8 positional test

The test is applied to **where the sentence sits**, **never to a cell the audited party wrote**.
**LOAD-BEARING iff striking it leaves one of these with no remaining stated ground in its own
host** — closed, numbered, exhaustive:

- **L1** a four-box **Status** label on a row of the item's table;
- **L2** a **Book** cell's transcription (the sentence *is* the transcription);
- **L3** the `UNDISCLOSED-ELECTION` disclosure or its *"does it bite here"* clause;
- **L4** any `OUR-ANSWER` presence, any `RECORD-SHAPE` presence, `FROZEN <sha>`, or `F`'s
  helper-`def` list;
- **L5** the two-entry `BOOK-ISSUE` pairing's open statement of the added condition;
- **L6** a sentence inside a `/-- … -/` docstring that is **a mandated fixed-form sentence per
  this file** or **transcribes a book line** — *everything else inside a docstring is decorative
  by position*;
- **L7** the item's `STATUS.md` ***Status*** cell (the *Notes* cell is **never** L7);
- **L8** the record's **only** durable statement that a load-bearing step is **unproven /
  not-yet-established / whose warrant was rejected as circular**, or that a printed hypothesis or
  conjunct was **dropped or weakened** in the registered statement.

**Printed tie-break:** a sentence whose L-test the judge **cannot compute positionally** is
**DECORATIVE**.

**LOAD-BEARING ⇒ BLOCKING, exactly as before** — DEFECT → its owning stage, full loop-back, full
re-gate; nothing here is released. **DECORATIVE ⇒ `STRIKE`:** the judge prints it in the
**`STRIKE-LIST`** field — *host · exact byte range · its sha256 · which L-test was applied and at
what position* — and **you, the owning writer, remove those bytes and nothing else, in the same
round**. The verdict word is unchanged, **no gate re-pass is owed**, and the **reviewer** verifies
execution before acceptance.

**The strike operator — three iron constraints, because a deletion CAN invert a sentence:**

- **(i) whole units only.** A strike removes one or more **whole sentences, whole bullets, or
  whole table cells**. A struck range that is a **proper substring of a sentence is NOT
  strikeable** — it is a rewrite and it blocks.
- **(ii) per-host pure-deletion diff — the ONLY admissible verification.**
  `git diff -U0 <pre-strike>..HEAD -- <host>` must show **every hunk pure-`-`, zero `+` lines**,
  and every removed hunk **byte-identical to a range the `STRIKE-LIST` printed**. A whole-file
  subsequence test is **not sufficient** and is never the verification.
- **(iii) grammatical residue.** A strike's residue is repaired in the same change from a
  **closed printed token set** — verb concord, article, terminal punctuation, list separator —
  and such a repair is **never** `CURE-BY-SUBSTITUTED-PROSE`. The per-host diff must show no
  token outside that set. Anything more is a rewrite and blocks.

**Substituting prose on a strike host is `CURE-BY-SUBSTITUTED-PROSE` and blocks** — the four cures
are unchanged (a book line quoted with its page; a compiling artifact; a pointer to the item's
tracked `audit-log/` entry; **deletion**), and on a decorative host **deletion is the only
operator**. A round's `STRIKE-LIST` is capped at **12 hosts**; the excess is named and carried as
one open class.

## Example entry (placeholder — illustrative only)

> A fictitious representation theorem, showing the slim format and all four statuses.
> The DRIFT row shows why such a theorem could **not** be marked done; the BOOK-ISSUE row
> shows a load-bearing book-absent condition and its paired book-literal record.

### EX — `Rubinstein.Lecture01.Preferences.exists_utility_of_complete_transitive`

- **Book:** Lecture 1, p. 14, Theorem A *(fictitious)*. · **Type:** Theorem —
  the **corrected self-set target** paired with the book-literal record `EX-book`
  (the printed p. 14 sentence, registered untouched, `BOOK-ISSUE`, never `DONE`). ·
  **Statement:** a complete and transitive preference relation on a **nonempty** set is
  representable by a utility function.

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| a preference relation `≼` on `X` | `(pref : X → X → Prop)` | FAITHFUL | the object studied |
| completeness | `(hcomplete : ∀ a b, pref a b ∨ pref b a)` | FAITHFUL | — |
| transitivity | `(htrans : Transitive pref)` | FAITHFUL | — |
| — | `[DecidableEq X]` | LEAN-ONLY | box 2: the statement itself mentions `Finset.filter (pref · a) s`, which does not elaborate without it — a decidability need only; available for every `X` via `Classical.decEq`, so no mathematics changes |
| — (book-absent, load-bearing) | `(hne : Nonempty X)` | BOOK-ISSUE | box 3: printed nowhere in the result's printed context (pages read: p. 14), and the theorem is **false** without it — compiling counterexample `scratch/EX_empty_probe.lean` (exit 0). The printed universal claim stays the untouched book-literal record **`EX-book`** (`BOOK-ISSUE`, never `DONE` — a **terminal** state, not a pending one, per `OWNER RULING 2026-08-10`: the printed sentence is never amended); **this** entry is our corrected self-set target, with the added condition disclosed here, in the docstring, and in `STATUS.md` |
| — | `[Fintype X]` | DRIFT | box 4: book states this for an arbitrary set; finite `X` narrows the theorem — must be removed before this can be done |
| — (conclusion) — | `∃ u : X → ℝ, ∀ a b, pref a b ↔ u a ≤ u b` | FAITHFUL | the conclusion (to be proven), not a premise |

- **Instances:** `[DecidableEq X]`, `[Fintype X]`.
- **Laundering:** conclusion is in the conclusion, not a premise.
- **Verdict:** one **LEAN-ONLY** (`[DecidableEq X]`); one **BOOK-ISSUE** (`hne`, paired
  with book-literal `EX-book`); carries a **DRIFT** (`[Fintype X]`) → **not done**; fix
  required.

---

## Stable-anchor rule (durable records) — panel verdict 2026-07-30, as amended by Amendment No. 1

*(Adjudicated 2026-07-30 by the owner-delegated adversarial panel on the line-number
record-format question; refutation pass run — the rule core survived, the census/enforcement/
landing components were cured by Amendment No. 1. Landed by the fleet coordinator as clerical
execution under the 2026-07-30 delegation's bridge; if the owner on spot-check disowns the
bridge, this landing reverts to an owner-executed edit — the rule's content is unchanged
either way. Full record: `ledger/STATUS.md` run banner, 2026-07-30.)*

A durable record — a `book-reference/` entry, an `audit-log/` entry, a `STATUS.md` row or
banner block, a `.lean` docstring or header comment, and the standing ledgers (`blocked.md`,
`departures.md`, `retro-review.md`, `_precedents.md`) — anchors every claim it makes so that
the anchor resolves by **content or by pinned substrate**, never by position into a mutable
file alone.

1. **Load-bearing anchors** (each must alone suffice to locate the referent): (i) a fully
   qualified **Lean declaration name**, plus a binder name or short verbatim quotation when
   the claim concerns part of a declaration; (ii) a **ledger identifier** — item ID, entry
   heading (date + entry type + ID + Lean name), precedent key, or a hypothesis-table row
   named by its Lean cell; (iii) a **book page with a verbatim quotation**, naming the
   edition/printing where printings diverge; (iv) a **commit SHA**, alone or as the pinned
   coordinate `<path> @ <sha>:<line>` — positional-into-immutable is a full anchor, the same
   principle as the edition-pinned book page and `FROZEN <sha>`; (v) in dated audit-log event
   entries only: a scratch artifact path + exit code (the 2026-07-29 evidence ruling,
   unchanged), and **verbatim quoted tool output, line numbers included** — quoting what a
   tool printed is quotation, never citation.
2. **A line number into a mutable tracked file is never load-bearing.** It may appear only
   immediately beside a stable anchor that alone suffices, as a verification convenience. For
   a referent with no stable name (WIP debris, an unnamed proof step, a position inside an
   entry): inside a **dated event entry**, a co-anchored coordinate is legal — the entry's
   date and the unit's branch are its implicit pin, and naming the commit once per entry is
   recommended; **outside a dated event entry**, such a referent is cited in the SHA-pinned
   form or not at all.
3. **Cross-checkout citations name their substrate, whatever the anchor form.** A citation
   into a state that is not the citing document's own branch or checkout names the branch or
   commit. This binds declaration names, entry headings, and quotations exactly as it binds
   coordinates — checkout divergence defeats every unpinned anchor form equally.
4. **Zero file-line citations in `.lean` files and in `book-reference/` entries.** Shipped
   code carries the 2026-07-29 three forms only; `book-reference/` uses its own spec grammar
   (ID, row key, quotation, page, `FROZEN <sha>`), which covers all its referents.
5. **Enforcement — existing routing, no new finding class.** The mechanical check, specified
   in the format specs, is:
   `rg -n '\.(lean|md):[0-9]+|`:[0-9]+`|\(:[0-9]+\)|\bline [0-9]+'`
   **Do not re-add `-E`.** In ripgrep `-E` is `--encoding`, so the flag swallowed the pattern
   as an encoding name and the command died with `error parsing flag -E` — exit **2**, never
   running. Verified 2026-08-23; three entries in `ledger/audit-log/` record a "no hit" from
   this form and their sweep did not execute. Exit **1** = zero hits (clean); exit **0** = hits
   to triage against the exemption list; exit **2** = the command failed and nothing was checked.
   over the changed record — the four alternates catching the full form (`Foo.lean:212`), the
   two continuation styles that dominate the corpus (backticked `` `:441` `` and parenthesized
   `(:93)`), and prose "line 217" (the `\b` boundary excludes "deadline 2026" and its kin) —
   minus the exemption list: book pages, rule-item references ("red line N", "box N", `P-N`,
   "§N"), `@<sha>`-pinned forms, and verbatim quoted tool output. **The grep is a floor, not
   the definition:** clause 2 defines the violation, and a positional coordinate in any
   styling — including colon-free lists such as `` `272/279/287` `` — is in scope when a gate
   reads the record. An unaccompanied or substrate-less instance is an ordinary record-format
   defect: the auditor reports it, the audit-judge computes DEFECT → the record's owning
   author, the reviewer's library-grade pass covers docstrings, and the retrospective suite
   files it under F13.
6. **Existing citations — three classes.** (a) Append-only `audit-log/` entries (~175
   instances on main, census 2026-07-30): **grandfathered as dated event records, never
   rewritten** (red line 12). (b) Snapshot and standing-ledger instances — census as verified
   2026-07-30 (dated figures; the content keys, not the line numbers quoted here, are the
   anchors): `STATUS.md` **24**; `retro-review.md` **1** (the `Differentiability.lean:1292`
   debt note); `book-reference/` entry files **0** — nothing to sweep there; `blocked.md` /
   `departures.md` **0**; `ledger/book-reference/_precedents.md` **28 positional referents**
   (15 full-form + 13 continuation-style bare `:NNN`) in the live P-1–P-5 "Entries citing it"
   columns and the Open-forks bullet. **General disposition:** repaired to stable anchors
   whenever the containing row or entry is next edited, in the same change (no backlog); one
   one-time docs-only sweep of the STATUS.md and retro-review.md instances is authorized
   (docs-only ⇒ reviewer-only re-run, §2.10); dated UPDATE/CORRECTION text is history —
   corrections append, never silently edit. **`_precedents.md` disposition (owner-aware):**
   (ii) when the suspension lifts, the **statement-smith** (the file's row-owner) repairs
   the citation columns to stable anchors — entry ID + hypothesis-row key — in the same
   change as the first post-suspension row edit, or as a standalone docs-only change if none
   comes first; (iii) panel determination on §2.8's re-filing clause: re-anchoring a
   citation column changes no canonical box and no canonical wording, so it is **not**
   "amending a precedent row" in §2.8's sense and triggers **no** re-filing — flagged
   plainly for owner spot-check; (iv) the open forks are untouched — the repair may alter no
   classification content, and the P-1/P-2/P-4 fork resolutions remain reserved to the owner
   exactly as the file records.
   (c) `.lean` docstrings: nothing to repair (zero instances, verified 2026-07-30); the
   clause is preventive.

**Definition — "dated event entry"** (clauses 1(v) and 2): an append-only, dated record — an
entry under its dated heading in an `audit-log/` slice, or a dated STATUS.md banner /
handover / UPDATE / CORRECTION block whose text, once written, is corrected only by
appending. Clause 1(v)'s scratch-path and tool-output allowances remain audit-log-only (the
2026-07-29 ruling's own scope); clause 2's implicit-pin carve-out applies to the whole
defined class. In all cases clause 2's first sentence still governs: the co-anchor must
alone suffice.


## Edition-coordinate citation standard — panel verdict 2026-08-02, as amended

*(Adjudicated by the owner-delegated adversarial panel on the edition-coordinate citation
class; refutation pass returned REFUTED_IN_PART and the adjudicator's Amendment No. 1
re-issued the operationalization in full. The printing register R lives in
`ledger/book-reference/_printings.md` and is referenced, never copied.)*

PART II — THE STANDARD, RE-ISSUED IN FULL
=====================================================================
(Blocks marked UNCHANGED are reprinted verbatim from the verdict so the landed spec is complete and self-contained; blocks marked CURED replace their predecessors entirely.)

--- THE CITATION AND ITS UNIT (CURED — new, and prior to everything else) ---

**U.** Every book coordinate standing in a durable record is exactly one CITATION. Its DESIGNATOR is the nearest printing designator preceding it inside its own UNIT. The UNIT is the sentence, bounded additionally — and this is what makes the rule computable on this corpus — by a Markdown table-cell boundary (`|`), a list-item boundary (a new `*` / `-` / `N.` marker), a blockquote line prefix (`>`), and a paragraph break. A citation with no designator in its unit is BARE. Granularity is the citation, never the block: a paragraph, bullet, or table cell that pins one printing and cites another bare contains one compliant citation and one violation, not one compliant block.

--- S. THE RESOLUTION TEST (CURED — clause (b) restated as the rule actually applied, plus the unobtained-row asymmetry) ---

**S.** A book coordinate — printed page, PDF page, Problem, Problem Set, Lecture or section number — is an anchor only under a designator that RESOLVES. Resolution is a table lookup, never a judgment about books:

A designator `D` RESOLVES iff one of the following holds.
  (i)  `D` is empty — the citation is BARE — in which case it denotes the project's formalization target, `book/rubinstein.pdf` (see S-a), and is checked under Floor F2.
  (ii) A sha256 prefix of at least 8 hex digits stands in the citation's own unit. This resolves whether or not the register lists the document.
  (iii) EXACTLY ONE FINGERPRINTED row of the printing register (R) ANSWERS TO `D`, AND NO OTHER ROW OF ANY KIND ANSWERS TO `D`. A row "answers to `D`" iff the string `D` appears verbatim in that row's ANSWERS-TO cell. A row is FINGERPRINTED iff it carries a sha256 prefix; a row without one is UNOBTAINED.

**The asymmetry, which is the whole point of listing documents nobody holds:** an UNOBTAINED row counts for AMBIGUITY and never for RESOLUTION. It can make a designator fail to resolve; it can never make one resolve. A designator answered only by unobtained rows does not resolve, because clause 1(iii)'s anchor is "a book page with a verbatim quotation" and no one can check a quotation against a document nobody has read.

A designator that fails this test is not a printing name, and a coordinate attached to it is not an anchor. **Where no resolving designator can be supplied, THE COORDINATE COMES OUT AND THE QUOTATION STANDS ALONE — a citation that cannot be resolved is never dressed as one.** The quotation is the content anchor and is never optional.

*Recorded, not argued away (the refuter's item (d), which I sustain):* clause 1 of the stable-anchor rule enumerates five anchor forms and none of them is a page-less quotation, so S's fallback is licensed by clause 1's preamble ("resolve by content or by pinned substrate") and not by clause 1(iii). My verdict's phrase "as clause 1(iii) already says" was wrong and is withdrawn. The fallback's content is unchanged: a quotation whose page cannot be honestly located is still a quotation, and it is strictly better than a coordinate that points at the wrong book.

--- S-a. THE TARGET (UNCHANGED, reprinted) ---

**S-a.** Target citations stay bare. `book/rubinstein.pdf` is *the book*; an unqualified "printed p. 58" means it. The register carries its one identity row, so "the 2025 revised edition" and "version 2025" resolve — and "this 2024 revision" does NOT, a 2024 build being a different, announced, never-read document. *(Under the cured S this conclusion is now mechanical rather than asserted: "this 2024 revision" is answered only by the UNOBTAINED row `[2024-ANNOUNCED]`, so it fails clause (iii).)*

--- S-b. PER CITATION (CURED — the granularity rule now lives in U) ---

**S-b.** Per citation, never per block — the unit is fixed by U. A block that pins one printing and cites another bare is a violation, and a block-granularity checker passes it.

--- S-c. QUANTIFIED CLAIMS OVER PRINTINGS (UNCHANGED, reprinted) ---

**S-c.** A claim quantified over printings names its members. An assertion that printings do or do not contain a sentence is asserted of the printings examined, named one line each from the register, with any register printing not examined named as unexamined, and it records the procedure — a page render, or a text extraction WITH the exact search string and its case-folding. No unqualified "every printing …".

=====================================================================

PART IV — THE FLOORS, REPLACING TRIGGER T ENTIRELY (CURED)
=====================================================================

T was designator-first. That is the drafting error behind BREAKs 2 and 3: it could not see a bare coordinate, it missed the corpus's own designator styles, and it over-fired on the target. The replacement is **COORDINATE-FIRST**, which removes all three failures at once — the sweep no longer has to guess what a printing designator looks like, because it finds coordinates and then READS the designator off the unit.

**THE SWEEP.** Over the changed record, grep the COORDINATE alternation:
`printed pp?\. ?\d+` | `PDF pp?\. ?\d+` | `pr\. ?\d+` | `\bpp?\. ?\d+` | `page \d+` | `Problem \d` | `Problem Set \d` | `Question \d` | `Lecture \d`
Every hit is one citation. For each hit compute its UNIT (U) and read its DESIGNATOR. Then:

**FLOOR F1 — `EDITION-COORDINATE-UNRESOLVED`.** The citation is non-bare and its designator fails S. Finding → DEFECT → the record's owning author.

**FLOOR F2 — `BARE-COORDINATE-UNVERIFIED`.** The citation is bare. By S-a it asserts the TARGET, so it is checked against the target: extract or render the named page of `book/rubinstein.pdf` and find the quoted text. Not found ⇒ DEFECT. This floor needs no download, no register row, and no scholarship — the target is the one document the project always holds — and **it is the floor that closes the perverse incentive**: deleting a designator to silence F1 moves the citation into F2, where it fails immediately.

**FLOOR F3 — TARGET EXEMPTION, APPLIED MECHANICALLY OFF THE REGISTER.** A citation whose designator resolves to `[TARGET-2025]` is never an F1 finding; it is routed to F2's check. The exemption is a lookup in one ANSWERS-TO cell, not a reading of intent.

**THE FLOORS ARE A FLOOR, NOT THE DEFINITION.** S, U, S-a, S-b and S-c govern; the sweep is how a gate finds candidates. A coordinate in a styling the alternation misses is in scope when a gate reads the record, exactly as the stable-anchor rule's own clause 5 already says of its grep. Scope is the stable-anchor rule's enumerated durable-record classes — `book-reference/` entries, `audit-log/` entries, `STATUS.md` rows and banner blocks, `.lean` docstrings and header comments, and the standing ledgers. `notes/` is not among them and I do not extend it. **This is recorded because clause 5's own exemption list names "book pages": the standing mechanical check is blind to this class by construction, and these floors are what restore a trigger for it.**

=====================================================================


### Edition-coordinate standard — AMENDMENT No. 1 (delegated panel, 2026-08-02)

*(The record-format / retry-cap panel found the standard as first landed carried NO transition
clause, unlike its sibling the stable-anchor rule. Its first cure was itself refuted in part —
seven of eight breaks confirmed by the adjudicator's own re-verification — and the components
below REPLACE that cure in full. Clauses N, A, C, K and X are the operative text; nothing else
in U / S / S-a / S-b / S-c / the Floors changes.)*

=== §5. THE CURED RULE, replacing R1–R4 in full ===

**R1 IS WITHDRAWN ENTIRELY.** Its warrant is dead (B1), its granularity coincides with the sibling's where the loop lives (B2), its (c) limb is incoherent (B3), its census was the wrong census (B5) and its selector was not judgment-free (B8). I do not get to draft a better transition clause; PART IV's own "over the changed record" already scopes the standard, and clause 6 already disposes of legacy for the sibling.

**CLAUSE N — THE OPERATIVE CURE, and the only new rule I issue.** S(iii)'s "verbatim" is NORMALIZED before matching: Unicode casefold, Markdown emphasis markers (`*`, `_`, `` ` ``) stripped, whitespace collapsed across line breaks. Both sides of the comparison are normalized; nothing else in S, S-a, S-b, S-c, U or the Floors changes. Rationale, in the standard's own idiom: a designator names a DOCUMENT, and capitalization, emphasis and line-wrapping name no document. Round 10 asked for exactly this warrant and the standard gave it none. Measured effect on `main`: six citations move, five toward resolution and one toward F1-AMBIG, and none away from resolution (§1).

**CLAUSE A — the one contradiction the standard does carry, cured minimally.** PART IV's Scope sentence names `audit-log/` entries as an in-scope durable-record class, while red line 12 makes every entry unrepairable by anyone but its own author and forbids that author from rewriting a dated event record. So: **a citation inside an `audit-log/` entry is RECORDED by a gate and never ROUTED** — clause 6(a)'s own disposition, red line 12's own bar, no new category and no new obligation. Nothing else is grandfathered and no repair-on-touch duty is created; untouched records are simply out of scope by PART IV's own words.

**CLAUSE C — THE CURE SET, adopted from the gate rather than authored by me.** Round 10's F2 already enumerated the admissible cures, and I adopt its enumeration verbatim in substance: (i) lower-case / de-emphasize the designator so it matches the register — under N this now WORKS, which is the point; (ii) drop the designator, so the citation is bare ⇒ target ⇒ Floor F2, which it must then pass on a page read; (iii) add the designator string to the register row's ANSWERS-TO cell in the same change (R-2 makes the register the smith's); (iv) put an ≥8-hex sha256 **of the cited document** in the citation's own unit (round 10 fixed this reading: the three prefixes standing in that unit named three OTHER documents, so S(ii) did not rescue it); (v) where no resolving designator can be supplied, S's fallback — the coordinate comes out and the quotation stands. **NOT in the set: substituting a new prose designator for a failing one.** That is the operator that turned round 8's repair into round 9's defect and round 9's into round 10's, on both diffs I read. The smith elects which cure; nobody else does.

**CLAUSE K — THE COUNT, mine, issued here, scoped to PS4-P2 and to nothing else.** After N and A land, ONE fresh gate round recomputes the legs; whatever it routes takes ONE bounded statement-smith dispatch; then ONE fresh auditor → ONE fresh audit-judge. If that round's `AUDIT-VERDICT` routes ANY leg to the statement-smith — any host, old or new, same defect or not — worker routing on PS4-P2 is exhausted and the matter goes to fresh delegated adjudication or the owner, never to another worker. Its honest cost, stated not hidden: it can escalate on a genuinely new and trivially-fixable defect. That is the price of a selector nobody has to judge.

**CLAUSE X — THE EXIT STATE.** Under C, a compliant cure adds no new prose designator, so a compliant repair cannot mint a fresh F1 by orthography; under N, the orthography that a repair does re-roll no longer decides. Those two together are what bound the loop — not scope, which was R1's mistake. If a compliant repair still mints a routed leg, C is not the non-generative set I claim, the diagnosis is wrong, and the class should then be suspended after all. That test is one round away and is read off `git diff` plus the gate's own printed `Verdict:` line.


### The election disclosure — the ELECTING entry's own row (owner direction 2026-09-17)

An **election** is made where the printed words leave a rendering underdetermined and the
readings are not interchangeable, so a registered rendering cannot be written without
choosing one. The disclosure has **two sides, and both are printed** — a record that
*inherits* an election, and the entry that *makes* it:

| the entry | what it discloses | where the shape is printed |
|---|---|---|
| **inherits** an election (a book-literal record built from a registered rendering) | the **electing entry**, its **row**, and the **gate artifact** that adjudicated the election | *The undetermined-content book-literal record*, STEP 3, below |
| **makes** the election (its own `— (definiens) —` row) | **what** was elected; **each** alternative not taken, with a **computed separating instance for that alternative**; and the **gate artifact** | here |

**The electing entry's disclosure, in its row's *Reason*:**

> **Election, disclosed — ⟨what is elected⟩.** ⟨the printed words, and what they leave
> unstated⟩, and it is rendered at ⟨the election⟩. **Gate artifact:** ⟨the tracked
> `audit-log/` entry and finding whose compiling artifact adjudicated the election, each
> entry pinned to the commit it landed in — the Stable-anchor rule's clause 1(iv) form⟩.
> ⟨the alternatives not taken⟩ are not equivalent to this one: ⟨a computed separating
> instance for each alternative not taken⟩.

**The Gate artifact at registration — a fixed token, filled in after the first gate**
(`OWNER DIRECTION 2026-09-28`, given on the paper unit Kahneman & Tversky 1979, answering whether to stop a gate artifact that cannot exist
at registration from forcing a DEFECT round on every electing entry). When an electing entry is
first registered no gate record exists, so its **Gate artifact:** component is written as the
fixed token **`⟨pending first gate⟩`** and nothing else (durable-prose rule 3). At the item's
first gate round that token is **not** `UNDISCLOSED-ELECTION`; every other component of the
disclosure is owed in full at registration and is checked exactly as before. Once that gate's
`AUDIT-VERDICT` has adjudicated the election, the **statement-smith** replaces the token with the
pointer this shape prints — a `FIX-CATEGORY docs-only` write, alone or in the same change as any
repair the verdict routes — and the **reviewer** verifies it before acceptance: the pointer
resolves, and the entry it names contains a finding that adjudicates this election. A token still
standing at the reviewer blocks acceptance and is routed to the statement-smith. This moves **when**
the component is written; it removes nothing the disclosure must contain.

**One instance per alternative, never one for all of them.** A single instance warrants a
single non-equivalence; a claim over *n* alternatives on one instance is a durable sentence
its own warrant does not reach.

Naming the electing entry and its row is **vacuous on the electing entry itself** — it *is*
that entry and that row — which is why the two sides differ. Neither side is the other's
wording: a record filed under the inheriting shape when it made the election, or the
reverse, is **`UNDISCLOSED-ELECTION` → DEFECT → statement-smith**, the same finding STEP 3
routes.

Where a `_precedents.md` key governs the situation, that key's *Canonical Reason wording*
is this shape's instance for it and is binding as written (`CLAUDE.md` §2.8) — `P-22` is
the corpus's first.


### The undetermined-content book-literal record — a SECOND and DISJOINT exception

*(Adjudicated 2026-08-02 by the owner-delegated adversarial panel on the L09 shape deadlock;
refutation pass returned REFUTED_IN_PART and the adjudicator's Amendment No. 1 re-issued the
rule in full — the text below is that cured version. The 2026-07-30 printing-damage exception
and ALL FOUR of its limits are untouched, and nothing filed under it is re-opened.)*

§3. THE CURED RULE, RE-ISSUED IN FULL — THE VOCABULARY TEST
=====================================================================
Applied to every book-literal record by the statement-smith at filing and INDEPENDENTLY RE-DERIVED by the audit gate. Run in order; the first step that answers governs. Neither the coordinator nor a unit manager ever runs it — red line 10 untouched.

**STEP 1 — LOCATE.** The printed sentence quoted verbatim with its page under a designator that RESOLVES (S / `_printings.md`); the gate re-extracts or re-renders the page itself. *(Existing law: Floors F1–F3.)*

**STEP 2 — THE INK TEST, ON OUR OWN COPY.** This is `_format.md`'s OWN operative condition, not a rule of mine; what I add is the evidence standard for applying it, taken from `L04-D15-book`'s filed practice. **Diff our copy's sentence against the nearest FINGERPRINTED, OBTAINABLE ancestor printing** (descent fixed by document fingerprint — `Creator`/`Producer`, page count, sha256), recorded per **S-c**: each printing examined named one line, each register printing not examined named as unexamined, the procedure recorded. Exactly one outcome:
 • **DELETION** — an ancestor carries a predicate-determining clause our copy lacks, or our copy's sentence breaks off on its face ⇒ **TRIGGER A**, the printing-damage record, **exactly as written, limits 1–4 included**; recovered content is rendered in the **paired** entry and never here. *[`L04-D15-book`; undisturbed.]*
 • **NO DELETION** — our copy carries every clause its ancestor carries (an addition, an expansion, an intrusive word, a rewording, a false claim, a contested notion: none of these is a deletion) ⇒ **trigger A is CLOSED** ⇒ go to STEP 3. *[GS, MS, DJL.]*
 • **NO ANCESTOR OBTAINABLE** — recorded verbatim with the register keys tried, plus a standing re-check obligation on the item; the test then runs on the face of our copy alone. **No role is ever obliged to download anything** (`_printings.md` R-2) ⇒ go to STEP 3 unless the sentence breaks off on its face.
 *Stated plainly, because it was over-claimed once: the NO-DELETION direction is mechanical and needs no reading; the DELETION direction inherits `_format.md`'s existing judgment about what the deleted run carried, which is not mine to make mechanical.*

**STEP 3 — VOCABULARY.** For each term of the printed sentence, ask whether a **REGISTERED** rendering exists — a `book-reference/` entry (a Definition item, or a gate-passed `— (definiens) —` row), cited **by entry ID**, whose declaration is applicable **AT THE OBJECT TYPE THIS SENTENCE APPLIES THE TERM TO**. All checks mechanical: grep `book-reference/` for the registering entry; `#check` its declaration's type against the sentence's object type; confirm the change introduces no new definiens — `grep -nE '^\+\s*(noncomputable )?(def|abbrev|structure) '` over the change's diff of `book/lean/ papers/lean/ exams/lean/` — plus the requirement that every hypothesis and conclusion slot's Lean cell NAME a registered declaration applied to the record's binders (an inline formula permitted only where the Book cell transcribes a printed DISPLAYED FORMULA, never a prose gloss the corpus has not registered).
 • **Every term registered ⇒ ORDINARY SHAPE.** The declaration is written from those registered renderings only and left `sorry`. **MANDATORY DISCLOSURE OF INHERITED ELECTION (new, forced by BREAK 2):** where a registered rendering elects between non-equivalent readings of the printed words, the record NAMES the electing entry, its row, and the gate artifact that adjudicated the election. **This is the INHERITING side of the election disclosure; the ELECTING entry discloses on its own `— (definiens) —` row, in the shape printed above under *The election disclosure — the ELECTING entry's own row*.** **An undisclosed inherited election is a defect — `UNDISCLOSED-ELECTION` → DEFECT → statement-smith.** Without this the book-literal record silently inherits a contested reading, which is the laundering the shape exists to prevent, one entry removed.
 • **Some term unregistered at its object type ⇒ TRIGGER B**, the declaration-free record. The entry names that term, its slot, its object type, and the `#check` evidence.
 • **DOUBT RESOLVES TO THE NO-DECLARATION FORM, NEVER TO A DECLARATION.** The asymmetry is the rule's safety property: a wrongly-written declaration launders an authored meaning under the book's ID (red line 5, the one line that must never be crossed); a wrongly-withheld one costs only mechanical discoverability and is repaired by one later grep. This is §6.1's *"be book-faithful when unsure"* applied to record shape.

**STEP 4 — NO BINDER, IN THE RECORD.** An undetermined token is never rendered as a free predicate in the record's own proposition. A binder standing for it does not leave it open — it ERASES it. One `example`: if `Record ↔ RecordWithTokenDeleted` (hypothesis position) or `Record ↔ (hypotheses → False)` (conclusion position) compiles, the token carries nothing. **Bounding does not save the RECORD** — an example shows a lower bound is erasable from the schema outright, and another closes the other position (both axiom-free). A binder is legal in a record only where the BOOK PRINTS a constraint on it and that constraint is itself registered — PS2's `(S : I → I → Prop)` with its printed `(hS : IsApproxSame S)` — which is the ordinary shape, not a schema.
 **STEP 4 GOVERNS THE RECORD, NOT THE FALSITY CERTIFICATE — this is the scope line the verdict lacked.** In NEGATIVE position a bounded binder is neither inert nor an election: `(∀ P, (∀ a, P a → Nec a) → ¬ (∀ a, H a → P a)) ↔ ¬ (∀ a, H a → Nec a)`, axiom-free. So a certificate of the form *"false under every reading obeying `Nec`"*, with `Nec` **PROVED of the book's own printed glosses**, is legitimate and is STRONGER than a certificate against one authored reading. Where such a certificate is obtainable, the record's falsity claim carries it.

**THE ENTRY (trigger B).** *Lean names:* **none, and that is the record's content** · **Eligibility bullet** — STEP 2's diff (per S-c, each printing named and fingerprinted) and STEP 3's evidence (term, slot, object type, `#check`, grep), with artifact provenance in the item's **tracked** `audit-log/` slice · **the ordinary four-column hypothesis table**, `none` Lean cells, statuses computed as `L04-D15-book` computes them, the box-3-vs-blank mismatch stated plainly and **open and reserved to the owner** (limit 3, re-issued) · a closing `— (falsity of the printed sentence) —` line naming the compiling counterexample that earns the item's `BOOK-ISSUE`, its audit-log provenance, and **plainly whatever it is conditional on** · *Instances* · *Laundering* · *Verdict* (item `BOOK-ISSUE`, its earning artifact, never `DONE`, its paired corrected target) · **THE OPEN DECLARATION — one sentence, character-for-character, in THREE PLACES:**
 `RECORD-SHAPE: NO DECLARATION — the book defines no "<term>" at this object type; nothing is registered under this ID.`
 — in the entry's **Lean names** bullet (smith), in the passage's **section comment** in the `.lean` file (smith; a comment, never a declaration — it quotes the printed sentence verbatim with its page and points to the tracked `audit-log/` entry: forms (i) and (iii) of the 2026-07-29 evidence ruling), and in the item's **`STATUS.md` note (the row's owner — on this run the fleet coordinator, not the smith)**. Any one of the three missing ⇒ the shape is not claimed and the record is a defect; **the presence check is run by the gate on the state the gate reads, so the router sequences all three before it** (§5). *(The device is the `OUR-ANSWER` open declaration's; both advocates proposed it independently and I adopt it from them, claiming no novelty.)*

**The trigger-B record's audit-log pointers at registration — the same fixed token**
(`OWNER DIRECTION 2026-09-28`, given on the paper unit Holmström 1979;
the mechanism of *The Gate artifact at registration* above, applied to this record). When a
trigger-B record is first registered no gate record exists, so each of its three pointers to the
item's tracked `audit-log/` slice — the **Eligibility bullet**'s artifact provenance, the closing
falsity line's audit-log provenance, and the **section comment**'s pointer — is written as the
fixed token **`⟨pending first gate⟩`** and nothing else (durable-prose rule 3). At the item's first
gate round that token is **not** a missing component; every other component of the record is owed
in full at registration and is checked exactly as before. Once that gate's `AUDIT-VERDICT` is
written, the **statement-smith** replaces each token with its pointer — a `FIX-CATEGORY docs-only`
write, alone or in the same change as any repair the verdict routes — and the **reviewer**
verifies it before acceptance: each pointer resolves, and the entry it names contains the artifact
the component names. A token still standing at the reviewer blocks acceptance and is routed to the
statement-smith. This moves **when** the pointers are written; it removes nothing the record must
contain.

**HEADING STRINGS.** Trigger A (unchanged): `### <ID> — (no Lean declaration: the sentence as printed determines no predicate)`. Trigger B (new): `### <ID> — (no Lean declaration: the book defines no "<term>" at this object type)`. Both share the prefix `(no Lean declaration:` so the CLASS greps as one, and diverge after it so the TRIGGERS grep apart — neither is ever stretched to cover the other.

**FINDINGS AND ROUTING — existing lanes, names only:** `SHAPE-INELIGIBLE` (a record claims a trigger and fails its test) · `UNREGISTERED-DEFINIENS` (a book-literal declaration whose statement forces an unregistered definiens) · `UNDISCLOSED-ELECTION` (STEP 3 for the inheriting side; *The election disclosure — the ELECTING entry's own row* for the electing side) · `ERASED-TOKEN` (STEP 4) — **each → DEFECT → statement-smith.**

**WHY THIS CANNOT BECOME A GENERAL ESCAPE — each property re-checked after the cure, and the one I over-claimed is corrected:** (a) the trigger is a diff plus a `#check`, and the direction that fires is the mechanical one; (b) **CORRECTED** — my verdict claimed the rule *"REFUSES `L09-C3(GS)` on a `#check`"*; it does not, it **ADMITS** GS, by a diff at STEP 2 and `#check`s at STEP 3, and what it refuses on a `#check` is MS and DJL. The sharp comparison survives in the other direction: Side A's D1–D5 could not have refused MS/DJL on anything but a judgment; (c) it cannot cover a determinate-but-contested sentence (limit 2's target) — a FORK is a dispute about which registered notion, STEP 3 finds one registered, the shape closes, and the gate computes FORK/DRIFT under the ordinary rules, now with the election disclosed; (d) it cannot cover a merely FALSE sentence — falsity is not silence; `L08-C3-book` and GS name only registered notions and keep their declarations; (e) it cannot be gamed by registering the term first — a `def` introduced in the same change fails STEP 3's diff check, and a `def` registered in a PRIOR change is exactly the right lane (its own `— (definiens) —` row goes through the four-box rule, the gate computes DRIFT if it elects, and STEP 3 now forces the election to be disclosed wherever it is inherited). **The corpus has already run this:** `L09-C3` registered five inline notions from this passage and REFUSED monotonicity, and that refusal is `DONE`, gate-passed and reviewer-approved; (f) it cannot be opened by a binder in the record, and it does not over-fire on PS2's constrained `(S : I → I → Prop)`.

=====================================================================


## The printed-question carve-out (owner ruling 2026-08-04a)

**The one carve-out — a printed *question* owes no book-literal record** (owner ruling 2026-08-04a). The two-entry disposition presupposes that the book **printed a sentence** our version departs from. Where the cited page prints only a **question** — *"characterize …"*, *"what can you say about …"* — there is no printed claim to register verbatim, and manufacturing one would oblige the statement-smith to **author a conclusion the page does not print**: precisely the laundering the two-entry rule exists to prevent. So a target whose book text is a printed question **owes no paired book-literal record**, and that absence is never `ORPHAN-BOOK-ISSUE`. The honesty obligation is carried instead, in full, by the **`OUR-ANSWER`** discipline — the answer form filed `OUR-ANSWER`, its open declaration standing character-for-character in all four presences, and the Verdict line naming it. **Scope, strictly:** this reaches only the *book-literal record*, and only where the cited page prints no claim. It changes no box, licenses no added hypothesis, and leaves the two-entry disposition untouched wherever the book **does** print a sentence — there both entries stay mandatory. A book-absent row filed FAITHFUL is unaffected and remains `NO-BOOK-FAITHFUL`. **Provenance is settled by transcribing the cited page, never by inference.**
