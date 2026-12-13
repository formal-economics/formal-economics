# audit-log — faithfulness audit log (index + format spec)

An **append-only** history of audit actions: at each point in time, what was
checked against the book and what was found. This file is the **index and the
format spec**; the per-item entries live in one file per lecture / problem set
under `audit-log/`.

## Where entries live — one file per lecture / problem set

The auditor and audit-judge — and the **reviewer**, for its `CLOSE-OUT-VERIFICATION`
entry (`CLAUDE.md` §2.10, *The one-round gate*, Rule 2) — **read and append only the file
for the item's lecture** (not the whole log), keeping each read small.

| Item | File |
|------|------|
| Lecture `NN` item (`LNN-…`) | `audit-log/LectureNN.md` |
| Problem Set `N` item (`PSN-…`) | `audit-log/ProblemSetN.md` |

**Create the slice file on the first audit of that lecture / set** (copy the short
header from an existing one, pointing back here). A non-item event (e.g. a
documentation-format review) goes in the slice of the lecture it concerns.

## Entry authors — fixed, each the single owner of its own entry type

Every slice is **append-only** with fixed authors (`CLAUDE.md` §2.10, red line 12);
none may edit, amend, or delete another's entry. A later author that disagrees
records that in **its own** entry and routes the defect.

| Entry type | Author | Heading |
|---|---|---|
| audit findings (**no verdict**) | **auditor** (stage 5a) | `### YYYY-MM-DD — AUDIT-FINDINGS of <ID> (<name>)` |
| audit verdict (gate b) | **audit-judge** (stage 5b) | `### YYYY-MM-DD — AUDIT-VERDICT of <ID> (<name>)` |
| in-route artifact verification, findings half (**no gate verdict**) | **auditor** (stage 5a) | `### YYYY-MM-DD — IN-ROUTE ARTIFACT VERIFICATION of <ID> (<sub-target>, or the item itself on the claim pipeline) — auditor` |
| in-route artifact verification, verdict half (**no gate verdict**) | **audit-judge** (stage 5b) | `### YYYY-MM-DD — IN-ROUTE ARTIFACT VERIFICATION of <ID> (<sub-target>, or the item itself on the claim pipeline) — audit-judge` |
| close-out verification | **reviewer** | `### YYYY-MM-DD — CLOSE-OUT-VERIFICATION of <ID> (<name>)` |
| terminal / referee verdict (problem sets) | **problem-supervisor** | `### YYYY-MM-DD — TERMINAL / REFEREE of <ID> (<name>)` |
| retro-suite re-audit | **recheck-supervisor** | `### YYYY-MM-DD — RE-AUDIT (retro suite) of <ID> (<name>)` |

Entries dated **before 2026-07-16** use the old single-author `audit of <ID>`
template (Verdict + four one-line checks) — historical record, never rewritten.

## Relationship to STATUS.md (no duplication)

- **This log = historical events.** "At this date, I audited / checked / found X."
  Append-only, never overwritten.
- **`STATUS.md` = current snapshot.** "Right now, each item is in state Y."
  Repeatedly overwritten.

They have different jobs and must not repeat each other's content. Transient
proof-status (build / `sorry` / `#print axioms` right now) is **not** persisted
prose here beyond the one axioms line per audit event.

## The gate's unit on a Problem Set — the BIG PROBLEM, not the sub-target

**Scope: Problem-Set problems only** (`CLAUDE.md` §2.10, *The per-problem audit gate*, owner
ruling 2026-09-02). A lecture item's per-item gate is untouched and nothing here reaches a
lecture.

On a Problem-Set problem the audit gate runs **once for the whole problem**, after its last
sub-target's route work is finished: **one auditor dispatch and one audit-judge dispatch**,
whose **item is the problem** and whose **corpus is every one of its sub-targets** — the
auditable corpus **(A)–(E)** computed **per sub-target and unioned**. The **statement-only
early pass folds into that one gate** and is no longer dispatched per sub-target, so a problem
carries no early-pass pair of its own. The **reviewer** likewise runs once. One
`AUDIT-FINDINGS` / `AUDIT-VERDICT` pair therefore covers the **whole problem**, filed under the
problem's `<ID>`.

**The three IN-ROUTE ARTIFACT VERIFICATIONS are not gate rounds, and the list is CLOSED at
three.** A mid-route auditor / audit-judge pair dispatched for `notes/problem-workflow.md`
**§4.2 Step 0**, **§7.4 case 2**, or **§8.2 / §8.4** — because a **routing decision** depends on
the answer — verifies **one artifact against one claim**, renders **no gate verdict**, opens **no
`RECORDED-ITEMS` batch**, and files the **`IN-ROUTE ARTIFACT VERIFICATION`** entry below, each
role under its own fixed authorship: never an `AUDIT-FINDINGS` / `AUDIT-VERDICT` pair, and never
the problem's gate. **On the claim pipeline the same entry has one use**: a prover's
counterexample on a book or paper item (`notes/workflow.md` §5 case 2a, `OWNER RULING
2026-11-15`), filed under the item's own `<ID>`.

**The batching is of DISPATCHES, never of CHECKS.** Every auditor check **1–9 runs at full
depth on every sub-target of the problem, one by one**, and the entry records it **per
sub-target by name**; an auditor that reports a check "for the problem" instead of per
sub-target **has not run it** — that is `CLOSURE-INCOMPLETE` at the judge. Likewise **every
finding names the sub-target it condemns**.

**A DEFECT routes its own sub-target, never the batch.** The judge's verdict names, per
sustained finding, **which sub-target** it condemns and that sub-target's owning stage; the
fix-category rule then re-runs only **that** sub-target's gates. **A clean sub-target is never
re-gated because a sibling was condemned** — batching a dispatch must never become batching a
loop-back.

**Everything else is untouched**: the fixed entry authors and the append-only rule above, the
templates below, class closure (KEY + DOMAIN command + one disposition per host), the four-box
rule, the mathematical-force boundary list, the three verdicts, `RECORDED-ITEMS` and
`STRIKE-LIST`, the fix-category and loop-back rules, the twice-back cap, gate freshness (red
line 14), and the write lanes (red line 12). **Auditor before audit-judge before reviewer stays
fixed** (red line 13).

## Mandatory entry formats (drafting target ≤ ~20 lines AND ≤ 2,500 bytes each — see the cap paragraph below for what it excludes and why it is advisory)

The checks are performed **in full** (the role files mandate a compiling artifact
per check); the *record* cites artifacts, it does not reproduce them. Detail that
does not fit belongs in the code docstring or `book-reference.md`, not here.

**Auditor — findings, facts only, no verdict word:**

```
### YYYY-MM-DD — AUDIT-FINDINGS of `<ID>` (`<Lean name>`)

- **Checks run:** which of the role file's checks ran; any NOT-RUN named as such.
  **On a Problem-Set problem, recorded PER SUB-TARGET BY NAME** — checks 1–9 at full depth on
  each sub-target, one by one; a check recorded "for the problem" instead of per sub-target
  **has not been run**, and the judge computes `CLOSURE-INCOMPLETE` (`CLAUDE.md` §2.10, *The
  per-problem audit gate*, owner ruling 2026-09-02).
- **Findings:** one line each — the fact + artifact path + exit code
  (e.g. UNFIRED clause, INERT binder, NEITHER-SETTLED binder, NOT-STATED sentence,
  CIRCULAR-WARRANT, cycle / anachronism, unresolved identifier; a counterexample scan
  is a `SEARCH-OUTCOME` record). "No findings" on a check is stated
  with the artifact that looked. **A finding whose evidence is a test that FAILED at a
  named host carries its class on the same line** (`CLAUDE.md` §2.10):
  `KEY: <what was condemned> · DOMAIN: <the command, run> → N hosts · <host>: CONDEMNED |
  CLEAR: <artifact|book line>` (the DOMAIN is bounded by the item's **auditable corpus
  (A)–(E)** — `CLAUDE.md` §2.10, *The one-round gate*, Rule 1 — and nothing outside it is a
  condemnable host; one disposition per host; "excluded" / "out of scope" is not a
  disposition, **except** that `OBSERVATION: <host> · <what> · <artifact>` **is a complete
  disposition** for a host outside the corpus; testing capped at 12 with the excess named).
  A finding that condemns no host — FORK, NEITHER-SETTLED, SEARCH-OUTCOME — carries none of
  this. **On a Problem-Set problem every finding names the SUB-TARGET it condemns**, and the
  corpus (A)–(E) bounding its DOMAIN is computed **per sub-target and unioned**.
- **OBSERVATIONS:** *mandatory field.* One line per thing found wrong **outside** the item's
  auditable corpus (A)–(E) — `OBSERVATION: <host> · <what is wrong> · <artifact>` — which
  **routes nothing, blocks nothing, and enters no `RECORDED-ITEMS` batch**. The unit boundary
  (a problem set → the problem-supervisor's `TERMINAL` entry; a lecture → the lecture-complete
  / merge gate) reads the accumulated `OBSERVATIONS` **once** and dispatches at most one brief
  per owning file, off the critical path. `— none` when there are none. Sits **OUTSIDE both
  caps**.
- **`#print axioms`:** the actual output, item + helpers.
- **See:** book-reference `<ID>`, STATUS `<ID>`.
```

**Audit-judge — the verdict, every finding adjudicated:**

```
### YYYY-MM-DD — AUDIT-VERDICT of `<ID>` (`<Lean name>`)

- **Verdict:** PASS / PASS-WITH-RECORDED-ITEMS / DEFECT → owning stage — one line.
  **On a Problem-Set problem it names, per sustained finding, WHICH SUB-TARGET it condemns and
  that sub-target's owning stage: a DEFECT routes its own sub-target, never the batch, and the
  fix-category rule then re-runs only that sub-target's gates — a clean sub-target is never
  re-gated because a sibling was condemned** (`CLAUDE.md` §2.10, *The per-problem audit gate*,
  owner ruling 2026-09-02).
- **RECORDED-ITEMS:** *mandatory on a `PASS-WITH-RECORDED-ITEMS`; **permitted on a `DEFECT`**,
  where it **defers ROUTING, never VERIFICATION** — the next pass re-gates the blocking legs in
  full **and** additionally re-verifies every host the deferred legs' repair touched, by commands
  **4 and 5** of the close-out verification below (`CLAUDE.md` §2.10, *The one-round gate*,
  Rule 3).*
  One line per deferred finding — `<finding> · <host> · → <owning stage>` — every one of
  which must fall inside the judge's **closed printed NON-BLOCKING set**
  (`.claude/agents/audit-judge.md` §6). These are **sustained and routed**, never waived.
  The item's `STATUS.md` row reads `DONE (records open: n)` with `n` = this field's length,
  and the batch is closed out at the unit boundary (a problem set → the problem-supervisor's
  terminal boundary for that problem; a lecture → the lecture-complete / merge gate) by **one brief per owning stage named in the `RECORDED-ITEMS` field**, reading that stage verbatim off the field and re-routing nothing (§2.9): a `book-reference/` row or a `.lean` docstring → a **statement-smith** brief; a `STATUS.md` / `blocked.md` row → **that file's writer**; an `audit-log/` entry → **that entry's own author, in a new entry** (append-only, red line 12). **The arms are bounded by Rule 1's corpus** (*The one-round gate*): a `blocked.md` row, and any `audit-log/` entry that is not an **(E)** host, are **out of corpus** — such a record is never a `RECORDED-ITEM` in the first place, and is carried as an **`OBSERVATIONS`** line instead. Each brief names only the `ledger/audit-log/` slice and the item IDs; each worker reads the `RECORDED-ITEMS` entries itself and repairs **only the hosts in its own lane** (`notes/workflow.md` §7 lane matrix). However many briefs the batch needs, **the close-out owes NO auditor dispatch and NO audit-judge dispatch** (*The one-round gate*, Rule 2): it is the named owners' **write**, and then the **reviewer's** five-command **`CLOSE-OUT-VERIFICATION`**, recorded in this slice under the template below. **A close-out never opens a batch**, never records `RECORDED-ITEMS`, and cannot re-arm red line 14's gate-re-pass clause — **a batch closes exactly once**. **Like `DISPOSITIONS`, `OBSERVATIONS` and `STRIKE-LIST`, this field sits OUTSIDE both caps** — a deferred finding is
  recorded in full or it is not recorded at all. An empty or absent field on a
  `PASS-WITH-RECORDED-ITEMS` is a malformed entry.
- **STRIKE-LIST:** *mandatory whenever this round condemns a durable sentence the **L1–L8**
  positional test computes **DECORATIVE*** (`CLAUDE.md` §2.10, *The one-round gate*, Rule 3).
  Boundary item 10's **detection is not narrowed** — every refuted durable sentence is still
  found, condemned and **removed**; only its disposition is positional. **LOAD-BEARING (L1–L8)
  ⇒ BLOCKING exactly as before** — DEFECT → its owning stage, full loop-back, full re-gate, and
  never a strike. **DECORATIVE ⇒ `STRIKE`:** one line per struck range —
  *host · exact byte range · its sha256 · which L-test was applied and at what position*. The
  owning writer removes those bytes and nothing else **in the same round**; the verdict word is
  unchanged (`PASS`, or `PASS-WITH-RECORDED-ITEMS` if the round also carries non-blocking form
  findings), **no gate re-pass is owed**, and the **reviewer** verifies execution before
  acceptance. **The strike operator — three iron constraints:** **(i) whole units only** — whole
  sentences, whole bullets, or whole table cells; a struck range that is a **proper substring of
  a sentence is NOT strikeable**, it is a rewrite and it blocks; **(ii) per-host pure-deletion
  diff, the ONLY admissible verification** — `git diff -U0 <pre-strike>..HEAD -- <host>` shows
  every hunk pure-`-`, zero `+` lines, each removed hunk byte-identical to a range this field
  printed (a whole-file subsequence test is **not sufficient** and is never the verification);
  **(iii) grammatical residue** repaired in the same change from a **closed printed token set**
  (verb concord, article, terminal punctuation, list separator), which is never
  `CURE-BY-SUBSTITUTED-PROSE` — the diff showing no token outside that set. **Substituting prose
  on a strike host is `CURE-BY-SUBSTITUTED-PROSE` and blocks.** Capped at **12 hosts**, the
  excess named and carried as one open class. Sits **OUTSIDE both caps**.
- **OBSERVATIONS:** *mandatory field.* One line per thing wrong **outside** the item's auditable
  corpus (A)–(E) — `OBSERVATION: <host> · <what is wrong> · <artifact>` — which **routes nothing,
  blocks nothing, and enters no `RECORDED-ITEMS` batch**; it is a complete disposition, read once
  at the unit boundary. **Transition, one-time:** every currently-open `RECORDED-ITEM` whose host
  Rule 1 moves out of corpus is **closed `OUT-OF-CORPUS`** by the next gate that reads the batch,
  recorded once in that gate's own entry and re-recorded as an `OBSERVATIONS` line — **no batch
  stays open on a host no gate may audit**. `— none` when there are none. Sits **OUTSIDE both
  caps**.
- **Adjudications:** one line per finding — DEFECT (routed) or NO-DEFECT with its
  warrant (the verbatim book line or the compiling artifact — never a warrant that
  presupposes the conclusion it serves, `CLAUDE.md` §2.10). No finding left
  unadjudicated; a missing artifact or NOT-RUN check ⇒ not PASS.
- **Class closure:** one line — the DOMAIN commands **re-run by the judge**, and per
  command whether every returned host is disposed. Every DOMAIN is bounded by the item's
  **auditable corpus (A)–(E)** (on a Problem-Set problem computed **per sub-target and
  unioned**), and **no gate condemns a sentence a gate wrote** — a gate's
  own entry, another round's entry, and a count a prior verdict computed are not condemnable
  hosts. **Carve-out, absolute:** that reaches a gate's **narrative prose only**; a gate's
  **completeness apparatus** — its DOMAIN command, its disposition list, its check-run list,
  its `RECORDED-ITEMS` and `STRIKE-LIST` fields — **stays in domain**, so
  `CLOSURE-INCOMPLETE`, `CLOSURE-UNREPAIRED` and a **missing mandated gate record** are
  untouched and still ⇒ not PASS. An undisposed host is
  `CLOSURE-INCOMPLETE` ⇒ not PASS; a host a prior round recorded CONDEMNED and still
  failing is `CLOSURE-UNREPAIRED` and is the **same** defect for §2.10's cap. Every DEFECT
  routed names **every** condemned host, so the repair lands in one change.
- **Spot re-derivations:** one line — which quiet checks the judge re-derived itself.
- **`#print axioms`:** re-run, the actual output.
- **See:** the AUDIT-FINDINGS entry above, book-reference `<ID>`, STATUS `<ID>`.
```

**Reviewer — the close-out verification (a write, then a VERIFICATION; never an audit):**

```
### YYYY-MM-DD — CLOSE-OUT-VERIFICATION of `<ID>` (`<Lean name>`)

- **Batch:** the gating `AUDIT-VERDICT` entry being closed out (its date + ID) and `n` = its
  `RECORDED-ITEMS` length, and/or the `STRIKE-LIST` whose execution is verified. The reviewer's
  ordinary acceptance precondition is satisfied by that **gating** round's verdict: a close-out
  has **no** `AUDIT-FINDINGS` / `AUDIT-VERDICT` pair of its own and **must not be sent back for
  one**.
- **1. `FIX-CATEGORY docs-only`:** the four instruments, **the transitive-import-closure
  instrument included and mandatory** — each with its artifact + exit code.
- **2. Check 1 in full, never demoted:** root `lake build` exit 0, and `#print axioms` on the
  item and every helper — the actual output, `sorryAx` absent.
- **3. Per recorded host:** the recorded test re-run to zero hits, **or** the per-host
  pure-deletion diff `git diff -U0 <pre-strike>..HEAD -- <host>` — every hunk pure-`-`, zero
  `+` lines, each removed hunk byte-identical to a range the `STRIKE-LIST` printed. One line
  per host.
- **4. Book cells touched:** `git diff <gated sha>..HEAD -- ledger/book-reference/` — every
  *Book* cell the close-out diff touches re-verified against the **printed page** (typically
  0–3 cells).
- **5. Four-box census:** the **column-assigned** census (`python3 tools/check_ledger_tables.py`,
  bare) byte-identical to the pre-close-out census, unless a Status change *was itself* the
  recorded item.
- **Outcome (graded), so a failure is not a new gate round:** PASS; or a failure of **3, 4 or 5**
  → re-dispatched **once** to the same owning writer (no gate, no panel); or a failure of **1 or
  2** → escalated to the owner / the escalation panel.
- **See:** the gating AUDIT-VERDICT above, book-reference `<ID>`, STATUS `<ID>`.
```

**Auditor and audit-judge — the in-route artifact verification (one claim, one artifact, one
outcome word; NOT a gate round):**

```
### YYYY-MM-DD — IN-ROUTE ARTIFACT VERIFICATION of `<ID>` (`<sub-target>`, or the item itself on the claim pipeline) — <auditor|audit-judge>

- **Use:** which use — on a Problem-Set problem, `notes/problem-workflow.md` §4.2 Step 0 (a
  claimed counterexample) / §7.4 case 2 (a Route-B non-existence proof) / §8.2 / §8.4 (a Route-C
  claimed winning artifact), a list **closed at three** (`CLAUDE.md` §2.10, *The per-problem audit
  gate*, owner ruling 2026-09-02); on the claim pipeline, `notes/workflow.md` §5 case 2a (a
  prover's counterexample on a book or paper item, `OWNER RULING 2026-11-15`).
- **Claim:** the one claim verified — one line.
- **Context** (on a counterexample only): each condition the source prints in the result's printed
  context (`CLAUDE.md` §2.8), with its page; then the `CONTEXT:` line (`all satisfied, proved in
  the artifact` / `violates <condition, page>` / `unsettled for <condition, page>`; any violated
  condition makes it `violates`) — the audit-judge's entry gives its own.
- **Artifact:** path + exit code, and **check 1 in full** — `lake build` exit 0, `#print axioms`
  (the actual output), no `sorryAx`, no hidden `sorry` — plus whatever the claim itself needs.
- **Outcome:** `VERIFIED` / `NOT-VERIFIED`. **Not a gate verdict**, and nothing beyond the
  domain: no hypothesis table, no prose sweep, no class closure, no four-box census, no
  `RECORDED-ITEMS`, no `STRIKE-LIST`, no `OBSERVATIONS` routing.
- **See:** book-reference `<ID>`, STATUS `<ID>`.
```

- A **re-audit** is a **fresh pair of entries** (fresh dispatches, never an edit of
  a prior entry) — gate independence requires each audit be an independent event.
- A **close-out is not a re-audit.** It owes **no auditor dispatch and no audit-judge
  dispatch**: the named owners write, and the reviewer records the five-command
  `CLOSE-OUT-VERIFICATION` above. A **batch closes exactly once**, and a `STRIKE-LIST` close
  likewise re-runs no gate (`CLAUDE.md` §2.10, *The one-round gate*, Rules 2 and 3; red line
  14).

## Iron law

Keep every entry **short** — the templates above, ≤ ~20 lines each. Anything longer
means detail that belongs elsewhere (docstring / `book-reference.md` / the cited
artifact). A long, rambling log goes unread and is therefore worthless.

**The cap is ≤ ~20 lines AND ≤ 2,500 bytes — both, because the line cap alone stopped
binding — and BOTH are measured on the entry EXCLUDING its `DISPOSITIONS`,
`RECORDED-ITEMS`, `OBSERVATIONS` and `STRIKE-LIST` fields.**

**The cap is ADVISORY: it is a drafting target, never a routed finding** (owner ruling
2026-08-23). Measured 2026-08-23 over the 414 `AUDIT-FINDINGS` / `AUDIT-VERDICT` entries in `ledger/audit-log/`, dispositions excluded: **406 of 414 (98%)** exceed the byte cap and not one has
ever been routed against on that ground, so routing it now would mint a defect class 98% of the
corpus already violates — the manufactured-round pattern `CLAUDE.md` §2.10 rule 3 exists to
stop. Write to the cap; never raise `ENTRY-EXCEEDS-SPEC-SHAPE` as a finding, and never let an
over-long entry bar a PASS. The reason the cap still matters is cost, not compliance: every
later auditor and judge on the unit reads the whole slice. That
exclusion is not a loophole, it is the same carve-out `auditor.md` already grants the prose
sweep on the 12-host axis, and without it the two rules collide and manufacture a round: the
sweep obliges **one disposition per prose host** (dozens, often past a hundred), the cap forbids
the bytes, and "the host list will not fit" is a **non-disposition** that `audit-judge.md` 3c
computes as `CLOSURE-INCOMPLETE ⇒ not PASS`. An obedient auditor would have to break one rule or
the other, and either break is an automatic extra round. Dispositions are the checkable substance
the class-closure rule exists for; they are never what gets cut. Measured 2026-08-20: `ledger/audit-log/Lecture08.md` averages 11,662 B per entry
at **654 bytes per line** (57% of its lines exceed 500 B) against `notes/workflow.md`'s 82
B/line — every entry meets the 20-line cap while running 4.7x the byte cap. The slices are
now 5.5 MB (`Lecture08.md` 1.45 MB, `ProblemSet4.md` 1.07 MB), and every future auditor and
judge on that unit pays to read them. Nothing leaves the record: the templates above already
put one line per finding, per disposition, per adjudication — the byte cap simply enforces
what the line cap was written to mean.

**The class-closure fields do not license length.** A KEY, a pasted command, and `N`
dispositions belong on **one line per finding** (`host: CONDEMNED` / `host: CLEAR: <ref>`,
comma-separated). They replace prose that was longer and less useful — a completeness
sentence quantified over a set nobody wrote down. **A long host list is never a reason to stop
disposing.** The `DISPOSITIONS`, `OBSERVATIONS` and `STRIKE-LIST` fields sit outside both caps precisely
so that a large class is recorded in full; "the class is large" is a fact about the defect, not a disposition, and an
undisposed host is `CLOSURE-INCOMPLETE` however the entry phrases it. **`OBSERVATIONS` and
`STRIKE-LIST` sit outside both caps on the same ground** — an out-of-corpus observation and a
struck byte range are recorded in full or not at all.

**The pipe rule applies to every table in this corpus too** (owner ruling 2026-08-20).
A literal `|` inside a cell is written `\|`, **code spans included** — GFM splits the row on
pipes before it parses inline code — and the check is **column-assigned, never count-based**:
`python3 tools/check_ledger_tables.py`, quoted **bare** — its default corpus already includes
this corpus. A condemned host **inside an entry here is repaired by that entry's own author, in
a new entry** (append-only, red line 12), not by the statement-smith. Escaping the delimiter
pipe instead of the
content pipe restores the cell count while leaving the label in the wrong cell, so a
count-only check passes a still-broken row. Full statement: `ledger/book-reference/_format.md`
*Iron laws*.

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
