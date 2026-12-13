# The escalation panel — how a question that would have gone to the owner is settled

**Authority:** `OWNER RULING 2026-08-20`, extending `OWNER RULING 2026-07-30` from the eight
items of that one run to a **standing** mechanism, and — the new half — to the **scoping**
questions that ruling had reserved back to the owner. `ledger/STATUS.md` records both.

**The one-sentence version.** Anything the rules address to the owner is decided instead by a
small, structurally adversarial panel; the ruling is executed immediately, recorded in
`ledger/panel-rulings.md`, and remains reversible by the owner. **Nothing blocks.**

---

## 1. What this does NOT change — read this half first

- **The convener decides nothing.** `CLAUDE.md` §2.9 and red lines 9–11 are untouched. The
  session that convenes a panel produces no mathematical, faithfulness, or scoping judgment
  of its own, and writes no substance into any brief. A delegation to *a panel* is not a
  delegation to *the coordinator* — reading it as one collapses the audit's independence at
  exactly the moment the owner has stopped gatekeeping.
- **Every gate stage stands.** Auditor → audit-judge → reviewer → problem-supervisor are
  never waived, by a banner, a panel, or a track.
- **Convergence is not proof.** A position both advocates reach still faces an independent
  refutation pass — `CLAUDE.md` §2.10's no-circular-warrant rule, applied to panels.
- **No panel may certify a load-bearing step "true" on a warrant that presupposes it.** Truth
  takes an independent argument or a compiling witness; failing both, the honest record is
  *not yet established*.

## 2. When a panel is convened

Whenever a rule says *escalate to the owner* and the campaign is live. Concretely: an
`UNDECIDED`; a third-attempt `BLOCKED`; a defect not routable to a single owning stage; the
twice-back cap (`CLOSURE-UNREPAIRED` included); an interpretive `FORK`; a `PRECEDENT-CONFLICT`
that needs a standard set; a scoping question (what a target includes, whether a sub-part is
formalizable, whether a run's scope covers X).

**Not a panel:** a `BOOK-ISSUE` record — standingly answered (`OWNER RULING 2026-08-10`: the
printed sentence is never amended), so it is a terminal record and no one is waiting on it.

## 3. Shape — four agents, one question, one pass

The convener poses the question **as a binary**, mechanically: **Side A** = the disposition the
escalating record itself proposes, quoted from that record; **Side B** = its denial. Nothing
else is authored.

**Where the record proposes no single disposition** — a scoping question, a `FORK`, an
`UNDECIDED` with two live readings — the mechanical construction does not apply and **the
convener does not compose one**: composing the alternatives *is* the judgment (§2.9, red line
10), and §5's one-panel rule would then make the convener's framing unappealable. The
escalating worker must state its options **verbatim in its own report**, and the panel rules on
that enumeration; if the report states none, the convener **reports up** and convenes nothing.

| Step | Agent | Brief carries |
|---|---|---|
| 1 | **Advocate A** and **Advocate B**, dispatched **in parallel** | the escalating worker's report **verbatim**, the binary, "act per `notes/escalation-panel.md` §4 as Side A / Side B" |
| 2 | **Refuter** | the leading position and its evidence only, "try to refute it per §4" |
| 3 | **Referee** | all three outputs verbatim, "render the ruling per §5" |

Four dispatches. Do not grow it: a two-sided question does not need a committee.

## 4. What an advocate and the refuter owe

- **Evidence or nothing.** A book line quoted with its page, a compiling artifact with its
  exit code, a `#print axioms` line, or a counter-model. Prose assertion carries no weight and
  the referee is instructed to discount it.
- **State what undercuts your own case** — the single strongest fact against your side, named
  plainly. An advocate that files none is treated as having found none, and the referee weighs
  it accordingly.
- **Novelty is not evidence.** No ruling may rest weight on an artifact's being *new* — that a
  probe was written for this panel says nothing about whether it compiles or what it shows. The
  refuter checks the advocates' scratch trees as a matter of course.
- **Independence is structural.** Each panel member is a **fresh dispatch** with no access to
  the others' reasoning except as its brief supplies it verbatim; no member is a resumed agent
  being asked to re-bless its own earlier position (the rule that makes an integrity gate's
  re-run honest, `CLAUDE.md` §2.10, applied to panels).
- **The refuter's default is refutation.** Its job is to break the leading position, not to
  balance it; "I could not break it, and here is precisely what I tried" is its success case.

## 5. The ruling

The referee re-derives the load-bearing evidence **itself** — never adjudicating off a
summary — and renders exactly one of:

- **`SETTLED`** — the disposition, the decisive evidence, and what it changes (which file,
  which row, which status).
- **`PANEL-UNDECIDED`** — neither side carried it. The referee then elects the **most
  conservative honest disposition**: the one that *records the gap* rather than claims a
  result — a standing `sorry`, `UNDECIDED`, `not-yet-established`, the narrower scope. Never
  "true, just hard to prove". **The run proceeds on that election**; it is not a block.

**A panel rules; it never executes, and it never stands in for a gate.** Two sentences, because
this is where a delegation would otherwise dissolve the write-lanes:

1. **The change is made by its single owning stage** — the statement-smith for a signature,
   definition or ledger entry, the prover for a proof, the entry's own author inside an
   append-only `audit-log/` slice (`CLAUDE.md` §2.10, red line 12). The panel writes only
   `ledger/panel-rulings.md`.
2. **`CLAUDE.md` §2.10's fix-category re-run then runs to completion**, exactly as after any
   other repair: signature ⇒ prover + auditor + audit-judge + reviewer; proof ⇒ auditor +
   audit-judge + reviewer; docs-only ⇒ reviewer. **An item reaches the reviewer only on a fresh
   audit-judge `PASS` or `PASS-WITH-RECORDED-ITEMS` — never on a panel ruling** (red line 13),
   and a panel may not overturn,
   substitute for, or pre-empt a gate verdict. Where the panel's own trigger was a gate DEFECT,
   it settles the *question the gate escalated*; the gate still re-runs on the repair.

**`OWNER-REVIEW` flag.** If the question would change *what the project is for* rather than
what a sentence means — amending `CLAUDE.md`, dropping a formalization target, changing the
mission — the ruling is still rendered and still executed, but its first line reads
`OWNER-REVIEW:` and it is executed **provisionally**. Anything outside the repository
(`git push`, publishing) is never done by a panel or a track, under any ruling.

**One panel per question.** If the same question returns, that is recorded as a repeat and the
conservative disposition of §5 stands; do not convene a second panel to get a different
answer.

## 6. The record

Append to `ledger/panel-rulings.md`, ≤ 20 lines, this template, and nothing else:

```
### YYYY-MM-DD — PANEL RULING on <ID> — <one-line question>
- **Trigger:** <the rule that would have escalated to the owner> · **Convened by:** <track>
- **Binary:** A = <quoted from the escalating record> / B = <its denial>
- **A's case / B's case:** <one line each, evidence named>
- **Refutation pass:** <what was attempted, what survived>
- **RULING:** SETTLED <disposition> | PANEL-UNDECIDED → <conservative election>
- **Decisive evidence:** <book line + page | artifact + exit code | counter-model>
- **Changes:** <file · row · status>
- **Reversible by the owner. [OWNER-REVIEW]** (last token only if §5's flag applies)
```

## The absence rule — binding on every panel (added 2026-08-20)

A panel may not rule on the ground *"the book prints this nowhere"* until the whole-book
extraction has been re-run in **both index spellings and both typographic forms** — letter
indices (`p_i`, `x_i`) and numeral indices (`p1`, `x1`), subscript and inline — with **both**
extractions and hit counts pasted into the ruling. On 2026-08-20 a PS6-P1(a) panel spent 44
minutes and ruled two ledger rows to `DRIFT` off a numeral-only search for a formula the book
prints in **letter** indices at printed p. 73; a second panel withdrew the ruling nine hours
later as unexecutable. An absence claim is a universal over the book; `CLAUDE.md` §2.10 rule 4
forbids writing an undischarged one, and a panel is not exempt.
