# Construction library — the project's zoo of reusable example objects

This is the **object-level companion to `notes/proof-playbook.md`**. The playbook stores
reusable *proof strategies*; this file stores reusable *objects* — the concrete
constructions that recur as the **witness** an example problem must exhibit, or the
**counterexample** that breaks a claim. It is the **witness-constructor's first port of
call** (`.claude/agents/witness-constructor.md`), the object analog of what Mathlib is
to the scout: before inventing an example from scratch, look here for a gadget that
already does the job (or a small variant of one).

Why this exists: Route A (proving) reuses **lemmas** — Mathlib plus our finished
theorems. The construction world (Route B, `notes/problem-workflow.md`) has no ready
library of **objects** to reuse; mathematicians keep such a catalogue by hand (cf.
*Counterexamples in Topology*). So we build our own, and grow it as we solve problems.
Finding the *right* example is usually the hardest, most creative step of a construction
problem and is expensive to rediscover — this file captures it once.

## How this file grows (curation policy)

- **Written by the playbook-curator only.** Exactly like the playbook, this file is
  distilled **once per completed lecture / problem set** (every item at the end of its
  pipeline — ✅, a terminal `BOOK-ISSUE`, or left standing on a named `sorry` once its attempts
  are spent or the owner has stopped it — and build green; `OWNER RULING 2026-11-02`) by the
  `playbook-curator`, from **CONFIRMED** items only (audit-judge PASS + reviewer APPROVED); an
  item left standing on a `sorry` is not confirmed and contributes nothing of its own. No worker
  edits it mid-pipeline; the witness-constructor and planner **read** it, never write it.
  (The orchestrator authors nothing here — that would be cross-lecture coaching, `CLAUDE.md`
  §2.9.)
- **Verified-only.** A gadget earns an entry only from an item that was genuinely
  confirmed. Cite the source item id(s) in brackets.
- **Curate, don't pile.** Search first; **merge** a new gadget into a near-duplicate
  rather than adding a twin; **retire** one a stronger/more general gadget supersedes;
  keep the file **capped (~25 entries)** and entry **numbers stable** (a retired number
  stays retired).
- **Object, not strategy.** A *proof route* belongs in the playbook; a *Lean tactic
  quirk* belongs in `lean-gotchas.md`. This file holds **objects**: what the gadget is,
  what property it witnesses or breaks, and when to reach for it.

## Entry format

Each entry is four lines:
- **What it is** — the carrier + relation / function, tersely.
- **Its power** — the property it *witnesses* (satisfies) or *breaks* (violates).
- **Reach for it when** — the trigger phrasing in a problem.
- **Seen in** — the confirmed item id(s) it came from.

---

## The zoo
