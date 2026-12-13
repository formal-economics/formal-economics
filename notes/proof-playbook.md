# proof-playbook.md — reusable derivation strategies

Worker-facing institutional memory: the **mathematical strategies** that carried
verified items through this project's pipeline. Division of labour with
`notes/lean-gotchas.md`: **playbook = mathematical strategy; gotchas = Lean
mechanical pitfalls** — a tactic quirk or elaboration trap goes there, never here.

## How this file grows (curation policy)

- **When & who — a per-lecture retrospective, worker-authored.** This file is
  distilled by the dedicated **`playbook-curator`** (`.claude/agents/playbook-curator.md`),
  which runs **once** when a **whole lecture or problem set is complete** (every item at
  the end of its pipeline — ✅, a terminal `BOOK-ISSUE`, or left standing on a named
  `sorry` once its attempts are spent or the owner has stopped it — and `lake build`
  green; `OWNER RULING 2026-11-02`) — **never** per item, and **never** the
  orchestrator's own hand. The orchestrator / fleet coordinator only **triggers** the
  curator and hands it logistics (which lecture, which files); it authors **no** entry
  itself — the playbook is worker-facing method guidance, so the orchestrator writing it
  would be cross-lecture coaching, forbidden by `CLAUDE.md` §2.9. (Cadence & trigger:
  `notes/workflow.md` §6a, sequential; `notes/parallel-workflow.md` §4/§6, parallel.)
- **Curated, deduplicated, capped (~20 entries).** Search this file before adding;
  merge a near-duplicate into the existing entry; retire the superseded. Entry
  numbers are **stable** — never renumber, a retired number stays retired.
- **Verified patterns only.** Every entry comes from a CONFIRMED derivation —
  **audit-judge PASS + reviewer APPROVED** — never an unverified shortcut; an item left
  standing on a `sorry` is not confirmed and contributes nothing of its own. Cite the
  source item(s) in brackets.
- **Advisory: "try first, then verify."** A pattern is a starting point, never a
  mandate — the prover type-checks every step itself, and the audit gate ignores this
  file entirely.
- **Strategy only.** Mathematical approach, decomposition, construction choice.
  Lean mechanics belong in `notes/lean-gotchas.md`.

## A. Faithful modeling (surveyor / statement-smith)

## B. Proof strategy (planner / prover)

## C. Reusable routes (project library)

## D. Faithfulness refined while proving (flag back, never silently patch)
