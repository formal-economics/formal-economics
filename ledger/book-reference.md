# book-reference — faithfulness ledger (index)

The **single source of truth** for auditing faithfulness: a per-hypothesis,
line-by-line correspondence between each Lean main theorem's signature (typeclass
instances included) and the hypotheses of the original result in Rubinstein,
classifying every hypothesis **FAITHFUL / LEAN-ONLY / BOOK-ISSUE / DRIFT** by the
mechanical four-box rule, and each **Route-D answer form** `F`
**FAITHFUL / OUR-ANSWER / DRIFT** by the **answer-form rule**
(`CLAUDE.md` §2.8, spec in `book-reference/_format.md`), to make
*hypothesis laundering* (CLAUDE.md §2.5, §2.8) impossible to hide.

This file is the **index**. The format spec + example entry, and the per-item
entries, live under [`book-reference/`](book-reference/).

## Where things live

- **Format spec + example entry** — [`book-reference/_format.md`](book-reference/_format.md).
  The exact entry layout, the **four-box status rule**, the **answer-form rule** for a
  Route-D `F`, and the iron laws.
- **Classification precedent index** — [`book-reference/_precedents.md`](book-reference/_precedents.md).
  One row per recurring situation, with its canonical box and wording. **Grep it before
  classifying**; a divergence not amended in the same change is `PRECEDENT-CONFLICT`
  (`CLAUDE.md` §2.8 — "no second description").
- **Entries — one file per lecture / problem set:**

  | Item | File |
  |------|------|
  | Lecture `NN` item (`LNN-…`) | [`book-reference/LectureNN.md`](book-reference/) |
  | Problem Set `N` item (`PSN-…`) | `book-reference/ProblemSetN.md` |

  Existing: [`Lecture01.md`](book-reference/Lecture01.md) ·
  [`Lecture02.md`](book-reference/Lecture02.md) ·
  [`Lecture03.md`](book-reference/Lecture03.md) ·
  [`Lecture04.md`](book-reference/Lecture04.md) ·
  [`Lecture05.md`](book-reference/Lecture05.md) ·
  [`Lecture06.md`](book-reference/Lecture06.md) ·
  [`Lecture07.md`](book-reference/Lecture07.md) ·
  [`Lecture08.md`](book-reference/Lecture08.md) ·
  [`Lecture09.md`](book-reference/Lecture09.md).
  Records of the papers and of the MIT problem sets:
  [`paper-reference/`](paper-reference/) · [`exam-reference/`](exam-reference/).
  **Create the file on the first item of that lecture / set** (copy an existing
  file's short header, pointing back to `_format.md`).

## How to read it

When working an item, read **`_format.md` + that item's lecture file only** — never
the whole ledger. The statement-smith writes/updates the item's entry in the same
change as its signature (§2.8, no backlog); the auditor verifies it.
