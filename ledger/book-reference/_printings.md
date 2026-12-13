# _printings.md — the printing register

Issued by the owner-delegated adversarial panel of 2026-08-02 on the edition-coordinate
citation class (adjudication + independent refutation pass + the adjudicator's Amendment
No. 1). Governed exactly as `_precedents.md` is: the **statement-smith** maintains it, the
**audit-judge** checks citations against it. One table, one file, never copied — the nine
files carrying the stable-anchor rule reference it by filename.

PART III — R. THE PRINTING REGISTER, RE-ISSUED (CURED)
=====================================================================

**R-1. WHERE IT LIVES — one table, one file, never copied.** The register is a NEW file, `ledger/book-reference/_printings.md`, a sibling of `_precedents.md`. It is NOT reproduced in `_format.md`, not in `audit-log.md`, and not in any role file. The nine files that carry the stable-anchor rule carry S / S-a / S-b / S-c / U and the three floors, and REFERENCE the register by filename. One standard, one copy of the data — which is what §2.8's uniformity discipline requires and what nine synchronised copies of a growing bibliographic table would have destroyed.

**R-2. WHO MAINTAINS IT — the statement-smith, on the lane the constitution already built.** The register is governed exactly as `_precedents.md` is, and no new lane is invented: before attaching a coordinate to a non-target designator, the statement-smith greps `_printings.md`. Listed and resolving ⇒ cite it. Not listed, and the smith holds the document ⇒ the smith ADDS THE ROW IN THE SAME CHANGE (no backlog), naming its own entry as the setter, on the ordinary evidence discipline (a fingerprint and a self-description it read). Not listed, and the smith cannot obtain the document ⇒ **the smith adds no row, the designator does not resolve, and S's fallback fires: the coordinate comes out and the quotation stands.** No role is ever obliged to download anything, and no role is ever blocked. This is the point on which the brief's demand and red line 10 meet: scholarship is never required of anyone, because the honest alternative is always available.

**R-3. WHO CHECKS IT.** The audit-judge checks every citation in the changed record against the register, exactly as it already checks every hypothesis row against `_precedents.md`. A citation whose designator does not resolve is `EDITION-COORDINATE-UNRESOLVED` → DEFECT → the record's owning author. Existing routing; no new finding class beyond the name.

**R-4. COLUMNS.** `Key | sha256 (≥8 hex, or "— UNOBTAINED") | pp | Self-description, verbatim | ANSWERS-TO (every designator string this row answers to, verbatim, one per line) | Verified-by`.

**R-5. SEED ROWS.** Panel-issued, with per-row provenance stated because provenance is the column's job:

| Key | sha256 | pp | Self-description (verbatim) | ANSWERS-TO | Verified-by |
|---|---|---|---|---|---|
| `[TARGET-2025]` | `bbca1f09…` | 194 | "Second Edition: version 2025" | `book/rubinstein.pdf` · "the 2025 revised edition" · "version 2025" · "the 2025 printing" · "our 2025 file" · "our own 2025 printing" · **and the EMPTY designator (S-a)** | adjudicator 2026-08-02, own `shasum`/`pdfinfo`/render |
| `[PUP2020]` | `fe3ee9fd…` | 187 | "Second Edition"; "– 2nd ed."; "This is the 2018 revision of the second edition"; ISBN 978-0-691-15413-8; © 2012 | `PUP2020.pdf` · "the 2020 printing" · "2020 printing" · "2020" · "the 2018 revision of the second edition" | — |
| `[2E-2015]` | `f7cea2c4…` | 172 | "Second Edition"; "– 2nd ed."; "revised version, last updated January 11th, 2015"; ISBN 978-0-691-15413-8 | `Rubinstein2007.pdf` · `ed2ndsmith.pdf` · "the 2015 revised posting" · "the author's 2015 revised posting" | adjudicator 2026-08-02, own `curl` |
| `[2E-PUP-PRINT]` | — | — | "Second Edition"; Princeton UP 2012; ISBN 978-0-691-15413-8 | "the Princeton UP printed second edition" · "the printed second edition" | — |
| `[1E-2005]` | `d464dd80…` | 162 | no "Second Edition" / "2nd ed." string; page headers "October 21, 2005 … Page number NN"; ISBN 978-0-691-12030-0 / -12031-7 | `Rubinstein2005.pdf` · "the 2005 first edition" · "the first edition" · "the publisher's posted first edition" | adjudicator 2026-08-02, own `curl` |
| `[REV-2007-CH13]` | — UNOBTAINED | 66 | chapters 1–3 only; no Lecture-4 material | `Rubinstein-revision.pdf` | corroboration sweep 2026-07-30 |
| `[PRE2015-UNMAPPED]` | — UNOBTAINED (eight builds) | 149 · 173 · 176 · 179 · 179 · 164 · 164 · 167 | unknown | **"the first edition" · "the 2005 first edition" · every bare year designator in 2005–2015 that no FINGERPRINTED row pins** | corroboration sweep 2026-07-30 |
| `[2E-PRINT-2007]` | — UNOBTAINED | unknown | unknown | "the 2007 second edition" | the working ledger |
| `[SCAN-2019]` | — UNOBTAINED | unknown | unknown | "the 2019 scan" | the working ledger |
| `[2024-ANNOUNCED]` | — UNOBTAINED | unknown | unknown | "this 2024 revision" · "the 2024 build" · "the 2024 revision" | — |
| `[MIT14121-PS1]` | `b7992ebc…` | 3 | page-1 header "14.121 Problem Set #1"; "Due September 14, 2005"; PDF metadata Title "14.121 Microeconomic Theory I: Problem set 1", Author "Ellison, Glenn"; `Creator: TeX`, `Producer: MiKTeX pdfTeX-1.20a` | `exams/pdf/mit-14121/MIT14121-PS1.pdf` · "MIT 14.121 Problem Set 1" · "MIT 14.121 Problem Set #1" · `MIT14_121F15_ps1f05.pdf` | statement-smith 2026-09-05, own `shasum`/`pdfinfo`, entry `MIT1-P1-4` of `ledger/exam-reference/MIT14121-PS1.md` (MIT 14.121 exam track) |
| `[MIT14121-PS2]` | `1b84e0d0…` | 3 | "14.121 Problem Set #2"; "Due September 28, 2005"; PDF metadata Title "14.121 Microeconomic Theory I: Problem set 2", Author "Ellison, Glenn", Creator "TeX", Producer "MiKTeX pdfTeX-1.20a" | `exams/pdf/mit-14121/MIT14121-PS2.pdf` · "MIT 14.121 Problem Set #2" · "MIT 14.121 Problem Set 2" | **statement-smith, setter entry `MIT2-P1(a)` (`ledger/exam-reference/MIT14121-PS2.md`), 2026-09-05** — own `shasum -a 256` and `pdfinfo` on the downloaded sheet; provenance URL in `exams/pdf/mit-14121/SOURCES.txt`. Added under R-2 (a non-book corpus document); no other row answers to any of its designator strings |
| `[MIT14121-PS3]` | `e55f7fa6…` | 2 | "14.121 Problem Set #3"; "Due October 5, 2005"; PDF metadata Title "14.121 Microeconomic Theory I: Problem set 3", Author "Ellison, Glenn", Creator "TeX", Producer "MiKTeX pdfTeX-1.20a" | `exams/pdf/mit-14121/MIT14121-PS3.pdf` · "MIT 14.121 Problem Set #3" · "MIT 14.121 Problem Set 3" | **statement-smith, setter entry `MIT3-P3-T1` (`ledger/exam-reference/MIT14121-PS3.md`), 2026-09-27** — own `shasum -a 256`, `pdfinfo` and page render on the downloaded sheet |
| `[MIT14121-PS4]` | `591ba154…` | 2 | "14.121 Problem Set #4"; "Due October 12, 2005"; PDF metadata Title "14.121 Microeconomic Theory I: Problem set 4", Author "Ellison, Glenn", Creator "TeX", Producer "MiKTeX pdfTeX-1.20a" | `exams/pdf/mit-14121/MIT14121-PS4.pdf` · "MIT 14.121 Problem Set #4" · "MIT 14.121 Problem Set 4" · `[MIT14121-PS4]` | **statement-smith, setter entry `MIT4-P1-T1` (`ledger/exam-reference/MIT14121-PS4.md`), 2026-10-10** — own `shasum -a 256`, `pdfinfo` and page render on the downloaded sheet |
| `[MIT14121-PS6]` | `726e00d3…` | 2 | "14.121 Problem Set #6"; "Due October 26, 2005"; PDF metadata Title "14.121 Microeconomic Theory I: Problem set 6", Author "Ellison, Glenn", Creator "TeX", Producer "MiKTeX pdfTeX-1.20a" | `[MIT14121-PS6]` · `exams/pdf/mit-14121/MIT14121-PS6.pdf` · "MIT 14.121 Problem Set #6" · "MIT 14.121 Problem Set 6" | **statement-smith, setter entry `MIT6-P1-T1` (`ledger/exam-reference/MIT14121-PS6.md`), 2026-10-09** — own `shasum -a 256`, `pdfinfo` and page render on the downloaded sheet |
| `[MWG 1995]` | — | — | Mas-Colell, Whinston and Green, *Microeconomic Theory*, Oxford University Press, 1995; cited by printed page; text not reproduced | "Mas-Colell, Whinston and Green, *Microeconomic Theory*" · "MWG" | — |

> In this release the sha256 and page-count cells of `[2E-PUP-PRINT]` and `[MWG 1995]`, and the
> Verified-by cells of `[PUP2020]`, `[2E-PUP-PRINT]`, `[2024-ANNOUNCED]` and `[MWG 1995]`, are
> left blank.

**R-6. THE OPERATIVE CONSEQUENCES, computed once here so no one recomputes them by judgment:**
- **"second edition" / "the second edition" is answered by FOUR rows and therefore NEVER RESOLVES.** It may never carry a coordinate. This is the standing PS4-P2 defect.
- **"the 2020 printing" resolves** — one fingerprinted row, no other row answers to it.
- **"the 2005 first edition" / "the first edition" DOES NOT RESOLVE** — `[1E-2005]` is fingerprinted but `[PRE2015-UNMAPPED]` also answers to it, and eight pre-2015 builds are unmapped as to year. The cure is one word: append `d464dd80` in the citation's own unit, and clause (ii) resolves it regardless of the register. This is cheap, honest, and it is the whole lesson of this panel in miniature — a NAME is not a resolution; a FINGERPRINT is.
- **"this 2024 revision" does not resolve** (answered only by an unobtained row), so a line of the working ledger is a genuine defect and not a naming quibble.
- **An unqualified coordinate resolves to `[TARGET-2025]`** and goes to Floor F2.
- The register's first task — mapping the eight unmapped page counts to years, and fingerprinting `[2E-PRINT-2007]` / `[SCAN-2019]` — now has an owner (the statement-smith, on the same-change lane) and, crucially, **the rule works correctly without it**: an unmapped document blocks a bare year designator instead of being silently ignored. Incompleteness makes the rule stricter, never wronger.

=====================================================================
