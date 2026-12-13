#!/usr/bin/env python3
"""check_ledger_tables.py — the column-assigned malformed-row check for the ledger corpus.

WHY (the `MALFORMED-TABLE-ROW` class, escalated 2026-08-13, ruled 2026-08-20). A literal
`|` inside a table cell — **including inside a code span**, where GitHub-flavored Markdown
still treats it as a cell delimiter — shifts every later cell, so a reader (human or agent)
reads the classification label out of the wrong column. **A count-only check does not catch
this**: escaping the *delimiter* pipe instead of the *content* pipe restores the cell count
while leaving the label in the wrong cell, and 19 rows were once "cured" exactly that way.
So this check is COLUMN-ASSIGNED: it finds the header's classification column and reads the
cell at that index.

Per-table policy, decided by the header:
  * `Book … | Lean … | Status | Reason`  → a hypothesis table: the Status cell must be
    EXACTLY one of the five box labels (decoration and a footnote marker stripped). An
    empty Status cell is itself a violation (`_format.md` §4 makes the box mandatory).
  * any other table with a `Status` / `Verdict` column → the cell must CONTAIN a legal
    label of that vocabulary. (These rows carry dates and parentheticals by design; a
    shifted cell carries a fragment of prose or Lean and matches nothing.)
  * a table with neither → width check only.

Usage:
    python3 tools/check_ledger_tables.py                 # the whole ledger corpus (the DOMAIN)
    python3 tools/check_ledger_tables.py FILE [FILE...]   # explicit files
    python3 tools/check_ledger_tables.py --census [FILE...]  # box counts, read at the Status index

Exit 0 = clean, 1 = violations (printed as `file:line: CODE msg`),
2 = the command did not run (unknown flag) — never read a 2 as clean.
"""
import glob
import re
import sys

# `_format.md` §4 — a hypothesis row's five legal boxes.
BOX = {"FAITHFUL", "LEAN-ONLY", "OUR-ANSWER", "BOOK-ISSUE", "DRIFT"}
# `STATUS.md`'s status legend.
STATUS_WORDS = {"TODO", "STATED", "IN PROGRESS", "PROVED", "DONE", "BLOCKED", "N/A",
                "BOOK-ISSUE", "UNDECIDED", "PARTIAL", "WITHDRAWN", "DEMOTED",
                "ESCALATED", "DEFERRED", "BOOK ERROR"} | BOX
# `retro-review.md`'s verdict legend.
VERDICT_WORDS = {"pending", "in-review", "CLEAN", "DEFECT", "FORK"}

SPLIT = re.compile(r"(?<!\\)\|")
DELIM = re.compile(r"^\s*\|?\s*:?-{1,}:?\s*(\|\s*:?-{1,}:?\s*)*\|?\s*$")
FOOTNOTE = re.compile(r"[†‡*†‡][₀-₉¹²³]*$")

DEFAULT_CORPUS = (["ledger/STATUS.md", "ledger/STATUS-archive.md",
                   "ledger/retro-review.md", "ledger/departures.md",
                   "ledger/blocked.md", "ledger/panel-rulings.md",
                   "ledger/book-reference.md", "ledger/audit-log.md"]
                  + sorted(glob.glob("ledger/book-reference/*.md"))
                  + sorted(glob.glob("ledger/audit-log/*.md"))
                  + sorted(glob.glob("ledger/exam-reference/*.md"))
                  + sorted(glob.glob("ledger/paper-reference/*.md")))


def cells(line):
    """Split a row on UNescaped pipes, dropping the leading/trailing empties."""
    parts = SPLIT.split(line.rstrip("\n"))
    if parts and parts[0].strip() == "":
        parts = parts[1:]
    if parts and parts[-1].strip() == "":
        parts = parts[:-1]
    return [p.strip() for p in parts]


def bare(cell):
    """Strip bold/italic/backtick decoration and a trailing footnote marker."""
    c = cell.strip().strip("*_` ").strip()
    return FOOTNOTE.sub("", c).strip()



def policy(header):
    """Return (index, kind) of the classification column, or (None, None)."""
    names = [bare(h).lower() for h in header]
    if len(header) >= 3 and "book" in names[0] and "lean" in names[1]:
        for k, n in enumerate(names):
            if n == "status":
                return k, "BOX"
    for k, n in enumerate(names):
        if n == "status":
            return k, "STATUS"
    for k, n in enumerate(names):
        if n == "verdict":
            return k, "VERDICT"
    return None, None


def scan(path):
    """Yield (line_no, header, sep_width, kind, idx, row_cells) for every table row."""
    lines = open(path, encoding="utf-8").read().split("\n")
    fenced = False
    i = 0
    while i < len(lines):
        line = lines[i]
        if line.lstrip().startswith("```") or line.lstrip().startswith("~~~"):
            fenced = not fenced
            i += 1
            continue
        if fenced or "|" not in line or i + 1 >= len(lines) or not DELIM.match(lines[i + 1]):
            i += 1
            continue
        header = cells(line)
        sep = cells(lines[i + 1])
        idx, kind = policy(header)
        yield ("HEADER", i + 1, header, len(sep), kind, idx, header)
        j = i + 2
        while j < len(lines) and "|" in lines[j] and not lines[j].lstrip().startswith("```"):
            yield ("ROW", j + 1, header, len(sep), kind, idx, cells(lines[j]))
            j += 1
        i = j


def check_file(path):
    out = []
    for what, ln, header, nsep, kind, idx, row in scan(path):
        if what == "HEADER":
            if len(header) != nsep:
                out.append((path, ln, "DELIM-WIDTH",
                            f"header has {len(header)} cells, separator has {nsep}"))
            continue
        if len(row) != nsep:
            out.append((path, ln, "CELL-COUNT",
                        f"row has {len(row)} cells, table has {nsep} — an unescaped `|` in a "
                        f"cell (write it `\\|`, code spans included)"))
            continue
        if idx is None or idx >= len(row):
            continue
        label = bare(row[idx])
        if kind == "BOX":
            if label not in BOX:
                out.append((path, ln, "STATUS-LABEL",
                            f"column {idx} (`Status`) reads {row[idx]!r}, not one of "
                            f"{sorted(BOX)} — a hypothesis row's box is mandatory"))
        elif kind in ("STATUS", "VERDICT"):
            words = STATUS_WORDS if kind == "STATUS" else VERDICT_WORDS
            if label and not any(w.lower() in label.lower() for w in words):
                out.append((path, ln, "STATUS-LABEL",
                            f"column {idx} (`{kind.title()}`) reads {row[idx]!r}, which "
                            f"contains no legal label — the columns have probably shifted"))
    return out


def census(files):
    counts = {b: 0 for b in sorted(BOX)}
    for path in files:
        for what, ln, header, nsep, kind, idx, row in scan(path):
            if what == "ROW" and kind == "BOX" and idx is not None and len(row) == nsep \
               and idx < len(row):
                lab = bare(row[idx])
                if lab in counts:
                    counts[lab] += 1
    width = max(len(b) for b in counts)
    for b, n in counts.items():
        print(f"{b:<{width}}  {n}")
    print(f"{'TOTAL':<{width}}  {sum(counts.values())}")
    return 0


KNOWN_FLAGS = {"--census"}


def main(argv):
    args = argv[1:]
    # An unknown flag must never be silently ignored: this script's exit code is read as
    # evidence that a check RAN, so accepting `--entry-cap` (never implemented) and exiting
    # 0 reports "no violations" for a check that never executed. Verified 2026-08-23.
    unknown = [a for a in args if a.startswith("-") and a not in KNOWN_FLAGS]
    if unknown:
        print(f"error: unknown flag(s): {' '.join(unknown)}", file=sys.stderr)
        print(f"known flags: {' '.join(sorted(KNOWN_FLAGS))}", file=sys.stderr)
        print("this script checks table rows only; it has no entry-size mode.",
              file=sys.stderr)
        return 2
    do_census = "--census" in args
    files = [a for a in args if not a.startswith("-")] or DEFAULT_CORPUS
    files = [f for f in files if glob.os.path.exists(f)]
    if do_census:
        return census(files)
    bad = []
    for f in files:
        bad += check_file(f)
    for path, ln, code, msg in bad:
        print(f"{path}:{ln}: {code} {msg}")
    print(f"\n{len(files)} file(s) checked, {len(bad)} violation(s).")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
