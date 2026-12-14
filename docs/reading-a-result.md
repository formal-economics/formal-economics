# How to read a result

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

Three of the five rows of entry `L02-C2`, the theorem of the README's example (cells shortened, reasons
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
