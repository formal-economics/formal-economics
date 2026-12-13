# exams/lean — the Lean library `Exams`

Lean answers to the problem sets listed in [`../../README.md`](../../README.md). `Exams`
is its own `lean_lib` in `lakefile.toml` (`srcDir = "exams/lean"`), with the root import
file `exams/lean/Exams.lean`.

## Layout

One folder per collection and one file per concept inside it, as in the textbook library
(`CLAUDE.md` §2.3):

    exams/lean/Exams/
      MIT14121/    MIT 14.121, Problem Sets 1–6

Declarations live in the namespace `Exams.MIT14121`, or `Exams.MIT14121.PS<k>` for those
of Problem Set k. Each new file gets an `import` line in `exams/lean/Exams.lean`.

## What differs from the textbook library

- **The pipeline.** A problem goes through the problem-solving pipeline
  ([`notes/problem-workflow.md`](../../../notes/problem-workflow.md)): it is cut into
  parts, and each part takes the route of its kind.
- **Records.** Items are registered in `ledger/exam-reference/MIT14121-PS<k>.md`, never in
  `ledger/book-reference/`. The format is `ledger/book-reference/_format.md`, with "the
  book prints it" read as "the document prints it". Where a question asks for an object
  it does not define, such as a condition, the supplied object's row is `OUR-ANSWER`.
- **Imports run one way.** `Exams` may import `Rubinstein`, never the reverse.
- **Everything else is the same**: hypotheses classified against the source (§2.5, §2.8),
  `sorry` only on a named top-level lemma (§2.7), narrow imports (§3.4), no import cycles
  (§3.3), and audit before review (§2.10).

## Citing the source in a docstring

Name the collection, the problem set and the question, for example

    MIT 14.121 Problem Set 1, Question 3(b)
    (`exams/pdf/mit-14121/MIT14121-PS1.pdf`)

That path exists once `exams/pdf/fetch.sh` has run. Never cite a scratch file or any other
file that a fresh clone cannot obtain (`CLAUDE.md` §2.8).
