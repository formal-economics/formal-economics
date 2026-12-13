# book/

The textbooks formalized in this repository, one Lean library each under `lean/`.

| Library | Textbook | Version the records cite |
|---|---|---|
| `Rubinstein` | Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*, Lectures 1–9 | the 2025 version of the second edition |

## Rubinstein

- **The book.** Princeton University Press published the second edition in 2012
  (ISBN 978-0-691-15413-8). The author revises the book and posts the current version
  free of charge. The records cite the version whose title page reads "Second Edition:
  version 2025" (a PDF of 194 pages). The author's website is
  <https://arielrubinstein.tau.ac.il/>; a later posting may paginate differently.
- **The Lean.** [`lean/Rubinstein/`](lean/Rubinstein/), root file `lean/Rubinstein.lean`.
  One folder per lecture, `Lecture01` to `Lecture09`, and one file per concept inside
  it. Module names start with `Rubinstein.`, for example `Rubinstein.Lecture02.Utility`.
- **The records.** [`../ledger/book-reference/`](../ledger/book-reference/), one file per
  lecture, `Lecture01.md` to `Lecture09.md`. An item's ID starts with its lecture:
  `L02-C2` is an item of Lecture 2.
- **Pages.** A page number in a record or a docstring is a printed page of the 2025
  version, unless the citation names another printing. Printed page N is page N + 10 of
  the PDF, and some records give both (`pr.53 / PDF 63`). Printings of the book differ in
  places; `../ledger/book-reference/_printings.md` lists the printings the records cite.

## The PDFs are not distributed

The textbook PDFs are not distributed with this repository, and `.gitignore` keeps them
out of version control. Building the libraries does not need them. To check a record
against the page, or to run the agents, obtain the book and put it at
`book/rubinstein.pdf`, the path that the agents' instructions use.

## Adding a textbook

A later textbook gets its own Lake library under `lean/<Book>/`, next to `Rubinstein`,
and a row in the table above.
