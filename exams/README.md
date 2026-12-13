# exams/

Problem sets from other courses, worked by the problem-solving pipeline
([`../notes/problem-workflow.md`](../notes/problem-workflow.md)). This release contains one
collection.

| Collection | Lean | Records |
|---|---|---|
| MIT 14.121 *Microeconomic Theory I*, Problem Sets 1–6 | [`lean/Exams/MIT14121/`](lean/Exams/MIT14121/) | `../ledger/exam-reference/MIT14121-PS1.md` … `MIT14121-PS6.md` |

## MIT 14.121

- **The sheets.** Six problem sets from the 2005 running of the course, posted on MIT
  OpenCourseWare under the Fall 2015 listing of the course:
  <https://ocw.mit.edu/courses/14-121-microeconomic-theory-i-fall-2015/>. The sheets
  contain no solutions.
- **Terms.** The sheets are not distributed with this repository. Each sheet refers
  readers to MIT OpenCourseWare's terms of use, <http://ocw.mit.edu/terms>.
- **Getting them.** `pdf/mit-14121/SOURCES.txt` lists each sheet's file name and its
  OpenCourseWare address. `pdf/fetch.sh` downloads the missing sheets into
  `pdf/mit-14121/`, where the records and docstrings cite them; `pdf/fetch.sh --check`
  only reports whether each address still answers.
- **Item IDs.** `MIT3-P2` is Question 2 of Problem Set 3; a further suffix names a
  sub-target of the question, as its record cuts it.
- **Textbook exercises.** Several questions refer to exercises in Mas-Colell, Whinston
  and Green, *Microeconomic Theory* (Oxford University Press, 1995), cited in the records
  as `[MWG 1995]`. The records give the exercise numbers and quote only the few words of
  an exercise that a row classifies.

## Adding a collection

A new collection gets its own folder under `lean/Exams/`, its records under
`../ledger/exam-reference/`, and its rows in `../ledger/STATUS.md`. Where its sheets can be
downloaded, a `pdf/<collection>/SOURCES.txt` of `<file name><TAB><address>` lines tells
`fetch.sh` where to find them.
