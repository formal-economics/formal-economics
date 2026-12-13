# papers/lean — the Lean library `Papers`

Lean formalizations of the papers listed in [`../../README.md`](../../README.md). `Papers`
is its own `lean_lib` in `lakefile.toml` (`srcDir = "papers/lean"`), with the root import
file `papers/lean/Papers.lean`. A paper's definitions and results go through the same
pipeline as the textbook's ([`notes/workflow.md`](../../../notes/workflow.md)), one item at
a time, with the paper in the textbook's place.

## Layout

One folder per paper and one file per concept inside it, as in the textbook library
(`CLAUDE.md` §2.3):

    papers/lean/Papers/
      Holmstrom1979/          Holmström (1979), "Moral Hazard and Observability"
      KahnemanTversky1979/    Kahneman and Tversky (1979), "Prospect Theory: An Analysis of Decision under Risk"
      KamenicaGentzkow2011/   Kamenica and Gentzkow (2011), "Bayesian Persuasion"
      RichterRubinstein2019/  Richter and Rubinstein (2019), "Convex preferences: A new definition"

Declarations live in the namespace `Papers.<Folder>`, for example
`Papers.KamenicaGentzkow2011.Environment`. Each new file gets an `import` line in
`papers/lean/Papers.lean`.

## What differs from the textbook library

- **Records.** A paper's items are registered in `ledger/paper-reference/<Folder>.md`,
  never in `ledger/book-reference/`. The format is `ledger/book-reference/_format.md`, with
  "the book prints it" read as "the paper prints it".
- **Imports run one way.** `Papers` may import `Rubinstein`, never the reverse.
- **Everything else is the same**: hypotheses classified against the source (§2.5, §2.8),
  `sorry` only on a named top-level lemma (§2.7), narrow imports (§3.4), no import cycles
  (§3.3), and audit before review (§2.10).

## Citing the source in a docstring

Cite the paper by author, year and title, with the item's own label and its printed page,
and point to `papers/README.md` for the full reference. Never cite a PDF path or any other
file that a fresh clone does not contain (`CLAUDE.md` §2.8).
