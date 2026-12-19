# papers/

The research papers formalized in this repository. Each paper has a folder of Lean files
under [`lean/Papers/`](lean/Papers/) (the library `Papers`) and a file of assumption
records in [`../ledger/paper-reference/`](../ledger/paper-reference/); the folder, the
record file (`<Folder>.md`) and the Lean namespace (`Papers.<Folder>`) share one name.

| Folder | Paper |
|---|---|
| `Holmstrom1979` | Bengt Holmström, "Moral Hazard and Observability," *The Bell Journal of Economics* 10(1), Spring 1979, pp. 74–91. <https://doi.org/10.2307/3003320> |
| `KahnemanTversky1979` | Daniel Kahneman and Amos Tversky, "Prospect Theory: An Analysis of Decision under Risk," *Econometrica* 47(2), March 1979, pp. 263–291. <https://doi.org/10.2307/1914185> |
| `Nash1950` | [J. F. Nash, Jr., The Bargaining Problem](https://doi.org/10.2307/1907266), Econometrica 18(2), 155–162. Gain normalization, assumptions and product characterization, pp. 158–159. |
| `Rubinstein1982` | [A. Rubinstein, Perfect Equilibrium in a Bargaining Model](https://arielrubinstein.tau.ac.il/papers/11.pdf), Econometrica 50(1), 97–109. Conclusion 2, p. 108, interior fixed discounts. |
| `BinmoreRubinsteinWolinsky1986` | [K. Binmore, A. Rubinstein and A. Wolinsky, The Nash Bargaining Solution in Economic Modelling](https://arielrubinstein.tau.ac.il/papers/24.pdf), RAND Journal of Economics 17(2), 176–188. Proposition 4, p. 183, linear time-preference specialization. See also Proposition 6, p. 185, on exit. |
| `KamenicaGentzkow2011` | Emir Kamenica and Matthew Gentzkow, "Bayesian Persuasion," *American Economic Review* 101(6), October 2011, pp. 2590–2615. <https://doi.org/10.1257/aer.101.6.2590> |
| `RichterRubinstein2019` | Michael Richter and Ariel Rubinstein, "Convex preferences: A new definition," *Theoretical Economics* 14(4), November 2019, pp. 1169–1183. <https://doi.org/10.3982/TE3286> |

In `../ledger/STATUS.md` the items of these papers have the IDs `H79-…`, `KT79-…`,
`KG11-…` and `RR19-…`.

## Pages and copies

Page numbers in the records and docstrings are printed pages of these published journal
versions. The PDFs are not distributed with this repository; obtain them through the
links above. Building the library does not need them. To check a record against the
page, or to run the agents, put them in `papers/pdf/` under these names:

    holmstrom-1979-moral-hazard-and-observability.pdf
    kahneman-tversky-1979-prospect-theory.pdf
    kamenica-gentzkow-2011-bayesian-persuasion.pdf
    richter-rubinstein-2019-convex-preferences.pdf

`.gitignore` keeps them out of version control.

A record that cites "the copy listed in `papers/README.md`" means the copy of the published
version the records were checked against, identified by its SHA-256: Holmström
`b51f5cce…`, Kahneman–Tversky `a067b122…`, Kamenica–Gentzkow `64ddd290…`,
Richter–Rubinstein `55b2f1ba…`. Its PDF page numbers refer to that copy; printed page
numbers refer to the journal.

## Adding a paper

A new paper gets a folder under `lean/Papers/`, a record file in
`../ledger/paper-reference/`, rows in `../ledger/STATUS.md`, and a row in the table above.
