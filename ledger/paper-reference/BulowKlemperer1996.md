# Bulow and Klemperer (1996) · competition record

[Historical comparison](https://www.nber.org/papers/w4608) · [Sources](../../papers/README.md)

The private-value comparison motivates a change of environment. We make no assertion about the common-value case, an extensive-form negotiation or equilibrium in an English clock auction. The results below concern two explicitly defined revenue rules. The combined statements are in `Papers.BulowKlemperer1996`. They reuse the indexed grid and order statistics in `Papers.Myerson1981.Grid`.

| Economic condition | Lean hypothesis or definition | Treatment in the finite model | Role |
|---|---|---|---|
| Symmetric independent private values | `Grid`, `E` | Retained | Every coordinate has the same finite law, including the entrant |
| Nonnegative values and zero seller value | `base`, `wins` | Explicit | Mean signed score equals the bottom value |
| Continuum of bids | `Grid.full`, `strict` | Replaced | Positive masses generate positive tie probabilities |
| One more buyer | `finiteComparison` | Retained | Positive n compared with its successor |
| Revenue benchmark | `Optimal`, `myerson` | Specialized | Feasible BIC direct mechanisms with interim participation |
| Ordinary zero-reserve receipts | `spa`, `second`, `secondCDF` | Defined | Truthful second-highest bid including multiplicities |
| Compulsory allocation | `forced`, `shift` | Alternative institution | Remove exclusion, retain score ranking and grid payments |
| Positive competition result | `competition`, `correctedBK` | Derived | Guaranteed for compulsory sale using a certificate, including irregular grids |
| Distribution-free allocation | `highestBid` | Separate rule | Highest value with priority, critical payments and no reserve |
| Ordinary inequality on regular grids | `regularCounterexample` | Refuted extension | Strict failure exists at every positive n |
| Gap sign | `failure`, `separation` | Quantitative result | Welfare residual versus cut exposure, or margin versus two deductions |
| Sharp loss bound | `sharpBound`, `attainedBound` | Quantitative result | Support span, positive n, varying extremal binary distribution |
| Fixed-law failure | `upper`, `eventual` | Quantitative result | At least two values and explicit strict threshold |
| Binary law | `binaryGap` | Derived | Nonnegative low value, positive spread, both masses strictly positive |
| Nonregular reversal | `threeValues` | Exact witness | Support 1, 2, 3 with masses 5/8, 1/8, 1/4 |

The sign identities use an ironing certificate, supplied by the existence theorem. No sign assumption enters their premises. The ordinary rule is an order statistic. The alternative rule is a direct mechanism with separate feasibility, incentive and expected-payment proofs. Its ranking may depend on the law.

### Scope of the comparison

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| Independent private values | `g : Grid` and product expectation `g.E` | DRIFT | The common law has finite support with positive masses. Ties can occur with positive probability. |
| An additional buyer | `n : ℕ`, `hn : 0 < n` | FAITHFUL | The comparison is between a positive number of buyers and one more. |
| — (conclusion) — | [finiteComparison](../../papers/lean/Papers/BulowKlemperer1996/Comparison.lean) | DRIFT | The guarantee uses compulsory sale with critical grid payments. The ordinary second price can fall short even under discrete regularity. |
