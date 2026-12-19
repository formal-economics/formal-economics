# Myerson (1981) · payment and allocation record

[Source and scope](../../papers/README.md) · [Particularly relevant source text](https://www.cs.princeton.edu/courses/archive/spr10/cos444/papers/myerson81.pdf)

The comparison is with the feasibility and optimality argument in sections 4–6 of *Optimal Auction Design*, especially Lemmas 2 and 3, equation (5.1) and the critical threshold in (5.3). No theorem is offered as a literal transcription of an interval-type result. The following declarations use the prefix `Papers.Myerson1981.Grid`.

| Economic condition | Lean hypothesis or definition | Treatment in the finite model | Role |
|---|---|---|---|
| One seller, one object | `feasible` | Retained | Nonnegative allocations, total at most one at each profile |
| Seller value | `value`, `wins` | Specialized | Zero outside return fixes the eligibility boundary |
| Type interval with positive density | `Grid.m`, `strict`, `full` | Replaced | Finitely many strictly increasing values with positive masses |
| Nonnegative values | `Grid.base`, `valMono` | Explicit | Needed for compulsory sale and the top reserve argument |
| Independent types | `E`, `resample` | Retained | Product averaging with replacement of one coordinate |
| Bidder-specific laws | Single grid parameter | Specialized | All draws have one marginal |
| Value interdependence | `IC`, `IR` | Specialized | Only own value times own allocation enters gross utility |
| Payments | `Rule`, `interim` | Explicit | Real expected transfers, no sign restriction on competitors |
| Report deviations | `IC`, `BIC`, `DSIC` | Adapted | Every ordered pair of support indices, weak inequalities |
| Participation | `IR` inside `BIC` or `DSIC` | Retained | Interim for competitors, ex post for the implementing auction |
| Envelope normalization | `tight`, `equalityTest` | Changed | Zero bottom utility alone leaves slack on finite grids |
| Regularity | `inc raw` | Adapted | Weak monotonicity of discrete revenue slopes |
| Pooling | `Block`, `ironing` | Derived | Nonnegative lifts with zero endpoints, flat scores across positive lifts |
| Ties | `wins`, `unique` | Explicit | Lower bidder index precedes higher index |
| Winning price | `eligible`, `cutoff`, `charge` | Adapted | Minimum winning support value, zero payment on a loss |
| Existence of optimizer | `myerson`, `reserveOptimal` | Derived | Positive bidder count, deterministically implemented, BIC upper bound |
| Conventional reserve price | `ordinaryFails` | Counterexample | Values 2 and 3, equal masses, two bidders, every real reserve |

The score certificate is constructed from the grid. Its existence and the existence of a revenue maximizer are conclusions. The cumulative distribution is indexed by the probability strictly below a type. The final index has zero tail and is unavailable as a report.

### Scope of the optimality result

| Book hypothesis | Lean hypothesis | Status | Reason |
|---|---|---|---|
| Value distributions on intervals | `g : Grid` | DRIFT | A common finite support with positive masses replaces continuous distributions. Values start at a nonnegative lower endpoint. |
| Seller and bidder valuations | `g.Optimal`, `g.BIC` | DRIFT | The seller has zero value. Utility depends on the bidder’s own value, allocation and payment. |
| Bidders | `hn : 0 < n` | FAITHFUL | There is at least one buyer. |
| Ironing | `B : g.Block 0 w d` in `myerson` | DRIFT | This is a discrete certificate. The proof of [finiteComparison](../../papers/lean/Papers/BulowKlemperer1996/Comparison.lean) obtains it from the grid by `ironing`. |
| — (conclusion) — | `g.Optimal n (give n w) (g.charge n w) (g.value n w)` | DRIFT | Optimality concerns the finite reporting problem. Critical prices are winning grid values. |
