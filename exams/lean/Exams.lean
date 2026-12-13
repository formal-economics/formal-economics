/-
Root import file for the public-exam formalizations.

Lean formalizations of **externally authored** problem sets —
material this project did not write and had never seen, used to demonstrate that the
pipeline transfers beyond the book it was built on. The source PDFs and their
provenance live in `exams/pdf/`; the proofs live under `exams/lean/Exams/`.

This is a separate library from `Rubinstein` on purpose. `Rubinstein` is the
formalization of the book and its faithfulness ledger governs it; nothing here is a
book item, so nothing here belongs in that library or in `ledger/book-reference/`.
Dependencies run one way: `Exams` may import `Rubinstein`, never the reverse
(CLAUDE.md §3.3).

Add a new `import` line here for each Lean file created under `exams/lean/Exams/`.
-/

import Exams.MIT14121.CESDemand
import Exams.MIT14121.CESIndirectUtility
import Exams.MIT14121.LinearLeontief
import Exams.MIT14121.CESLimits
import Exams.MIT14121.ElasticityOfSubstitution
import Exams.MIT14121.ElasticityLinearLeontiefCobbDouglas
import Exams.MIT14121.FisherDemand
import Exams.MIT14121.QuasiLinearDemand
import Exams.MIT14121.QuasiLinearHicksianDemand
import Exams.MIT14121.QuasiLinearIndirectUtility
import Exams.MIT14121.QuasiLinearExpenditure
import Exams.MIT14121.MaxAddMinUtility
import Exams.MIT14121.MaxAddMinDemand
import Exams.MIT14121.Insurance
import Exams.MIT14121.MeterFeeding
import Exams.MIT14121.FeedingPopulation
import Exams.MIT14121.Betweenness
import Exams.MIT14121.AllaisParadox
import Exams.MIT14121.Preferences
import Exams.MIT14121.Utility
import Exams.MIT14121.Lexicographic
import Exams.MIT14121.UtilityFromExpenditure
import Exams.MIT14121.IndifferenceCurve
import Exams.MIT14121.RecoveredUtility
import Exams.MIT14121.RepresentativeConsumer
import Exams.MIT14121.IncreasingDifferences
import Exams.MIT14121.DemandElasticity
import Exams.MIT14121.TechnologySkill
import Exams.MIT14121.DeadweightLoss
import Exams.MIT14121.DeadweightLossSign
import Exams.MIT14121.MonopolyOutput
import Exams.MIT14121.GeometricMeanExpenditure
import Exams.MIT14121.GeometricMeanHicksianDemand
import Exams.MIT14121.GeometricMeanCompensatingVariation
import Exams.MIT14121.GeometricMeanPriceIndexes
import Exams.MIT14121.GeometricMeanCostOfLiving
import Exams.MIT14121.Substitutes
import Exams.MIT14121.SubstitutesExistence
import Exams.MIT14121.DeprivationPayment
