/-
Root import file for the Rubinstein formalization.

Formalization of Ariel Rubinstein, *Lecture Notes in Microeconomic Theory:
The Economic Agent* (2025 revised edition).

This file imports every module in the project so that `lake build` checks the
whole development at once. Add a new `import` line here for each Lean file you
create under `book/lean/Rubinstein/`.
-/

import Rubinstein.Basic
import Rubinstein.Lecture01.Preferences
import Rubinstein.Lecture01.Indifference
import Rubinstein.Lecture01.OrderExtension
import Rubinstein.Lecture02.Utility
import Rubinstein.Lecture02.InducedLexicographic
import Rubinstein.Lecture02.Lexicographic
import Rubinstein.Lecture02.Continuity
import Rubinstein.Lecture02.Debreu
import Rubinstein.Lecture02.ContourContinuity
import Rubinstein.Lecture03.Choice
import Rubinstein.Lecture03.Satisficing
import Rubinstein.Lecture03.Correspondences
import Rubinstein.Lecture03.ExtendedChoice
import Rubinstein.Lecture04.Monotonicity
import Rubinstein.Lecture04.Continuity
import Rubinstein.Lecture04.UtilityRepresentation
import Rubinstein.Lecture04.Convexity
import Rubinstein.Lecture04.LambdaConvexity
import Rubinstein.Lecture04.SinglePeaked
import Rubinstein.Lecture04.AlgebraicLinearOrdering
import Rubinstein.Lecture04.PsiConvexity
import Rubinstein.Lecture04.PsiConvexityInterior
import Rubinstein.Lecture04.NoConcaveRepresentation
import Rubinstein.Lecture04.Homothetic
import Rubinstein.Lecture04.QuasiLinear
import Rubinstein.Lecture04.Differentiability
import Rubinstein.Lecture05.ConsumerProblem
import Rubinstein.Lecture05.DifferentiableConsumerProblem
import Rubinstein.Lecture05.WalrasLaw
import Rubinstein.Lecture05.DemandFunction
import Rubinstein.Lecture05.RationalizableDemand
import Rubinstein.Lecture05.LawOfDemand
import Rubinstein.Lecture06.IndirectPreferences
import Rubinstein.Lecture06.BudgetSetPreferences
import Rubinstein.Lecture06.RoysIdentity
import Rubinstein.Lecture06.PrimeDualTurtle
import Rubinstein.Lecture06.PrimeDualConsumer
import Rubinstein.Lecture06.HicksianProperties
import Rubinstein.Lecture06.QuotientLimit
import Rubinstein.Lecture06.Technology
import Rubinstein.Lecture06.DerivedTechnology
import Rubinstein.Lecture06.ProducerBehavior
import Rubinstein.Lecture06.ReturnsMaximizer
import Rubinstein.Lecture06.SupplyFunction
import Rubinstein.Lecture06.SupplyProperties
import Rubinstein.Lecture06.ProfitProperties
import Rubinstein.Lecture07.Lotteries
import Rubinstein.Lecture07.ExpectedUtility
import Rubinstein.Lecture07.SubjectiveExpectedUtility
import Rubinstein.Lecture08.MonetaryLotteries
import Rubinstein.Lecture08.RiskAversion
import Rubinstein.Lecture08.RiskAversionRefutation
import Rubinstein.Lecture08.MoreRiskAverse
import Rubinstein.Lecture08.MoreRiskAverseRefutation
import Rubinstein.Lecture08.InvarianceToWealth
import Rubinstein.Lecture08.InvarianceToWealthRefutation
import Rubinstein.Lecture09.SocialChoice
import Rubinstein.Lecture09.Arrow
import Rubinstein.Lecture09.Independence
import Rubinstein.Lecture09.IndependenceTransitivity
import Rubinstein.Lecture09.RelatedIssues
import Rubinstein.Lecture09.RelatedIssuesRefutations
import Rubinstein.Lecture09.RelatedIssuesRefutationsDJL
import Rubinstein.Lecture09.GibbardSatterthwaite
import Rubinstein.Lecture09.MullerSatterthwaite
import Rubinstein.Lecture09.ChoiceArrow
