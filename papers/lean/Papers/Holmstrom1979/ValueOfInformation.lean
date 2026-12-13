/-
Holmström (1979), §5 "Value of information": *Proposition 3.*

Bengt Holmström, "Moral Hazard and Observability," *The Bell Journal of Economics* 10(1),
Spring 1979, pp. 74–91: §4, printed p. 82; §5, printed pp. 83–84; *Proposition 3.*, printed
p. 84; *Proof:*, printed pp. 85–86. Full reference: `papers/README.md`.

Faithfulness records: entries `H79-P3` and `H79-P3-fin` in
`ledger/paper-reference/Holmstrom1979.md`, each paired with the declaration-free record
`H79-P3-book` in the same file.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Topology.ClusterPt
import Papers.Holmstrom1979.CertaintyEquivalentRule
import Papers.Holmstrom1979.InformativeSignalDominance
import Papers.Holmstrom1979.Informativeness
import Papers.Holmstrom1979.SignalModel
import Papers.Holmstrom1979.ValueOfInformationNecessity
import Papers.Holmstrom1979.ValueOfInformationSufficiency
import Rubinstein.Lecture03.Satisficing

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

namespace SignalModel

variable {Y : Type*} [MeasurableSpace Y] (M : SignalModel Y)

/-! ### *Proposition 3.* — our corrected self-set target `H79-P3` -/

/-- **Holmström (1979), *Proposition 3.* (printed p. 84) — our corrected self-set target
`H79-P3`**, paired with the declaration-free record of the printed sentence, `H79-P3-book`.

The conditions this statement adds to the printed setting, stated openly: `hband`
(`StrictlyInsideBand`), `hG` (`PrincipalMarginalUtilityPos`), `hA` (`IsPreconnected M.A`), `hU`
(`AgentMarginalUtilityNonneg`), `hsep` (`AgentChoiceWellSeparated`), `hquad`
(`AgentChoiceQuadraticGrowth`), `hquadlb` (`AgentChoiceQuadraticLowerBound`), `hreg`
(`DiffUnderIntegralAt`) and `hzf` (`ZeroFreeAlongActions`), each classified at its row of
`H79-P3`. -/
theorem valuable_iff_informative (hM : M.Standing) (hV : M.MarginalDisutilityPos)
    (hFa : M.FaNonpos) (hFa' : M.FaNegSomewhere) (h21 : M.InFootnote21Class)
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (_hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A)
    (hU : M.AgentMarginalUtilityNonneg) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a)
    (hquadlb : M.AgentChoiceQuadraticLowerBound s a) (hreg : M.DiffUnderIntegralAt s a)
    (hzf : M.ZeroFreeAlongActions) :
    (∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a) ↔
      IsInformative M.A M.ν M.f := by
  refine ⟨fun hdom hni => ?_,
    fun hinf => aux_gen_dominates_of_informative hM hV hFa h21 hsb hinterior hband hG hA hU hsep
      hquad hquadlb hreg hzf hinf⟩
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : AuxGenSetup M s a D := ⟨hM, hsb, hband, hU, hinterior, hreg, hDA, hAD, hDc⟩
  exact aux_gen_not_dominates_of_noninformative hM hV hFa hFa' h21 s a hsb hinterior hband hG hA
    hU hsep hquad hquadlb hreg hzf hni (H.mrs_gain_integrable hsep hquad hG hFa' hni) hdom

/-! ### *Proposition 3.* on a finitely carried reference measure — our corrected self-set target
`H79-P3-fin` -/

/-- **Holmström (1979), *Proposition 3.* (printed p. 84) — our corrected self-set target
`H79-P3-fin`**, paired with the declaration-free record of the printed sentence, `H79-P3-book`.

The conditions this statement adds to the printed setting, stated openly: `hband`
(`StrictlyInsideBand`), `hG` (`PrincipalMarginalUtilityPos`), `hA` (`IsPreconnected M.A`), `hU`
(`AgentMarginalUtilityNonneg`), `hsep` (`AgentChoiceWellSeparated`), `hquad`
(`AgentChoiceQuadraticGrowth`), `hquadlb` (`AgentChoiceQuadraticLowerBound`) and `hfin`
(`FinitelyCarried`), each classified at its row of `H79-P3-fin`. -/
theorem valuable_iff_informative_of_finitelyCarried (hM : M.Standing)
    (hV : M.MarginalDisutilityPos) (hFa : M.FaNonpos) (hFa' : M.FaNegSomewhere)
    (h21 : M.InFootnote21Class) (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (_hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A)
    (hU : M.AgentMarginalUtilityNonneg) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a)
    (hquadlb : M.AgentChoiceQuadraticLowerBound s a) (hfin : M.FinitelyCarried) :
    (∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a) ↔
      IsInformative M.A M.ν M.f := by
  obtain ⟨S, hS, hnull⟩ := hfin
  have H : AuxFiniteSetup M S a := ⟨hS, hnull, hM, hsb.1.2.2.2.1⟩
  exact ⟨fun hdom hni => aux_not_dominates_of_noninformative H hsb hU hG hni hdom,
    fun hinf => aux_dominates_of_informative H hinterior hV hFa hFa' h21 hband hG hA hU hsep
      hquad hquadlb hinf⟩

set_option linter.style.longLine false in
/-!
### The printed sentence of *Proposition 3.* — the record `H79-P3-book`

RECORD-SHAPE: NO DECLARATION — the paper defines no "strictly Pareto dominates" at this object type; nothing is registered under this ID.

The printed sentence is transcribed, with its page, in the ledger entry `H79-P3-book`
(`ledger/paper-reference/Holmstrom1979.md`). `valuable_iff_informative` and
`valuable_iff_informative_of_finitelyCarried` above are the corrected self-set targets `H79-P3`
and `H79-P3-fin` paired with that record.

The record's audit-log provenance: the entry *2026-10-19 — AUDIT-FINDINGS of `H79-P3-fin`* at
commit `bb51e45b` and the entry *2026-10-19 — AUDIT-VERDICT of `H79-P3-fin`* at commit
`72c1ab60`, both of the tracked slice `ledger/audit-log/Holmstrom1979.md`.
-/

end SignalModel

end Papers.Holmstrom1979
