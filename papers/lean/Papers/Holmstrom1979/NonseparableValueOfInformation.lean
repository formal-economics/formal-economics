/-
Holmström (1979), "Moral Hazard and Observability": *Remarks:* (1), printed p. 86. Full reference:
`papers/README.md`.

Faithfulness records: entry `H79-R1` in `ledger/paper-reference/Holmstrom1979.md`, paired with
the declaration-free record `H79-R1-book` in the same file.
-/

import Papers.Holmstrom1979.NonseparableBoundedRegime

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y] (M : GeneralSignalModel Y)

/-! ### *Remarks:* (1) — our corrected self-set target `H79-R1` -/

/-- **Holmström (1979), *Remarks:* (1) (printed p. 86) — our corrected self-set target
`H79-R1`**, paired with the declaration-free record of the printed sentence, `H79-R1-book`.

The conditions this statement adds to the printed setting, stated openly: `hband`
(`StrictlyInsideBand`), `hG` (`PrincipalMarginalUtilityPos`), `hA` (`IsPreconnected M.A`), `hconc`
(`AgentRiskAverse`), `hH2` (`MarginalDisutilityPos`), `hH1` (`AgentMarginalUtilityPosAt`), `hH1d`
(`AgentMarginalUtilityDifferentiableAt`), `hsep` (`AgentChoiceWellSeparated`), `hquad`
(`AgentChoiceQuadraticGrowth`), `hquadlb` (`AgentChoiceQuadraticLowerBound`), `hreg`
(`DiffUnderIntegralAt`) and `hzf` (`ZeroFreeAlongActions`), each classified at its row of
`H79-R1`. -/
theorem valuable_of_informative (hdens : M.Density) (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ)
    (hsb : M.IsSecondBest s a)
    (hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a)
    (hzf : M.ZeroFreeAlongActions) (hinf : IsInformative M.A M.ν M.f) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  sorry

set_option linter.style.longLine false in
/-!
### The printed sentence of *Remarks:* (1) — the record `H79-R1-book`

RECORD-SHAPE: NO DECLARATION — the paper defines no "nonseparable" at this object type; nothing is registered under this ID.

The printed sentence is transcribed, with its page, in the ledger entry `H79-R1-book`
(`ledger/paper-reference/Holmstrom1979.md`). `valuable_of_informative` above is the corrected
self-set target `H79-R1` paired with that record.

The record's audit-log provenance: ⟨pending first gate⟩.
-/

end GeneralSignalModel

end Papers.Holmstrom1979
