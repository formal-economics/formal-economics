/-
Holmström (1979), §5 "Value of information": *Remarks:* (4) — an additional signal `y₂` when a
signal `y₁` is already observed: the program (1)–(3) for a sharing rule on the payoff and `y₁`,
and strict Pareto dominance of such a rule by a sharing rule on the payoff, `y₁` and `y₂`.

Bengt Holmström, "Moral Hazard and Observability," *The Bell Journal of Economics* 10(1),
Spring 1979, pp. 74–91: §2, printed p. 76; §4, printed p. 82; §5, printed pp. 83–84;
*Proposition 3.*, printed p. 84; *Remarks:* (4), printed p. 86. Full reference:
`papers/README.md`.

Faithfulness records: entries `H79-R4-P` and `H79-R4-P-conc` in
`ledger/paper-reference/Holmstrom1979.md`.
-/
import Papers.Holmstrom1979.AdditionalSignalCertaintyEquivalent
import Papers.Holmstrom1979.AdditionalSignalDominance
import Papers.Holmstrom1979.AdditionalSignalModel
import Papers.Holmstrom1979.CertaintyEquivalentRule
import Papers.Holmstrom1979.InformativeSignalDominance
import Papers.Holmstrom1979.Informativeness

open MeasureTheory Set Filter

namespace Papers.Holmstrom1979

namespace SignalModel

variable {Y₁ Y₂ : Type*} [MeasurableSpace (Y₁ × Y₂)] (M : SignalModel (Y₁ × Y₂))

/-- **Holmström (1979), *Remarks:* (4) (printed p. 86) — `H79-R4-P`, the record of the printed
sentence**, paired with our corrected self-set target `H79-R4-P-conc`,
`valuable_given_iff_informative_given_of_riskAverse` below. It is the claim the panel ruling
*2026-10-22 — PANEL RULING on `H79-R4`* of `ledger/panel-rulings.md` names AMB-1 (P); every
hypothesis is classified at entry `H79-R4-P` of `ledger/paper-reference/Holmstrom1979.md`. -/
theorem valuable_given_iff_informative_given (s : ℝ → Y₁ → ℝ) (a : ℝ)
    (hsb : M.IsSecondBestGiven s a)
    (hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffAndFirst s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A) :
    (∃ (σ : ℝ → Y₁ × Y₂ → ℝ) (a' : ℝ), M.StrictlyParetoDominatesGiven σ a' s a) ↔
      IsInformativeGiven M.A M.ν M.f := by
  sorry

/-- **Holmström (1979), *Remarks:* (4) (printed p. 86) — our corrected self-set target
`H79-R4-P-conc`**, paired with the record of the printed sentence, `H79-R4-P`,
`valuable_given_iff_informative_given` above.

The conditions this statement adds to the printed remark, stated openly: `hriskAverse` (`U` twice
differentiable with `U″ < 0` everywhere, the formula of the field
`SignalModel.Standing.agent_riskAverse`), `hprincipalConcave` (`G` twice differentiable with
`G″ ≤ 0` everywhere, the formula of the field `SignalModel.Standing.principal_concave`), `hV`
(`MarginalDisutilityPos`), `hFa` (`FaNonpos`), `hdensity` (`f(·, ·, b)` `ν`-integrable with integral
`1` at every action `b ∈ A`, the formula of the field `SignalModel.Standing.density`), `hderivs`
(every action an accumulation point of `A`, and `fa` and `faa` the first and second derivatives of
`f` in the action within `A` at every action, the formula of the field
`SignalModel.Standing.derivs_wellDefined`), `h21g` (`InFootnote21ClassGiven`), `hband`
(`StrictlyInsideBandGiven`), `hG` (`PrincipalMarginalUtilityPos`), `hA` (`IsPreconnected M.A`), `hU`
(`AgentMarginalUtilityNonneg`), `hsep` (`AgentChoiceWellSeparatedGiven`), `hquad`
(`AgentChoiceQuadraticGrowthGiven`), `hquadlb` (`AgentChoiceQuadraticLowerBoundGiven`), `hreg`
(`DiffUnderIntegralAtGiven`) and `hzf` (`ZeroFreeAlongActions`), each classified at its row of
`H79-R4-P-conc`. -/
theorem valuable_given_iff_informative_given_of_riskAverse (s : ℝ → Y₁ → ℝ) (a : ℝ)
    (hsb : M.IsSecondBestGiven s a)
    (_hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffAndFirst s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A)
    (hriskAverse : Differentiable ℝ M.U ∧ Differentiable ℝ (deriv M.U) ∧
      ∀ w, deriv (deriv M.U) w < 0)
    (hprincipalConcave : Differentiable ℝ M.G ∧ Differentiable ℝ (deriv M.G) ∧
      ∀ w, deriv (deriv M.G) w ≤ 0)
    (hV : M.MarginalDisutilityPos) (hFa : M.FaNonpos)
    (hdensity : ∀ b ∈ M.A, Integrable (fun p => M.f p.1 p.2 b) M.ν ∧ ∫ p, M.f p.1 p.2 b ∂M.ν = 1)
    (hderivs : ∀ b ∈ M.A, AccPt b (𝓟 M.A) ∧ ∀ x y,
      HasDerivWithinAt (fun b' => M.f x y b') (M.fa x y b) M.A b ∧
      HasDerivWithinAt (fun b' => M.fa x y b') (M.faa x y b) M.A b)
    (h21g : M.InFootnote21ClassGiven) (hband : M.StrictlyInsideBandGiven s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A)
    (hU : M.AgentMarginalUtilityNonneg) (hsep : M.AgentChoiceWellSeparatedGiven s a)
    (hquad : M.AgentChoiceQuadraticGrowthGiven s a)
    (hquadlb : M.AgentChoiceQuadraticLowerBoundGiven s a) (hreg : M.DiffUnderIntegralAtGiven s a)
    (hzf : M.ZeroFreeAlongActions) :
    (∃ (σ : ℝ → Y₁ × Y₂ → ℝ) (a' : ℝ), M.StrictlyParetoDominatesGiven σ a' s a) ↔
      IsInformativeGiven M.A M.ν M.f := by
  have hM := aux_r4_standing hriskAverse hprincipalConcave hdensity hderivs hzf
  refine ⟨fun hdom hni => aux_r4_not_dominates_of_noninformativeGiven s a hsb _hunique hinterior
    hriskAverse hprincipalConcave hV hFa hdensity hderivs h21g hband hG hA hU hsep hquad hquadlb
    hreg hzf hni hdom, fun hinf => ?_⟩
  exact aux_r4_dominates_of_informativeGiven hM hV hFa h21g hsb hinterior hband hG hA hU hsep
    hquad hquadlb hreg hzf hinf

end SignalModel

end Papers.Holmstrom1979
