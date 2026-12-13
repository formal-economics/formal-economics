/-
Holmström (1979), §5 "Value of information": *Remarks:* (3) — a dichotomous contract improving on
the second-best sharing rule on the payoff alone.

Bengt Holmström, "Moral Hazard and Observability," *The Bell Journal of Economics* 10(1),
Spring 1979, pp. 74–91: §2, printed pp. 76–78; §3, printed p. 80; §4, printed p. 82;
*Proposition 3.* and footnote 21, printed p. 84; *Remarks:* (3) and footnote 22, printed p. 86.
Full reference: `papers/README.md`.

Faithfulness records: entries `H79-R3` and `H79-R3-conc` in
`ledger/paper-reference/Holmstrom1979.md`.
-/
import Papers.Holmstrom1979.SignalModel

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

open scoped Classical in
/-- The contract paying `u x` when the signal lies in `Y₀` and `v x` when it lies in `Y₀ᶜ`. -/
noncomputable def dichotomousContract {Y : Type*} (Y₀ : Set Y) (u v : ℝ → ℝ) : ℝ → Y → ℝ :=
  fun x y => if y ∈ Y₀ then u x else v x

namespace SignalModel

/-- At every action `b ∈ A`: `b` is an accumulation point of `A`, `fa (x, y, b)` is the derivative
of `f (x, y, ·)` within `A` at `b` at every `(x, y)`, and `(x, y) ↦ fa (x, y, b) / f (x, y, b)` is
continuous on the set where `f (x, y, b) ≠ 0`. -/
def LikelihoodRatioContinuous {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
    (M : SignalModel Y) : Prop :=
  ∀ b ∈ M.A, AccPt b (𝓟 M.A) ∧
    (∀ x y, HasDerivWithinAt (fun b' => M.f x y b') (M.fa x y b) M.A b) ∧
    ContinuousOn (fun p : ℝ × Y => M.fa p.1 p.2 b / M.f p.1 p.2 b) {p | M.f p.1 p.2 b ≠ 0}

/-- **Holmström (1979), *Remarks:* (3) (printed p. 86) — `H79-R3`, the record of the printed
sentence**, paired with our corrected self-set target `H79-R3-conc`,
`exists_dichotomousContract_of_valuable_of_riskAverse_of_concave` below. The printed
remark and the classification of each hypothesis are in the ledger entry `H79-R3`
(`ledger/paper-reference/Holmstrom1979.md`). -/
theorem exists_dichotomousContract_of_valuable {n : ℕ} (M : SignalModel (Fin n → ℝ))
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A) (hcont : M.LikelihoodRatioContinuous) :
    (∃ (σ : ℝ → (Fin n → ℝ) → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a) →
      ∃ Y₀ : Set (Fin n → ℝ), MeasurableSet Y₀ ∧ ∃ (u v : ℝ → ℝ) (a' : ℝ),
        M.StrictlyParetoDominates (dichotomousContract Y₀ u v) a' s a := by
  sorry

/-- **Holmström (1979), *Remarks:* (3) (printed p. 86) — our corrected self-set target
`H79-R3-conc`**, paired with the record of the printed sentence, `H79-R3`,
`exists_dichotomousContract_of_valuable` above.

The conditions this statement adds to the printed remark, stated openly: `hriskAverse` (`U` twice
differentiable with `U″ < 0` everywhere, the formula of the field
`SignalModel.Standing.agent_riskAverse`), `hconcave` (`G` twice differentiable with `G″ ≤ 0`
everywhere, the formula of the field `SignalModel.Standing.principal_concave`), `hdensity`
(`f(·, ·, b)` `ν`-integrable with integral `1` at every action `b ∈ A`, the formula of the field
`SignalModel.Standing.density`), `hsupport` (`f(·, ·, b)` positive `ν`-almost everywhere at every
action `b ∈ A`, the formula of the field `SignalModel.Standing.support`), `hV` (`V′ > 0` at every
action of `A`, `SignalModel.MarginalDisutilityPos`), `hFa` (`F_a ≤ 0` at every action of `A` and
every payoff level, `SignalModel.FaNonpos`), `hA` (`IsPreconnected M.A`), `hU` (`U′(t) ≥ 0` for
`ν`-almost every `(x, y)` and every share `t ∈ [c, d + x]`,
`SignalModel.AgentMarginalUtilityNonneg`), `h21` (footnote 21's class,
`SignalModel.InFootnote21Class`) and `hband` (`s(x)` strictly between `c` and `d + x` for `ν`-almost
every `(x, y)`, `SignalModel.StrictlyInsideBand`), each classified at its row of `H79-R3-conc`. -/
theorem exists_dichotomousContract_of_valuable_of_riskAverse_of_concave {n : ℕ}
    (M : SignalModel (Fin n → ℝ)) (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A) (hcont : M.LikelihoodRatioContinuous)
    (hriskAverse : Differentiable ℝ M.U ∧ Differentiable ℝ (deriv M.U) ∧
      ∀ w, deriv (deriv M.U) w < 0)
    (hconcave : Differentiable ℝ M.G ∧ Differentiable ℝ (deriv M.G) ∧
      ∀ w, deriv (deriv M.G) w ≤ 0)
    (hdensity : ∀ b ∈ M.A, Integrable (fun p => M.f p.1 p.2 b) M.ν ∧ ∫ p, M.f p.1 p.2 b ∂M.ν = 1)
    (hsupport : ∀ b ∈ M.A, ∀ᵐ p ∂M.ν, 0 < M.f p.1 p.2 b) (hV : M.MarginalDisutilityPos)
    (hFa : M.FaNonpos) (hA : IsPreconnected M.A) (hU : M.AgentMarginalUtilityNonneg)
    (h21 : M.InFootnote21Class) (hband : M.StrictlyInsideBand s) :
    (∃ (σ : ℝ → (Fin n → ℝ) → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a) →
      ∃ Y₀ : Set (Fin n → ℝ), MeasurableSet Y₀ ∧ ∃ (u v : ℝ → ℝ) (a' : ℝ),
        M.StrictlyParetoDominates (dichotomousContract Y₀ u v) a' s a := by
  sorry

end SignalModel

end Papers.Holmstrom1979
