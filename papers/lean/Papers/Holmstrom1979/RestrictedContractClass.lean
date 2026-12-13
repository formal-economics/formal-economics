/-
Holmström (1979), §5 "Value of information": *Remarks:* (2) — the two classes of contracts the
remark names, the second-best pair among the sharing rules on the payoff alone that a class
contains, and the remark's registered statement.

Bengt Holmström, "Moral Hazard and Observability," *The Bell Journal of Economics* 10(1),
Spring 1979, pp. 74–91: §4, printed p. 82; §5, printed pp. 83–84; *Remarks:* (2), printed p. 86.
Full reference: `papers/README.md`.

Faithfulness record: entry `H79-R2` in `ledger/paper-reference/Holmstrom1979.md`.
-/
import Mathlib.Algebra.Module.LinearMap.Defs
import Papers.Holmstrom1979.FourPointSignalModel
import Papers.Holmstrom1979.Informativeness
import Papers.Holmstrom1979.SignalModel
import Rubinstein.Lecture03.Satisficing

namespace Papers.Holmstrom1979

/-- A *linear price function*: a sharing rule `σ(x, y) = α + β·x + ℓ(y)`, affine in the payoff
`x` and the signal `y`, with `ℓ` a linear functional on the signal's value space.

**Election**: the paper names the class *linear price functions* in *Remarks:* (2),
printed p. 86, and defines it nowhere; the elected reading is the sharing rules affine in the
payoff and the signal, `α + β·x + ℓ(y)`, and the readings considered and not taken are the rules
affine in the payoff alone, `α + β·x`; the rules linear in the payoff and the signal with no
intercept, `β·x + ℓ(y)`; and the rules affine in the payoff with coefficients depending on the
signal, `α(y) + β(y)·x`. -/
def IsLinearPriceRule {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (σ : ℝ → Y → ℝ) : Prop :=
  ∃ (α β : ℝ) (ℓ : Y →ₗ[ℝ] ℝ), ∀ x y, σ x y = α + β * x + ℓ y

/-- An *instruction-like step-function*: a sharing rule taking at most two values, `w₀` and
`w₁`.

**Election**: the paper names the class *instruction-like step-functions* in
*Remarks:* (2), printed p. 86, and defines it nowhere; the elected reading is the sharing rules
taking at most two values on the payoff-signal pairs, and the readings considered and not taken
are the rules taking finitely many values, the two-valued rules of the payoff alone, and the
two-valued rules of the signal alone. -/
def IsInstructionStepRule {Y : Type*} (σ : ℝ → Y → ℝ) : Prop :=
  ∃ w₀ w₁ : ℝ, ∀ x y, σ x y = w₀ ∨ σ x y = w₁

namespace SignalModel

variable {Y : Type*} [MeasurableSpace Y] (M : SignalModel Y)

/-- `(s, a)` is second best among the sharing rules on the payoff alone that the class `C`
contains: `payoffOnly s ∈ C`, `(payoffOnly s, a)` is feasible, and no feasible pair
`(payoffOnly s', a')` with `payoffOnly s' ∈ C` gives the principal a higher expected utility. -/
def IsSecondBestIn (C : Set (ℝ → Y → ℝ)) (s : ℝ → ℝ) (a : ℝ) : Prop :=
  payoffOnly s ∈ C ∧ M.IsFeasible (payoffOnly s) a ∧
    ∀ (s' : ℝ → ℝ) (a' : ℝ), payoffOnly s' ∈ C → M.IsFeasible (payoffOnly s') a' →
      M.principalEU (payoffOnly s') a' ≤ M.principalEU (payoffOnly s) a

/-- On the model `M`, informativeness is not sufficient for an improvement within the class `C`:
`M` meets `Standing`, `MarginalDisutilityPos`, `FaNonpos`, `FaNegSomewhere` and
`InFootnote21Class`; the signal is informative; and for some pair `(s, a)`, second best among
the sharing rules on the payoff alone that `C` contains, with `a` the agent's unique best response
to `s` and interior to `A`, no pair `(σ, a')` with `σ ∈ C` strictly Pareto dominates `(s, a)`. -/
def InformativenessNotSufficientWithin (C : Set (ℝ → Y → ℝ)) : Prop :=
  M.Standing ∧ M.MarginalDisutilityPos ∧ M.FaNonpos ∧ M.FaNegSomewhere ∧
    M.InFootnote21Class ∧ IsInformative M.A M.ν M.f ∧
    ∃ (s : ℝ → ℝ) (a : ℝ), M.IsSecondBestIn C s a ∧
      (∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a) ∧
      a ∈ interior M.A ∧ ¬ ∃ σ ∈ C, ∃ a', M.StrictlyParetoDominates σ a' s a

-- (Internal helper, not a book item.)
lemma aux_isSecondBestIn_of_isSecondBest {C : Set (ℝ → Y → ℝ)} {s : ℝ → ℝ} {a : ℝ}
    (hsb : M.IsSecondBest s a) (hC : payoffOnly s ∈ C) : M.IsSecondBestIn C s a :=
  ⟨hC, hsb.1, fun s' a' _ hf => hsb.2 s' a' hf⟩

-- (Internal helper, not a book item.)
lemma aux_informativenessNotSufficientWithin_of_isSecondBest {C : Set (ℝ → Y → ℝ)}
    {s : ℝ → ℝ} {a : ℝ} (hstd : M.Standing) (hV : M.MarginalDisutilityPos)
    (hFa : M.FaNonpos) (hFa' : M.FaNegSomewhere) (h21 : M.InFootnote21Class)
    (hinf : IsInformative M.A M.ν M.f) (hsb : M.IsSecondBest s a) (hC : payoffOnly s ∈ C)
    (huniq : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (hint : a ∈ interior M.A)
    (hnd : ¬ ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a) :
    M.InformativenessNotSufficientWithin C :=
  ⟨hstd, hV, hFa, hFa', h21, hinf, s, a, M.aux_isSecondBestIn_of_isSecondBest hsb hC, huniq,
    hint, fun ⟨σ, _, a', h⟩ => hnd ⟨σ, a', h⟩⟩

end SignalModel

-- (Internal helper, not a book item.)
lemma aux_isLinearPriceRule_payoffOnly_id {Y : Type*} [AddCommGroup Y] [Module ℝ Y] :
    IsLinearPriceRule (payoffOnly (Y := Y) fun x => x) :=
  ⟨0, 1, 0, fun x y => by simp [payoffOnly]⟩

-- (Internal helper, not a book item.)
lemma aux_isInstructionStepRule_payoffOnly {Y : Type*} {t : ℝ → ℝ} {w₀ w₁ : ℝ}
    (ht : ∀ x, t x = w₀ ∨ t x = w₁) : IsInstructionStepRule (payoffOnly (Y := Y) t) :=
  ⟨w₀, w₁, fun x _ => ht x⟩

namespace AuxFourPoint

-- (Internal helper, not a book item.)
lemma aux_informativenessNotSufficientWithin {C : Set (ℝ → ℝ → ℝ)} {t : ℝ → ℝ}
    (ht0 : t 0 = 0) (ht1 : t 1 = 1) (hC : payoffOnly t ∈ C) :
    auxModel.InformativenessNotSufficientWithin C :=
  auxModel.aux_informativenessNotSufficientWithin_of_isSecondBest aux_standing
    aux_marginalDisutilityPos aux_faNonpos aux_faNegSomewhere aux_inFootnote21Class
    aux_isInformative (aux_isSecondBest_payoffOnly ht0 ht1) hC
    (aux_eq_of_isArgmax_payoffOnly ht0 ht1) aux_mem_interior
    (aux_not_strictlyParetoDominates ht0 ht1)

end AuxFourPoint

/-- **Holmström (1979), *Remarks:* (2) (printed p. 86) — `H79-R2`**, at the two classes of
contracts the remark names, `IsLinearPriceRule` and `IsInstructionStepRule`. -/
theorem informativeness_not_sufficient_within_restricted_classes :
    (∃ (Y : Type) (_ : MeasurableSpace Y) (_ : AddCommGroup Y) (_ : Module ℝ Y)
        (M : SignalModel Y),
        M.InformativenessNotSufficientWithin {σ | IsLinearPriceRule σ}) ∧
      ∃ (Y : Type) (_ : MeasurableSpace Y) (M : SignalModel Y),
        M.InformativenessNotSufficientWithin {σ | IsInstructionStepRule σ} := by
  refine ⟨⟨ℝ, inferInstance, inferInstance, inferInstance, AuxFourPoint.auxModel, ?_⟩,
    ⟨ℝ, inferInstance, AuxFourPoint.auxModel, ?_⟩⟩
  · exact AuxFourPoint.aux_informativenessNotSufficientWithin (t := fun x => x) rfl rfl
      aux_isLinearPriceRule_payoffOnly_id
  · exact AuxFourPoint.aux_informativenessNotSufficientWithin
      (t := fun x => if x ≤ 1 / 2 then 0 else 1) (by norm_num) (by norm_num)
      (aux_isInstructionStepRule_payoffOnly (w₀ := 0) (w₁ := 1) fun _ => ite_eq_or_eq _ _ _)

end Papers.Holmstrom1979
