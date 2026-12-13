/-
Kamenica & Gentzkow (2011), "Bayesian Persuasion" — full reference in `papers/README.md`.
Section III ("Optimal Signals"), printed p. 2603: a worst action, Receiver being certain of her
action at a belief, and a belief leading to an action (catalogue item `KG11-20`); and
Proposition 4 (catalogue item `KG11-21`), whose proof the paper prints in Appendix D, printed
p. 2612.
-/

import Papers.KamenicaGentzkow2011.Value

namespace Papers.KamenicaGentzkow2011

variable {A Ω : Type*} [TopologicalSpace A] [CompactSpace A] [Fintype Ω]

universe w

open Classical in
-- (Internal helper, not a book item.)
noncomputable def worstSplitSignal (π : Signal.{_, w} Ω) (s₀ : π.S) (ω₀ : Ω) :
    Signal.{_, w} Ω where
  S := Option π.S
  prob ω o := Option.elim o (if ω = ω₀ then π.prob ω s₀ else 0)
    fun s => if s = s₀ ∧ ω = ω₀ then 0 else π.prob ω s
  prob_mem_stdSimplex ω := by
    have h0 := (π.prob_mem_stdSimplex ω).1
    refine ⟨fun o => ?_, ?_⟩
    · cases o with
      | none => dsimp only [Option.elim]; split_ifs <;> simp [h0]
      | some s => dsimp only [Option.elim]; split_ifs <;> simp [h0]
    · rw [Fintype.sum_option]
      dsimp only [Option.elim]
      have e := (π.prob_mem_stdSimplex ω).2
      by_cases hω : ω = ω₀
      · subst hω
        simp only [if_true, and_true]
        rw [Fintype.sum_eq_add_sum_subtype_ne _ s₀] at e ⊢
        rw [if_pos rfl, zero_add, ← e]
        congr 1
        exact Finset.sum_congr rfl fun s _ => if_neg s.2
      · simp only [hω, if_false, and_false, zero_add]
        exact e

open Classical in
omit [Fintype Ω] in
-- (Internal helper, not a book item.)
theorem aux_worstSplitSignal_prob_none (π : Signal.{_, w} Ω) (s₀ : π.S) (ω₀ ω : Ω) :
    (worstSplitSignal π s₀ ω₀).prob ω none = if ω = ω₀ then π.prob ω s₀ else 0 :=
  rfl

open Classical in
omit [Fintype Ω] in
-- (Internal helper, not a book item.)
theorem aux_worstSplitSignal_prob_some (π : Signal.{_, w} Ω) (s₀ : π.S) (ω₀ ω : Ω) (s : π.S) :
    (worstSplitSignal π s₀ ω₀).prob ω (some s) = if s = s₀ ∧ ω = ω₀ then 0 else π.prob ω s :=
  rfl

namespace Environment

/-- **A worst action** (catalogue item `KG11-20`): the action `a₀` at which Sender's utility
`E.v a₀ ω` is less than `E.v a ω` at every state `ω` and every action `a ≠ a₀`.

The printed sentence this renders is transcribed at one host: the entry `KG11-20` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `IsWorstAction` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
def IsWorstAction (E : Environment A Ω) (a₀ : A) : Prop :=
  ∀ ω : Ω, ∀ a : A, a ≠ a₀ → E.v a₀ ω < E.v a ω

namespace EquilibriumActionRule

variable {E : Environment A Ω}

/-- **Receiver is certain of her action at a belief** (catalogue item `KG11-20`): the belief `μ`
gives probability `0` to every state `ω` at which the set of maximizers over `A` of Receiver's
utility `fun b => E.u b ω` is not the singleton `{ahat.toFun μ}`.

The printed sentence this renders is transcribed at one host: the entry `KG11-20` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `IsCertainOfAction` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

* ‡₁, at the `μ` row — the belief `μ` ranges over `Δ(Ω)`; not taken: `int(Δ(Ω))`, and every
  `μ : Ω → ℝ`.
* `Δ(Ω)` is election ‡₄ of the entry `KG11-01`, disclosed at that entry's
  `prior_mem_intrinsicInterior` row. -/
def IsCertainOfAction (ahat : E.EquilibriumActionRule) (μ : stdSimplex ℝ Ω) : Prop :=
  ∀ ω : Ω, ({ahat.toFun μ} : Set A) ≠ {a | IsMaxOn (fun b => E.u b ω) Set.univ a} →
    (μ : Ω → ℝ) ω = 0

/-- **A belief leading to an action** (catalogue item `KG11-20`): the belief `μ` leads to the
action `a` when `a` is the action `ahat.toFun μ`.

The printed sentence this renders is transcribed at one host: the entry `KG11-20` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `LeadsTo` `— (definiens) —` row (CLAUDE.md
§2.10, the durable-prose contract, rule 1).

* ‡₁, at the `μ` row — the belief `μ` ranges over `Δ(Ω)`; not taken: `int(Δ(Ω))`, and every
  `μ : Ω → ℝ`.
* `Δ(Ω)` is election ‡₄ of the entry `KG11-01`, disclosed at that entry's
  `prior_mem_intrinsicInterior` row. -/
def LeadsTo (ahat : E.EquilibriumActionRule) (μ : stdSimplex ℝ Ω) (a : A) : Prop :=
  a = ahat.toFun μ

-- (Internal helper, not a book item.)
theorem aux_v_le_of_isWorstAction {a₀ : A} (hw : E.IsWorstAction a₀) (c : A) (ω : Ω) :
    E.v a₀ ω ≤ E.v c ω := by
  by_cases hc : c = a₀
  · rw [hc]
  · exact (hw ω c hc).le

-- (Internal helper, not a book item.)
theorem aux_v_lt_of_isWorstAction_of_degenerate (ahat : E.EquilibriumActionRule) {a₀ : A}
    (hw : E.IsWorstAction a₀) {ω₀ : Ω}
    (hne : ({a₀} : Set A) ≠ {a | IsMaxOn (fun b => E.u b ω₀) Set.univ a})
    {δ : Ω → ℝ} (hδ : δ ∈ stdSimplex ℝ Ω) (hδ₁ : δ ω₀ = 1) (hδ₀ : ∀ ω, ω ≠ ω₀ → δ ω = 0) :
    E.v a₀ ω₀ < E.v (ahat.toFun δ) ω₀ := by
  have hsum : ∀ g : Ω → ℝ, ∑ ω, δ ω * g ω = g ω₀ := fun g => by
    rw [Fintype.sum_eq_single ω₀ fun ω hω => by rw [hδ₀ ω hω, zero_mul], hδ₁, one_mul]
  have hc := ahat.mem_equilibriumActions δ hδ
  have hopt : ∀ x, x ∈ E.optimalActions δ ↔ ∀ y, E.u y ω₀ ≤ E.u x ω₀ := fun x => by
    simp only [optimalActions, Set.mem_setOf_eq, isMaxOn_univ_iff, hsum]
  have hcv : ∀ x ∈ E.optimalActions δ, E.v x ω₀ ≤ E.v (ahat.toFun δ) ω₀ := fun x hx => by
    have := isMaxOn_iff.mp hc.2 x hx
    simpa only [hsum] using this
  by_cases hca : ahat.toFun δ = a₀
  · exfalso
    have ha₀ : a₀ ∈ {a | IsMaxOn (fun b => E.u b ω₀) Set.univ a} := by
      rw [← hca]
      exact isMaxOn_univ_iff.mpr ((hopt _).mp hc.1)
    obtain ⟨x, hx, hxa⟩ := ((Set.nontrivial_iff_ne_singleton ha₀).2 (Ne.symm hne)).exists_ne a₀
    have h1 := hcv x ((hopt x).mpr (isMaxOn_univ_iff.mp hx))
    rw [hca] at h1
    exact absurd (hw ω₀ x hxa) (not_lt.mpr h1)
  · exact hw ω₀ _ hca

-- (Internal helper, not a book item.)
theorem aux_worstSplitSignal_posterior_none (π : Signal.{_, w} Ω) (s₀ : π.S) (ω₀ : Ω)
    (hp : 0 < π.prob ω₀ s₀ * E.prior ω₀) :
    (worstSplitSignal π s₀ ω₀).posterior E.prior none ∈ stdSimplex ℝ Ω ∧
      (worstSplitSignal π s₀ ω₀).posterior E.prior none ω₀ = 1 ∧
      ∀ ω, ω ≠ ω₀ → (worstSplitSignal π s₀ ω₀).posterior E.prior none ω = 0 := by
  classical
  have hmarg : ∑ ω, (worstSplitSignal π s₀ ω₀).prob ω none * E.prior ω =
      π.prob ω₀ s₀ * E.prior ω₀ := by
    rw [Fintype.sum_eq_single ω₀ fun ω hω => by
      rw [aux_worstSplitSignal_prob_none, if_neg hω, zero_mul],
      aux_worstSplitSignal_prob_none, if_pos rfl]
  refine ⟨aux_posterior_mem_stdSimplex _ (hmarg ▸ hp), ?_, fun ω hω => ?_⟩
  · simp only [Signal.posterior]
    rw [hmarg, aux_worstSplitSignal_prob_none, if_pos rfl, div_self hp.ne']
  · simp only [Signal.posterior]
    rw [aux_worstSplitSignal_prob_none, if_neg hω, zero_mul, zero_div]

-- (Internal helper, not a book item.)
theorem aux_value_lt_value_worstSplitSignal (ahat : E.EquilibriumActionRule)
    (π : Signal.{_, w} Ω) (s₀ : π.S) (ω₀ : Ω) {a₀ : A} (hw : E.IsWorstAction a₀)
    (ha : ahat.toFun (π.posterior E.prior s₀) = a₀) (hp : 0 < π.prob ω₀ s₀ * E.prior ω₀)
    (hlt : E.v a₀ ω₀ <
      E.v (ahat.toFun ((worstSplitSignal π s₀ ω₀).posterior E.prior none)) ω₀) :
    ahat.value π < ahat.value (worstSplitSignal π s₀ ω₀) := by
  classical
  let T : π.S → ℝ := fun s =>
    ∑ ω, π.prob ω s * E.prior ω * E.v (ahat.toFun (π.posterior E.prior s)) ω
  let F : (worstSplitSignal π s₀ ω₀).S → ℝ := fun o =>
    ∑ ω, (worstSplitSignal π s₀ ω₀).prob ω o * E.prior ω *
      E.v (ahat.toFun ((worstSplitSignal π s₀ ω₀).posterior E.prior o)) ω
  have hL : ahat.value π = T s₀ + ∑ s : {s : π.S // s ≠ s₀}, T s :=
    (aux_value_eq_sum ahat π).trans (Fintype.sum_eq_add_sum_subtype_ne T s₀)
  have hR : ahat.value (worstSplitSignal π s₀ ω₀) = F none + ∑ s : π.S, F (some s) :=
    (aux_value_eq_sum ahat (worstSplitSignal π s₀ ω₀)).trans (Fintype.sum_option F)
  have hsome : ∀ s : {s : π.S // s ≠ s₀}, F (some s) = T s := by
    intro s
    have hprob : ∀ ω, (worstSplitSignal π s₀ ω₀).prob ω (some (s : π.S)) = π.prob ω s :=
      fun ω => by rw [aux_worstSplitSignal_prob_some, if_neg fun h => s.2 h.1]
    have hpost : (worstSplitSignal π s₀ ω₀).posterior E.prior (some (s : π.S)) =
        π.posterior E.prior s := by
      funext ω
      simp only [Signal.posterior, hprob]
    simp only [F, T, hprob, hpost]
  have hR' : ∑ s : π.S, F (some s) = F (some s₀) + ∑ s : {s : π.S // s ≠ s₀}, T s := by
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun s => F (some s)) s₀]
    congr 1
    exact Finset.sum_congr rfl fun s _ => hsome s
  have hstrict : T s₀ < F none + F (some s₀) := by
    simp only [T, F, ha, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun ω _ => ?_) ⟨ω₀, Finset.mem_univ _, ?_⟩
    · rw [aux_worstSplitSignal_prob_none, aux_worstSplitSignal_prob_some]
      by_cases hω : ω = ω₀
      · subst hω
        simp only [if_true, and_self, zero_mul, add_zero]
        exact mul_le_mul_of_nonneg_left hlt.le hp.le
      · simp only [hω, if_false, and_false, zero_mul, zero_add]
        exact mul_le_mul_of_nonneg_left (aux_v_le_of_isWorstAction hw _ ω)
          (mul_nonneg ((π.prob_mem_stdSimplex ω).1 s₀) (aux_prior_nonneg ω))
    · rw [aux_worstSplitSignal_prob_none, aux_worstSplitSignal_prob_some]
      simp only [if_true, and_self, zero_mul, add_zero]
      exact mul_lt_mul_of_pos_left hlt hp
  rw [hL, hR, hR']
  linarith

/-- **Proposition 4** (catalogue item `KG11-21`): if the signal `π` is optimal and induces the
belief `μ` at the prior `E.prior`, and `μ` leads to a worst action, Receiver is certain of her
action at `μ`.

The printed proposition this renders is transcribed at one host: the entry `KG11-21` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `— (conclusion) —` row (CLAUDE.md §2.10,
the durable-prose contract, rule 1). -/
theorem isCertainOfAction_of_isOptimal (ahat : E.EquilibriumActionRule) (π : Signal Ω)
    (μ : stdSimplex ℝ Ω) (hπ : ahat.IsOptimal π) (hμ : π.InducesBelief E.prior μ)
    (hworst : ∃ a, ahat.LeadsTo μ a ∧ E.IsWorstAction a) :
    ahat.IsCertainOfAction μ := by
  intro ω₀ hne
  by_contra hμ₀
  obtain ⟨a₀, ha₀, hw⟩ := hworst
  rw [← show a₀ = ahat.toFun μ from ha₀] at hne
  obtain ⟨s₀, hs₀, hpost⟩ := aux_exists_realization_of_inducesBelief hμ
  have hp : 0 < π.prob ω₀ s₀ * E.prior ω₀ := by
    rw [aux_prob_mul_prior π s₀ ω₀, hpost]
    exact mul_pos hs₀ (lt_of_le_of_ne (μ.2.1 ω₀) (Ne.symm hμ₀))
  obtain ⟨hδ, hδ₁, hδ₀⟩ := aux_worstSplitSignal_posterior_none (E := E) π s₀ ω₀ hp
  have hlt := aux_v_lt_of_isWorstAction_of_degenerate ahat hw hne hδ hδ₁ hδ₀
  have hval := aux_value_lt_value_worstSplitSignal ahat π s₀ ω₀ hw
    (by rw [hpost]; exact ha₀.symm) hp hlt
  exact hπ ⟨worstSplitSignal π s₀ ω₀, fun h => (h ▸ hval).false, hval⟩

end EquilibriumActionRule

end Environment

end Papers.KamenicaGentzkow2011
