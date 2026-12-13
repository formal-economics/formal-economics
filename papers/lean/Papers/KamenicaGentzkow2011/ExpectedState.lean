/-
Kamenica & Gentzkow (2011), "Bayesian Persuasion" — full reference in `papers/README.md`.
Section I.A ("Setup"), printed p. 2594: "Sender's payoff depends only on the expected state"
(catalogue item `KG11-04`). Section II, subsection "Sender's Payoff Depends only on the Expected
State", printed p. 2602: `ṽ` and `Ṽ` (catalogue item `KG11-17`), and Proposition 3 — our
corrected version (catalogue item `KG11-18`) and its book-literal record (`KG11-18-book`).
-/

import Papers.KamenicaGentzkow2011.ConcaveClosure

universe w

namespace Papers.KamenicaGentzkow2011

variable {A Ω : Type*} [TopologicalSpace A] [CompactSpace A] [Fintype Ω]

-- (Internal helper, not a book item.) `concaveClosureOn` is unchanged by relabelling its domain
-- along an injective linear map `φ`.
theorem aux_concaveClosureOn_eq_of_range_eq_image {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (φ : V →ₗ[ℝ] W) (hφ : Function.Injective φ)
    (s : Set V) (t : Set W) (f : s → ℝ) (g : t → ℝ)
    (hgraph : Set.range (fun y : t => ((y : W), g y)) =
      (φ.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) '' Set.range (fun y : s => ((y : V), f y)))
    (a : s) (b : t) (hab : (b : W) = φ a) :
    concaveClosureOn t g b = concaveClosureOn s f a := by
  unfold concaveClosureOn
  congr 1
  ext z
  simp only [Set.mem_setOf_eq]
  rw [hgraph, ← LinearMap.image_convexHull, hab, LinearMap.coe_prodMap, LinearMap.id_coe]
  exact (hφ.prodMap Function.injective_id).mem_set_image (a := ((a : V), z))

namespace Environment.EquilibriumActionRule

variable {E : Environment A Ω}

/-- **Sender's payoff depends only on the expected state** (catalogue item `KG11-04`): each
state `ω` is the real number `x ω`, Receiver's equilibrium action `ahat.toFun μ` at a belief `μ`
depends only on the expected state `∑ ω, μ ω * x ω`, and Sender's utility `E.v a ω` from an
action `a` does not depend on the state `ω`.

The printed passage this renders is transcribed at one host: the entry `KG11-04` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `— (definiens) —` row (CLAUDE.md §2.10,
the durable-prose contract, rule 1).

* ‡₁, at the `x` row — the state is a real number through an injective map `x : Ω ↪ ℝ` the
  caller supplies; not taken: a map `Ω → ℝ` that need not be injective, and `Ω` a set of reals
  with `x` its inclusion.
* ‡₂, at the `action_factorsThrough` row — *Receiver's action* is her equilibrium action
  `ahat.toFun μ`; not taken: her set of optimal actions `E.optimalActions μ`, and her expected
  utility from each action.
* ‡₃, at that same row — the beliefs compared range over `Δ(Ω)`; not taken: `int(Δ(Ω))`, and
  every `μ : Ω → ℝ`.
* ‡₄, at the `v_eq` row — Sender's utility from each action is the same at every state; not
  taken: the same ordering of the actions at every state, and utilities at different states
  agreeing up to a positive affine transformation.
* `Δ(Ω)` is election ‡₄ of the entry `KG11-01`, disclosed at that entry's
  `prior_mem_intrinsicInterior` row. -/
structure SenderPayoffDependsOnlyOnExpectedState (ahat : E.EquilibriumActionRule) (x : Ω ↪ ℝ) :
    Prop where
  /-- Receiver's equilibrium action at a belief depends only on the expected state (elections
  ‡₂ and ‡₃). -/
  action_factorsThrough :
    Function.FactorsThrough (fun μ : stdSimplex ℝ Ω => ahat.toFun μ)
      (fun μ : stdSimplex ℝ Ω => ∑ ω, (μ : Ω → ℝ) ω * x ω)
  /-- Sender's utility from each action is the same at every state (election ‡₄). -/
  v_eq : ∀ a ω ω', E.v a ω = E.v a ω'

-- (Internal helper, not a book item.) A belief's expectation of a state-independent function is
-- that function's value.
theorem aux_sum_mul_eq_of_mem_stdSimplex_of_forall_eq {μ : Ω → ℝ} (hμ : μ ∈ stdSimplex ℝ Ω)
    {f : Ω → ℝ} (hf : ∀ ω ω', f ω = f ω') (ω₀ : Ω) : ∑ ω, μ ω * f ω = f ω₀ :=
  calc ∑ ω, μ ω * f ω = ∑ ω, μ ω * f ω₀ := Finset.sum_congr rfl fun ω _ => by rw [hf ω ω₀]
    _ = f ω₀ := by rw [← Finset.sum_mul, hμ.2, one_mul]

-- (Internal helper, not a book item.) Under `KG11-04`, `v̂(μ)` is Sender's utility from the
-- equilibrium action at `μ`, at any state.
theorem aux_senderUtilityAtBelief_eq_v_of_expectedState {ahat : E.EquilibriumActionRule}
    {x : Ω ↪ ℝ} (h : ahat.SenderPayoffDependsOnlyOnExpectedState x) (μ : stdSimplex ℝ Ω)
    (ω₀ : Ω) : ahat.senderUtilityAtBelief μ = E.v (ahat.toFun μ) ω₀ :=
  aux_sum_mul_eq_of_mem_stdSimplex_of_forall_eq μ.2 (h.v_eq _) ω₀

-- (Internal helper, not a book item.) Under `KG11-04`, `v̂` factors through the expected state.
theorem aux_factorsThrough_senderUtilityAtBelief_expectedState {ahat : E.EquilibriumActionRule}
    {x : Ω ↪ ℝ} (h : ahat.SenderPayoffDependsOnlyOnExpectedState x) :
    Function.FactorsThrough (fun μ : stdSimplex ℝ Ω => ahat.senderUtilityAtBelief μ)
      (fun μ : stdSimplex ℝ Ω => ∑ ω, (μ : Ω → ℝ) ω * x ω) := by
  intro μ μ' hEq
  obtain ⟨ω₀⟩ : Nonempty Ω := Finset.univ_nonempty_iff.mp
    (Finset.nonempty_of_sum_ne_zero (f := (μ : Ω → ℝ)) (ne_of_eq_of_ne μ.2.2 one_ne_zero))
  change ahat.senderUtilityAtBelief μ = ahat.senderUtilityAtBelief μ'
  rw [aux_senderUtilityAtBelief_eq_v_of_expectedState h μ ω₀,
    aux_senderUtilityAtBelief_eq_v_of_expectedState h μ' ω₀]
  exact congrArg (fun a => E.v a ω₀) (h.action_factorsThrough hEq)

/-- **`ṽ`, Sender's expected utility as a function of the expected state** (catalogue item
`KG11-17`): when Sender's payoff depends only on the expected state, some real function `ṽ` on
`ℝ` satisfies `ṽ(∑ ω, μ ω * x ω) = v̂(μ)` at every belief `μ`. The paper's `Ṽ`, the concave
closure of `ṽ`, is `concaveClosureOn` (entry `KG11-27`) at `V = ℝ` and `s = Set.univ`.

The printed sentences this renders are transcribed at one host: the entry `KG11-17` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `— (conclusion) —` row (CLAUDE.md §2.10,
the durable-prose contract, rule 1).

* ‡₁, at the `— (conclusion) —` row — the identity is asserted at every `μ` of `Δ(Ω)`; not
  taken: at every `μ` of `int(Δ(Ω))`.
* ‡₂, at that same row — one `ṽ` serves every `μ`; not taken: a `ṽ` for each `μ`.
* ‡₃, at the `— (definiens) —` row — the supremum defining `Ṽ` is Mathlib's `sSup` on `ℝ`,
  whose value at a set not bounded above is `0`; not taken: the supremum in `EReal`. -/
theorem exists_eq_senderUtilityAtBelief_of_senderPayoffDependsOnlyOnExpectedState
    (ahat : E.EquilibriumActionRule) (x : Ω ↪ ℝ)
    (h : ahat.SenderPayoffDependsOnlyOnExpectedState x) :
    ∃ vt : ℝ → ℝ, ∀ μ : stdSimplex ℝ Ω,
      vt (∑ ω, (μ : Ω → ℝ) ω * x ω) = ahat.senderUtilityAtBelief μ := by
  exact ⟨Function.extend (fun μ : stdSimplex ℝ Ω => ∑ ω, (μ : Ω → ℝ) ω * x ω)
      (fun μ => ahat.senderUtilityAtBelief μ) 0,
    fun μ => (aux_factorsThrough_senderUtilityAtBelief_expectedState h).extend_apply 0 μ⟩

/-- **Proposition 3, our corrected version** (catalogue item `KG11-18`): when Sender's payoff
depends only on the expected state, for a real function `ṽ` on the image of `Δ(Ω)` under the
expected state `μ ↦ ∑ ω, μ ω * x ω` with `ṽ(∑ ω, μ ω * x ω) = v̂(μ)` at every belief `μ`, Sender
benefits from persuasion if and only if the concave closure `Ṽ` of `ṽ` at the prior's expected
state is greater than `ṽ` there.

The printed sentence this renders is transcribed at one host: the entry `KG11-18-book` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `— (conclusion) —` row (CLAUDE.md §2.10,
the durable-prose contract, rule 1).

**The added condition, openly stated (BOOK-ISSUE):** `ṽ` is a function on the image
`(fun μ => ∑ ω, μ ω * x ω) '' stdSimplex ℝ Ω` of `Δ(Ω)`, where the paper prints the domain `ℝ`;
it is classified **BOOK-ISSUE** at the entry `KG11-18`'s `vt` row, paired with the book-literal
record `KG11-18-book`.

* ‡₁, at the `vt` row — the statement is made of every `ṽ` satisfying the identity; not taken:
  of some such `ṽ`, and of one such `ṽ` fixed by a construction.
* ‡₂, at the `hvt` row — the identity is asserted at every `μ` of `Δ(Ω)`; not taken: at every
  `μ` of `int(Δ(Ω))`, and at the prior only.
* The real values of the states are election ‡₁ of the entry `KG11-04`, disclosed at that
  entry's `x` row; the range of the point at which `concaveClosureOn` is evaluated is election
  ‡₁ of the entry `KG11-27`, disclosed at its docstring. -/
theorem benefitsFromPersuasion_iff_concaveClosureOn_expectedState_gt
    (ahat : E.EquilibriumActionRule) (x : Ω ↪ ℝ)
    (hx : ahat.SenderPayoffDependsOnlyOnExpectedState x)
    (vt : (fun μ : Ω → ℝ => ∑ ω, μ ω * x ω) '' stdSimplex ℝ Ω → ℝ)
    (hvt : ∀ μ : stdSimplex ℝ Ω,
      vt ⟨∑ ω, (μ : Ω → ℝ) ω * x ω, Set.mem_image_of_mem _ μ.2⟩ =
        ahat.senderUtilityAtBelief μ) :
    BenefitsFromPersuasion.{w} ahat ↔
      concaveClosureOn ((fun μ : Ω → ℝ => ∑ ω, μ ω * x ω) '' stdSimplex ℝ Ω) vt
          ⟨∑ ω, E.prior ω * x ω,
            Set.mem_image_of_mem _ (intrinsicInterior_subset E.prior_mem_intrinsicInterior)⟩ >
        vt ⟨∑ ω, E.prior ω * x ω,
          Set.mem_image_of_mem _ (intrinsicInterior_subset E.prior_mem_intrinsicInterior)⟩ := by
  -- `KG11-27` at `k = 1`, with the expected state as the linear map `T`, then relabelled along
  -- `ℝ ≃ₗ[ℝ] (Fin 1 → ℝ)`.
  let T : (Ω → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
    LinearMap.pi (fun _ : Fin 1 => Fintype.linearCombination ℝ (⇑x))
  let φ : ℝ →ₗ[ℝ] (Fin 1 → ℝ) := (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.toLinearMap
  have hmem : ∀ y ∈ T '' stdSimplex ℝ Ω,
      y 0 ∈ (fun μ : Ω → ℝ => ∑ ω, μ ω * x ω) '' stdSimplex ℝ Ω := by
    rintro _ ⟨μ, hμ, rfl⟩
    exact ⟨μ, hμ, rfl⟩
  let vt1 : T '' stdSimplex ℝ Ω → ℝ := fun y => vt ⟨(y : Fin 1 → ℝ) 0, hmem y y.2⟩
  have hvt1 : ∀ μ : stdSimplex ℝ Ω,
      ahat.senderUtilityAtBelief μ = vt1 ⟨T μ, Set.mem_image_of_mem T μ.2⟩ :=
    fun μ => (hvt μ).symm
  rw [benefitsFromPersuasion_iff_concaveClosureOn_gt ahat 1 T vt1 hvt1]
  have hgraph : Set.range (fun y : T '' stdSimplex ℝ Ω => ((y : Fin 1 → ℝ), vt1 y)) =
      (φ.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) ''
        Set.range (fun y : (fun μ : Ω → ℝ => ∑ ω, μ ω * x ω) '' stdSimplex ℝ Ω =>
          ((y : ℝ), vt y)) := by
    ext p
    constructor
    · rintro ⟨⟨_, μ, hμ, rfl⟩, rfl⟩
      exact ⟨_, ⟨⟨_, μ, hμ, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨_, μ, hμ, rfl⟩, rfl⟩, rfl⟩
      exact ⟨⟨_, μ, hμ, rfl⟩, rfl⟩
  rw [aux_concaveClosureOn_eq_of_range_eq_image φ
    (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.injective _ _ vt vt1 hgraph
    ⟨∑ ω, E.prior ω * x ω,
      Set.mem_image_of_mem _ (intrinsicInterior_subset E.prior_mem_intrinsicInterior)⟩ _ rfl]
  exact Iff.rfl

end Environment.EquilibriumActionRule

set_option linter.style.longLine false in
/-!
`KG11-18-book` — Proposition 3 as printed (printed p. 2602): the printed sentence is transcribed
at the entry `KG11-18-book` of `ledger/paper-reference/KamenicaGentzkow2011.md`, and its
book-literal record is that entry.
RECORD-SHAPE: NO DECLARATION — the paper defines no "Sender’s payoff depends only on the expected state" at this object type; nothing is registered under this ID.
The compiling counterexample that earns its `BOOK-ISSUE`: the Check 3 bullet of the gate-round-1
AUDIT-FINDINGS entry of `KG11-04`, `KG11-17`, `KG11-18`, `KG11-18-book` (run item B8), commit
`1470fef3`, in `ledger/audit-log/KamenicaGentzkow2011.md`.
-/

end Papers.KamenicaGentzkow2011
