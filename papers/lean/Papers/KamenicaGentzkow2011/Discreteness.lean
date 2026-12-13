/-
Kamenica & Gentzkow (2011), "Bayesian Persuasion" — full reference in `papers/README.md`.
Section II ("When Does Sender Benefit from Persuasion?"), printed p. 2601: Receiver's preference
discrete at a belief (catalogue item `KG11-15`). Appendix B ("Proof of Proposition 2"), printed
p. 2611: Lemma 1 (catalogue item `KG11-26`).
-/

import Papers.KamenicaGentzkow2011.Equilibrium

namespace Papers.KamenicaGentzkow2011

variable {A Ω : Type*} [TopologicalSpace A] [CompactSpace A] [Fintype Ω]

namespace Environment.EquilibriumActionRule

variable {E : Environment A Ω}

/-- **Receiver's preference is discrete at a belief** (catalogue item `KG11-15`): some `ε > 0`
has `∑ ω, μ ω * E.u (ahat.toFun μ) ω` greater than `∑ ω, μ ω * E.u a ω + ε` at every action `a`
other than `ahat.toFun μ`.

The printed sentence this renders is transcribed at one host: the entry `KG11-15` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `PreferenceIsDiscreteAt`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

* ‡₁, at the `μ` row — the belief `μ` ranges over `Δ(Ω)`; not taken: `int(Δ(Ω))`, and every
  `μ : Ω → ℝ`.
* `Δ(Ω)` is election ‡₄ of the entry `KG11-01`, disclosed at that entry's
  `prior_mem_intrinsicInterior` row. -/
def PreferenceIsDiscreteAt (ahat : E.EquilibriumActionRule) (μ : stdSimplex ℝ Ω) : Prop :=
  ∃ ε > (0 : ℝ), ∀ a ≠ ahat.toFun μ,
    ∑ ω, (μ : Ω → ℝ) ω * E.u (ahat.toFun μ) ω > ∑ ω, (μ : Ω → ℝ) ω * E.u a ω + ε

/-- **Lemma 1 with `A` finite** (ledger entry `KG11-26`): at a belief `μ` at which Receiver's
preference is not discrete, some action `a` other than `ahat.toFun μ` has
`∑ ω, E.u (ahat.toFun μ) ω * μ ω = ∑ ω, E.u a ω * μ ω`.

The printed sentence this renders is transcribed at one host: the entry `KG11-26` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `— (conclusion) —` row (CLAUDE.md §2.10,
the durable-prose contract, rule 1). The framing sentence `[Finite A]` is imported from is
transcribed at the `[Finite A]` row of the entry `KG11-26`. -/
theorem exists_ne_sum_eq_of_not_preferenceIsDiscreteAt [Finite A]
    (ahat : E.EquilibriumActionRule) (μ : stdSimplex ℝ Ω) (h : ¬ ahat.PreferenceIsDiscreteAt μ) :
    ∃ a ≠ ahat.toFun μ,
      ∑ ω, E.u (ahat.toFun μ) ω * (μ : Ω → ℝ) ω = ∑ ω, E.u a ω * (μ : Ω → ℝ) ω := by
  set f : A → ℝ := fun a => ∑ ω, (μ : Ω → ℝ) ω * E.u a ω
  have hopt : ∀ a, f a ≤ f (ahat.toFun μ) :=
    isMaxOn_univ_iff.mp (ahat.mem_equilibriumActions (μ : Ω → ℝ) μ.2).1
  have hswap : ∀ a, ∑ ω, E.u a ω * (μ : Ω → ℝ) ω = f a := fun a =>
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  by_contra hne
  push Not at hne
  apply h
  have hgap : ∀ a : {a : A // a ≠ ahat.toFun μ}, 0 < f (ahat.toFun μ) - f a.1 := by
    intro a
    have hneq : f (ahat.toFun μ) ≠ f a.1 := by
      have := hne a.1 a.2
      rwa [hswap, hswap] at this
    exact sub_pos.mpr (lt_of_le_of_ne (hopt a.1) (Ne.symm hneq))
  rcases isEmpty_or_nonempty {a : A // a ≠ ahat.toFun μ} with hemp | hnon
  · exact ⟨1, one_pos, fun a ha => isEmptyElim (⟨a, ha⟩ : {a : A // a ≠ ahat.toFun μ})⟩
  · obtain ⟨a₀, ha₀⟩ := Finite.exists_min (fun a : {a : A // a ≠ ahat.toFun μ} =>
      f (ahat.toFun μ) - f a.1)
    refine ⟨(f (ahat.toFun μ) - f a₀.1) / 2, half_pos (hgap a₀), fun a ha => ?_⟩
    have h1 := ha₀ ⟨a, ha⟩
    have h2 := hgap a₀
    change f (ahat.toFun μ) > f a + _
    simp only at h1
    linarith

end Environment.EquilibriumActionRule

end Papers.KamenicaGentzkow2011
