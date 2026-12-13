/-
Kamenica & Gentzkow (2011), "Bayesian Persuasion" — full reference in `papers/README.md`.
Appendix E ("Proof of Proposition 5"), printed p. 2613: Lemma 3 (catalogue item `KG11-29`).
-/

import Papers.KamenicaGentzkow2011.Value

universe w

namespace Papers.KamenicaGentzkow2011

variable {A Ω : Type*} [TopologicalSpace A] [CompactSpace A] [Fintype Ω]

namespace Environment.EquilibriumActionRule

variable {E : Environment A Ω}

-- (Internal helper, not a book item.)
theorem aux_exists_signal_of_family (ahat : E.EquilibriumActionRule) {α : Type*} [Fintype α]
    (c : α → ℝ) (x : α → stdSimplex ℝ Ω) (hc0 : ∀ a, 0 ≤ c a) (hc1 : ∑ a, c a = 1)
    (hbp : ∀ ω, ∑ a, c a * (x a : Ω → ℝ) ω = E.prior ω) :
    ∃ π' : Signal.{_, w} Ω, ahat.value π' = ∑ a, c a * ahat.senderUtilityAtBelief (x a) := by
  set e := Fintype.equivFin α
  have h1 : ∑ j, c (e.symm j) = 1 := (Equiv.sum_comp e.symm c).trans hc1
  have h2 : ∀ ω, ∑ j, c (e.symm j) * (x (e.symm j) : Ω → ℝ) ω = E.prior ω := fun ω =>
    (Equiv.sum_comp e.symm (fun a => c a * (x a : Ω → ℝ) ω)).trans (hbp ω)
  refine ⟨signalOfFamily (fun j => c (e.symm j)) (fun j => x (e.symm j)) (fun j => hc0 _) h1 h2,
    ?_⟩
  rw [aux_value_signalOfFamily]
  exact Equiv.sum_comp e.symm (fun a => c a * ahat.senderUtilityAtBelief (x a))

-- (Internal helper, not a book item.)
theorem aux_exists_value_gt_of_lt_senderUtilityAtBelief_mix (ahat : E.EquilibriumActionRule)
    (π : Signal.{_, w} Ω) {sl sr : π.S} (hsl : 0 < ∑ ω, π.prob ω sl * E.prior ω)
    (hsr : 0 < ∑ ω, π.prob ω sr * E.prior ω) {μl μr μm : stdSimplex ℝ Ω}
    (hpl : π.posterior E.prior sl = (μl : Ω → ℝ)) (hpr : π.posterior E.prior sr = (μr : Ω → ℝ))
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hm : (μm : Ω → ℝ) = γ • (μl : Ω → ℝ) + (1 - γ) • (μr : Ω → ℝ))
    (hlt : γ * ahat.senderUtilityAtBelief μl + (1 - γ) * ahat.senderUtilityAtBelief μr <
      ahat.senderUtilityAtBelief μm) :
    ∃ π' : Signal.{_, w} Ω, ahat.value π < ahat.value π' := by
  classical
  obtain ⟨hγ0, hγ1⟩ := hγ
  obtain ⟨g, hg1, hg2, hg3⟩ := aux_exists_family_of_signal ahat π
  set P : π.S → ℝ := fun s => ∑ ω, π.prob ω s * E.prior ω with hP
  have hgl : g sl = μl := stdSimplex.ext ((hg1 sl hsl).trans hpl)
  have hgr : g sr = μr := stdSimplex.ext ((hg1 sr hsr).trans hpr)
  set κ := min (P sl) (P sr)
  have hκ0 : 0 < κ := lt_min hsl hsr
  have hκl : κ ≤ P sl := min_le_left _ _
  have hκr : κ ≤ P sr := min_le_right _ _
  set d : π.S → ℝ := fun s =>
    P s - (if s = sl then κ * γ else 0) - (if s = sr then κ * (1 - γ) else 0) with hd
  let c : Option π.S → ℝ := fun o => o.elim κ d
  let x : Option π.S → stdSimplex ℝ Ω := fun o => o.elim μm g
  have hc0 : ∀ o, 0 ≤ c o := by
    rintro (_ | s)
    · exact hκ0.le
    · have h1 : 0 ≤ κ * γ := mul_nonneg hκ0.le hγ0
      have h2 : 0 ≤ κ * (1 - γ) := mul_nonneg hκ0.le (sub_nonneg.2 hγ1)
      change 0 ≤ d s
      simp only [hd]
      split_ifs with hl hr hr
      · subst hl; nlinarith
      · subst hl; nlinarith
      · subst hr; nlinarith
      · simp only [sub_zero]; exact aux_marginal_nonneg π s
  have hc1 : ∑ o, c o = 1 := by
    rw [Fintype.sum_option]
    change κ + ∑ s, d s = 1
    simp only [hd]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Fintype.sum_ite_eq', Fintype.sum_ite_eq']
    have := aux_sum_marginal (E := E) π
    simp only [hP]
    rw [this]
    ring
  have hbp : ∀ ω, ∑ o, c o * (x o : Ω → ℝ) ω = E.prior ω := by
    intro ω
    rw [Fintype.sum_option]
    change κ * (μm : Ω → ℝ) ω + ∑ s, d s * (g s : Ω → ℝ) ω = E.prior ω
    simp only [hd, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Fintype.sum_ite_eq']
    rw [hg2 ω, hgl, hgr, hm, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    ring
  obtain ⟨π', hπ'⟩ := aux_exists_signal_of_family.{w} ahat c x hc0 hc1 hbp
  refine ⟨π', ?_⟩
  have hval : ahat.value π' = ahat.value π + κ * (ahat.senderUtilityAtBelief μm -
      γ * ahat.senderUtilityAtBelief μl - (1 - γ) * ahat.senderUtilityAtBelief μr) := by
    rw [hπ', Fintype.sum_option]
    change κ * ahat.senderUtilityAtBelief μm + ∑ s, d s * ahat.senderUtilityAtBelief (g s) = _
    simp only [hd, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Fintype.sum_ite_eq']
    rw [hg3, hgl, hgr]
    ring
  rw [hval]
  exact lt_add_of_pos_right _ (mul_pos hκ0 (by linarith))

/-- **Lemma 3** (catalogue item `KG11-29`): if the beliefs `μl` and `μr` are induced by the
optimal signal `π`, and the belief `μm` is `γ • μl + (1 - γ) • μr` for a weight `γ` in
`Set.Icc 0 1`, then `v̂(μm) ≤ γ * v̂(μl) + (1 - γ) * v̂(μr)`.

The printed sentence this renders is transcribed at one host: the entry `KG11-29` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `— (conclusion) —` row (CLAUDE.md §2.10,
the durable-prose contract, rule 1). -/
theorem senderUtilityAtBelief_le_of_isOptimal_of_inducesBelief (ahat : E.EquilibriumActionRule)
    (π : Signal.{_, w} Ω) (hπ : ahat.IsOptimal π) (μl : stdSimplex ℝ Ω) (μr : stdSimplex ℝ Ω)
    (hl : π.InducesBelief E.prior μl) (hr : π.InducesBelief E.prior μr) (μm : stdSimplex ℝ Ω)
    (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hm : (μm : Ω → ℝ) = γ • (μl : Ω → ℝ) + (1 - γ) • (μr : Ω → ℝ)) :
    ahat.senderUtilityAtBelief μm ≤
      γ * ahat.senderUtilityAtBelief μl + (1 - γ) * ahat.senderUtilityAtBelief μr := by
  refine not_lt.mp fun hlt => ?_
  obtain ⟨sl, hsl, hpl⟩ := aux_exists_realization_of_inducesBelief hl
  obtain ⟨sr, hsr, hpr⟩ := aux_exists_realization_of_inducesBelief hr
  obtain ⟨π', hgt⟩ :=
    aux_exists_value_gt_of_lt_senderUtilityAtBelief_mix ahat π hsl hsr hpl hpr hγ hm hlt
  exact hπ ⟨π', ne_of_apply_ne ahat.value (ne_of_gt hgt), hgt⟩

end Environment.EquilibriumActionRule

end Papers.KamenicaGentzkow2011
