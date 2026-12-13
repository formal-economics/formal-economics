/-
Kamenica & Gentzkow (2011), "Bayesian Persuasion" — full reference in `papers/README.md`.
Section I.B ("Simplifying the Problem"), printed p. 2596: the concave closure `V` of `v̂`
(catalogue item `KG11-11`); printed p. 2597: Corollary 2 (catalogue item `KG11-12`).
Appendix C ("Proof of Proposition 3"), printed p. 2611: Proposition 6 — its concave closure
`Ṽ` and our corrected version of the proposition (catalogue item `KG11-27`), and its
book-literal record (`KG11-27-book`).
Appendix E ("Proof of Proposition 5"), printed p. 2613: Lemma 2 (catalogue item `KG11-28`).
Section II ("When Does Sender Benefit from Persuasion?"), printed p. 2600: Remark 1 (catalogue
item `KG11-13`).
-/

import Papers.KamenicaGentzkow2011.OptimalValue
import Mathlib.Analysis.Convex.Function

universe w

namespace Papers.KamenicaGentzkow2011

variable {A Ω : Type*} [TopologicalSpace A] [CompactSpace A] [Fintype Ω]

/-- **The concave closure of a real function on a set** (catalogue item `KG11-27`): the
paper's `Ṽ` of Proposition 6 — for a real function `f` on a set `s` of a real vector space `V`,
the value at a point `x` of `s` is the supremum of the reals `z` such that `((x : V), z)` lies in
the convex hull, in `V × ℝ`, of the graph `Set.range fun y : s => ((y : V), f y)` of `f`.

The printed sentences this renders are transcribed at the entries `KG11-27-book` and `KG11-11`
of `ledger/paper-reference/KamenicaGentzkow2011.md`, as named at the entry `KG11-27`'s
`concaveClosureOn` `— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

* ‡₁, at the `x` row — the point `x` ranges over the domain `s` of `f`; not taken: every point
  of `V`. -/
noncomputable def concaveClosureOn {V : Type*} [AddCommGroup V] [Module ℝ V] (s : Set V)
    (f : s → ℝ) (x : s) : ℝ :=
  sSup {z : ℝ | ((x : V), z) ∈ convexHull ℝ (Set.range fun y : s => ((y : V), f y))}

-- (Internal helper, not a book item.)
theorem aux_exists_pos_add_smul_sub_mem_of_mem_intrinsicInterior {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    {s : Set V} {x y : V} (hx : x ∈ intrinsicInterior ℝ s) (hy : y ∈ s) :
    ∃ ε : ℝ, 0 < ε ∧ x + ε • (x - y) ∈ s := by
  obtain ⟨x', hx', rfl⟩ := mem_intrinsicInterior.mp hx
  have hxs : (x' : V) ∈ s := intrinsicInterior_subset hx
  have h : ∀ t : ℝ, (x' : V) + t • ((x' : V) - y) ∈ affineSpan ℝ s := by
    intro t
    have h := (affineSpan ℝ s).smul_vsub_vadd_mem t (mem_affineSpan ℝ hxs) (mem_affineSpan ℝ hy)
      (mem_affineSpan ℝ hxs)
    rw [vsub_eq_sub, vadd_eq_add, add_comm] at h
    exact h
  let g : ℝ → affineSpan ℝ s := fun t => ⟨(x' : V) + t • ((x' : V) - y), h t⟩
  have hg : Continuous g :=
    (by fun_prop : Continuous fun t : ℝ => (x' : V) + t • ((x' : V) - y)).subtype_mk h
  have hg0 : g 0 = x' := Subtype.ext (by simp [g])
  have hmem : g ⁻¹' interior ((↑) ⁻¹' s) ∈ nhds (0 : ℝ) :=
    hg.continuousAt.preimage_mem_nhds (by rw [hg0]; exact isOpen_interior.mem_nhds hx')
  obtain ⟨ε, hε, hεs⟩ := Filter.Eventually.exists_gt hmem
  exact ⟨ε, hε, (interior_subset hεs : g ε ∈ ((↑) : affineSpan ℝ s → V) ⁻¹' s)⟩

namespace Environment.EquilibriumActionRule

variable {E : Environment A Ω}

/-- **The concave closure of `v̂`** (catalogue item `KG11-11`): the paper's `V(μ)`, the supremum
of the reals `z` such that `((μ : Ω → ℝ), z)` lies in the convex hull, in `(Ω → ℝ) × ℝ`, of the
graph `Set.range fun ν => ((ν : Ω → ℝ), v̂(ν))` of `v̂`.

The printed definition this renders is transcribed at one host: the entry `KG11-11` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `— (definiens) —` row (CLAUDE.md §2.10,
the durable-prose contract, rule 1).

* ‡₁, at the `μ` row — the belief `μ` ranges over `Δ(Ω)`; not taken: `int(Δ(Ω))`, and every
  `μ : Ω → ℝ`.
* `Δ(Ω)` is election ‡₄ of the entry `KG11-01`, disclosed at that entry's
  `prior_mem_intrinsicInterior` row. -/
noncomputable def concaveClosure (ahat : E.EquilibriumActionRule) (μ : stdSimplex ℝ Ω) : ℝ :=
  sSup {z : ℝ | ((μ : Ω → ℝ), z) ∈
    convexHull ℝ
      (Set.range fun ν : stdSimplex ℝ Ω => ((ν : Ω → ℝ), ahat.senderUtilityAtBelief ν))}

-- (Internal helper, not a book item.)
theorem aux_fibre_nonempty (ahat : E.EquilibriumActionRule) (μ : stdSimplex ℝ Ω) :
    {z : ℝ | ((μ : Ω → ℝ), z) ∈ convexHull ℝ
      (Set.range fun ν : stdSimplex ℝ Ω => ((ν : Ω → ℝ), ahat.senderUtilityAtBelief ν))}.Nonempty :=
  ⟨_, subset_convexHull ℝ _ ⟨μ, rfl⟩⟩

-- (Internal helper, not a book item.)
theorem aux_fibre_bddAbove (ahat : E.EquilibriumActionRule) (μ : stdSimplex ℝ Ω) :
    BddAbove {z : ℝ | ((μ : Ω → ℝ), z) ∈ convexHull ℝ
      (Set.range fun ν : stdSimplex ℝ Ω => ((ν : Ω → ℝ), ahat.senderUtilityAtBelief ν))} := by
  obtain ⟨C, hC⟩ := aux_senderUtilityAtBelief_bound ahat
  refine ⟨C, fun z hz => ?_⟩
  have hsub : convexHull ℝ
      (Set.range fun ν : stdSimplex ℝ Ω => ((ν : Ω → ℝ), ahat.senderUtilityAtBelief ν)) ⊆
      {p : (Ω → ℝ) × ℝ | p.2 ≤ C} :=
    convexHull_min (Set.range_subset_iff.mpr fun ν => (le_abs_self _).trans (hC ν))
      (convex_halfSpace_le (LinearMap.snd ℝ (Ω → ℝ) ℝ).isLinear C)
  exact hsub hz

-- (Internal helper, not a book item.)
theorem aux_graph_family_of_signal (ahat : E.EquilibriumActionRule) (π : Signal Ω) :
    ∃ g : π.S → stdSimplex ℝ Ω,
      (∀ s, 0 < ∑ ω, π.prob ω s * E.prior ω → (g s : Ω → ℝ) = π.posterior E.prior s) ∧
      ∑ s, (∑ ω, π.prob ω s * E.prior ω) •
        (((g s : stdSimplex ℝ Ω) : Ω → ℝ), ahat.senderUtilityAtBelief (g s)) =
        (E.prior, ahat.value π) := by
  obtain ⟨g, hpost, hbp, hval⟩ := aux_exists_family_of_signal ahat π
  refine ⟨g, hpost, Prod.ext ?_ ?_⟩
  · rw [Prod.fst_sum]
    funext ω
    simp only [Prod.smul_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact hbp ω
  · rw [Prod.snd_sum]
    simp only [Prod.smul_mk, smul_eq_mul]
    exact hval.symm

-- (Internal helper, not a book item.)
theorem aux_prior_value_mem_convexHull (ahat : E.EquilibriumActionRule) (π : Signal Ω) :
    (E.prior, ahat.value π) ∈ convexHull ℝ
      (Set.range fun ν : stdSimplex ℝ Ω => ((ν : Ω → ℝ), ahat.senderUtilityAtBelief ν)) := by
  obtain ⟨g, -, hsum⟩ := aux_graph_family_of_signal ahat π
  exact mem_convexHull_of_exists_fintype (fun s => ∑ ω, π.prob ω s * E.prior ω)
    (fun s => (((g s : stdSimplex ℝ Ω) : Ω → ℝ), ahat.senderUtilityAtBelief (g s)))
    (aux_marginal_nonneg π) (aux_sum_marginal π) (fun s => ⟨g s, rfl⟩) hsum

-- (Internal helper, not a book item.)
theorem aux_exists_signal_of_mem_convexHull (ahat : E.EquilibriumActionRule) {z : ℝ}
    (h : (E.prior, z) ∈ convexHull ℝ
      (Set.range fun ν : stdSimplex ℝ Ω => ((ν : Ω → ℝ), ahat.senderUtilityAtBelief ν))) :
    ∃ π : Signal.{_, w} Ω, ahat.value π = z := by
  obtain ⟨ι, _, wt, p, h0, h1, hp, hsum⟩ := mem_convexHull_iff_exists_fintype.mp h
  choose ν hν using hp
  have hfst := congrArg Prod.fst hsum
  rw [Prod.fst_sum] at hfst
  simp only [← hν, Prod.smul_mk] at hfst
  have hsnd := congrArg Prod.snd hsum
  rw [Prod.snd_sum] at hsnd
  simp only [← hν, Prod.smul_mk, smul_eq_mul] at hsnd
  refine aux_exists_signal_of_bayesPlausible ahat (pmfOfFamily wt h0 h1 ν) ?_ z ?_
  · exact (aux_tsum_pmfOfFamily wt h0 h1 ν (fun μ => (μ : Ω → ℝ))).trans hfst
  · have h := aux_tsum_pmfOfFamily wt h0 h1 ν ahat.senderUtilityAtBelief
    simp only [smul_eq_mul] at h
    exact h.trans hsnd

-- (Internal helper, not a book item.)
theorem aux_concaveClosure_prior_eq_sSup_range_value (ahat : E.EquilibriumActionRule) :
    ahat.concaveClosure ⟨E.prior, intrinsicInterior_subset E.prior_mem_intrinsicInterior⟩ =
      sSup (Set.range fun π : Signal.{_, w} Ω => ahat.value π) := by
  unfold concaveClosure
  congr 1
  ext z
  exact ⟨fun hz => aux_exists_signal_of_mem_convexHull ahat hz,
    fun ⟨π, hπ⟩ => hπ ▸ aux_prior_value_mem_convexHull ahat π⟩

/-- **Corollary 2, first sentence** (catalogue item `KG11-12`): the value of an optimal signal
`π` is the concave closure `V` of `v̂` at the prior `E.prior`.

The printed sentence this renders is transcribed at one host: the entry `KG11-12` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `value_eq_concaveClosure_of_isOptimal`
`— (conclusion) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1). -/
theorem value_eq_concaveClosure_of_isOptimal (ahat : E.EquilibriumActionRule)
    (π : Signal.{_, w} Ω) (hπ : ahat.IsOptimal π) :
    ahat.value π =
      ahat.concaveClosure ⟨E.prior, intrinsicInterior_subset E.prior_mem_intrinsicInterior⟩ := by
  have h : ahat.concaveClosure ⟨E.prior, intrinsicInterior_subset E.prior_mem_intrinsicInterior⟩ =
      sSup (Set.range fun π : Signal.{_, w} Ω => ahat.value π) :=
    aux_concaveClosure_prior_eq_sSup_range_value ahat
  rw [h]
  exact (aux_isGreatest_range_value_of_isOptimal ahat π hπ).csSup_eq.symm

/-- **Corollary 2, second sentence** (catalogue item `KG11-12`): Sender benefits from persuasion
if and only if the concave closure `V` of `v̂` at the prior `E.prior` is greater than `v̂` at the
prior.

The printed sentence this renders is transcribed at one host: the entry `KG11-12` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its
`benefitsFromPersuasion_iff_concaveClosure_gt` `— (conclusion) —` row (CLAUDE.md §2.10, the
durable-prose contract, rule 1). -/
theorem benefitsFromPersuasion_iff_concaveClosure_gt (ahat : E.EquilibriumActionRule) :
    BenefitsFromPersuasion.{w} ahat ↔
      ahat.concaveClosure ⟨E.prior, intrinsicInterior_subset E.prior_mem_intrinsicInterior⟩ >
        ahat.senderUtilityAtBelief
          ⟨E.prior, intrinsicInterior_subset E.prior_mem_intrinsicInterior⟩ := by
  rw [gt_iff_lt]
  constructor
  · rintro ⟨π, hπ⟩
    rw [aux_gain_eq_value_sub, sub_pos] at hπ
    exact hπ.trans_le (le_csSup (aux_fibre_bddAbove ahat _)
      (aux_prior_value_mem_convexHull ahat π))
  · intro h
    obtain ⟨z, hz, hlt⟩ := exists_lt_of_lt_csSup (aux_fibre_nonempty ahat _) h
    obtain ⟨π, rfl⟩ : ∃ π : Signal.{_, w} Ω, ahat.value π = z :=
      aux_exists_signal_of_mem_convexHull ahat hz
    exact ⟨π, by rw [aux_gain_eq_value_sub, sub_pos]; exact hlt⟩

-- (Internal helper, not a book item.)
theorem aux_convexHull_graphOn_eq_image (ahat : E.EquilibriumActionRule) {k : ℕ}
    (T : (Ω → ℝ) →ₗ[ℝ] (Fin k → ℝ)) (vt : T '' stdSimplex ℝ Ω → ℝ)
    (hvt : ∀ μ : stdSimplex ℝ Ω,
      ahat.senderUtilityAtBelief μ = vt ⟨T μ, Set.mem_image_of_mem T μ.2⟩) :
    convexHull ℝ (Set.range fun y : T '' stdSimplex ℝ Ω => ((y : Fin k → ℝ), vt y)) =
      T.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) '' convexHull ℝ
        (Set.range fun ν : stdSimplex ℝ Ω => ((ν : Ω → ℝ), ahat.senderUtilityAtBelief ν)) := by
  rw [LinearMap.image_convexHull]
  congr 1
  ext p
  constructor
  · rintro ⟨⟨_, ν, hν, rfl⟩, rfl⟩
    refine ⟨((ν : Ω → ℝ), ahat.senderUtilityAtBelief ⟨ν, hν⟩), ⟨⟨ν, hν⟩, rfl⟩, ?_⟩
    simp only [LinearMap.prodMap_apply, LinearMap.id_coe, id_eq, hvt]
    rfl
  · rintro ⟨_, ⟨ν, rfl⟩, rfl⟩
    refine ⟨⟨T ν, Set.mem_image_of_mem T ν.2⟩, ?_⟩
    simp only [LinearMap.prodMap_apply, LinearMap.id_coe, id_eq, hvt]

-- (Internal helper, not a book item.)
theorem aux_fibreOn_bddAbove (ahat : E.EquilibriumActionRule) {k : ℕ}
    (T : (Ω → ℝ) →ₗ[ℝ] (Fin k → ℝ)) (vt : T '' stdSimplex ℝ Ω → ℝ)
    (hvt : ∀ μ : stdSimplex ℝ Ω,
      ahat.senderUtilityAtBelief μ = vt ⟨T μ, Set.mem_image_of_mem T μ.2⟩)
    (t : Fin k → ℝ) :
    BddAbove {z : ℝ | (t, z) ∈ convexHull ℝ
      (Set.range fun y : T '' stdSimplex ℝ Ω => ((y : Fin k → ℝ), vt y))} := by
  obtain ⟨C, hC⟩ := aux_senderUtilityAtBelief_bound ahat
  refine ⟨C, fun z hz => ?_⟩
  have hsub : convexHull ℝ
      (Set.range fun y : T '' stdSimplex ℝ Ω => ((y : Fin k → ℝ), vt y)) ⊆
      {p : (Fin k → ℝ) × ℝ | p.2 ≤ C} := by
    refine convexHull_min (Set.range_subset_iff.mpr ?_)
      (convex_halfSpace_le (LinearMap.snd ℝ (Fin k → ℝ) ℝ).isLinear C)
    rintro ⟨_, ν, hν, rfl⟩
    exact (hvt ⟨ν, hν⟩).symm.trans_le ((le_abs_self _).trans (hC _))
  exact hsub hz

-- (Internal helper, not a book item.)
theorem aux_concaveClosure_le_concaveClosureOn (ahat : E.EquilibriumActionRule) {k : ℕ}
    (T : (Ω → ℝ) →ₗ[ℝ] (Fin k → ℝ)) (vt : T '' stdSimplex ℝ Ω → ℝ)
    (hvt : ∀ μ : stdSimplex ℝ Ω,
      ahat.senderUtilityAtBelief μ = vt ⟨T μ, Set.mem_image_of_mem T μ.2⟩)
    (μ : stdSimplex ℝ Ω) :
    ahat.concaveClosure μ ≤
      concaveClosureOn (T '' stdSimplex ℝ Ω) vt ⟨T μ, Set.mem_image_of_mem T μ.2⟩ := by
  unfold concaveClosure concaveClosureOn
  refine csSup_le_csSup (aux_fibreOn_bddAbove ahat T vt hvt _) (aux_fibre_nonempty ahat μ) ?_
  intro z hz
  rw [Set.mem_setOf_eq, aux_convexHull_graphOn_eq_image ahat T vt hvt]
  exact ⟨((μ : Ω → ℝ), z), hz, by simp⟩

-- (Internal helper, not a book item.)
theorem aux_concaveClosure_gt_of_concaveClosureOn_gt (ahat : E.EquilibriumActionRule) {k : ℕ}
    (T : (Ω → ℝ) →ₗ[ℝ] (Fin k → ℝ)) (vt : T '' stdSimplex ℝ Ω → ℝ)
    (hvt : ∀ μ : stdSimplex ℝ Ω,
      ahat.senderUtilityAtBelief μ = vt ⟨T μ, Set.mem_image_of_mem T μ.2⟩)
    (h : concaveClosureOn (T '' stdSimplex ℝ Ω) vt
          ⟨T E.prior,
            Set.mem_image_of_mem T (intrinsicInterior_subset E.prior_mem_intrinsicInterior)⟩ >
        vt ⟨T E.prior,
          Set.mem_image_of_mem T (intrinsicInterior_subset E.prior_mem_intrinsicInterior)⟩) :
    ahat.concaveClosure ⟨E.prior, intrinsicInterior_subset E.prior_mem_intrinsicInterior⟩ >
      ahat.senderUtilityAtBelief
        ⟨E.prior, intrinsicInterior_subset E.prior_mem_intrinsicInterior⟩ := by
  set μ₀ : stdSimplex ℝ Ω :=
    ⟨E.prior, intrinsicInterior_subset E.prior_mem_intrinsicInterior⟩ with hμ₀
  have hc : vt ⟨T E.prior,
      Set.mem_image_of_mem T (intrinsicInterior_subset E.prior_mem_intrinsicInterior)⟩ =
      ahat.senderUtilityAtBelief μ₀ := (hvt μ₀).symm
  rw [hc, gt_iff_lt] at h
  rw [gt_iff_lt]
  unfold concaveClosureOn at h
  obtain ⟨z, hz, hlt⟩ := exists_lt_of_lt_csSup (by exact ⟨_, subset_convexHull ℝ _ ⟨_, rfl⟩⟩) h
  rw [Set.mem_setOf_eq, aux_convexHull_graphOn_eq_image ahat T vt hvt] at hz
  obtain ⟨⟨μ', z'⟩, hq, hLq⟩ := hz
  simp only [LinearMap.prodMap_apply, LinearMap.id_coe, id_eq, Prod.mk.injEq] at hLq
  obtain ⟨hTμ', rfl⟩ := hLq
  have hμ' : μ' ∈ stdSimplex ℝ Ω :=
    (convexHull_min (Set.range_subset_iff.2 fun ν : stdSimplex ℝ Ω =>
      Set.mk_mem_prod ν.2 (Set.mem_univ (ahat.senderUtilityAtBelief ν)))
      ((convex_stdSimplex ℝ Ω).prod convex_univ) hq).1
  obtain ⟨ε, hε, hb⟩ :=
    aux_exists_pos_add_smul_sub_mem_of_mem_intrinsicInterior E.prior_mem_intrinsicInterior hμ'
  set μb : stdSimplex ℝ Ω := ⟨E.prior + ε • (E.prior - μ'), hb⟩ with hμb
  have hTb : T (E.prior + ε • (E.prior - μ')) = T E.prior := by simp [hTμ']
  have hvb : ahat.senderUtilityAtBelief μb = ahat.senderUtilityAtBelief μ₀ := by
    rw [hvt μb, hvt μ₀]
    exact congrArg vt (Subtype.ext hTb)
  have h1ε : (0 : ℝ) < 1 + ε := by linarith
  have hab : ε / (1 + ε) + 1 / (1 + ε) = 1 := by field_simp; ring
  have hmix : (E.prior, (ε / (1 + ε)) * z' + (1 / (1 + ε)) * ahat.senderUtilityAtBelief μ₀) ∈
      convexHull ℝ
        (Set.range fun ν : stdSimplex ℝ Ω => ((ν : Ω → ℝ), ahat.senderUtilityAtBelief ν)) := by
    have hcomb := convex_convexHull ℝ _ hq (subset_convexHull ℝ _ ⟨μb, rfl⟩)
      (show (0 : ℝ) ≤ ε / (1 + ε) by positivity) (show (0 : ℝ) ≤ 1 / (1 + ε) by positivity) hab
    convert hcomb using 1
    refine Prod.ext ?_ ?_
    · change E.prior = (ε / (1 + ε)) • μ' + (1 / (1 + ε)) • (E.prior + ε • (E.prior - μ'))
      funext ω
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
    · simp only [Prod.smul_mk, Prod.snd_add, smul_eq_mul, hvb]
  have hle := le_csSup (aux_fibre_bddAbove ahat μ₀) hmix
  refine lt_of_lt_of_le ?_ hle
  have hpos : 0 < ε / (1 + ε) := by positivity
  have hv : ε / (1 + ε) * ahat.senderUtilityAtBelief μ₀ +
      1 / (1 + ε) * ahat.senderUtilityAtBelief μ₀ = ahat.senderUtilityAtBelief μ₀ := by
    rw [← add_mul, hab, one_mul]
  have := mul_lt_mul_of_pos_left hlt hpos
  linarith

/-- **Proposition 6, our corrected version** (catalogue item `KG11-27`): for a linear map `T`
from `Ω → ℝ` to `Fin k → ℝ` and a real function `ṽ` on the image `T '' stdSimplex ℝ Ω` of
`Δ(Ω)` with `v̂(μ) = ṽ(Tμ)` at every belief `μ`, Sender benefits from persuasion if and only if
the concave closure `Ṽ` of `ṽ` at `Tμ₀` is greater than `ṽ(Tμ₀)`.

The printed sentences this renders are transcribed at one host: the entry `KG11-27-book` of
`ledger/paper-reference/KamenicaGentzkow2011.md` (CLAUDE.md §2.10, the durable-prose contract,
rule 1).

**The added condition, openly stated (BOOK-ISSUE):** `ṽ` is a function on the image
`T '' stdSimplex ℝ Ω` of `Δ(Ω)`, where the paper's footnote 13 prints the domain `ℝ^k`; it is
classified **BOOK-ISSUE** at the entry `KG11-27`'s `vt` row, paired with the book-literal record
`KG11-27-book`.

* ‡₂, at the `T` row — *linear* is rendered at a Mathlib linear map `(Ω → ℝ) →ₗ[ℝ] (Fin k → ℝ)`;
  not taken: a Mathlib affine map `(Ω → ℝ) →ᵃ[ℝ] (Fin k → ℝ)`.
* ‡₃, at the `hvt` row — `v̂(μ) = ṽ(Tμ)` is asserted at every `μ` of `Δ(Ω)`; not taken: at every
  `μ` of `int(Δ(Ω))`, and at the prior only.
* ‡₁ is the range of the point at which `concaveClosureOn` is evaluated, disclosed at its
  docstring. -/
theorem benefitsFromPersuasion_iff_concaveClosureOn_gt (ahat : E.EquilibriumActionRule) (k : ℕ)
    (T : (Ω → ℝ) →ₗ[ℝ] (Fin k → ℝ)) (vt : T '' stdSimplex ℝ Ω → ℝ)
    (hvt : ∀ μ : stdSimplex ℝ Ω,
      ahat.senderUtilityAtBelief μ = vt ⟨T μ, Set.mem_image_of_mem T μ.2⟩) :
    BenefitsFromPersuasion.{w} ahat ↔
      concaveClosureOn (T '' stdSimplex ℝ Ω) vt
          ⟨T E.prior,
            Set.mem_image_of_mem T (intrinsicInterior_subset E.prior_mem_intrinsicInterior)⟩ >
        vt ⟨T E.prior,
          Set.mem_image_of_mem T (intrinsicInterior_subset E.prior_mem_intrinsicInterior)⟩ := by
  rw [benefitsFromPersuasion_iff_concaveClosure_gt]
  refine ⟨fun h => ?_, aux_concaveClosure_gt_of_concaveClosureOn_gt ahat T vt hvt⟩
  exact (hvt _).symm.trans_lt (h.trans_le (aux_concaveClosure_le_concaveClosureOn ahat T vt hvt _))

-- (Internal helper, not a book item.)
theorem aux_exists_value_gt_of_mem_fibre_gt (ahat : E.EquilibriumActionRule)
    (π : Signal.{_, w} Ω) {s₀ : π.S} (hs₀ : 0 < ∑ ω, π.prob ω s₀ * E.prior ω)
    {μ' : stdSimplex ℝ Ω} (hpost : π.posterior E.prior s₀ = (μ' : Ω → ℝ)) {z : ℝ}
    (hz : ((μ' : Ω → ℝ), z) ∈ convexHull ℝ
      (Set.range fun ν : stdSimplex ℝ Ω => ((ν : Ω → ℝ), ahat.senderUtilityAtBelief ν)))
    (hlt : ahat.senderUtilityAtBelief μ' < z) :
    ∃ π' : Signal.{_, w} Ω, ahat.value π < ahat.value π' := by
  classical
  obtain ⟨g, hgpost, hsum⟩ := aux_graph_family_of_signal ahat π
  have hg0 : g s₀ = μ' := Subtype.ext ((hgpost s₀ hs₀).trans hpost)
  set P : π.S → ℝ := fun s => ∑ ω, π.prob ω s * E.prior ω with hP
  set p : ℝ := P s₀ with hp
  let c : Option π.S → ℝ := fun o => o.elim p fun s => P s - if s = s₀ then p else 0
  let x : Option π.S → (Ω → ℝ) × ℝ := fun o =>
    o.elim ((μ' : Ω → ℝ), z) fun s => (((g s : stdSimplex ℝ Ω) : Ω → ℝ),
      ahat.senderUtilityAtBelief (g s))
  have hc0 : ∀ o, 0 ≤ c o := by
    rintro (_ | s)
    · exact hs₀.le
    · by_cases h : s = s₀
      · subst h
        change 0 ≤ P s - if s = s then p else 0
        rw [if_pos rfl, hp, sub_self]
      · simp only [c, Option.elim_some, if_neg h, sub_zero]
        exact aux_marginal_nonneg π s
  have hc1 : ∑ o, c o = 1 := by
    rw [Fintype.sum_option]
    simp only [c, Option.elim_none, Option.elim_some]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ s₀, if_pos (Finset.mem_univ _),
      hP, aux_sum_marginal π]
    ring
  have hx : ∀ o, x o ∈ convexHull ℝ
      (Set.range fun ν : stdSimplex ℝ Ω => ((ν : Ω → ℝ), ahat.senderUtilityAtBelief ν)) := by
    rintro (_ | s)
    · exact hz
    · exact subset_convexHull ℝ _ ⟨g s, rfl⟩
  have hmem := (convex_convexHull ℝ _).sum_mem (t := Finset.univ) (fun o _ => hc0 o) hc1
    (fun o _ => hx o)
  have heq : ∑ o, c o • x o =
      (E.prior, ahat.value π + p * (z - ahat.senderUtilityAtBelief μ')) := by
    rw [Fintype.sum_option]
    simp only [c, x, Option.elim_none, Option.elim_some, sub_smul, ite_smul, zero_smul]
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_ite_eq' Finset.univ s₀,
      if_pos (Finset.mem_univ _), hg0]
    refine Prod.ext ?_ ?_
    · simp
    · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_mk, smul_eq_mul]
      ring
  rw [heq] at hmem
  obtain ⟨π', hπ'⟩ := aux_exists_signal_of_mem_convexHull.{w} ahat hmem
  exact ⟨π', hπ' ▸ lt_add_of_pos_right _ (mul_pos hs₀ (sub_pos.2 hlt))⟩

/-- **Lemma 2** (catalogue item `KG11-28`): at a belief `μ'` induced by an optimal signal `π`,
the concave closure `V` of `v̂` equals `v̂`.

The printed sentence this renders is transcribed at one host: the entry `KG11-28` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `— (conclusion) —` row (CLAUDE.md §2.10,
the durable-prose contract, rule 1). -/
theorem concaveClosure_eq_senderUtilityAtBelief_of_inducesBelief (ahat : E.EquilibriumActionRule)
    (π : Signal.{_, w} Ω) (hπ : ahat.IsOptimal π) (μ' : stdSimplex ℝ Ω)
    (hμ' : π.InducesBelief E.prior μ') :
    ahat.concaveClosure μ' = ahat.senderUtilityAtBelief μ' := by
  refine le_antisymm (csSup_le (aux_fibre_nonempty ahat μ') fun z hz => ?_)
    (le_csSup (aux_fibre_bddAbove ahat μ') (subset_convexHull ℝ _ ⟨μ', rfl⟩))
  refine not_lt.mp fun hlt => ?_
  obtain ⟨s₀, hs₀, hpost⟩ := aux_exists_realization_of_inducesBelief hμ'
  obtain ⟨π', hgt⟩ := aux_exists_value_gt_of_mem_fibre_gt ahat π hs₀ hpost hz hlt
  exact hπ ⟨π', ne_of_apply_ne ahat.value hgt.ne', hgt⟩

-- (Internal helper, not a book item.)
omit [Fintype Ω] in
theorem aux_exists_combo_eq_of_mem_intrinsicInterior {s : Set (Ω → ℝ)} {x z : Ω → ℝ}
    (hx : x ∈ intrinsicInterior ℝ s) (hz : z ∈ s) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ w ∈ s, (1 - ε) • w + ε • z = x := by
  obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.mp hx
  haveI : Nonempty (affineSpan ℝ s) := ⟨y⟩
  have hz' : z ∈ affineSpan ℝ s := mem_affineSpan ℝ hz
  obtain ⟨δ, hδ, hmem⟩ :=
    (eventually_homothety_mem_of_mem_interior ℝ (⟨z, hz'⟩ : affineSpan ℝ s) hy).exists_gt
  have hcoe : ((AffineMap.homothety (⟨z, hz'⟩ : affineSpan ℝ s) δ y : affineSpan ℝ s) : Ω → ℝ) =
      AffineMap.homothety z δ (y : Ω → ℝ) := by
    simp [AffineMap.homothety_apply]
  have hδ0 : δ ≠ 0 := by positivity
  refine ⟨1 - δ⁻¹, ?_, ?_, AffineMap.homothety z δ (y : Ω → ℝ), hcoe ▸ hmem, ?_⟩
  · have : δ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hδ
    linarith
  · have : 0 < δ⁻¹ := inv_pos.mpr (by linarith)
    linarith
  · rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring

-- (Internal helper, not a book item.)
open Classical in
theorem aux_convexHull_graph_subset_hypograph (ahat : E.EquilibriumActionRule)
    (hconc : ConcaveOn ℝ (stdSimplex ℝ Ω) fun μ =>
      if h : μ ∈ stdSimplex ℝ Ω then ahat.senderUtilityAtBelief ⟨μ, h⟩ else 0) :
    convexHull ℝ
        (Set.range fun ν : stdSimplex ℝ Ω => ((ν : Ω → ℝ), ahat.senderUtilityAtBelief ν)) ⊆
      {p : (Ω → ℝ) × ℝ | p.1 ∈ stdSimplex ℝ Ω ∧ p.2 ≤
        (fun μ => if h : μ ∈ stdSimplex ℝ Ω then ahat.senderUtilityAtBelief ⟨μ, h⟩ else 0)
          p.1} := by
  refine convexHull_min ?_ hconc.convex_hypograph
  rintro _ ⟨ν, rfl⟩
  refine ⟨ν.2, ?_⟩
  dsimp only
  rw [dif_pos (show (ν : Ω → ℝ) ∈ stdSimplex ℝ Ω from ν.2)]
  exact le_rfl

-- (Internal helper, not a book item.)
open Classical in
theorem aux_exists_mem_convexHull_gt_of_convexOn_of_not_concaveOn (ahat : E.EquilibriumActionRule)
    (hconv : ConvexOn ℝ (stdSimplex ℝ Ω) fun μ =>
      if h : μ ∈ stdSimplex ℝ Ω then ahat.senderUtilityAtBelief ⟨μ, h⟩ else 0)
    (hnconc : ¬ ConcaveOn ℝ (stdSimplex ℝ Ω) fun μ =>
      if h : μ ∈ stdSimplex ℝ Ω then ahat.senderUtilityAtBelief ⟨μ, h⟩ else 0)
    {μ₀ : Ω → ℝ} (hμ₀ : μ₀ ∈ intrinsicInterior ℝ (stdSimplex ℝ Ω)) :
    ∃ Z : ℝ, (μ₀, Z) ∈ convexHull ℝ
        (Set.range fun ν : stdSimplex ℝ Ω => ((ν : Ω → ℝ), ahat.senderUtilityAtBelief ν)) ∧
      ahat.senderUtilityAtBelief ⟨μ₀, intrinsicInterior_subset hμ₀⟩ < Z := by
  set f : (Ω → ℝ) → ℝ := fun μ =>
    if h : μ ∈ stdSimplex ℝ Ω then ahat.senderUtilityAtBelief ⟨μ, h⟩ else 0 with hf
  have hfeq : ∀ μ (h : μ ∈ stdSimplex ℝ Ω), f μ = ahat.senderUtilityAtBelief ⟨μ, h⟩ :=
    fun μ h => by simp only [hf, dif_pos h]
  set G := Set.range fun ν : stdSimplex ℝ Ω => ((ν : Ω → ℝ), ahat.senderUtilityAtBelief ν)
  have hgraph : ∀ μ (h : μ ∈ stdSimplex ℝ Ω), (μ, f μ) ∈ G :=
    fun μ h => ⟨⟨μ, h⟩, by rw [hfeq μ h]; rfl⟩
  have hs := convex_stdSimplex ℝ Ω
  rw [concaveOn_iff_forall_pos] at hnconc
  push Not at hnconc
  obtain ⟨x, hx, y, hy, a, b, ha, hb, hab, hlt⟩ := hnconc hs
  simp only [smul_eq_mul] at hlt
  have hz : a • x + b • y ∈ stdSimplex ℝ Ω := hs hx hy ha.le hb.le hab
  obtain ⟨ε, hε0, hε1, w, hw, hcomb⟩ := aux_exists_combo_eq_of_mem_intrinsicInterior hμ₀ hz
  refine ⟨(1 - ε) * f w + ε * (a * f x + b * f y), ?_, ?_⟩
  · have hmem := convex_convexHull ℝ G (subset_convexHull ℝ G (hgraph w hw))
      (convex_convexHull ℝ G (subset_convexHull ℝ G (hgraph x hx))
        (subset_convexHull ℝ G (hgraph y hy)) ha.le hb.le hab)
      (by linarith : (0 : ℝ) ≤ 1 - ε) hε0.le (by ring : 1 - ε + ε = 1)
    convert hmem using 1
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst]
      exact hcomb.symm
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  · have hineq := hconv.2 hw hz (by linarith : (0 : ℝ) ≤ 1 - ε) hε0.le (by ring)
    rw [hcomb] at hineq
    simp only [smul_eq_mul] at hineq
    rw [← hfeq μ₀ (intrinsicInterior_subset hμ₀)]
    have := mul_lt_mul_of_pos_left hlt hε0
    linarith

open Classical in
/-- **Remark 1, first sentence** (catalogue item `KG11-13`): if `v̂` is concave on `Δ(Ω)`, then at
every prior `μ₀` in `int(Δ(Ω))` Sender does not benefit from persuasion — in the environment `E`
with its field `prior` replaced by `μ₀`, for the rule with the same action `ahat.toFun μ` at every
belief `μ`.

The printed sentence this renders is transcribed at one host: the entry `KG11-13` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its `not_benefitsFromPersuasion_of_concaveOn`
`— (conclusion) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

* ‡₁, at the `not_benefitsFromPersuasion_of_concaveOn` `— (conclusion) —` row — the prior `μ₀`
  ranges over `int(Δ(Ω))`, in the rendering `intrinsicInterior ℝ (stdSimplex ℝ Ω)` of elections
  ‡₄ and ‡₅ of the entry `KG11-01`; not taken: every `μ₀` in `Δ(Ω)`.
* ‡₂, at the `hconc` row — *concave* is Mathlib's `ConcaveOn ℝ`; not taken: `StrictConcaveOn ℝ`.
* ‡₃, at the `hconc` row — *concave* is said of `v̂` on all of `Δ(Ω)`; not taken: on
  `int(Δ(Ω))`. -/
theorem not_benefitsFromPersuasion_of_concaveOn (ahat : E.EquilibriumActionRule)
    (hconc : ConcaveOn ℝ (stdSimplex ℝ Ω) fun μ =>
      if h : μ ∈ stdSimplex ℝ Ω then ahat.senderUtilityAtBelief ⟨μ, h⟩ else 0) :
    ∀ (μ₀ : Ω → ℝ) (hμ₀ : μ₀ ∈ intrinsicInterior ℝ (stdSimplex ℝ Ω)),
      ¬ BenefitsFromPersuasion.{w}
        (E := { E with prior := μ₀, prior_mem_intrinsicInterior := hμ₀ })
        ⟨ahat.toFun, ahat.mem_equilibriumActions⟩ := by
  intro μ₀ hμ₀
  rw [benefitsFromPersuasion_iff_concaveClosure_gt, gt_iff_lt, not_lt]
  refine csSup_le (aux_fibre_nonempty _ _) fun z hz => ?_
  obtain ⟨hs, hle⟩ := aux_convexHull_graph_subset_hypograph ahat hconc hz
  dsimp only at hs hle
  rw [dif_pos hs] at hle
  exact hle

open Classical in
/-- **Remark 1, second sentence** (catalogue item `KG11-13`): if `v̂` is convex and not concave on
`Δ(Ω)`, then at every prior `μ₀` in `int(Δ(Ω))` Sender benefits from persuasion — in the
environment `E` with its field `prior` replaced by `μ₀`, for the rule with the same action
`ahat.toFun μ` at every belief `μ`.

The printed sentence this renders is transcribed at one host: the entry `KG11-13` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, its
`benefitsFromPersuasion_of_convexOn_of_not_concaveOn` `— (conclusion) —` row (CLAUDE.md §2.10,
the durable-prose contract, rule 1).

* ‡₁, ‡₂ and ‡₃ — as at `not_benefitsFromPersuasion_of_concaveOn`; ‡₂ and ‡₃ render *concave* in
  `hnconc`.
* ‡₄, at the `hconv` row — *convex* is Mathlib's `ConvexOn ℝ`; not taken: `StrictConvexOn ℝ`.
* ‡₅, at the `hconv` row — *convex* is said of `v̂` on all of `Δ(Ω)`; not taken: on
  `int(Δ(Ω))`. -/
theorem benefitsFromPersuasion_of_convexOn_of_not_concaveOn (ahat : E.EquilibriumActionRule)
    (hconv : ConvexOn ℝ (stdSimplex ℝ Ω) fun μ =>
      if h : μ ∈ stdSimplex ℝ Ω then ahat.senderUtilityAtBelief ⟨μ, h⟩ else 0)
    (hnconc : ¬ ConcaveOn ℝ (stdSimplex ℝ Ω) fun μ =>
      if h : μ ∈ stdSimplex ℝ Ω then ahat.senderUtilityAtBelief ⟨μ, h⟩ else 0) :
    ∀ (μ₀ : Ω → ℝ) (hμ₀ : μ₀ ∈ intrinsicInterior ℝ (stdSimplex ℝ Ω)),
      BenefitsFromPersuasion.{w}
        (E := { E with prior := μ₀, prior_mem_intrinsicInterior := hμ₀ })
        ⟨ahat.toFun, ahat.mem_equilibriumActions⟩ := by
  intro μ₀ hμ₀
  obtain ⟨Z, hmem, hlt⟩ :=
    aux_exists_mem_convexHull_gt_of_convexOn_of_not_concaveOn ahat hconv hnconc hμ₀
  refine (benefitsFromPersuasion_iff_concaveClosure_gt _).mpr ?_
  exact hlt.trans_le (le_csSup (aux_fibre_bddAbove _ _) hmem)

end Environment.EquilibriumActionRule

set_option linter.style.longLine false in
/-!
`KG11-27-book` — Proposition 6 as printed (printed p. 2611, Appendix C, with footnote 13 on
printed p. 2602): the printed sentences are transcribed at the entry `KG11-27-book` of
`ledger/paper-reference/KamenicaGentzkow2011.md`, and its book-literal record is that entry.
RECORD-SHAPE: NO DECLARATION — the paper defines no "concave closure" at this object type; nothing is registered under this ID.
The compiling counterexample that earns its `BOOK-ISSUE`: the Check 3 bullet of the gate-round-1
AUDIT-FINDINGS entry of `KG11-27`, `KG11-27-book` (run item B7), commit `6f15b9ab`, in
`ledger/audit-log/KamenicaGentzkow2011.md`.
-/

end Papers.KamenicaGentzkow2011
