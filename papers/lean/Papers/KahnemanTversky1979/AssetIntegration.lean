/-
Kahneman & Tversky (1979), "Prospect Theory: An Analysis of Decision under Risk" — full
reference in `papers/README.md`. Section 2 ("Critique"), printed p. 264: tenet (ii) of
expected utility theory, *Asset Integration* (catalogue item `KT79-03`).
-/

import Papers.KahnemanTversky1979.Prospects

namespace Papers.KahnemanTversky1979

variable {W X : Type*} [HAdd W X W]

/-- **The prospect `P` integrated with the asset position `w`** (catalogue item `KT79-03`).

The printed list this renders — the argument of `U` in the display of tenet (ii) — is
transcribed at one host: the entry `KT79-03` of `ledger/paper-reference/KahnemanTversky1979.md`,
its `AssetIntegration` `— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract,
rule 1). -/
def Prospect.integrate (P : Prospect X) (w : W) : Prospect W where
  pairs := P.pairs.map fun q => (w + q.1, q.2)
  prob_nonneg := by
    simp only [Multiset.mem_map]
    rintro _ ⟨q, hq, rfl⟩
    exact P.prob_nonneg q hq
  sum_prob := by
    rw [Multiset.map_map]
    exact P.sum_prob

/-- **Tenet (ii) of expected utility theory, *Asset Integration*** (catalogue item `KT79-03`).

The printed tenet this renders — its display and the two sentences glossing it — is
transcribed at one host: the entry `KT79-03` of `ledger/paper-reference/KahnemanTversky1979.md`,
its `AssetIntegration` `— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract,
rule 1). -/
def AssetIntegration (acceptable : Prospect X → W → Prop) (U : Prospect W → ℝ) (u : W → ℝ) :
    Prop :=
  ∀ (P : Prospect X) (w : W), acceptable P w ↔ U (P.integrate w) > u w

end Papers.KahnemanTversky1979
