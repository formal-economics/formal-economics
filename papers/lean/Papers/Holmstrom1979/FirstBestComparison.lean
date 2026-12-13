/-
Holmström (1979), §2 "Optimal sharing rules when the payoff alone is observed": *Corollary 1.*

Bengt Holmström, "Moral Hazard and Observability," *The Bell Journal of Economics* 10(1),
Spring 1979, pp. 74–91: *Corollary 1.*, printed p. 78, display (9); *Proof of corollary 1*,
Appendix, printed p. 90. Full reference: `papers/README.md`.

Faithfulness record: entry `H79-C1` in `ledger/paper-reference/Holmstrom1979.md`, paired with
the declaration-free record `H79-C1-book` in the same file.
-/
import Papers.Holmstrom1979.SharingRule

open MeasureTheory Set

namespace Papers.Holmstrom1979

namespace Model

variable (M : Model)

-- (Internal helper, not a book item.)
lemma aux_char_lt {m : ℝ → ℝ} {c e sx σx r lam : ℝ}
    (hmono : StrictMonoOn m (Icc c e)) (hcont : c < e → ContinuousOn m (Icc c e))
    (hsx : sx ∈ Icc c e) (hσx : σx ∈ Icc c e) (hσ : m σx = lam) (hr : r < lam)
    (hcσ : c < σx) (h1 : (∃ t ∈ Icc c e, m t = r) → m sx = r)
    (h2 : (∀ t ∈ Icc c e, r < m t) → sx = c) : sx < σx := by
  refine lt_of_le_of_ne (aux_char_le hmono hcont hsx hσx hσ hr.le h1 h2) fun heq => ?_
  by_cases hex : ∃ t ∈ Icc c e, m t = r
  · have h := h1 hex
    rw [heq, hσ] at h
    exact absurd h hr.ne'
  · push Not at hex
    have hall : ∀ t ∈ Icc c e, r < m t := fun t ht =>
      isPreconnected_Icc.lt_of_ne (hcont (hcσ.trans_le hσx.2)) hex
        ⟨σx, hσx, by rw [hσ]; exact hr⟩ ht
    have := h2 hall
    linarith

/-- **Holmström (1979), *Corollary 1.* (printed p. 78, display (9)) — our corrected self-set
target `H79-C1`**, paired with the declaration-free record of the printed sentence, `H79-C1-book`.

The conditions this statement adds to the printed setting, stated openly: `hσ` (at every outcome
`x` of `X`, `σ x ∈ [c, d + x]` and `mrs x (σ x) = λ`), `hσc` (`c < σ x` at almost every outcome
of `X`), `hG` (`PrincipalMarginalUtilityPos`) and `hreg` (`DiffUnderIntegralAt`), each classified
at its row of `H79-C1`, where `hmrs` (`MrsStrictMono`) is classified too. -/
theorem secondBest_ge_firstBest_of_fa_nonneg_and_lt_of_fa_neg (hM : M.Standing) (s : ℝ → ℝ)
    (a lam mu : ℝ) (hsb : M.IsSecondBest s a) (h7 : M.Char7 s a lam mu)
    (h8 : M.Adjoint8 s a mu) (h6 : M.FOC6 s a) (_hP1 : M.MarginalDisutilityPos)
    (hP2 : M.FaNonpos) (hP3 : M.FaNegSomewhere) (hmrs : M.MrsStrictMono) (σ : ℝ → ℝ)
    (hσ : ∀ x ∈ M.X, σ x ∈ Icc M.c (M.d + x) ∧ M.mrs x (σ x) = lam)
    (hσc : ∀ᵐ x ∂(volume.restrict M.X), x ∈ M.X → M.c < σ x)
    (hG : M.PrincipalMarginalUtilityPos) (hreg : M.DiffUnderIntegralAt s a) :
    (∀ᵐ x ∂(volume.restrict M.X), x ∈ M.X → 0 ≤ M.fa x a → σ x ≤ s x) ∧
      (∀ᵐ x ∂(volume.restrict M.X), x ∈ M.X → M.fa x a < 0 → s x < σ x) := by
  have ha : a ∈ M.A := hsb.1.2.2.2.1
  have hmu : 0 < mu := aux_mu_pos M hM hsb.1 h7 h8 h6 hP2 hP3 hmrs
    (fun x hx => ⟨σ x, (hσ x hx).1, (hσ x hx).2⟩) hG hreg
  constructor
  · filter_upwards [h7] with x h7x hx hfa
    have hr : lam ≤ M.rhs7 a lam mu x :=
      le_add_of_nonneg_right (mul_nonneg hmu.le (div_nonneg hfa ((hM.density a ha).1 x hx)))
    exact aux_char_ge (hmrs x hx) (aux_mrs_continuousOn M hM hmrs hG hx) (hsb.1.1.1 x hx)
      (hσ x hx).1 (hσ x hx).2 hr h7x.1 h7x.2.2
  · filter_upwards [h7, hσc, hM.support a ha] with x h7x hσcx hfx hx hfa
    have hr : M.rhs7 a lam mu x < lam :=
      add_lt_of_neg_right lam (mul_neg_of_pos_of_neg hmu (div_neg_of_neg_of_pos hfa hfx))
    exact aux_char_lt (hmrs x hx) (aux_mrs_continuousOn M hM hmrs hG hx) (hsb.1.1.1 x hx)
      (hσ x hx).1 (hσ x hx).2 hr (hσcx hx) h7x.1 h7x.2.1

set_option linter.style.longLine false in
/-!
### The printed sentence of *Corollary 1.* — the record `H79-C1-book`

RECORD-SHAPE: NO DECLARATION — the paper defines no "first-best solution" at this object type; nothing is registered under this ID.

The printed sentence is transcribed, with its page, in the ledger entry `H79-C1-book`
(`ledger/paper-reference/Holmstrom1979.md`).
`secondBest_ge_firstBest_of_fa_nonneg_and_lt_of_fa_neg` above is the corrected self-set target
`H79-C1` paired with that record.

The record's audit-log provenance: the entry *2026-10-04 — AUDIT-FINDINGS of `H79-C1`* at commit
`900f675f` and the entry *2026-10-06 — AUDIT-VERDICT of `H79-C1`* at commit `ad7c7cfe`, both of
the tracked slice `ledger/audit-log/Holmstrom1979.md`.
-/

end Model

end Papers.Holmstrom1979
