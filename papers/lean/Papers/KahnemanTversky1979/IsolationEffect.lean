/-
Kahneman & Tversky (1979), "Prospect Theory: An Analysis of Decision under Risk" — full
reference in `papers/README.md`. Section 2 ("Critique"), subsection *The Isolation Effect*,
printed p. 273: Problems 11 and 12, and what the paper states of them, and of a wealth of
`100000`, under utility theory (catalogue item `KT79-07`).
-/

import Papers.KahnemanTversky1979.AssetIntegration
import Papers.KahnemanTversky1979.RiskAversion
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.NormNum

namespace Papers.KahnemanTversky1979

/-- (Internal helper, not a book item.) **A prospect of `ℝ` integrated with `a`, then with `b`, is
that prospect integrated with `b + a`.** -/
theorem Prospect.integrate_integrate (P : Prospect ℝ) (a b : ℝ) :
    (P.integrate a).integrate b = P.integrate (b + a) := by
  simp only [Prospect.integrate, Multiset.map_map, Function.comp_def, add_assoc]

/-- (Internal helper, not a book item.) **`Prospect.sure x` integrated with `w` is
`Prospect.sure (w + x)`.** -/
theorem Prospect.integrate_sure (x w : ℝ) :
    (Prospect.sure x).integrate w = Prospect.sure (w + x) :=
  rfl

/-- (Internal helper, not a book item.) **If `RiskAversion u`, then `u` is strictly concave on
`ℝ`.** -/
theorem aux_strictConcaveOn_of_riskAversion (u : ℝ → ℝ) (hra : RiskAversion u) :
    StrictConcaveOn ℝ Set.univ u :=
  strictConcaveOn_univ_of_deriv2_neg hra.2.1.continuous hra.2.2.2

/-! ### The printed problems 11 and 12, the display's prospect and the gamble

The printed text these declarations render is transcribed at one host: the entry `KT79-07` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `— (definiens) —` rows of these
declarations (CLAUDE.md §2.10, the durable-prose contract, rule 1). -/

/-- **Problem 11's prospect `A`** (catalogue item `KT79-07`).

**The election this rendering makes is disclosed in full at the entry `KT79-07` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Problem11.A` `— (definiens) —` row**, filed
under precedent key `P-51` of `ledger/book-reference/_precedents.md`. Written out in full: the
outcomes and amounts of money of this passage are typed `ℝ`, amounts of money. The readings not
taken — `ℕ`, an arbitrary outcome type, and tenet (ii)'s final states — are separated from this
one at that row. -/
def Problem11.A : Prospect ℝ := Prospect.withNull 1000 0.5 (by norm_num) (by norm_num)

/-- **Problem 11's prospect `B`** (catalogue item `KT79-07`). -/
def Problem11.B : Prospect ℝ := Prospect.sure 500

/-- **Problem 11's bonus** (catalogue item `KT79-07`). -/
def Problem11.bonus : ℝ := 1000

/-- **Problem 12's prospect `C`** (catalogue item `KT79-07`). -/
def Problem12.C : Prospect ℝ := Prospect.withNull (-1000) 0.5 (by norm_num) (by norm_num)

/-- **Problem 12's prospect `D`** (catalogue item `KT79-07`). -/
def Problem12.D : Prospect ℝ := Prospect.sure (-500)

/-- **Problem 12's bonus** (catalogue item `KT79-07`). -/
def Problem12.bonus : ℝ := 2000

/-- **The prospect the printed display on Problems 11 and 12 sets equal to `A` and to `C`**
(catalogue item `KT79-07`). -/
def Problems11And12.finalStatesAC : Prospect ℝ where
  pairs := {(2000, 0.5), (1000, 0.5)}
  prob_nonneg := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro q (rfl | rfl) <;> norm_num
  sum_prob := by norm_num

/-- **The gamble of the printed example on a wealth of `100000`** (catalogue item `KT79-07`). -/
def gamble95000or105000 : Prospect ℝ where
  pairs := {(95000, 0.5), (105000, 0.5)}
  prob_nonneg := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro q (rfl | rfl) <;> norm_num
  sum_prob := by norm_num

/-! ### What the paper states of Problems 11 and 12, and of a wealth of `100000` -/

/-- **Problems 11 and 12, viewed in terms of final states, are identical** (catalogue item
`KT79-07`).

The printed text this renders is named at one host: the entry `KT79-07` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row, which
discloses in full the readings this statement takes (CLAUDE.md §2.10, the durable-prose contract,
rule 1).

**The readings this statement takes, written out in full:** an option viewed in terms of final
states is the option integrated, by `Prospect.integrate`, with what one owns plus the problem's
bonus; *identical* is equality of prospects, `A` with `C` and `B` with `D`, at every holding `w`;
and the printed display is rendered at the bonus alone, no holding counted. The reading not
taken — the display with a holding counted — is separated from this one at that row. -/
theorem problems11And12_finalStates :
    (∀ w : ℝ, Problem11.A.integrate (w + Problem11.bonus) =
        Problem12.C.integrate (w + Problem12.bonus) ∧
      Problem11.B.integrate (w + Problem11.bonus) =
        Problem12.D.integrate (w + Problem12.bonus)) ∧
    Problem11.A.integrate Problem11.bonus = Problems11And12.finalStatesAC ∧
    Problems11And12.finalStatesAC = Problem12.C.integrate Problem12.bonus ∧
    Problem11.B.integrate Problem11.bonus = Prospect.sure (1500 : ℝ) ∧
    Prospect.sure (1500 : ℝ) = Problem12.D.integrate Problem12.bonus := by
  have hA : Problem11.A.integrate Problem11.bonus = Problems11And12.finalStatesAC := by
    simp only [Problem11.A, Problem11.bonus, Problems11And12.finalStatesAC, Prospect.withNull,
      Prospect.integrate, Prospect.mk.injEq, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton]
    norm_num
  have hC : Problems11And12.finalStatesAC = Problem12.C.integrate Problem12.bonus := by
    simp only [Problem12.C, Problem12.bonus, Problems11And12.finalStatesAC, Prospect.withNull,
      Prospect.integrate, Prospect.mk.injEq, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton]
    norm_num
    exact Multiset.cons_swap _ _ _
  have hB : Problem11.B.integrate Problem11.bonus = Prospect.sure (1500 : ℝ) := by
    rw [Problem11.B, Prospect.integrate_sure, Problem11.bonus]
    norm_num
  have hD : Prospect.sure (1500 : ℝ) = Problem12.D.integrate Problem12.bonus := by
    rw [Problem12.D, Prospect.integrate_sure, Problem12.bonus]
    norm_num
  refine ⟨fun w => ⟨?_, ?_⟩, hA, hC, hB, hD⟩
  · rw [← Prospect.integrate_integrate Problem11.A Problem11.bonus w,
      ← Prospect.integrate_integrate Problem12.C Problem12.bonus w, hA, hC]
  · rw [← Prospect.integrate_integrate Problem11.B Problem11.bonus w,
      ← Prospect.integrate_integrate Problem12.D Problem12.bonus w, hB, hD]

/-- **Problem 12 is obtained from Problem 11 by adding `1000` to the bonus and subtracting `1000`
from every outcome** (catalogue item `KT79-07`).

The printed text this renders is named at one host: the entry `KT79-07` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row, which
discloses in full the reading this statement takes (CLAUDE.md §2.10, the durable-prose contract,
rule 1).

**The reading this statement takes, written out in full:** the printed subtraction acts on every
pair of each prospect, the null outcome `0` of the notation `(x, p)` included, each probability
kept, `A` giving `C` and `B` giving `D`. The reading not taken — the subtraction from the printed
outcome alone — is separated from this one at that row. -/
theorem problem12_obtained_from_problem11 :
    Problem12.bonus = Problem11.bonus + 1000 ∧
    Problem12.C.pairs = Problem11.A.pairs.map (fun q => (q.1 - 1000, q.2)) ∧
    Problem12.D.pairs = Problem11.B.pairs.map (fun q => (q.1 - 1000, q.2)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Problem11.bonus, Problem12.bonus]
    norm_num
  · simp only [Problem11.A, Problem12.C, Prospect.withNull, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.map_singleton]
    norm_num
    exact Multiset.cons_swap _ _ _
  · simp only [Problem11.B, Problem12.D, Prospect.sure, Multiset.map_singleton]
    norm_num

/-- **The pattern of Problems 11 and 12 is not that of utility theory, whatever one owns**
(catalogue item `KT79-07`).

The printed text this renders is named at one host: the entry `KT79-07` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row, which
discloses in full the readings this statement takes (CLAUDE.md §2.10, the durable-prose contract,
rule 1).

**The readings this statement takes, written out in full:** utility theory carries tenet (ii) with
tenet (i), so one who owns `w` and has been given a problem's bonus currently owns `w` plus that
bonus, and chooses between the problem's options integrated with that amount; and the claim is
made of one person, with one utility and one holding, facing both problems. The readings not
taken — tenet (i) alone, the person choosing between the options as printed, and two persons, one
for each problem — are separated from these at that row.

**Its scope, utility theory, is disclosed in full at the entry `KT79-07`, its `hpref` row**,
filed under precedent key `P-53` of `ledger/book-reference/_precedents.md`. Written out in full:
tenet (i), `_hU`, with the link `hpref` — at every amount `v` he currently owns, the person prefers
`P` to `Q` exactly when `U P > U Q`. The readings not taken — a weak link and a one-way link — are
separated from this one at that row. -/
theorem problem11_problem12_not_expectedUtility (prefers : ℝ → Prospect ℝ → Prospect ℝ → Prop)
    (U : Prospect ℝ → ℝ) (u : ℝ → ℝ) (_hU : Expectation U u)
    (hpref : ∀ (v : ℝ) (P Q : Prospect ℝ), prefers v P Q ↔ U P > U Q) (w : ℝ) :
    ¬ (prefers (w + Problem11.bonus) (Problem11.B.integrate (w + Problem11.bonus))
          (Problem11.A.integrate (w + Problem11.bonus)) ∧
      prefers (w + Problem12.bonus) (Problem12.C.integrate (w + Problem12.bonus))
          (Problem12.D.integrate (w + Problem12.bonus))) := by
  rintro ⟨h11, h12⟩
  obtain ⟨hAC, hBD⟩ := problems11And12_finalStates.1 w
  rw [hpref, hAC, hBD] at h11
  rw [hpref] at h12
  exact lt_asymm h11 h12

/-- **Utility theory assigns a wealth of `100000` the utility `u 100000`, whether it is reached
from `95000` or from `105000`** (catalogue item `KT79-07`).

The printed text this renders is named at one host: the entry `KT79-07` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row (CLAUDE.md
§2.10, the durable-prose contract, rule 1). Its scope is tenet (i), `hU`, the `hU` row of that
entry. -/
theorem utility_of_wealth_regardless_of_priorWealth (U : Prospect ℝ → ℝ) (u : ℝ → ℝ)
    (hU : Expectation U u) :
    U ((Prospect.sure ((100000 : ℝ) - 95000)).integrate (95000 : ℝ)) = u 100000 ∧
    U ((Prospect.sure ((100000 : ℝ) - 105000)).integrate (105000 : ℝ)) = u 100000 := by
  refine ⟨?_, ?_⟩
  · rw [hU, Prospect.integrate_sure, Prospect.expectedUtility_sure]
    norm_num
  · rw [hU, Prospect.integrate_sure, Prospect.expectedUtility_sure]
    norm_num

/-- **Under utility theory the choice between a sure wealth of `100000` and the gamble is the
same whether one owns `95000` or `105000`** (catalogue item `KT79-07`).

The printed text this renders is named at one host: the entry `KT79-07` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row (CLAUDE.md
§2.10, the durable-prose contract, rule 1).

**Its scope, utility theory, is disclosed in full at the entry `KT79-07`, its `hpref` row**,
filed under precedent key `P-53` of `ledger/book-reference/_precedents.md`. Written out in full:
tenet (i), `_hU`, with the link `hpref` — at every amount `v` he currently owns, the person prefers
`P` to `Q` exactly when `U P > U Q`. The readings not taken — a weak link and a one-way link — are
separated from this one at that row. -/
theorem choice_independent_of_currentWealth (prefers : ℝ → Prospect ℝ → Prospect ℝ → Prop)
    (U : Prospect ℝ → ℝ) (u : ℝ → ℝ) (_hU : Expectation U u)
    (hpref : ∀ (v : ℝ) (P Q : Prospect ℝ), prefers v P Q ↔ U P > U Q) :
    (prefers 95000 (Prospect.sure 100000) gamble95000or105000 ↔
      prefers 105000 (Prospect.sure 100000) gamble95000or105000) ∧
    (prefers 95000 gamble95000or105000 (Prospect.sure 100000) ↔
      prefers 105000 gamble95000or105000 (Prospect.sure 100000)) := by
  exact ⟨(hpref _ _ _).trans (hpref _ _ _).symm, (hpref _ _ _).trans (hpref _ _ _).symm⟩

/-- **With tenet (iii), a sure wealth of `100000` is preferred to the gamble at every amount one
owns** (catalogue item `KT79-07`).

The printed text this renders is named at one host: the entry `KT79-07` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row, which
discloses in full the reading this statement takes (CLAUDE.md §2.10, the durable-prose contract,
rule 1).

**The reading this statement takes, written out in full:** the printed *always* is every amount
`v` the person may currently own. The reading not taken — the two amounts `95000` and `105000`
alone — is separated from this one at that row.

**The election this statement makes is disclosed in full at the entry `KT79-07`, its `hra` row**,
filed under precedent key `P-29` of `ledger/book-reference/_precedents.md`. Written out in full:
the printed *risk aversion* is tenet (iii), `RiskAversion u`, not the risk-averse person. The
reading not taken is separated from this one at that row.

**Its scope, utility theory, is disclosed in full at the entry `KT79-07`, its `hpref` row**,
filed under precedent key `P-53` of `ledger/book-reference/_precedents.md`. Written out in full:
tenet (i), `hU`, with the link `hpref` — at every amount `v` he currently owns, the person prefers
`P` to `Q` exactly when `U P > U Q`. The readings not taken — a weak link and a one-way link — are
separated from this one at that row. -/
theorem sure_preferred_to_gamble_of_riskAversion (prefers : ℝ → Prospect ℝ → Prospect ℝ → Prop)
    (U : Prospect ℝ → ℝ) (u : ℝ → ℝ) (hU : Expectation U u)
    (hpref : ∀ (v : ℝ) (P Q : Prospect ℝ), prefers v P Q ↔ U P > U Q) (hra : RiskAversion u) :
    ∀ v : ℝ, prefers v (Prospect.sure 100000) gamble95000or105000 := by
  have hG : gamble95000or105000 =
      Prospect.twoPoint 95000 105000 0.5 0.5 (by norm_num) (by norm_num) (by norm_num) :=
    rfl
  have hR : gamble95000or105000.IsRisky := by
    rw [hG]
    exact Prospect.twoPoint_isRisky (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hEV : gamble95000or105000.expectedValue = 100000 := by
    rw [hG, Prospect.twoPoint_expectedValue]
    norm_num
  have h := aux_expectedUtility_lt_of_strictConcaveOn u
    (aux_strictConcaveOn_of_riskAversion u hra) gamble95000or105000 hR
  rw [hEV] at h
  intro v
  rw [hpref, hU, hU, Prospect.expectedUtility_sure]
  exact h

end Papers.KahnemanTversky1979
