/-
Kahneman & Tversky (1979), "Prospect Theory: An Analysis of Decision under Risk" — full
reference in `papers/README.md`. Section 3 ("Theory"), printed pp. 283–284: the objection that
`π` is the identity function, the objection from dominance to the nonlinearity of `π`, and the
direct and indirect violations of dominance (catalogue item `KT79-15`).
-/

import Papers.KahnemanTversky1979.Evaluation
import Papers.KahnemanTversky1979.EditingPhase

namespace Papers.KahnemanTversky1979

/-! ### The objection that `π` is the identity function -/

-- (Internal helper, not a book item.) The pairs of `(x, p; y, q)` when `p + q < 1`.
theorem aux_dominance_simple_pairs (x : ℝ) (p : unitInterval) (y : ℝ) (q : unitInterval)
    (hpq : (p : ℝ) + q ≤ 1) (hlt : (p : ℝ) + q < 1) :
    (Prospect.simple x p y q hpq).pairs =
      {(x, (p : ℝ)), (y, (q : ℝ)), (0, 1 - (p : ℝ) - q)} := by
  simp only [Prospect.simple, if_neg hlt.ne]

-- (Internal helper, not a book item.) `P.combine` depends only on the outcomes of `P`, listed
-- with multiplicity, and on the chance of each outcome.
theorem aux_dominance_combine_congr (P Q : Prospect ℝ)
    (h1 : P.pairs.map Prod.fst = Q.pairs.map Prod.fst) (h2 : ∀ z, P.chance z = Q.chance z) :
    P.combine = Q.combine := by
  apply Prospect.ext_pairs
  simp only [Prospect.combine, h1]
  exact Multiset.map_congr rfl fun z _ => by rw [h2]

-- (Internal helper, not a book item.) Summing `g r * v x` over the pairs `(x, r)` of a prospect
-- meets equation (1), with `π r := g r`, when `v 0 = 0`, `g 0 = 0` and `g 1 = 1`.
theorem aux_dominance_equation1_pairsSum (g v : ℝ → ℝ) (hv : v 0 = 0) (hg0 : g 0 = 0)
    (hg1 : g 1 = 1) :
    Equation1 (fun P => (P.pairs.map fun z => g z.2 * v z.1).sum) (fun r => g r) v := by
  refine ⟨hv, by simpa using hg0, by simpa using hg1, fun x p y q hpq _ => ?_⟩
  simp only [Prospect.simple]
  split_ifs <;> simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, hv, mul_zero, add_zero]

/-- **Combination makes `(x, p; x, q)` and `(x, p'; x, q')` one prospect, and equation (1) does
not force `π(p) + π(q) = π(p') + π(q')`** (catalogue item `KT79-15`).

The printed text this renders is named at one host: the entry `KT79-15` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The elections this statement makes are disclosed in full at that host.** Written out in full:
the prospects `(x, p; x, q)` and `(x, p'; x, q')`, with `p + q = p' + q' < 1`, are combined
(`Prospect.combine`, registered at the entry `KT79-08`) into one and the same prospect; and some
`V`, `π` and `v` meeting equation (1) (`Equation1`, registered at the entry `KT79-09`) have
`π(p) + π(q) ≠ π(p') + π(q')` at some such `p`, `q`, `p'`, `q'`. The readings not taken are
separated from this one by the instances written at that row. -/
theorem identityFunctionObjection_invalid :
    (∀ (x : ℝ) (p q p' q' : unitInterval) (heq : (p : ℝ) + q = p' + q') (hlt : (p' : ℝ) + q' < 1),
        (Prospect.simple x p x q (heq.trans_lt hlt).le).combine =
          (Prospect.simple x p' x q' hlt.le).combine) ∧
      ∃ (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ) (v : ℝ → ℝ), Equation1 V π v ∧
        ∃ p q p' q' : unitInterval, (p : ℝ) + q = p' + q' ∧ (p' : ℝ) + q' < 1 ∧
          π p + π q ≠ π p' + π q' := by
  refine ⟨fun x p q p' q' heq hlt => ?_, ?_⟩
  · have hlt' : (p : ℝ) + q < 1 := heq.trans_lt hlt
    apply aux_dominance_combine_congr
    · rw [aux_dominance_simple_pairs x p x q _ hlt', aux_dominance_simple_pairs x p' x q' _ hlt]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
    · intro z
      simp only [Prospect.chance]
      rw [aux_dominance_simple_pairs x p x q _ hlt', aux_dominance_simple_pairs x p' x q' _ hlt]
      simp only [Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton]
      split_ifs <;> simp <;> linarith
  · refine ⟨_, _, _, aux_dominance_equation1_pairsSum (fun s => 2 * s - s ^ 2) (fun z => z) rfl
      (by norm_num) (by norm_num), ⟨0.1, by norm_num, by norm_num⟩,
      ⟨0.2, by norm_num, by norm_num⟩, ⟨0.15, by norm_num, by norm_num⟩,
      ⟨0.15, by norm_num, by norm_num⟩, ?_, ?_, ?_⟩ <;> norm_num

/-! ### Dominance and the linearity of `π` -/

/-- **Preference obeys dominance** (catalogue item `KT79-15`), `prefers P Q` reading *`P` is
preferred to `Q`*.

The printed text this renders is named at one host: the entry `KT79-15` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `ObeysDominance` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The election this rendering makes is disclosed in full at that host.** Written out in full:
every prospect that dominates another (`Prospect.Dominates`, registered at the entry `KT79-26`)
is preferred to it. The readings not taken are separated from this one by the instances written
at that row. -/
def ObeysDominance (prefers : Prospect ℝ → Prospect ℝ → Prop) : Prop :=
  ∀ P Q : Prospect ℝ, P.Dominates Q → prefers P Q

/-- **`π` is essentially linear** (catalogue item `KT79-15`).

The printed text this renders is named at one host: the entry `KT79-15` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `EssentiallyLinear` `— (definiens) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The election this rendering makes is disclosed in full at that host.** Written out in full:
for some real `c`, `π r = c * r` at every probability `r` strictly less than `1`. The readings not
taken are separated from this one by the instances written at that row. -/
def EssentiallyLinear (π : unitInterval → ℝ) : Prop :=
  ∃ c : ℝ, ∀ r : unitInterval, (r : ℝ) < 1 → π r = c * r

-- (Internal helper, not a book item.) The probability with which `(x, p; y, q)`, `p + q < 1`,
-- yields an outcome of at least `t`.
theorem aux_dominance_tail_simple (x : ℝ) (p : unitInterval) (y : ℝ) (q : unitInterval)
    (hpq : (p : ℝ) + q ≤ 1) (hlt : (p : ℝ) + q < 1) (t : ℝ) :
    (((Prospect.simple x p y q hpq).pairs.filter fun z => t ≤ z.1).map Prod.snd).sum =
      (if t ≤ x then (p : ℝ) else 0) + (if t ≤ y then (q : ℝ) else 0) +
        (if t ≤ 0 then 1 - (p : ℝ) - q else 0) := by
  rw [aux_dominance_simple_pairs x p y q hpq hlt]
  simp only [Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton]
  split_ifs <;> simp
  ring

-- (Internal helper, not a book item.) `simple_dominates_simple` with no condition on the sign
-- of `y`.
theorem aux_dominance_simple_dominates_simple_of_lt (x y : ℝ) (p q p' q' : unitInterval)
    (hxy : x > y) (hp : p > p') (heq : (p : ℝ) + q = p' + q') (hlt : (p' : ℝ) + q' < 1) :
    (Prospect.simple x p y q (heq.trans_lt hlt).le).Dominates
      (Prospect.simple x p' y q' hlt.le) := by
  have hlt' : (p : ℝ) + q < 1 := heq.trans_lt hlt
  have hp' : (p' : ℝ) < p := hp
  refine ⟨fun t => ?_, ⟨x, ?_⟩⟩ <;>
    rw [aux_dominance_tail_simple x p y q _ hlt', aux_dominance_tail_simple x p' y q' _ hlt] <;>
    split_ifs <;> linarith

-- (Internal helper, not a book item.) The value of a simple prospect `(x, p; y, q)` with
-- `p + q < 1`, under equation (1).
theorem aux_dominance_value_simple {V : Prospect ℝ → ℝ} {π : unitInterval → ℝ} {v : ℝ → ℝ}
    (h1 : Equation1 V π v) (x : ℝ) (p : unitInterval) (y : ℝ) (q : unitInterval)
    (hpq : (p : ℝ) + q ≤ 1) (hlt : (p : ℝ) + q < 1) :
    V (Prospect.simple x p y q hpq) = π p * v x + π q * v y :=
  h1.2.2.2 x p y q hpq ((isRegularProspect_iff x p y q hpq).mpr (Or.inl hlt))

-- (Internal helper, not a book item.) No prospect dominates itself.
theorem aux_dominance_not_dominates_self (P : Prospect ℝ) : ¬ P.Dominates P :=
  fun ⟨_, _, ht⟩ => lt_irrefl _ ht

-- (Internal helper, not a book item.) Where a preference read through equation (1) obeys
-- dominance, the two cross inequalities between the differences of `π`, at every pair of
-- outcomes `b < a`.
theorem aux_dominance_cross_of_obeysDominance (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ)
    (v : ℝ → ℝ) (prefers : Prospect ℝ → Prospect ℝ → Prop) (h1 : Equation1 V π v)
    (hpref : ∀ P Q : Prospect ℝ, prefers P Q → V P > V Q) (hdom : ObeysDominance prefers)
    (p q p' q' : unitInterval) (hp : p > p') (heq : (p : ℝ) + q = p' + q')
    (hlt : (p' : ℝ) + q' < 1) (a b : ℝ) (hab : b < a) :
    (π q' - π q) * v b < (π p - π p') * v a ∧ (π p - π p') * v b < (π q' - π q) * v a := by
  have hlt' : (p : ℝ) + q < 1 := heq.trans_lt hlt
  have hp' : (p' : ℝ) < p := hp
  constructor
  · have hv := hpref _ _ (hdom _ _ (aux_dominance_simple_dominates_simple_of_lt a b p q p' q'
      hab hp heq hlt))
    rw [aux_dominance_value_simple h1 a p b q _ hlt',
      aux_dominance_value_simple h1 a p' b q' _ hlt] at hv
    linarith
  · have hq : q' > q := show (q : ℝ) < q' by linarith
    have hv := hpref _ _ (hdom _ _ (aux_dominance_simple_dominates_simple_of_lt a b q' p' q p
      hab hq (by linarith) (by linarith)))
    rw [aux_dominance_value_simple h1 a q' b p' _ (by linarith),
      aux_dominance_value_simple h1 a q b p _ (by linarith)] at hv
    linarith

-- (Internal helper, not a book item.) No `w` with `w 1 > 0` grows by a factor `m > 1` across
-- every pair of points `s < t`.
theorem aux_dominance_false_of_growth (w : ℝ → ℝ) (m : ℝ) (hm : 1 < m) (hw : 0 < w 1)
    (h : ∀ s t : ℝ, s < t → m * w s < w t) : False := by
  have key : ∀ n : ℕ, m ^ n * w 1 ≤ w (2 - 1 / ((n : ℝ) + 1)) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlt : (2 : ℝ) - 1 / ((n : ℝ) + 1) < 2 - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        exact sub_lt_sub_left (one_div_lt_one_div_of_lt hn (by linarith)) 2
      calc m ^ (n + 1) * w 1 = m * (m ^ n * w 1) := by ring
        _ ≤ m * w (2 - 1 / ((n : ℝ) + 1)) := by gcongr
        _ ≤ _ := (h _ _ hlt).le
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (w 2 / w 1) hm
  have h2 : w 2 < m ^ n * w 1 := by rwa [div_lt_iff₀ hw] at hn
  have hs : (2 : ℝ) - 1 / ((n : ℝ) + 1) < 2 := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have h3 := h _ _ hs
  have h4 := key n
  have h5 : w (2 - 1 / ((n : ℝ) + 1)) ≤ m * w (2 - 1 / ((n : ℝ) + 1)) :=
    le_mul_of_one_le_left (by nlinarith [pow_pos (zero_lt_one.trans hm) n]) hm.le
  linarith

-- (Internal helper, not a book item.) The two cross inequalities at every pair of outcomes
-- `b < a`, with `v 0 = 0`, force the two differences `A` and `B` to be equal.
theorem aux_dominance_eq_of_cross (v : ℝ → ℝ) (A B : ℝ) (hv0 : v 0 = 0)
    (hI : ∀ a b : ℝ, b < a → B * v b < A * v a)
    (hII : ∀ a b : ℝ, b < a → A * v b < B * v a) : A = B := by
  have hA : 0 < A * v 1 := by simpa [hv0] using hI 1 0 one_pos
  have hB : 0 < B * v 1 := by simpa [hv0] using hII 1 0 one_pos
  by_contra hne
  have hA0 : A ≠ 0 := left_ne_zero_of_mul hA.ne'
  have hB0 : B ≠ 0 := left_ne_zero_of_mul hB.ne'
  have hv1 : v 1 ≠ 0 := right_ne_zero_of_mul hA.ne'
  have hk : 0 < B / A := by
    rw [← mul_div_mul_right B A hv1]
    exact div_pos hB hA
  have hk' : 0 < A / B := by
    rw [← inv_div]
    exact inv_pos.mpr hk
  -- the growth factor `m := max (B / A) (A / B)`
  have hgrowI : ∀ s t : ℝ, s < t → B / A * (A * v s) < A * v t := fun s t hst => by
    rw [← mul_assoc, div_mul_cancel₀ B hA0]
    exact hI t s hst
  have hgrowII : ∀ s t : ℝ, s < t → A / B * (A * v s) < A * v t := fun s t hst => by
    calc A / B * (A * v s) < A / B * (B * v t) := mul_lt_mul_of_pos_left (hII t s hst) hk'
      _ = A * v t := by rw [← mul_assoc, div_mul_cancel₀ A hB0]
  have hm : 1 < max (B / A) (A / B) := by
    rcases lt_or_gt_of_ne (show B / A ≠ 1 from fun h => hne ((div_eq_one_iff_eq hA0).mp h).symm)
      with h | h
    · refine lt_of_lt_of_le ?_ (le_max_right _ _)
      rw [← inv_div]
      exact (one_lt_inv₀ hk).mpr h
    · exact lt_of_lt_of_le h (le_max_left _ _)
  refine aux_dominance_false_of_growth (fun s => A * v s) _ hm hA fun s t hst => ?_
  rcases max_cases (B / A) (A / B) with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]; exact hgrowI s t hst
  · rw [h]; exact hgrowII s t hst

/-- **At `x > y > 0`, `p > p'` and `p + q = p' + q' < 1`, the simple prospect `(x, p; y, q)`
dominates `(x, p'; y, q')`** (catalogue item `KT79-15`).

The printed text this renders is named at one host: the entry `KT79-15` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

Written out in full: the simple prospects (`Prospect.simple`, registered at the entry `KT79-09`)
stand in the relation `Prospect.Dominates` registered at the entry `KT79-26`, whose election is
disclosed at that entry. -/
theorem simple_dominates_simple (x y : ℝ) (p q p' q' : unitInterval) (hxy : x > y) (hy : y > 0)
    (hp : p > p') (heq : (p : ℝ) + q = p' + q') (hlt : (p' : ℝ) + q' < 1) :
    (Prospect.simple x p y q (heq.trans_lt hlt).le).Dominates
      (Prospect.simple x p' y q' hlt.le) := by
  exact aux_dominance_simple_dominates_simple_of_lt x y p q p' q' hxy hp heq hlt

/-- **Where a preference read through equation (1) obeys dominance, the inequality between the
values of `(x, p; y, q)` and `(x, p'; y, q')`, the inequality between the quotients, and the
equality of the two differences of `π` hold** (catalogue item `KT79-15`), at `x > y > 0`,
`p > p'` and `p + q = p' + q' < 1`.

The printed text this renders is named at one host: the entry `KT79-15` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The elections this statement makes are disclosed in full at that entry** — its `hpref` row,
filed under precedent key `P-81` of `ledger/book-reference/_precedents.md`, its `ObeysDominance`
`— (definiens) —` row, and this theorem's `— (conclusion) —` row. Written out in full: a
preference for `P` over `Q` gives `V Q < V P`, no converse imposed; the two printed inequalities
are both asserted, each quotient term for term; the printed limit as `y` approaches `x`, of two
quantities neither of which depends on `y`, is their equality. The readings not taken are
separated from this one by the instances written at those rows. -/
theorem weights_of_obeysDominance (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ) (v : ℝ → ℝ)
    (prefers : Prospect ℝ → Prospect ℝ → Prop) (h1 : Equation1 V π v)
    (hpref : ∀ P Q : Prospect ℝ, prefers P Q → V P > V Q) (hdom : ObeysDominance prefers)
    (x y : ℝ) (p q p' q' : unitInterval) (hxy : x > y) (hy : y > 0) (hp : p > p')
    (heq : (p : ℝ) + q = p' + q') (hlt : (p' : ℝ) + q' < 1) :
    π p * v x + π q * v y > π p' * v x + π q' * v y ∧
      (π p - π p') / (π q' - π q) > v y / v x ∧
        π p - π p' = π q' - π q := by
  have hcross := aux_dominance_cross_of_obeysDominance V π v prefers h1 hpref hdom p q p' q' hp
    heq hlt
  have hv0 : v 0 = 0 := h1.1
  have hI := (hcross x y hxy).1
  refine ⟨by linarith, ?_, aux_dominance_eq_of_cross v _ _ hv0 (fun a b hab => (hcross a b hab).1)
    (fun a b hab => (hcross a b hab).2)⟩
  have hBx : 0 < (π q' - π q) * v x := by simpa [hv0] using (hcross x 0 (hy.trans hxy)).2
  rw [gt_iff_lt, ← sub_pos, div_sub_div _ _ (left_ne_zero_of_mul hBx.ne')
    (right_ne_zero_of_mul hBx.ne')]
  exact div_pos (by linarith) hBx

-- (Internal helper, not a book item.) A function vanishing at `0`, additive and monotone on
-- `[0, 1)`, is linear there.
theorem aux_dominance_linear_of_monotone_additive (f : ℝ → ℝ) (hf0 : f 0 = 0)
    (hadd : ∀ a b : ℝ, 0 ≤ a → 0 < b → a + b < 1 → f (a + b) = f a + f b)
    (hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < 1 → f a ≤ f b) :
    ∀ r : ℝ, 0 ≤ r → r < 1 → f r = 2 * f (1 / 2) * r := by
  have hnsmul : ∀ n : ℕ, ∀ s : ℝ, 0 < s → (n : ℝ) * s < 1 → f (n * s) = n * f s := by
    intro n
    induction n with
    | zero => intro s _ _; simp [hf0]
    | succ n ih =>
      intro s hs hns
      push_cast at hns ⊢
      have hns' : (n : ℝ) * s < 1 := by nlinarith
      rw [add_mul, one_mul, hadd _ _ (by positivity) hs (by linarith), ih s hs hns']
      ring
  have hrat : ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) < 1 → f q = 2 * f (1 / 2) * q := by
    intro q hq0 hq1
    have hN : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    obtain ⟨M, hM⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.mpr (by exact_mod_cast hq0))
    have hqeq : (q : ℝ) = (M : ℝ) / q.den := by
      rw [Rat.cast_def, hM, Int.cast_natCast]
    have hs : (0 : ℝ) < 1 / (2 * q.den) := by positivity
    have hhalf : f (1 / 2) = q.den * f (1 / (2 * q.den)) := by
      have h := hnsmul q.den (1 / (2 * q.den)) hs (by field_simp; norm_num)
      rwa [show (q.den : ℝ) * (1 / (2 * q.den)) = 1 / 2 by field_simp] at h
    have hq : f q = ((2 * M : ℕ) : ℝ) * f (1 / (2 * q.den)) := by
      have hMq : ((2 * M : ℕ) : ℝ) * (1 / (2 * q.den)) = q := by
        rw [hqeq]
        push_cast
        field_simp
      have h := hnsmul (2 * M) (1 / (2 * q.den)) hs (by rw [hMq]; exact hq1)
      rwa [hMq] at h
    rw [hq, hhalf, hqeq]
    push_cast
    field_simp
  intro r hr0 hr1
  have hfr : 0 ≤ f r := hf0 ▸ hmono 0 r le_rfl hr0 hr1
  have hc : 0 ≤ 2 * f (1 / 2) := by
    have := hf0 ▸ hmono 0 (1 / 2) le_rfl (by norm_num) (by norm_num)
    linarith
  set c := 2 * f (1 / 2) with hcdef
  rcases lt_trichotomy (f r) (c * r) with hlt | heq | hgt
  · exfalso
    have hcpos : 0 < c := by
      rcases hc.lt_or_eq with h | h
      · exact h
      · rw [← h] at hlt; linarith
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show f r / c < r by rwa [div_lt_iff₀ hcpos, mul_comm])
    have hq0 : 0 ≤ (q : ℝ) := le_trans (div_nonneg hfr hcpos.le) hq1.le
    have h1 := hmono q r hq0 hq2.le hr1
    rw [hrat q hq0 (hq2.trans hr1)] at h1
    rw [div_lt_iff₀ hcpos] at hq1
    linarith
  · exact heq
  · exfalso
    rcases hc.lt_or_eq with hcpos | hc0
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
        (lt_min hr1 (show r < f r / c by rwa [lt_div_iff₀ hcpos, mul_comm]))
      have hq0 : 0 ≤ (q : ℝ) := hr0.trans hq1.le
      have h1 := hmono r q hr0 hq1.le (lt_of_lt_of_le hq2 (min_le_left _ _))
      rw [hrat q hq0 (lt_of_lt_of_le hq2 (min_le_left _ _))] at h1
      have h2 : (q : ℝ) < f r / c := lt_of_lt_of_le hq2 (min_le_right _ _)
      rw [lt_div_iff₀ hcpos] at h2
      linarith
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hr1
      have hq0 : 0 ≤ (q : ℝ) := hr0.trans hq1.le
      have h1 := hmono r q hr0 hq1.le hq2
      rw [hrat q hq0 hq2, ← hc0] at h1
      rw [← hc0] at hgt
      linarith

-- (Internal helper, not a book item.) Where a preference read through equation (1) obeys
-- dominance, `π` is essentially linear.
theorem aux_dominance_essentiallyLinear_of_obeysDominance (V : Prospect ℝ → ℝ)
    (π : unitInterval → ℝ) (v : ℝ → ℝ) (prefers : Prospect ℝ → Prospect ℝ → Prop)
    (h1 : Equation1 V π v) (hpref : ∀ P Q : Prospect ℝ, prefers P Q → V P > V Q)
    (hdom : ObeysDominance prefers) : EssentiallyLinear π := by
  have hcross := aux_dominance_cross_of_obeysDominance V π v prefers h1 hpref hdom
  have hv0 : v 0 = 0 := h1.1
  have hπ0 : π 0 = 0 := h1.2.1
  set P : ℝ → unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one with hPdef
  have hP : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ((P r : unitInterval) : ℝ) = r := fun r h0 h1 => by
    rw [hPdef, Set.projIcc_of_mem _ ⟨h0, h1⟩]
  have hP0 : P 0 = 0 := Subtype.ext (hP 0 le_rfl zero_le_one)
  -- additivity of `π` and the sign of its increments, read off the cross inequalities
  have key : ∀ a h : ℝ, 0 ≤ a → 0 < h → a + h < 1 →
      π (P (a + h)) - π (P a) = π (P h) ∧ 0 < (π (P (a + h)) - π (P a)) * v 1 := by
    intro a h ha hh hah
    have hc := hcross (P (a + h)) 0 (P a) (P h)
      (show ((P a : unitInterval) : ℝ) < P (a + h) by
        rw [hP a ha (by linarith), hP (a + h) (by linarith) hah.le]; linarith)
      (by rw [hP a ha (by linarith), hP (a + h) (by linarith) hah.le, hP h hh.le (by linarith)]
          simp)
      (by rw [hP a ha (by linarith), hP h hh.le (by linarith)]; exact hah)
    rw [hπ0, sub_zero] at hc
    refine ⟨aux_dominance_eq_of_cross v _ _ hv0 (fun a b hab => (hc a b hab).1)
      (fun a b hab => (hc a b hab).2), ?_⟩
    simpa [hv0] using (hc 1 0 one_pos).1
  have hv1 : v 1 ≠ 0 := by
    have := (key 0 (1 / 2) le_rfl (by norm_num) (by norm_num)).2
    exact right_ne_zero_of_mul this.ne'
  -- the kernel, applied to `f r := v 1 * π (P r)`
  have hlin := aux_dominance_linear_of_monotone_additive (fun r => v 1 * π (P r))
    (by simp only [hP0, hπ0, mul_zero])
    (fun a b ha hb hab => by
      rw [← (key a b ha hb hab).1]
      ring)
    (fun a b ha hab hb1 => by
      rcases hab.lt_or_eq with hlt | rfl
      · have := (key a (b - a) ha (by linarith) (by linarith)).2
        rw [add_sub_cancel] at this
        nlinarith
      · exact le_rfl)
  refine ⟨2 * (v 1 * π (P (1 / 2))) / v 1, fun r hr => ?_⟩
  have h := hlin r (unitInterval.nonneg r) hr
  rw [show P r = r from Set.projIcc_val _ r] at h
  apply mul_left_cancel₀ hv1
  rw [h]
  field_simp

/-- **`π` is essentially linear, or the preference does not obey dominance** (catalogue item
`KT79-15`).

The printed text this renders is named at one host: the entry `KT79-15` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The elections this statement makes are disclosed in full at that entry** — its `hpref` row,
filed under precedent key `P-81` of `ledger/book-reference/_precedents.md`, and its
`ObeysDominance` and `EssentiallyLinear` `— (definiens) —` rows. Written out in full: a
preference for `P` over `Q` gives `V Q < V P`, no converse imposed; a violation of dominance is
the preference not obeying dominance (`ObeysDominance`). The readings not taken are separated
from this one by the instances written at those rows. -/
theorem essentiallyLinear_or_not_obeysDominance (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ)
    (v : ℝ → ℝ) (prefers : Prospect ℝ → Prospect ℝ → Prop) (h1 : Equation1 V π v)
    (hpref : ∀ P Q : Prospect ℝ, prefers P Q → V P > V Q) :
    EssentiallyLinear π ∨ ¬ ObeysDominance prefers := by
  by_cases hdom : ObeysDominance prefers
  · exact Or.inl (aux_dominance_essentiallyLinear_of_obeysDominance V π v prefers h1 hpref hdom)
  · exact Or.inr hdom

/-! ### Direct and indirect violations of dominance -/

/-- **A prospect chosen once the dominated offered prospects are eliminated is dominated by no
offered prospect** (catalogue item `KT79-15`).

The printed text this renders is named at one host: the entry `KT79-15` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The elections this statement makes are disclosed in full at that host.** Written out in full:
the prospect `c` of highest value (`IsProspectOfHighestValue`, registered at the entry `KT79-09`)
among the offered prospects `S` left once the dominated ones are rejected (`rejectDominated`,
registered at the entry `KT79-08`, with the relation `Prospect.Dominates` registered at the entry
`KT79-26`) is dominated by no offered prospect. The readings not taken are separated from this
one by the instances written at that row. -/
theorem not_dominated_of_isProspectOfHighestValue_rejectDominated (V : Prospect ℝ → ℝ)
    (π : unitInterval → ℝ) (v : ℝ → ℝ) (h1 : Equation1 V π v) (S : Set (Prospect ℝ))
    (c : Prospect ℝ) (hc : IsProspectOfHighestValue V (rejectDominated Prospect.Dominates S) c) :
    ∀ Q ∈ S, ¬ Q.Dominates c := by
  intro Q hQ hQc
  by_cases hQeq : Q = c
  · subst hQeq
    exact aux_dominance_not_dominates_self Q hQc
  · exact hc.1.2 ⟨Q, hQ, hQeq, hQc⟩

/-- **Some model of equation (1) has prospects `A`, `B`, `C`, with `A` chosen over `B` and `B`
over `C` once the dominated prospects are eliminated, and `C` dominating `A`** (catalogue item
`KT79-15`).

The printed text this renders is named at one host: the entry `KT79-15` of
`ledger/paper-reference/KahnemanTversky1979.md`, this theorem's `— (conclusion) —` row
(CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The elections this statement makes are disclosed in full at that host.** Written out in full:
some `V`, `π` and `v` meeting equation (1) (`Equation1`, registered at the entry `KT79-09`) and
some prospects `A`, `B`, `C` have `A` the prospect of highest value (`IsProspectOfHighestValue`)
among the offered pair `{A, B}` left once the dominated ones are rejected (`rejectDominated`, with
the relation `Prospect.Dominates` registered at the entry `KT79-26`), `B` the prospect of highest
value among `{B, C}` left likewise, and `C` dominating `A`. The readings not taken are separated
from this one by the instances written at that row. -/
theorem exists_indirectViolationOfDominance :
    ∃ (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ) (v : ℝ → ℝ), Equation1 V π v ∧
      ∃ A B C : Prospect ℝ,
        IsProspectOfHighestValue V (rejectDominated Prospect.Dominates {A, B}) A ∧
          IsProspectOfHighestValue V (rejectDominated Prospect.Dominates {B, C}) B ∧
            C.Dominates A := by
  refine ⟨_, _, _, aux_dominance_equation1_pairsSum (fun s => 2 * s - s ^ 2) (fun z => z) rfl
    (by norm_num) (by norm_num),
    Prospect.simple 100 ⟨0.4, by norm_num, by norm_num⟩ 99 ⟨0.1, by norm_num, by norm_num⟩
      (by norm_num),
    Prospect.simple 80 1 0 0 (by norm_num),
    Prospect.simple 100 ⟨0.5, by norm_num, by norm_num⟩ 99 0 (by norm_num), ?_, ?_, ?_⟩
  · refine ⟨⟨Or.inl rfl, ?_⟩, ?_⟩
    · rintro ⟨Q, hQ, hQA, hd⟩
      rcases hQ with rfl | rfl
      · exact hQA rfl
      · have := hd.1 90
        rw [aux_dominance_tail_simple 100 _ 99 _ _ (by norm_num)] at this
        norm_num [Prospect.simple, Multiset.insert_eq_cons, Multiset.filter_cons,
          Multiset.filter_singleton] at this
    · rintro P ⟨hP, -⟩ hPA
      rcases hP with rfl | rfl
      · exact absurd rfl hPA
      · norm_num [Prospect.simple]
  · refine ⟨⟨Or.inl rfl, ?_⟩, ?_⟩
    · rintro ⟨Q, hQ, hQB, hd⟩
      rcases hQ with rfl | rfl
      · exact hQB rfl
      · have := hd.1 50
        rw [aux_dominance_tail_simple 100 _ 99 0 _ (by norm_num)] at this
        norm_num [Prospect.simple, Multiset.insert_eq_cons, Multiset.filter_cons,
          Multiset.filter_singleton] at this
    · rintro P ⟨hP, -⟩ hPB
      rcases hP with rfl | rfl
      · exact absurd rfl hPB
      · norm_num [Prospect.simple]
  · exact simple_dominates_simple 100 99 _ 0 _ _ (by norm_num) (by norm_num)
      (show ((0.4 : ℝ)) < 0.5 by norm_num) (by norm_num) (by norm_num)

end Papers.KahnemanTversky1979
