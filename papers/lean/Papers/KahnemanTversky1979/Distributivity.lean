/-
Kahneman & Tversky (1979), "Prospect Theory: An Analysis of Decision under Risk" — full
reference in `papers/README.md`. Appendix, printed p. 290: the distributivity axiom; and the
bilinear representation of equation (1), printed pp. 276 and 290 (catalogue item `KT79-24`).
-/

import Papers.KahnemanTversky1979.Representations
import Papers.KahnemanTversky1979.Dominance
import Papers.KahnemanTversky1979.AdditiveScale

namespace Papers.KahnemanTversky1979.Appendix

/-! ### The distributivity axiom -/

/-- **The distributivity axiom**, of a preference relation `pref` between prospects (catalogue
item `KT79-24`).

The printed text this renders is transcribed at one host: the entry `KT79-24` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Appendix.Distributivity`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The elections this rendering makes are disclosed in full at that host.** Written out in full:
`(z, p)` is `Prospect.withNull z p`, the prospect `(z, p; 0, 1 − p)`; and the axiom is asserted
at every `x`, `y`, `z`, `p`, `q` at which `(x, p; y, p)` and `(x, q; y, q)` are prospects of the
set of `IsDomainProspect`. The readings not taken are separated from
this one by the instances written at that row. -/
def Distributivity (pref : Prospect ℝ → Prospect ℝ → Prop) : Prop :=
  ∀ (x y z : ℝ) (p q : unitInterval) (hp : IsDomainProspect x p y p)
    (hq : IsDomainProspect x q y q),
    (AntisymmRel pref (Prospect.simple x p y p hp.2.le) (Prospect.withNull z p p.2.1 p.2.2) ↔
      AntisymmRel pref (Prospect.simple x q y q hq.2.le) (Prospect.withNull z q q.2.1 q.2.2))

/-! ### The bilinear representation -/

/-- **`V`, `π` and `v` satisfy equation (1), and the scale `V` preserves the preference order
`pref`** (catalogue item `KT79-24`).

The printed text this renders is transcribed at one host: the entry `KT79-24` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Appendix.IsBilinearRepresentation`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The election this rendering makes is disclosed in full at that host.** Written out in full:
`Equation1 V π v` holds; and at every two prospects `P` and `Q`, each a prospect of the set of
`IsDomainProspect` or a prospect `(z, r)` (`Prospect.withNull z r`), `pref P Q` holds exactly
when `V Q ≤ V P`. The readings not taken are separated from this one by the instances written at
that row. -/
def IsBilinearRepresentation (pref : Prospect ℝ → Prospect ℝ → Prop) (V : Prospect ℝ → ℝ)
    (π : unitInterval → ℝ) (v : ℝ → ℝ) : Prop :=
  Equation1 V π v ∧
    ∀ P Q : Prospect ℝ,
      ((∃ (x : ℝ) (p : unitInterval) (y : ℝ) (q : unitInterval) (h : IsDomainProspect x p y q),
          P = Prospect.simple x p y q h.2.le) ∨
        ∃ (z : ℝ) (r : unitInterval), P = Prospect.withNull z r r.2.1 r.2.2) →
      ((∃ (x : ℝ) (p : unitInterval) (y : ℝ) (q : unitInterval) (h : IsDomainProspect x p y q),
          Q = Prospect.simple x p y q h.2.le) ∨
        ∃ (z : ℝ) (r : unitInterval), Q = Prospect.withNull z r r.2.1 r.2.2) →
      (pref P Q ↔ V Q ≤ V P)

/-- **A unique `π` and a ratio-scale `v`**, among the bilinear representations of the preference
order `pref` (catalogue item `KT79-24`).

The printed text this renders is named at one host: the entry `KT79-24` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `Appendix.BilinearUniqueness`
`— (definiens) —` row (CLAUDE.md §2.10, the durable-prose contract, rule 1).

**The election this rendering makes is disclosed in full at that host.** Written out in full:
for every `V'`, `π'`, `v'` with `IsBilinearRepresentation pref V' π' v'`, `π' = π`, and there is
a real `a > 0` with `v' x = a * v x` at every outcome `x`. The readings not taken are separated
from this one by the instances written at that row. -/
def BilinearUniqueness (pref : Prospect ℝ → Prospect ℝ → Prop) (π : unitInterval → ℝ)
    (v : ℝ → ℝ) : Prop :=
  ∀ (V' : Prospect ℝ → ℝ) (π' : unitInterval → ℝ) (v' : ℝ → ℝ),
    IsBilinearRepresentation pref V' π' v' → π' = π ∧ ∃ a : ℝ, 0 < a ∧ ∀ x : ℝ, v' x = a * v x

/-! ### Internal helpers of `exists_bilinearRepresentation_unique` -/

/-- (Internal helper, not a book item.) **The probability `1 / 4`.** -/
noncomputable def aux_distributivity_quarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

local notation "𝓆" => aux_distributivity_quarter

local macro "𝒲[" z:term ", " r:term "]" : term =>
  `(Prospect.withNull $z ($r : unitInterval) (Subtype.prop ($r : unitInterval)).1
    (Subtype.prop ($r : unitInterval)).2)

/-- (Internal helper, not a book item.) **`aux_distributivity_quarter` is `1 / 4`.** -/
theorem aux_distributivity_quarter_coe : ((𝓆 : unitInterval) : ℝ) = 1 / 4 := rfl

/-- (Internal helper, not a book item.) **`0 < 1 / 4`.** -/
theorem aux_distributivity_quarter_pos : 0 < ((𝓆 : unitInterval) : ℝ) := by
  rw [aux_distributivity_quarter_coe]; norm_num

/-- (Internal helper, not a book item.) **`1 / 4 + 1 / 4 < 1`.** -/
theorem aux_distributivity_quarter_add_lt : ((𝓆 : unitInterval) : ℝ) + 𝓆 < 1 := by
  rw [aux_distributivity_quarter_coe]; norm_num

local macro "𝒮[" a:term ", " b:term "]" : term =>
  `(Prospect.simple $a 𝓆 $b 𝓆 aux_distributivity_quarter_add_lt.le)

/-- (Internal helper, not a book item.) **`(x, p; y, q) = (y, q; x, p)`.** -/
theorem aux_distributivity_simple_swap (x : ℝ) (p : unitInterval) (y : ℝ) (q : unitInterval)
    (h : (p : ℝ) + q ≤ 1) (h' : (q : ℝ) + p ≤ 1) :
    Prospect.simple x p y q h = Prospect.simple y q x p h' := by
  apply Prospect.ext_pairs
  simp only [Prospect.simple, add_comm (q : ℝ) p]
  split_ifs
  · exact Multiset.cons_swap _ _ _ |>.trans rfl
  · rw [sub_right_comm]; exact Multiset.cons_swap _ _ _

/-- (Internal helper, not a book item.) **The type of the binder `hsplit` of
`exists_bilinearRepresentation_unique`.** -/
def aux_distributivity_Hsplit (pref : Prospect ℝ → Prospect ℝ → Prop) : Prop :=
  ∀ (z : ℝ) (r q : unitInterval) (h : IsDomainProspect z r 0 q),
    AntisymmRel pref (Prospect.withNull z r r.2.1 r.2.2) (Prospect.simple z r 0 q h.2.le)

/-- (Internal helper, not a book item.) **`pref P R ↔ pref Q T` when `P ≃ Q` and `R ≃ T`, for a
transitive `pref`.** -/
theorem aux_distributivity_pref_congr {pref : Prospect ℝ → Prospect ℝ → Prop}
    (htrans : IsTrans (Prospect ℝ) pref) {P Q R T : Prospect ℝ} (h₁ : AntisymmRel pref P Q)
    (h₂ : AntisymmRel pref R T) : pref P R ↔ pref Q T :=
  ⟨fun h => htrans.trans _ _ _ h₁.2 (htrans.trans _ _ _ h h₂.1),
    fun h => htrans.trans _ _ _ h₁.1 (htrans.trans _ _ _ h h₂.2)⟩

/-- (Internal helper, not a book item.) **`AntisymmRel pref` is transitive for a transitive
`pref`.** -/
theorem aux_distributivity_equiv_trans {pref : Prospect ℝ → Prospect ℝ → Prop}
    (htrans : IsTrans (Prospect ℝ) pref) {P Q R : Prospect ℝ} (h₁ : AntisymmRel pref P Q)
    (h₂ : AntisymmRel pref Q R) : AntisymmRel pref P R :=
  ⟨htrans.trans _ _ _ h₁.1 h₂.1, htrans.trans _ _ _ h₂.2 h₁.2⟩

/-- (Internal helper, not a book item.) **`AntisymmRel pref P P` for a connected `pref`.** -/
theorem aux_distributivity_equiv_refl {pref : Prospect ℝ → Prospect ℝ → Prop}
    (hconn : Std.Total pref) (P : Prospect ℝ) : AntisymmRel pref P P :=
  ⟨(hconn.total P P).elim id id, (hconn.total P P).elim id id⟩

/-- (Internal helper, not a book item.) **For a transitive `pref` with `Independence` and `hsplit`,
`q + p < 1` and `q + p' < 1` give `pref (y, q; x, p) (y, q; x', p') ↔ pref (x, p) (x', p')`.** -/
theorem aux_distributivity_pref_slot₂ {pref : Prospect ℝ → Prospect ℝ → Prop}
    (htrans : IsTrans (Prospect ℝ) pref) (hI : Independence pref)
    (hsplit : aux_distributivity_Hsplit pref) {x x' y : ℝ} {p p' q : unitInterval}
    (h : (q : ℝ) + p < 1) (h' : (q : ℝ) + p' < 1) :
    pref (Prospect.simple y q x p h.le) (Prospect.simple y q x' p' h'.le) ↔
      pref 𝒲[x, p] 𝒲[x', p'] := by
  have hp : (p : ℝ) + (0 : unitInterval) < 1 := by
    rw [Set.Icc.coe_zero, add_zero]; linarith [unitInterval.nonneg q]
  have hp' : (p' : ℝ) + (0 : unitInterval) < 1 := by
    rw [Set.Icc.coe_zero, add_zero]; linarith [unitInterval.nonneg q]
  have h0 : ((0 : unitInterval) : ℝ) + p < 1 := by
    rw [Set.Icc.coe_zero, zero_add]; linarith [unitInterval.nonneg q]
  have h0' : ((0 : unitInterval) : ℝ) + p' < 1 := by
    rw [Set.Icc.coe_zero, zero_add]; linarith [unitInterval.nonneg q]
  rw [hI y q x p 0 0 x' p' (aux_representations_isDomainProspect_of_lt h)
    (aux_representations_isDomainProspect_of_lt h') (aux_representations_isDomainProspect_of_lt h0)
    (aux_representations_isDomainProspect_of_lt h0')]
  rw [aux_distributivity_simple_swap 0 0 x p _ hp.le,
    aux_distributivity_simple_swap 0 0 x' p' _ hp'.le]
  exact (aux_distributivity_pref_congr htrans
    (hsplit x p 0 (aux_representations_isDomainProspect_of_lt hp))
    (hsplit x' p' 0 (aux_representations_isDomainProspect_of_lt hp'))).symm

/-- (Internal helper, not a book item.) **For a transitive `pref` with `Independence` and `hsplit`,
`q + p < 1`, `q + p' < 1` and `(x, p) ≃ (x', p')` give `(y, q; x, p) ≃ (y, q; x', p')`.** -/
theorem aux_distributivity_equiv_slot₂ {pref : Prospect ℝ → Prospect ℝ → Prop}
    (htrans : IsTrans (Prospect ℝ) pref) (hI : Independence pref)
    (hsplit : aux_distributivity_Hsplit pref) {x x' y : ℝ} {p p' q : unitInterval}
    (h : (q : ℝ) + p < 1) (h' : (q : ℝ) + p' < 1) (he : AntisymmRel pref 𝒲[x, p] 𝒲[x', p']) :
    AntisymmRel pref (Prospect.simple y q x p h.le) (Prospect.simple y q x' p' h'.le) :=
  ⟨(aux_distributivity_pref_slot₂ htrans hI hsplit h h').2 he.1,
    (aux_distributivity_pref_slot₂ htrans hI hsplit h' h).2 he.2⟩

/-- (Internal helper, not a book item.) **For a transitive `pref` with `Independence` and `hsplit`,
`p + q < 1` and `p' + q < 1` give `pref (x, p; y, q) (x', p'; y, q) ↔ pref (x, p) (x', p')`.** -/
theorem aux_distributivity_pref_slot₁ {pref : Prospect ℝ → Prospect ℝ → Prop}
    (htrans : IsTrans (Prospect ℝ) pref) (hI : Independence pref)
    (hsplit : aux_distributivity_Hsplit pref) {x x' y : ℝ} {p p' q : unitInterval}
    (h : (p : ℝ) + q < 1) (h' : (p' : ℝ) + q < 1) :
    pref (Prospect.simple x p y q h.le) (Prospect.simple x' p' y q h'.le) ↔
      pref 𝒲[x, p] 𝒲[x', p'] := by
  have hs : (q : ℝ) + p < 1 := by linarith
  have hs' : (q : ℝ) + p' < 1 := by linarith
  rw [aux_distributivity_simple_swap x p y q _ hs.le,
    aux_distributivity_simple_swap x' p' y q _ hs'.le]
  exact aux_distributivity_pref_slot₂ htrans hI hsplit hs hs'

/-- (Internal helper, not a book item.) **For a transitive `pref` with `Independence` and `hsplit`,
`p + q < 1`, `p' + q < 1` and `(x, p) ≃ (x', p')` give `(x, p; y, q) ≃ (x', p'; y, q)`.** -/
theorem aux_distributivity_equiv_slot₁ {pref : Prospect ℝ → Prospect ℝ → Prop}
    (htrans : IsTrans (Prospect ℝ) pref) (hI : Independence pref)
    (hsplit : aux_distributivity_Hsplit pref) {x x' y : ℝ} {p p' q : unitInterval}
    (h : (p : ℝ) + q < 1) (h' : (p' : ℝ) + q < 1) (he : AntisymmRel pref 𝒲[x, p] 𝒲[x', p']) :
    AntisymmRel pref (Prospect.simple x p y q h.le) (Prospect.simple x' p' y q h'.le) :=
  ⟨(aux_distributivity_pref_slot₁ htrans hI hsplit h h').2 he.1,
    (aux_distributivity_pref_slot₁ htrans hI hsplit h' h).2 he.2⟩

/-- (Internal helper, not a book item.) **For a transitive `pref` with `MultiplicativeZero` and
`hsplit`, `(x, 0) ≃ (0, 1 / 4)`.** -/
theorem aux_distributivity_withNull_zero_equiv {pref : Prospect ℝ → Prospect ℝ → Prop}
    (htrans : IsTrans (Prospect ℝ) pref) (hzero : MultiplicativeZero pref)
    (hsplit : aux_distributivity_Hsplit pref) (x : ℝ) :
    AntisymmRel pref 𝒲[x, (0 : unitInterval)] 𝒲[(0 : ℝ), 𝓆] := by
  have h1 : ((0 : unitInterval) : ℝ) + 𝓆 < 1 := by
    rw [Set.Icc.coe_zero, zero_add]; linarith [aux_distributivity_quarter_add_lt]
  have h2 : ((𝓆 : unitInterval) : ℝ) + (0 : unitInterval) < 1 := by
    rw [Set.Icc.coe_zero, add_zero]; linarith [aux_distributivity_quarter_add_lt]
  have e1 := hsplit x 0 𝓆 (aux_representations_isDomainProspect_of_lt h1)
  have e2 := hzero.2 0 𝓆 x 0 (aux_representations_isDomainProspect_of_lt h2)
    (aux_representations_isDomainProspect_of_lt h2)
  have e3 := hsplit 0 𝓆 0 (aux_representations_isDomainProspect_of_lt h2)
  rw [aux_distributivity_simple_swap x 0 0 𝓆 _ h2.le] at e1
  exact aux_distributivity_equiv_trans htrans e1 (aux_distributivity_equiv_trans htrans e2 e3.symm)

/-- (Internal helper, not a book item.) **A prospect `(x, p; y, q)` of the set of
`IsDomainProspect`, or a prospect `(z, r)`.** -/
def aux_distributivity_InDomain (P : Prospect ℝ) : Prop :=
  (∃ (x : ℝ) (p : unitInterval) (y : ℝ) (q : unitInterval) (h : IsDomainProspect x p y q),
      P = Prospect.simple x p y q h.2.le) ∨
    ∃ (z : ℝ) (r : unitInterval), P = Prospect.withNull z r r.2.1 r.2.2

/-- (Internal helper, not a book item.) **The type of the binder `hos` of
`exists_bilinearRepresentation_unique`.** -/
def aux_distributivity_Hos (pref : Prospect ℝ → Prospect ℝ → Prop) : Prop :=
  ∀ P : Prospect ℝ,
    ((∃ (x : ℝ) (p : unitInterval) (y : ℝ) (q : unitInterval) (h : IsDomainProspect x p y q),
        P = Prospect.simple x p y q h.2.le) ∨
      ∃ (z : ℝ) (r : unitInterval), P = Prospect.withNull z r r.2.1 r.2.2) →
    ∀ s : unitInterval, 0 < (s : ℝ) → ∃ y : ℝ,
      AntisymmRel pref P (Prospect.withNull y s s.2.1 s.2.2)

open Classical in
/-- (Internal helper, not a book item.) **Some `z` with `P ≃ (z, 1 / 4)`, if there is one; `0`
otherwise.** -/
noncomputable def aux_distributivity_level (pref : Prospect ℝ → Prospect ℝ → Prop)
    (P : Prospect ℝ) : ℝ :=
  if h : ∃ z : ℝ, AntisymmRel pref P 𝒲[z, 𝓆] then h.choose else 0

/-- (Internal helper, not a book item.) **Under `hos`, every prospect `P` with
`aux_distributivity_InDomain P` has `P ≃ (aux_distributivity_level pref P, 1 / 4)`.** -/
theorem aux_distributivity_level_spec {pref : Prospect ℝ → Prospect ℝ → Prop}
    (hos : aux_distributivity_Hos pref) {P : Prospect ℝ} (hP : aux_distributivity_InDomain P) :
    AntisymmRel pref P 𝒲[aux_distributivity_level pref P, 𝓆] := by
  have h : ∃ z : ℝ, AntisymmRel pref P 𝒲[z, 𝓆] := hos P hP 𝓆 aux_distributivity_quarter_pos
  unfold aux_distributivity_level
  rw [dif_pos h]
  exact h.choose_spec

/-- (Internal helper, not a book item.) **`aux_distributivity_InDomain (z, r)`.** -/
theorem aux_distributivity_inDomain_withNull (z : ℝ) (r : unitInterval) :
    aux_distributivity_InDomain 𝒲[z, r] := Or.inr ⟨z, r, rfl⟩

/-- (Internal helper, not a book item.) **`aux_distributivity_InDomain (x, p; y, q)` for
`p + q < 1`.** -/
theorem aux_distributivity_inDomain_simple {x : ℝ} {p : unitInterval} {y : ℝ} {q : unitInterval}
    (h : (p : ℝ) + q < 1) : aux_distributivity_InDomain (Prospect.simple x p y q h.le) :=
  Or.inl ⟨x, p, y, q, aux_representations_isDomainProspect_of_lt h, rfl⟩

/-- (Internal helper, not a book item.) **Under `hos`, `(x, 1 / 4; y, 1 / 4)` is indifferent to
`(aux_distributivity_level pref (x, 1 / 4; y, 1 / 4), 1 / 4)`.** -/
theorem aux_distributivity_pair_spec {pref : Prospect ℝ → Prospect ℝ → Prop}
    (hos : aux_distributivity_Hos pref) (x y : ℝ) :
    AntisymmRel pref 𝒮[x, y] 𝒲[aux_distributivity_level pref 𝒮[x, y], 𝓆] :=
  aux_distributivity_level_spec hos
    (aux_distributivity_inDomain_simple aux_distributivity_quarter_add_lt)

/-- (Internal helper, not a book item.) **Under `hsplit`, `(x, 1 / 4; 0, 1 / 4) ≃ (x, 1 / 4)`.** -/
theorem aux_distributivity_pair_zero {pref : Prospect ℝ → Prospect ℝ → Prop}
    (hsplit : aux_distributivity_Hsplit pref) (x : ℝ) : AntisymmRel pref 𝒮[x, 0] 𝒲[x, 𝓆] :=
  (hsplit x 𝓆 𝓆
    (aux_representations_isDomainProspect_of_lt aux_distributivity_quarter_add_lt)).symm

/-- (Internal helper, not a book item.) **`(x, 1 / 4; y, 1 / 4) = (y, 1 / 4; x, 1 / 4)`.** -/
theorem aux_distributivity_pair_swap (x y : ℝ) : 𝒮[x, y] = 𝒮[y, x] :=
  aux_distributivity_simple_swap _ _ _ _ aux_distributivity_quarter_add_lt.le
    aux_distributivity_quarter_add_lt.le

/-- (Internal helper, not a book item.) **Under `Cancellation`, `(a, 1 / 4; Y', 1 / 4) ≃
(a', 1 / 4; Y, 1 / 4)` and `(a', 1 / 4; Y'', 1 / 4) ≃ (a'', 1 / 4; Y', 1 / 4)` give
`(a, 1 / 4; Y'', 1 / 4) ≃ (a'', 1 / 4; Y, 1 / 4)`.** -/
theorem aux_distributivity_pair_cancel {pref : Prospect ℝ → Prospect ℝ → Prop}
    (hC : Cancellation pref) {a a' a'' Y Y' Y'' : ℝ}
    (h₁ : AntisymmRel pref 𝒮[a, Y'] 𝒮[a', Y]) (h₂ : AntisymmRel pref 𝒮[a', Y''] 𝒮[a'', Y']) :
    AntisymmRel pref 𝒮[a, Y''] 𝒮[a'', Y] := by
  have hd : ∀ u v : ℝ, IsDomainProspect u 𝓆 v 𝓆 := fun _ _ =>
    aux_representations_isDomainProspect_of_lt aux_distributivity_quarter_add_lt
  exact ⟨hC a 𝓆 Y 𝓆 a' 𝓆 Y' 𝓆 a'' 𝓆 Y'' 𝓆 (hd _ _) (hd _ _) (hd _ _) (hd _ _) (hd _ _) (hd _ _)
      h₁.1 h₂.1,
    hC a'' 𝓆 Y'' 𝓆 a' 𝓆 Y' 𝓆 a 𝓆 Y 𝓆 (hd _ _) (hd _ _) (hd _ _) (hd _ _) (hd _ _) (hd _ _)
      h₂.2 h₁.2⟩

/-- (Internal helper, not a book item.) **The type of the binder `hoi` of
`exists_bilinearRepresentation_unique`.** -/
def aux_distributivity_Hoi (pref : Prospect ℝ → Prospect ℝ → Prop) : Prop :=
  ∀ (x y : ℝ) (p q : unitInterval), 0 < (p : ℝ) → 0 < (q : ℝ) →
    (pref (Prospect.withNull x p p.2.1 p.2.2) (Prospect.withNull y p p.2.1 p.2.2) ↔
      pref (Prospect.withNull x q q.2.1 q.2.2) (Prospect.withNull y q q.2.1 q.2.2))

/-- (Internal helper, not a book item.) **The type of the binder `hde` of
`exists_bilinearRepresentation_unique`.** -/
def aux_distributivity_Hde (pref : Prospect ℝ → Prospect ℝ → Prop) : Prop :=
  ∀ (x y z x' y' z' : ℝ) (p r : unitInterval) (hr : (r : ℝ) + r < 1), 0 < (r : ℝ) →
    AntisymmRel pref (Prospect.simple x r y r hr.le) (Prospect.withNull z r r.2.1 r.2.2) →
      AntisymmRel pref (Prospect.withNull x p p.2.1 p.2.2) (Prospect.withNull x' r r.2.1 r.2.2) →
        AntisymmRel pref (Prospect.withNull y p p.2.1 p.2.2)
            (Prospect.withNull y' r r.2.1 r.2.2) →
          AntisymmRel pref (Prospect.withNull z p p.2.1 p.2.2)
              (Prospect.withNull z' r r.2.1 r.2.2) →
            AntisymmRel pref (Prospect.simple x' r y' r hr.le)
              (Prospect.withNull z' r r.2.1 r.2.2)

/-- (Internal helper, not a book item.) **The `AdditiveScale` on the outcomes with
`le x y := pref (y, 1 / 4) (x, 1 / 4)`, `add x y := aux_distributivity_level pref
(x, 1 / 4; y, 1 / 4)` and `zero := 0`.** -/
noncomputable def aux_distributivity_scale (pref : Prospect ℝ → Prospect ℝ → Prop)
    (hconn : Std.Total pref) (htrans : IsTrans (Prospect ℝ) pref) (hI : Independence pref)
    (hC : Cancellation pref) (hS : Solvability pref) (hA : ArchimedeanAxiom pref)
    (hsplit : aux_distributivity_Hsplit pref) (hos : aux_distributivity_Hos pref) :
    AdditiveScale ℝ where
  le x y := pref 𝒲[y, 𝓆] 𝒲[x, 𝓆]
  add x y := aux_distributivity_level pref 𝒮[x, y]
  zero := 0
  rel_total x y := hconn.total 𝒲[y, 𝓆] 𝒲[x, 𝓆]
  rel_trans x y z h₁ h₂ := htrans.trans _ _ _ h₂ h₁
  rel_comm x y := by
    have e2 : AntisymmRel pref 𝒮[y, x] 𝒲[aux_distributivity_level pref 𝒮[x, y], 𝓆] := by
      rw [aux_distributivity_pair_swap y x]; exact aux_distributivity_pair_spec hos x y
    exact (aux_distributivity_equiv_trans htrans (aux_distributivity_pair_spec hos y x).symm e2).1
  rel_assoc x y z := by
    have hq := aux_distributivity_quarter_add_lt
    have sp := aux_distributivity_pair_spec hos
    have h₁ : AntisymmRel pref 𝒮[x, y] 𝒮[0, aux_distributivity_level pref 𝒮[x, y]] := by
      rw [aux_distributivity_pair_swap 0]
      exact aux_distributivity_equiv_trans htrans (sp x y)
        (aux_distributivity_pair_zero hsplit _).symm
    have h₂ : AntisymmRel pref 𝒮[0, aux_distributivity_level pref 𝒮[y, z]] 𝒮[z, y] := by
      rw [aux_distributivity_pair_swap 0, aux_distributivity_pair_swap z]
      exact aux_distributivity_equiv_trans htrans (aux_distributivity_pair_zero hsplit _)
        (sp y z).symm
    have h₃ := aux_distributivity_pair_cancel hC h₁ h₂
    rw [aux_distributivity_pair_swap z] at h₃
    have e := aux_distributivity_equiv_trans htrans (sp _ z).symm
      (aux_distributivity_equiv_trans htrans h₃.symm (sp x _))
    exact ⟨e.2, e.1⟩
  rel_zero x := by
    have e := aux_distributivity_equiv_trans htrans (aux_distributivity_pair_spec hos x 0).symm
      (aux_distributivity_pair_zero hsplit x)
    exact ⟨e.2, e.1⟩
  rel_mono x x' y := by
    have hq := aux_distributivity_quarter_add_lt
    change pref 𝒲[x', 𝓆] 𝒲[x, 𝓆] ↔ pref 𝒲[aux_distributivity_level pref 𝒮[x', y], 𝓆]
      𝒲[aux_distributivity_level pref 𝒮[x, y], 𝓆]
    rw [← aux_distributivity_pref_congr htrans (aux_distributivity_pair_spec hos x' y)
      (aux_distributivity_pair_spec hos x y), aux_distributivity_pref_slot₁ htrans hI hsplit hq hq]
  rel_solvable b y y' w h₁ h₂ := by
    have hq := aux_distributivity_quarter_add_lt
    have hd : ∀ u v : ℝ, IsDomainProspect u 𝓆 v 𝓆 := fun _ _ =>
      aux_representations_isDomainProspect_of_lt hq
    have hrefl := aux_distributivity_equiv_refl hconn 𝒲[w, 𝓆]
    have h₁' : pref 𝒲[w, 𝓆] 𝒮[b, y'] := (aux_distributivity_pref_congr htrans hrefl
      (aux_distributivity_pair_spec hos b y').symm).1 h₁
    have h₂' : pref 𝒮[b, y] 𝒲[w, 𝓆] := (aux_distributivity_pref_congr htrans
      (aux_distributivity_pair_spec hos b y).symm hrefl).1 h₂
    obtain ⟨y'', q'', h₃, he⟩ := hS b 𝓆 y 𝓆 y' 𝓆 w 𝓆 (hd _ _) (hd _ _) h₂' h₁'
    refine ⟨aux_distributivity_level pref 𝒲[y'', q''], ?_⟩
    have e₁ := aux_distributivity_equiv_slot₂ htrans hI hsplit (y := b) h₃.2 hq
      (aux_distributivity_level_spec hos (aux_distributivity_inDomain_withNull y'' q''))
    have e := aux_distributivity_equiv_trans htrans (aux_distributivity_pair_spec hos _ _).symm
      (aux_distributivity_equiv_trans htrans e₁.symm he)
    exact ⟨e.2, e.1⟩
  rel_archimedean s y y' c c' hy hs := by
    have hq := aux_distributivity_quarter_add_lt
    have hd : ∀ u v : ℝ, IsDomainProspect u 𝓆 v 𝓆 := fun _ _ =>
      aux_representations_isDomainProspect_of_lt hq
    have sl₁ : ∀ u u' v : ℝ, pref 𝒮[u, v] 𝒮[u', v] ↔ pref 𝒲[u, 𝓆] 𝒲[u', 𝓆] := fun _ _ _ =>
      aux_distributivity_pref_slot₁ htrans hI hsplit hq hq
    have sl₂ : ∀ u v v' : ℝ, pref 𝒮[u, v] 𝒮[u, v'] ↔ pref 𝒲[v, 𝓆] 𝒲[v', 𝓆] := fun _ _ _ =>
      aux_distributivity_pref_slot₂ htrans hI hsplit hq hq
    intro hall
    refine hA s (fun _ => 𝓆) y 𝓆 y' 𝓆 c 𝓆 c' 𝓆 (fun _ => hd _ _) (fun _ => hd _ _) (hd _ _)
      (hd _ _) ?_ ?_ ?_
    · intro h
      exact hy ⟨(sl₂ _ _ _).1 h.2, (sl₂ _ _ _).1 h.1⟩
    · intro n
      have e : AntisymmRel pref 𝒲[aux_distributivity_level pref 𝒮[s n, y], 𝓆]
          𝒲[aux_distributivity_level pref 𝒮[s (n + 1), y'], 𝓆] := ⟨(hs n).2, (hs n).1⟩
      exact aux_distributivity_equiv_trans htrans (aux_distributivity_pair_spec hos _ _)
        (aux_distributivity_equiv_trans htrans e (aux_distributivity_pair_spec hos _ _).symm)
    · intro n
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hall n
      exact ⟨⟨(sl₁ _ _ _).2 h3, fun h => h4 ((sl₁ _ _ _).1 h)⟩,
        ⟨(sl₁ _ _ _).2 h1, fun h => h2 ((sl₁ _ _ _).1 h)⟩⟩

/-- (Internal helper, not a book item.) **For a transitive `pref` with `hoi` and `hos`, and `0 < p`,
`pref (y, 1 / 4) (x, 1 / 4) ↔ pref (κ y p, 1 / 4) (κ x p, 1 / 4)`, `κ z p` being
`aux_distributivity_level pref (z, p)`.** -/
theorem aux_distributivity_kappa_pref {pref : Prospect ℝ → Prospect ℝ → Prop}
    (htrans : IsTrans (Prospect ℝ) pref) (hoi : aux_distributivity_Hoi pref)
    (hos : aux_distributivity_Hos pref) {p : unitInterval} (hp : 0 < (p : ℝ)) (x y : ℝ) :
    pref 𝒲[y, 𝓆] 𝒲[x, 𝓆] ↔ pref 𝒲[aux_distributivity_level pref 𝒲[y, p], 𝓆]
      𝒲[aux_distributivity_level pref 𝒲[x, p], 𝓆] := by
  rw [← aux_distributivity_pref_congr htrans
    (aux_distributivity_level_spec hos (aux_distributivity_inDomain_withNull y p))
    (aux_distributivity_level_spec hos (aux_distributivity_inDomain_withNull x p))]
  exact (hoi y x p 𝓆 hp aux_distributivity_quarter_pos).symm

/-- (Internal helper, not a book item.) **For a transitive `pref` with `hde` and `hos`, writing
`κ z p` for
`aux_distributivity_level pref (z, p)` and `u ⊕ w` for
`aux_distributivity_level pref (u, 1 / 4; w, 1 / 4)`, `(κ (x ⊕ y) p, 1 / 4) ≃
(κ x p ⊕ κ y p, 1 / 4)`.** -/
theorem aux_distributivity_kappa_add {pref : Prospect ℝ → Prospect ℝ → Prop}
    (htrans : IsTrans (Prospect ℝ) pref) (hde : aux_distributivity_Hde pref)
    (hos : aux_distributivity_Hos pref) (p : unitInterval) (x y : ℝ) :
    AntisymmRel pref
      𝒲[aux_distributivity_level pref 𝒲[aux_distributivity_level pref 𝒮[x, y], p], 𝓆]
      𝒲[aux_distributivity_level pref 𝒮[aux_distributivity_level pref 𝒲[x, p],
        aux_distributivity_level pref 𝒲[y, p]], 𝓆] := by
  have sp := fun z r => aux_distributivity_level_spec (pref := pref) hos
    (aux_distributivity_inDomain_withNull z r)
  have e := hde x y _ _ _ _ p 𝓆 aux_distributivity_quarter_add_lt aux_distributivity_quarter_pos
    (aux_distributivity_pair_spec hos x y) (sp x p) (sp y p) (sp _ p)
  exact aux_distributivity_equiv_trans htrans e.symm (aux_distributivity_pair_spec hos _ _)

/-- (Internal helper, not a book item.) **For a transitive `pref` with `Independence`, `hsplit`
and `hos`, writing `κ z p` for `aux_distributivity_level pref (z, p)` and `u ⊕ w` for
`aux_distributivity_level pref (u, 1 / 4; w, 1 / 4)`, every `(x, p; y, q)` with `p + q < 1` has
`(x, p; y, q) ≃ (κ x p ⊕ κ y q, 1 / 4)`.** -/
theorem aux_distributivity_simple_equiv {pref : Prospect ℝ → Prospect ℝ → Prop}
    (htrans : IsTrans (Prospect ℝ) pref) (hI : Independence pref)
    (hsplit : aux_distributivity_Hsplit pref) (hos : aux_distributivity_Hos pref) {x : ℝ}
    {p : unitInterval} {y : ℝ} {q : unitInterval} (h : (p : ℝ) + q < 1) :
    AntisymmRel pref (Prospect.simple x p y q h.le)
      𝒲[aux_distributivity_level pref 𝒮[aux_distributivity_level pref 𝒲[x, p],
        aux_distributivity_level pref 𝒲[y, q]], 𝓆] := by
  have hq := aux_distributivity_quarter_add_lt
  have sp := fun z r => aux_distributivity_level_spec (pref := pref) hos
    (aux_distributivity_inDomain_withNull z r)
  refine aux_distributivity_equiv_trans htrans ?_ (aux_distributivity_pair_spec hos _ _)
  rcases lt_or_ge ((p : ℝ) + 𝓆) 1 with hp | hp
  · exact aux_distributivity_equiv_trans htrans
      (aux_distributivity_equiv_slot₂ htrans hI hsplit (y := x) h hp (sp y q))
      (aux_distributivity_equiv_slot₁ htrans hI hsplit hp hq (sp x p))
  · have hq' : ((𝓆 : unitInterval) : ℝ) + q < 1 := by
      rw [aux_distributivity_quarter_coe] at hp ⊢; linarith
    exact aux_distributivity_equiv_trans htrans
      (aux_distributivity_equiv_slot₁ htrans hI hsplit h hq' (sp x p))
      (aux_distributivity_equiv_slot₂ htrans hI hsplit
        (y := aux_distributivity_level pref 𝒲[x, p]) hq' hq (sp y q))

/-- The printed text this renders is named at one host: the entry `KT79-24(56)` of
`ledger/paper-reference/KahnemanTversky1979.md`, its `— (conclusion) —` row, which points at the
row of `KT79-24(56)-book` that transcribes it (CLAUDE.md §2.10, the durable-prose contract,
rule 1).

**The added conditions, stated openly:** `hconn : Std.Total pref`,
`htrans : IsTrans (Prospect ℝ) pref`, `hzero : MultiplicativeZero pref`, `hsplit`, `hess`,
`hos`, `hoi` and `hde`, and the antecedents `0 < (p : ℝ)` and `0 < (q : ℝ)` of `hD`, which the
printed sentence does not carry. Their rows are the rows of those binders of the entry
`KT79-24(56)`, each `BOOK-ISSUE`, with the compiling artifact that makes it load-bearing.

**The readings this statement takes:** the bilinear representation is `IsBilinearRepresentation`
with `BilinearUniqueness`, whose elections are disclosed at the entry `KT79-24`'s rows of those two
definitions; `hD` is `Distributivity` with those two antecedents added, its elections disclosed at
that entry's row of that definition; *Archimedean* is `ArchimedeanAxiom`, whose election is
disclosed at the entry `KT79-23`'s row of that definition. -/
theorem exists_bilinearRepresentation_unique (pref : Prospect ℝ → Prospect ℝ → Prop)
    (hconn : Std.Total pref) (htrans : IsTrans (Prospect ℝ) pref)
    (hzero : MultiplicativeZero pref)
    (hsplit : ∀ (z : ℝ) (r q : unitInterval) (h : IsDomainProspect z r 0 q),
      AntisymmRel pref (Prospect.withNull z r r.2.1 r.2.2) (Prospect.simple z r 0 q h.2.le))
    (hess : ∀ p : unitInterval, 0 < (p : ℝ) → ∃ x : ℝ,
      ¬ AntisymmRel pref (Prospect.withNull x p p.2.1 p.2.2) (Prospect.withNull 0 p p.2.1 p.2.2))
    (hos : ∀ P : Prospect ℝ,
      ((∃ (x : ℝ) (p : unitInterval) (y : ℝ) (q : unitInterval) (h : IsDomainProspect x p y q),
          P = Prospect.simple x p y q h.2.le) ∨
        ∃ (z : ℝ) (r : unitInterval), P = Prospect.withNull z r r.2.1 r.2.2) →
      ∀ s : unitInterval, 0 < (s : ℝ) → ∃ y : ℝ,
        AntisymmRel pref P (Prospect.withNull y s s.2.1 s.2.2))
    (hoi : ∀ (x y : ℝ) (p q : unitInterval), 0 < (p : ℝ) → 0 < (q : ℝ) →
      (pref (Prospect.withNull x p p.2.1 p.2.2) (Prospect.withNull y p p.2.1 p.2.2) ↔
        pref (Prospect.withNull x q q.2.1 q.2.2) (Prospect.withNull y q q.2.1 q.2.2)))
    (hde : ∀ (x y z x' y' z' : ℝ) (p r : unitInterval) (hr : (r : ℝ) + r < 1), 0 < (r : ℝ) →
      AntisymmRel pref (Prospect.simple x r y r hr.le) (Prospect.withNull z r r.2.1 r.2.2) →
        AntisymmRel pref (Prospect.withNull x p p.2.1 p.2.2) (Prospect.withNull x' r r.2.1 r.2.2) →
          AntisymmRel pref (Prospect.withNull y p p.2.1 p.2.2)
              (Prospect.withNull y' r r.2.1 r.2.2) →
            AntisymmRel pref (Prospect.withNull z p p.2.1 p.2.2)
                (Prospect.withNull z' r r.2.1 r.2.2) →
              AntisymmRel pref (Prospect.simple x' r y' r hr.le)
                (Prospect.withNull z' r r.2.1 r.2.2))
    (hI : Independence pref) (hC : Cancellation pref) (hS : Solvability pref)
    (hA : ArchimedeanAxiom pref)
    (hD : ∀ (x y z : ℝ) (p q : unitInterval) (hp : IsDomainProspect x p y p)
      (hq : IsDomainProspect x q y q), 0 < (p : ℝ) → 0 < (q : ℝ) →
      (AntisymmRel pref (Prospect.simple x p y p hp.2.le) (Prospect.withNull z p p.2.1 p.2.2) ↔
        AntisymmRel pref (Prospect.simple x q y q hq.2.le) (Prospect.withNull z q q.2.1 q.2.2))) :
    ∃ (V : Prospect ℝ → ℝ) (π : unitInterval → ℝ) (v : ℝ → ℝ),
      IsBilinearRepresentation pref V π v ∧ BilinearUniqueness pref π v := by

  have hq := aux_distributivity_quarter_add_lt
  have hq0 := aux_distributivity_quarter_pos
  set S := aux_distributivity_scale pref hconn htrans hI hC hS hA hsplit hos
  set lvl := aux_distributivity_level pref
  have sp : ∀ {P : Prospect ℝ}, aux_distributivity_InDomain P → AntisymmRel pref P 𝒲[lvl P, 𝓆] :=
    fun hP => aux_distributivity_level_spec hos hP
  have spW : ∀ (z : ℝ) (r : unitInterval), AntisymmRel pref 𝒲[z, r] 𝒲[lvl 𝒲[z, r], 𝓆] :=
    fun z r => sp (aux_distributivity_inDomain_withNull z r)
  -- the additive real scale `f`
  obtain ⟨f, hfa, hfl⟩ := S.exists_additive_real
  have hf_congr : ∀ {a b : ℝ}, AntisymmRel pref 𝒲[a, 𝓆] 𝒲[b, 𝓆] → f a = f b := fun h =>
    le_antisymm ((hfl _ _).1 h.2) ((hfl _ _).1 h.1)
  have hf0 : f 0 = 0 := by
    have h := hfa 0 0
    have e := S.rel_zero 0
    have : f (S.add 0 0) = f 0 := le_antisymm ((hfl _ _).1 e.1) ((hfl _ _).1 e.2)
    linarith
  obtain ⟨u, hu'⟩ := hess 𝓆 hq0
  have hu : ¬ AntisymmRel S.le u S.zero := fun h => hu' ⟨h.2, h.1⟩
  have hfu : f u ≠ 0 := by
    intro h
    exact hu ⟨(hfl _ _).2 (by rw [h]; exact hf0.ge), (hfl _ _).2 (by rw [h]; exact hf0.le)⟩
  -- the factor `μ p` of `κ · p`
  have hμ : ∀ p : unitInterval, 0 < (p : ℝ) → ∃ μ : ℝ, 0 < μ ∧ ∀ x, f (lvl 𝒲[x, p]) = μ * f x := by
    intro p hp
    refine S.additive_real_unique f (fun x => f (lvl 𝒲[x, p])) hfa hfl (fun x y => ?_)
      (fun x y => ?_) u hu
    · rw [← hfa]
      exact hf_congr (aux_distributivity_kappa_add htrans hde hos p x y)
    · exact (aux_distributivity_kappa_pref htrans hoi hos hp x y).trans (hfl _ _)
  have hκ0 : ∀ x, f (lvl 𝒲[x, (0 : unitInterval)]) = 0 := by
    intro x
    exact (hf_congr (aux_distributivity_equiv_trans htrans (spW x 0).symm
      (aux_distributivity_withNull_zero_equiv htrans hzero hsplit x))).trans hf0
  obtain ⟨μ₁, hμ₁, hμ₁f⟩ := hμ 1 (by simp)
  have hfu1 : f (lvl 𝒲[u, (1 : unitInterval)]) ≠ 0 := by
    rw [hμ₁f]; exact mul_ne_zero hμ₁.ne' hfu
  -- `v`, `π` and `V`
  set v : ℝ → ℝ := fun x => f (lvl 𝒲[x, (1 : unitInterval)]) with hv
  set g : ℝ → ℝ := fun t => f (lvl 𝒲[u, Set.projIcc 0 1 zero_le_one t]) /
    f (lvl 𝒲[u, (1 : unitInterval)]) with hg
  set π : unitInterval → ℝ := fun r => g r with hπ
  set V : Prospect ℝ → ℝ := fun P => (P.pairs.map fun z => g z.2 * v z.1).sum
  have hgr : ∀ r : unitInterval, g r = f (lvl 𝒲[u, r]) / f (lvl 𝒲[u, (1 : unitInterval)]) := by
    intro r
    simp only [hg, Set.projIcc_val]
  have hπv : ∀ (r : unitInterval) (x : ℝ), π r * v x = f (lvl 𝒲[x, r]) := by
    intro r x
    rcases (unitInterval.nonneg r).lt_or_eq with hr | hr
    · obtain ⟨μ, hμpos, hμf⟩ := hμ r hr
      simp only [hπ, hv, hgr, hμf, hμ₁f]
      field_simp
    · have hr0 : r = 0 := Subtype.ext hr.symm
      subst hr0
      simp only [hπ, hgr, hκ0, zero_div, zero_mul]
  have h1 : Equation1 V π v := by
    refine aux_dominance_equation1_pairsSum g v ?_ ?_ ?_
    · have := hπv 1 0
      simp only [hπ, hgr, div_self hfu1, one_mul] at this
      rw [this, hμ₁f, hf0, mul_zero]
    · change g ((0 : unitInterval) : ℝ) = 0
      rw [hgr, hκ0, zero_div]
    · change g ((1 : unitInterval) : ℝ) = 1
      rw [hgr, div_self hfu1]
  -- `V` is `f ∘ lvl` on the domain
  have hVlvl : ∀ P, aux_distributivity_InDomain P → V P = f (lvl P) := by
    rintro P (⟨x, p, y, q, h, rfl⟩ | ⟨z, r, rfl⟩)
    · rw [h1.2.2.2 x p y q h.2.le h.1, hπv, hπv, ← hfa]
      exact hf_congr (aux_distributivity_equiv_trans htrans
        (aux_distributivity_simple_equiv htrans hI hsplit hos h.2).symm
        (sp (aux_distributivity_inDomain_simple h.2)))
    · rw [aux_valueFunction_value_withNull h1]
      exact hπv r z
  have hrep : ∀ P Q, aux_distributivity_InDomain P → aux_distributivity_InDomain Q →
      (pref P Q ↔ V Q ≤ V P) := by
    intro P Q hP hQ
    rw [hVlvl P hP, hVlvl Q hQ, aux_distributivity_pref_congr htrans (sp hP) (sp hQ)]
    exact hfl _ _
  refine ⟨V, π, v, ⟨h1, hrep⟩, ?_⟩
  -- uniqueness
  rintro V' π' v' ⟨h1', hrep'⟩
  have hV'congr : ∀ {P Q}, aux_distributivity_InDomain P → aux_distributivity_InDomain Q →
      AntisymmRel pref P Q → V' P = V' Q := fun {P Q} hP hQ e =>
    le_antisymm ((hrep' Q P hQ hP).1 e.2) ((hrep' P Q hP hQ).1 e.1)
  set h : ℝ → ℝ := fun x => V' 𝒲[x, 𝓆]
  have hhW : ∀ x, h x = π' 𝓆 * v' x := fun x =>
    aux_valueFunction_value_withNull h1' x 𝓆 𝓆.2.1 𝓆.2.2
  have hha : ∀ x y, h (S.add x y) = h x + h y := by
    intro x y
    have e := hV'congr (aux_distributivity_inDomain_withNull _ _)
      (aux_distributivity_inDomain_simple hq) (aux_distributivity_pair_spec hos x y).symm
    change V' 𝒲[lvl 𝒮[x, y], 𝓆] = _
    rw [e, h1'.2.2.2 x 𝓆 y 𝓆 hq.le (aux_representations_isDomainProspect_of_lt hq).1, hhW, hhW]
  have hhl : ∀ x y, S.le x y ↔ h x ≤ h y := fun x y =>
    hrep' _ _ (aux_distributivity_inDomain_withNull _ _) (aux_distributivity_inDomain_withNull _ _)
  obtain ⟨c, hc, hcf⟩ := S.additive_real_unique f h hfa hfl hha hhl u hu
  have key : ∀ (r : unitInterval) (x : ℝ), π' r * v' x = c * (π r * v x) := by
    intro r x
    rw [← aux_valueFunction_value_withNull h1' x r r.2.1 r.2.2, hπv,
      hV'congr (aux_distributivity_inDomain_withNull _ _) (aux_distributivity_inDomain_withNull _ _)
        (spW x r)]
    exact hcf _
  have hv' : ∀ x, v' x = c * v x := by
    intro x
    have := key 1 x
    rwa [h1'.2.2.1, h1.2.2.1, one_mul, one_mul] at this
  have hvu : v u ≠ 0 := by
    change f (lvl 𝒲[u, (1 : unitInterval)]) ≠ 0
    exact hfu1
  refine ⟨funext fun r => ?_, c, hc, hv'⟩
  have := key r u
  rw [hv'] at this
  have hcv : c * v u ≠ 0 := mul_ne_zero hc.ne' hvu
  apply mul_right_cancel₀ hcv
  linarith

set_option linter.style.longLine false in
/-!
### The printed sentence on the bilinear representation — the book-literal record `KT79-24(56)-book`

RECORD-SHAPE: NO DECLARATION — the paper defines no "ratio-scale" at this object type; nothing is registered under this ID.

The printed sentence is transcribed, with its page, in the ledger entry `KT79-24(56)-book`
(`ledger/paper-reference/KahnemanTversky1979.md`), which also carries the vocabulary test that
puts this record in the declaration-free shape of `ledger/book-reference/_format.md`'s
*undetermined-content* exception — trigger B. The theorem above is the corrected self-set target
paired with that record.
-/

end Papers.KahnemanTversky1979.Appendix
