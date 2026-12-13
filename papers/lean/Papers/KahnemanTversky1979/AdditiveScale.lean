/-
Kahneman & Tversky (1979), "Prospect Theory: An Analysis of Decision under Risk" — full
reference in `papers/README.md`. Appendix, printed pp. 276 and 290: internal helpers of the
bilinear representation of equation (1) (catalogue item `KT79-24(56)`).
-/

import Mathlib.Data.Real.Embedding
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.MonoidLocalization.Order
import Mathlib.Order.Antisymmetrization

namespace Papers.KahnemanTversky1979.Appendix

/-- (Internal helper, not a book item.) **A total and transitive relation `le` on `α`, with an
operation `add` and an element `zero`, such that, up to `AntisymmRel le`, `add` is commutative
and associative with right unit `zero`; `le x x' ↔ le (add x y) (add x' y)`; every `w` with
`le (add b y') w` and `le w (add b y)` has some `m` with `add b m` and `w` related by
`AntisymmRel le`; and no sequence `s` with `add (s n) y` and `add (s (n + 1)) y'` related by
`AntisymmRel le` at every `n`, for `y` and `y'` not so related, lies strictly between two
elements.** -/
structure AdditiveScale (α : Type*) where
  le : α → α → Prop
  add : α → α → α
  zero : α
  rel_total : ∀ x y, le x y ∨ le y x
  rel_trans : ∀ x y z, le x y → le y z → le x z
  rel_comm : ∀ x y, le (add x y) (add y x)
  rel_assoc : ∀ x y z, AntisymmRel le (add (add x y) z) (add x (add y z))
  rel_zero : ∀ x, AntisymmRel le (add x zero) x
  rel_mono : ∀ x x' y, le x x' ↔ le (add x y) (add x' y)
  rel_solvable : ∀ b y y' w, le (add b y') w → le w (add b y) → ∃ m, AntisymmRel le (add b m) w
  rel_archimedean : ∀ (s : ℕ → α) (y y' c c' : α), ¬ AntisymmRel le y y' →
    (∀ n, AntisymmRel le (add (s n) y) (add (s (n + 1)) y')) →
    ¬ ∀ n, (le c' (s n) ∧ ¬ le (s n) c') ∧ (le (s n) c ∧ ¬ le c (s n))

/-- (Internal helper, not a book item.) **In a linearly ordered cancellative commutative monoid
with `b + m` taking every value between `b + y'` and `b + y`, and with no sequence `s`, with
`s n + y = s (n + 1) + y'` at every `n` for `y ≠ y'`, lying strictly between two elements, every
`b < a` and every `c`, `d` have some `n` with `c + n • b ≤ d + n • a`.** -/
theorem aux_additiveScale_exists_nsmul_le {M : Type*} [AddCommMonoid M] [LinearOrder M]
    [IsOrderedCancelAddMonoid M]
    (hsolv : ∀ b y y' w : M, b + y' ≤ w → w ≤ b + y → ∃ m, b + m = w)
    (harch : ∀ (s : ℕ → M) (y y' c c' : M), y ≠ y' → (∀ n, s n + y = s (n + 1) + y') →
      ¬ ∀ n, c' < s n ∧ s n < c)
    {a b : M} (hab : b < a) (c d : M) : ∃ n : ℕ, c + n • b ≤ d + n • a := by
  classical
  by_contra hcon
  push Not at hcon
  let step : M → M := fun t => if h : ∃ m, b + m = t + a then h.choose else t
  let s : ℕ → M := fun n => step^[n] (d + b + a)
  have hs0 : s 0 = d + b + a := rfl
  have hsucc : ∀ n, s (n + 1) = step (s n) := fun n => Function.iterate_succ_apply' _ _ _
  have hbound : ∀ n, s n + n • b = d + b + a + n • a → s n < c + b + a := by
    intro n hn
    have h1 : s n + n • b < c + b + a + n • b := by
      rw [hn]
      calc d + b + a + n • a = (d + n • a) + (b + a) := by abel
        _ < (c + n • b) + (b + a) := add_lt_add_left (hcon n) _
        _ = c + b + a + n • b := by abel
    exact lt_of_add_lt_add_right h1
  have hex : ∀ n, s n < c + b + a → ∃ m, b + m = s n + a := by
    intro n hn
    refine hsolv b (a + a + c) (s n) (s n + a) ?_ ?_
    · rw [add_comm b]; gcongr
    · calc s n + a ≤ c + b + a + a := by gcongr
        _ = b + (a + a + c) := by abel
  have hinv : ∀ n, s n + n • b = d + b + a + n • a := by
    intro n
    induction n with
    | zero => simp [hs0]
    | succ n ih =>
      obtain ⟨m, hm⟩ := hex n (hbound n ih)
      have hstep : b + s (n + 1) = s n + a := by
        rw [hsucc]
        have h : ∃ m, b + m = s n + a := ⟨m, hm⟩
        simp only [step, dif_pos h]
        exact h.choose_spec
      calc s (n + 1) + (n + 1) • b = (b + s (n + 1)) + n • b := by rw [succ_nsmul]; abel
        _ = (s n + n • b) + a := by rw [hstep]; abel
        _ = d + b + a + (n + 1) • a := by rw [ih, succ_nsmul]; abel
  have hstep : ∀ n, s n + a = s (n + 1) + b := by
    intro n
    have h : ∃ m, b + m = s n + a := hex n (hbound n (hinv n))
    rw [hsucc]
    simp only [step, dif_pos h]
    rw [add_comm _ b]
    exact h.choose_spec.symm
  have hmono : Monotone s := monotone_nat_of_le_succ fun n => by
    have h2 : s n + b ≤ s (n + 1) + b := by rw [← hstep n]; gcongr
    exact le_of_add_le_add_right h2
  refine harch s a b (c + b + a) (d + b + b) hab.ne' hstep fun n => ⟨?_, hbound n (hinv n)⟩
  calc d + b + b < d + b + a := by gcongr
    _ = s 0 := hs0.symm
    _ ≤ s n := hmono (Nat.zero_le n)

/-- (Internal helper, not a book item.) **Let `0 < b`. If, for all naturals `m₁`, `k₁`, `m₂`,
`k₂`, `m₁ a + k₁ b ≤ m₂ a + k₂ b` holds exactly when `m₁ a' + k₁ b' ≤ m₂ a' + k₂ b'` does, then
`a' * b = a * b'`.** -/
theorem aux_additiveScale_mul_eq_mul_of_pos {a b a' b' : ℝ} (hb : 0 < b)
    (H : ∀ m₁ k₁ m₂ k₂ : ℕ, (m₁ : ℝ) * a + k₁ * b ≤ m₂ * a + k₂ * b ↔
      (m₁ : ℝ) * a' + k₁ * b' ≤ m₂ * a' + k₂ * b') :
    a' * b = a * b' := by
  have hb' : 0 < b' := by
    have h := H 0 1 0 0
    simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add, add_zero] at h
    by_contra h'
    exact absurd (h.2 (not_lt.1 h')) (not_le.2 hb)
  have Hz : ∀ (m : ℕ) (n : ℤ), (m : ℝ) * a ≤ n * b → (m : ℝ) * a' ≤ n * b' := by
    intro m n hmn
    cases n with
    | ofNat k =>
      have h := (H m 0 0 k).1
      simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Int.ofNat_eq_natCast,
        Int.cast_natCast] at h hmn ⊢
      exact h hmn
    | negSucc k =>
      have h := (H m (k + 1) 0 0).1
      simp only [Nat.cast_zero, zero_mul, add_zero, Int.cast_negSucc, Nat.cast_add,
        Nat.cast_one, neg_mul] at h hmn ⊢
      have := h (by linarith)
      linarith
  have Hz' : ∀ (m : ℕ) (n : ℤ), (n : ℝ) * b ≤ m * a → (n : ℝ) * b' ≤ m * a' := by
    intro m n hmn
    cases n with
    | ofNat k =>
      have h := (H 0 k m 0).1
      simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Int.ofNat_eq_natCast,
        Int.cast_natCast] at h hmn ⊢
      exact h hmn
    | negSucc k =>
      have h := (H 0 0 m (k + 1)).1
      simp only [Nat.cast_zero, zero_mul, add_zero, Int.cast_negSucc, Nat.cast_add,
        Nat.cast_one, neg_mul] at h hmn ⊢
      have := h (by linarith)
      linarith
  have hq : ∀ q : ℚ, ((q.num : ℤ) : ℝ) = (q.den : ℝ) * q := by
    intro q
    have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
    rw [Rat.cast_def]
    field_simp
  have hden : ∀ q : ℚ, (0 : ℝ) < q.den := fun q => by exact_mod_cast q.den_pos
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hlt : a' / b' < a / b := by rw [div_lt_div_iff₀ hb' hb]; linarith
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have e1 : (q.den : ℝ) * a' < q.num * b' := by
      rw [hq]; rw [div_lt_iff₀ hb'] at hq1; nlinarith [hden q]
    have e2 : (q.num : ℝ) * b < q.den * a := by
      rw [hq]; rw [lt_div_iff₀ hb] at hq2; nlinarith [hden q]
    have := Hz' q.den q.num e2.le
    linarith
  · have hlt : a / b < a' / b' := by rw [div_lt_div_iff₀ hb hb']; linarith
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have e1 : (q.den : ℝ) * a < q.num * b := by
      rw [hq]; rw [div_lt_iff₀ hb] at hq1; nlinarith [hden q]
    have e2 : (q.num : ℝ) * b' < q.den * a' := by
      rw [hq]; rw [lt_div_iff₀ hb'] at hq2; nlinarith [hden q]
    have := Hz q.den q.num e1.le
    linarith

/-- (Internal helper, not a book item.) **Let `b ≠ 0`. If, for all naturals `m₁`, `k₁`, `m₂`,
`k₂`, `m₁ a + k₁ b ≤ m₂ a + k₂ b` holds exactly when `m₁ a' + k₁ b' ≤ m₂ a' + k₂ b'` does, then
`a' * b = a * b'`.** -/
theorem aux_additiveScale_mul_eq_mul {a b a' b' : ℝ} (hb : b ≠ 0)
    (H : ∀ m₁ k₁ m₂ k₂ : ℕ, (m₁ : ℝ) * a + k₁ * b ≤ m₂ * a + k₂ * b ↔
      (m₁ : ℝ) * a' + k₁ * b' ≤ m₂ * a' + k₂ * b') :
    a' * b = a * b' := by
  rcases lt_or_gt_of_ne hb with hb | hb
  · have := aux_additiveScale_mul_eq_mul_of_pos (a := -a) (b := -b) (a' := -a') (b' := -b')
      (by linarith) fun m₁ k₁ m₂ k₂ => by
        have h := H m₂ k₂ m₁ k₁
        constructor <;> intro h' <;> [have := h.1 (by linarith); have := h.2 (by linarith)] <;>
          linarith
    linarith
  · exact aux_additiveScale_mul_eq_mul_of_pos hb H

namespace AdditiveScale

variable {α : Type*} (S : AdditiveScale α)

/-- (Internal helper, not a book item.) **The carrier `α` of `S`, preordered by `S.le`.** -/
@[nolint unusedArguments]
def Pt (_ : AdditiveScale α) : Type _ := α

/-- (Internal helper, not a book item.) **`S.le` as a preorder on `S.Pt`.** -/
instance : Preorder S.Pt where
  le := S.le
  le_refl x := (S.rel_total x x).elim id id
  le_trans := S.rel_trans

/-- (Internal helper, not a book item.) **`S.le` is total.** -/
instance : @Std.Total S.Pt (· ≤ ·) := ⟨S.rel_total⟩

/-- (Internal helper, not a book item.) **The classes of `AntisymmRel S.le`.** -/
def Cls : Type _ := Antisymmetrization S.Pt (· ≤ ·)

/-- (Internal helper, not a book item.) **The linear order of `S.Cls`.** -/
noncomputable instance : LinearOrder S.Cls := by
  classical exact inferInstanceAs (LinearOrder (Antisymmetrization S.Pt (· ≤ ·)))

/-- (Internal helper, not a book item.) **The class of `x`.** -/
def cls (x : α) : S.Cls := toAntisymmetrization (α := S.Pt) (· ≤ ·) x

/-- (Internal helper, not a book item.) **`S.cls x ≤ S.cls y ↔ S.le x y`.** -/
theorem cls_le_cls {x y : α} : S.cls x ≤ S.cls y ↔ S.le x y := Iff.rfl

/-- (Internal helper, not a book item.) **`S.cls x < S.cls y ↔ S.le x y ∧ ¬ S.le y x`.** -/
theorem cls_lt_cls {x y : α} : S.cls x < S.cls y ↔ S.le x y ∧ ¬ S.le y x := Iff.rfl

/-- (Internal helper, not a book item.) **`S.cls x = S.cls y ↔ AntisymmRel S.le x y`.** -/
theorem cls_eq_cls {x y : α} : S.cls x = S.cls y ↔ AntisymmRel S.le x y := Quotient.eq

/-- (Internal helper, not a book item.) **Every class is `S.cls x` for some `x`.** -/
theorem cls_surjective (a : S.Cls) : ∃ x, S.cls x = a :=
  Quotient.exists_rep a

/-- (Internal helper, not a book item.) **`AntisymmRel S.le` is transitive.** -/
theorem equiv_trans {x y z : α} (h₁ : AntisymmRel S.le x y) (h₂ : AntisymmRel S.le y z) :
    AntisymmRel S.le x z :=
  ⟨S.rel_trans _ _ _ h₁.1 h₂.1, S.rel_trans _ _ _ h₂.2 h₁.2⟩

/-- (Internal helper, not a book item.) **`S.add` respects `AntisymmRel S.le` in both
arguments.** -/
theorem add_equiv {a₁ a₂ b₁ b₂ : α} (ha : AntisymmRel S.le a₁ a₂)
    (hb : AntisymmRel S.le b₁ b₂) : AntisymmRel S.le (S.add a₁ b₁) (S.add a₂ b₂) := by
  have h1 : AntisymmRel S.le (S.add a₁ b₁) (S.add a₂ b₁) :=
    ⟨(S.rel_mono _ _ _).1 ha.1, (S.rel_mono _ _ _).1 ha.2⟩
  have h2 : AntisymmRel S.le (S.add b₁ a₂) (S.add b₂ a₂) :=
    ⟨(S.rel_mono _ _ _).1 hb.1, (S.rel_mono _ _ _).1 hb.2⟩
  exact S.equiv_trans h1 (S.equiv_trans ⟨S.rel_comm _ _, S.rel_comm _ _⟩
    (S.equiv_trans h2 ⟨S.rel_comm _ _, S.rel_comm _ _⟩))

/-- (Internal helper, not a book item.) **`S.add` on the classes.** -/
noncomputable instance : Add S.Cls where
  add := Quotient.map₂ (sa := AntisymmRel.setoid S.Pt (· ≤ ·))
    (sb := AntisymmRel.setoid S.Pt (· ≤ ·)) (sc := AntisymmRel.setoid S.Pt (· ≤ ·))
    (fun a b => S.add a b) (fun _ _ ha _ _ hb => S.add_equiv ha hb)

/-- (Internal helper, not a book item.) **`S.cls (S.add x y) = S.cls x + S.cls y`.** -/
theorem cls_add (x y : α) : S.cls (S.add x y) = S.cls x + S.cls y := rfl

/-- (Internal helper, not a book item.) **Induction on the classes.** -/
theorem cls_ind {p : S.Cls → Prop} (h : ∀ x, p (S.cls x)) (a : S.Cls) : p a := by
  obtain ⟨x, rfl⟩ := S.cls_surjective a
  exact h x

/-- (Internal helper, not a book item.) **`S.zero` on the classes.** -/
instance : Zero S.Cls := ⟨S.cls S.zero⟩

/-- (Internal helper, not a book item.) **The classes form a commutative monoid.** -/
noncomputable instance : AddCommMonoid S.Cls where
  add_assoc a b c := by
    induction a using S.cls_ind; induction b using S.cls_ind; induction c using S.cls_ind
    simp only [← cls_add]
    exact S.cls_eq_cls.2 (S.rel_assoc _ _ _)
  zero_add a := by
    induction a using S.cls_ind
    change S.cls (S.add S.zero _) = _
    exact S.cls_eq_cls.2 (S.equiv_trans ⟨S.rel_comm _ _, S.rel_comm _ _⟩ (S.rel_zero _))
  add_zero a := by
    induction a using S.cls_ind
    change S.cls (S.add _ S.zero) = _
    exact S.cls_eq_cls.2 (S.rel_zero _)
  add_comm a b := by
    induction a using S.cls_ind; induction b using S.cls_ind
    simp only [← cls_add]
    exact S.cls_eq_cls.2 ⟨S.rel_comm _ _, S.rel_comm _ _⟩
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

/-- (Internal helper, not a book item.) **The classes form an ordered cancellative monoid.** -/
instance : IsOrderedCancelAddMonoid S.Cls where
  add_le_add_left a b h c := by
    induction a using S.cls_ind; induction b using S.cls_ind; induction c using S.cls_ind
    simp only [← cls_add, cls_le_cls] at h ⊢
    exact (S.rel_mono _ _ _).1 h
  le_of_add_le_add_left a b c h := by
    induction a using S.cls_ind; induction b using S.cls_ind; induction c using S.cls_ind
    simp only [← cls_add, cls_le_cls] at h ⊢
    rw [S.rel_mono _ _ _]
    exact S.rel_trans _ _ _ (S.rel_comm _ _) (S.rel_trans _ _ _ h (S.rel_comm _ _))

/-- (Internal helper, not a book item.) **`b + y' ≤ w ≤ b + y` gives `b + m = w` for some `m`,
on the classes.** -/
theorem cls_solvable (b y y' w : S.Cls) (h₁ : b + y' ≤ w) (h₂ : w ≤ b + y) :
    ∃ m, b + m = w := by
  induction b using S.cls_ind; induction y using S.cls_ind; induction y' using S.cls_ind
  induction w using S.cls_ind
  rw [← cls_add, cls_le_cls] at h₁ h₂
  obtain ⟨m, hm⟩ := S.rel_solvable _ _ _ _ h₁ h₂
  exact ⟨S.cls m, S.cls_eq_cls.2 hm⟩

/-- (Internal helper, not a book item.) **No sequence `s` of classes with `s n + y = s (n + 1) + y'`
at every `n`, for `y ≠ y'`, lies strictly between two classes.** -/
theorem cls_archimedean (s : ℕ → S.Cls) (y y' c c' : S.Cls) (hy : y ≠ y')
    (hs : ∀ n, s n + y = s (n + 1) + y') : ¬ ∀ n, c' < s n ∧ s n < c := by
  induction y using S.cls_ind; induction y' using S.cls_ind; induction c using S.cls_ind
  induction c' using S.cls_ind
  choose t ht using fun n => S.cls_surjective (s n)
  have hs' : s = fun n => S.cls (t n) := funext fun n => (ht n).symm
  subst hs'
  simp only [← cls_add, cls_eq_cls, cls_lt_cls] at hs ⊢
  exact S.rel_archimedean t _ _ _ _ (fun h => hy (S.cls_eq_cls.2 h)) hs

/-- (Internal helper, not a book item.) **The Grothendieck group of `S.Cls`.** -/
abbrev Diff : Type _ := Algebra.GrothendieckAddGroup S.Cls

/-- (Internal helper, not a book item.) **`of a ≤ of b ↔ a ≤ b`, into `S.Diff`.** -/
theorem of_le_of {a b : S.Cls} :
    Algebra.GrothendieckAddGroup.of a ≤ (Algebra.GrothendieckAddGroup.of b : S.Diff) ↔
      a ≤ b := by
  simp [Algebra.GrothendieckAddGroup.of, ← AddLocalization.mk_zero_eq_addMonoidOf_mk,
    AddLocalization.mk_le_mk]

/-- (Internal helper, not a book item.) **`S.Diff` is Archimedean.** -/
instance : Archimedean S.Diff where
  arch x {y} hy := by
    revert hy
    induction x using AddLocalization.ind with | H x => ?_
    induction y using AddLocalization.ind with | H y => ?_
    obtain ⟨c, ⟨d, -⟩⟩ := x
    obtain ⟨a, ⟨b, -⟩⟩ := y
    intro hy
    rw [← AddLocalization.mk_zero, AddLocalization.mk_lt_mk] at hy
    simp only [ZeroMemClass.coe_zero, zero_add] at hy
    obtain ⟨n, hn⟩ := aux_additiveScale_exists_nsmul_le S.cls_solvable S.cls_archimedean hy c d
    refine ⟨n, ?_⟩
    rw [AddLocalization.mk_nsmul, AddLocalization.mk_le_mk]
    simpa [add_comm _ c] using hn

/-- (Internal helper, not a book item.) **Some `f : α → ℝ` has `f (S.add x y) = f x + f y` and
`S.le x y ↔ f x ≤ f y` at every `x`, `y`.** -/
theorem exists_additive_real :
    ∃ f : α → ℝ, (∀ x y, f (S.add x y) = f x + f y) ∧ ∀ x y, S.le x y ↔ f x ≤ f y := by
  obtain ⟨φ, hφ⟩ := Archimedean.exists_orderAddMonoidHom_real_injective S.Diff
  have hmono : StrictMono φ := (OrderHomClass.mono φ).strictMono_of_injective hφ
  refine ⟨fun x => φ (Algebra.GrothendieckAddGroup.of (S.cls x)), fun x y => ?_, fun x y => ?_⟩
  · simp only [cls_add, map_add]
  · rw [hmono.le_iff_le, S.of_le_of, cls_le_cls]

/-- (Internal helper, not a book item.) **Let `f` and `g` each have `f (S.add x y) = f x + f y`
and `S.le x y ↔ f x ≤ f y` at every `x`, `y`, and let `u` not be `AntisymmRel S.le` to
`S.zero`. Then `g = c * f` for some real `c > 0`.** -/
theorem additive_real_unique (f g : α → ℝ) (hfa : ∀ x y, f (S.add x y) = f x + f y)
    (hfl : ∀ x y, S.le x y ↔ f x ≤ f y) (hga : ∀ x y, g (S.add x y) = g x + g y)
    (hgl : ∀ x y, S.le x y ↔ g x ≤ g y) (u : α) (hu : ¬ AntisymmRel S.le u S.zero) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, g x = c * f x := by
  have hf0 : f S.zero = 0 := by
    have h := hfa S.zero S.zero
    have h1 := (hfl _ _).1 (S.rel_zero S.zero).1
    have h2 := (hfl _ _).1 (S.rel_zero S.zero).2
    linarith
  have hg0 : g S.zero = 0 := by
    have h := hga S.zero S.zero
    have h1 := (hgl _ _).1 (S.rel_zero S.zero).1
    have h2 := (hgl _ _).1 (S.rel_zero S.zero).2
    linarith
  have hfg : ∀ x y, f x ≤ f y ↔ g x ≤ g y := fun x y => (hfl x y).symm.trans (hgl x y)
  have hfu : f u ≠ 0 := by
    intro h
    exact hu ⟨(hfl _ _).2 (by rw [h, hf0]), (hfl _ _).2 (by rw [h, hf0])⟩
  have hnat : ∀ (n : ℕ) (x : α), ∃ y, f y = n * f x ∧ g y = n * g x := by
    intro n x
    induction n with
    | zero => exact ⟨S.zero, by simp [hf0], by simp [hg0]⟩
    | succ n ih =>
      obtain ⟨y, hy1, hy2⟩ := ih
      exact ⟨S.add y x, by rw [hfa, hy1]; push_cast; ring, by rw [hga, hy2]; push_cast; ring⟩
  have hcomb : ∀ (m k : ℕ) (x : α), ∃ y, f y = m * f x + k * f u ∧ g y = m * g x + k * g u := by
    intro m k x
    obtain ⟨y₁, h₁, h₁'⟩ := hnat m x
    obtain ⟨y₂, h₂, h₂'⟩ := hnat k u
    exact ⟨S.add y₁ y₂, by rw [hfa, h₁, h₂], by rw [hga, h₁', h₂']⟩
  have key : ∀ x, g x * f u = f x * g u := by
    intro x
    refine aux_additiveScale_mul_eq_mul hfu fun m₁ k₁ m₂ k₂ => ?_
    obtain ⟨y, hy, hy'⟩ := hcomb m₁ k₁ x
    obtain ⟨z, hz, hz'⟩ := hcomb m₂ k₂ x
    rw [← hy, ← hz, ← hy', ← hz']
    exact hfg y z
  have hgu : 0 < g u / f u := by
    have hsign := hfg u S.zero
    have hsign' := hfg S.zero u
    rw [hf0, hg0] at hsign hsign'
    rcases lt_or_gt_of_ne hfu with h | h
    · have : g u < 0 := by
        rcases lt_or_ge (g u) 0 with h' | h'
        · exact h'
        · exact absurd (hsign'.2 h') (not_le.2 h)
      exact div_pos_of_neg_of_neg this h
    · have : 0 < g u := by
        rcases lt_or_ge 0 (g u) with h' | h'
        · exact h'
        · exact absurd (hsign.2 h') (not_le.2 h)
      exact div_pos this h
  refine ⟨g u / f u, hgu, fun x => ?_⟩
  field_simp
  linarith [key x]

end AdditiveScale

end Papers.KahnemanTversky1979.Appendix
