/-
`exams/pdf/mit-14121/MIT14121-PS6.pdf` — MIT 14.121 Problem Set 6, Question 3: technology and
skill. Externally authored problem set; not a Rubinstein book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS6.md`, entries
`MIT6-P3-T1`, `MIT6-P3-T2-W1`, `MIT6-P3-T2-W2`, `MIT6-P3-T3` and `MIT6-P3-T3-TYP`.
-/

import Exams.MIT14121.DemandElasticity
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Extr

namespace Exams.MIT14121.PS6

set_option linter.style.longLine false in
/-- **`exams/pdf/mit-14121/MIT14121-PS6.pdf` — MIT 14.121 Problem Set 6, Question 3(a).**
`HasIncreasingDifferencesInSkill G H` holds when, for all skill levels `s ≤ s'`,
`H s' - H s ≤ G s' - G s`.

`ANSWER-FORM: OURS — the document prints only the instruction to supply it; this object is ours, not the source's.`

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS6.md`, entry
`MIT6-P3-T1`, its `— (definiens) —` row. -/
def HasIncreasingDifferencesInSkill (G : ℝ → ℝ) (H : ℝ → ℝ) : Prop :=
  ∀ s s' : ℝ, s ≤ s' → H s' - H s ≤ G s' - G s

/-- **`exams/pdf/mit-14121/MIT14121-PS6.pdf` — MIT 14.121 Problem Set 6, Question 3(a).** Let
`G`, `H` and `c` be real functions of the skill level. If `HasIncreasingDifferencesInSkill G H`,
then for every set `S` of skill levels: if `s` is the greatest maximizer over `S` of
`x ↦ H x - c x` and `s'` the greatest maximizer over `S` of `x ↦ G x - c x`, then `s ≤ s'`.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS6.md`, entry
`MIT6-P3-T1`, its `— (conclusion) —` row. -/
theorem greatest_maximizer_le_of_hasIncreasingDifferencesInSkill (G : ℝ → ℝ) (H : ℝ → ℝ)
    (c : ℝ → ℝ) :
    HasIncreasingDifferencesInSkill G H →
      ∀ (S : Set ℝ) (s s' : ℝ),
        IsGreatest {x | x ∈ S ∧ IsMaxOn (fun x => H x - c x) S x} s →
        IsGreatest {x | x ∈ S ∧ IsMaxOn (fun x => G x - c x) S x} s' → s ≤ s' := by
  intro hID S s s' hs hs'
  exact aux_le_of_isMaxOn_of_isGreatest_singleCrossing (f := fun x => H x - c x)
    (g := fun x => G x - c x) (fun q _ q' _ hqq' h => by linarith [hID q q' hqq'])
    hs.1.1 hs.1.2 hs'

-- (Internal helper, not a book item.)
theorem aux_isGreatest_maximizers_pair_of_le (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hf : f a ≤ f b) :
    IsGreatest {x | x ∈ ({a, b} : Set ℝ) ∧ IsMaxOn f {a, b} x} b := by
  refine ⟨⟨Set.mem_insert_of_mem a (Set.mem_singleton b), isMaxOn_iff.mpr ?_⟩, ?_⟩
  · rintro x (rfl | rfl)
    · exact hf
    · exact le_rfl
  · rintro x ⟨hx, -⟩
    rcases hx with rfl | rfl
    · exact hab
    · exact le_rfl

-- (Internal helper, not a book item.)
theorem aux_isGreatest_maximizers_pair_of_lt (f : ℝ → ℝ) {a b : ℝ} (hf : f b < f a) :
    IsGreatest {x | x ∈ ({a, b} : Set ℝ) ∧ IsMaxOn f {a, b} x} a := by
  refine ⟨⟨Set.mem_insert a {b}, isMaxOn_iff.mpr ?_⟩, ?_⟩
  · rintro x (rfl | rfl)
    · exact le_rfl
    · exact hf.le
  · rintro x ⟨hx, hmax⟩
    rcases hx with rfl | rfl
    · exact le_rfl
    · exact absurd (isMaxOn_iff.mp hmax _ (Set.mem_insert _ _)) (not_le.mpr hf)

-- (Internal helper, not a book item.)
theorem aux_hasIncreasingDifferencesInSkill_of_greatest_maximizer_le (G H : ℝ → ℝ)
    (h : ∀ c : ℝ → ℝ, ∀ (S : Set ℝ) (s s' : ℝ),
      IsGreatest {x | x ∈ S ∧ IsMaxOn (fun x => H x - c x) S x} s →
      IsGreatest {x | x ∈ S ∧ IsMaxOn (fun x => G x - c x) S x} s' → s ≤ s') :
    HasIncreasingDifferencesInSkill G H := by
  intro a b hab
  by_contra hlt
  have hlt' : G b - H b < G a - H a := by linarith [not_le.mp hlt]
  have h0 : H a - H a ≤ H b - H b := by rw [sub_self, sub_self]
  have hba : b ≤ a := h H {a, b} b a
    (aux_isGreatest_maximizers_pair_of_le (fun x => H x - H x) hab h0)
    (aux_isGreatest_maximizers_pair_of_lt (fun x => G x - H x) hlt')
  have hEq : a = b := le_antisymm hab hba
  subst hEq
  exact hlt (by rw [sub_self, sub_self])

set_option linter.style.longLine false in
/-- **`exams/pdf/mit-14121/MIT14121-PS6.pdf` — MIT 14.121 Problem Set 6, Question 3(a), second sentence.**
There is no `C : (ℝ → ℝ) → (ℝ → ℝ) → Prop` such that: `HasIncreasingDifferencesInSkill G H` implies
`C G H` for all `G` and `H`; `C G H` holds and `HasIncreasingDifferencesInSkill G H` fails for some
`G` and `H`; and, for all `G`, `H` and `c` with `C G H` and every set `S` of skill levels, if `s` is
the greatest maximizer over `S` of `x ↦ H x - c x` and `s'` the greatest maximizer over `S` of
`x ↦ G x - c x`, then `s ≤ s'`.

`READING: OURS — [MIT14121-PS6] p. 1 prints only the question and no formula; R is ours, not the source's.`

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS6.md`, entry
`MIT6-P3-T2-W1`, its `— (our reading R) —` and `— (conclusion) —` rows. -/
theorem not_exists_weaker_than_hasIncreasingDifferencesInSkill_greatest_maximizer_le :
    ¬ ∃ C : (ℝ → ℝ) → (ℝ → ℝ) → Prop,
      (∀ G H : ℝ → ℝ, HasIncreasingDifferencesInSkill G H → C G H) ∧
      (∃ G H : ℝ → ℝ, C G H ∧ ¬ HasIncreasingDifferencesInSkill G H) ∧
      ∀ G H c : ℝ → ℝ, C G H →
        ∀ (S : Set ℝ) (s s' : ℝ),
          IsGreatest {x | x ∈ S ∧ IsMaxOn (fun x => H x - c x) S x} s →
          IsGreatest {x | x ∈ S ∧ IsMaxOn (fun x => G x - c x) S x} s' → s ≤ s' := by
  rintro ⟨C, -, ⟨G, H, hC, hnot⟩, hres⟩
  exact hnot (aux_hasIncreasingDifferencesInSkill_of_greatest_maximizer_le G H
    fun c => hres G H c hC)

set_option linter.style.longLine false in
/-- **`exams/pdf/mit-14121/MIT14121-PS6.pdf` — MIT 14.121 Problem Set 6, Question 3(a), second sentence.**
There is no `C : (ℝ → ℝ) → (ℝ → ℝ) → Prop` such that: `C G H` holds and
`HasIncreasingDifferencesInSkill G H` fails for some `G` and `H`; and, for all `G`, `H` and `c`
with `C G H` and every set `S` of skill levels, if `s` is the greatest maximizer over `S` of
`x ↦ H x - c x` and `s'` the greatest maximizer over `S` of `x ↦ G x - c x`, then `s ≤ s'`.

`READING: OURS — [MIT14121-PS6] p. 1 prints only the question and no formula; R is ours, not the source's.`

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS6.md`, entry
`MIT6-P3-T2-W2`, its `— (our reading R) —` and `— (conclusion) —` rows. -/
theorem not_exists_not_imp_hasIncreasingDifferencesInSkill_greatest_maximizer_le :
    ¬ ∃ C : (ℝ → ℝ) → (ℝ → ℝ) → Prop,
      (∃ G H : ℝ → ℝ, C G H ∧ ¬ HasIncreasingDifferencesInSkill G H) ∧
      ∀ G H c : ℝ → ℝ, C G H →
        ∀ (S : Set ℝ) (s s' : ℝ),
          IsGreatest {x | x ∈ S ∧ IsMaxOn (fun x => H x - c x) S x} s →
          IsGreatest {x | x ∈ S ∧ IsMaxOn (fun x => G x - c x) S x} s' → s ≤ s' := by
  rintro ⟨C, ⟨G, H, hC, hnot⟩, hres⟩
  exact hnot (aux_hasIncreasingDifferencesInSkill_of_greatest_maximizer_le G H
    fun c => hres G H c hC)

-- (Internal helper, not a book item.)
noncomputable def aux_jumpSkillSelection (t : ℝ) : ℝ := if t < -1 then 0 else 1

-- (Internal helper, not a book item.)
theorem aux_isGreatest_jumpSkillSelection (t : ℝ) :
    IsGreatest (Prod.snd '' {p : Bool × ℝ | p ∈ Set.univ ×ˢ ({0, 1} : Set ℝ) ∧
      IsMaxOn (fun q : Bool × ℝ =>
        cond q.1 ((fun s => 2 * s) q.2 - (fun s => s) q.2 - max (-t) 0)
          ((fun _ => (0 : ℝ)) q.2 - (fun s => s) q.2))
        (Set.univ ×ˢ ({0, 1} : Set ℝ)) p}) (aux_jumpSkillSelection t) := by
  unfold aux_jumpSkillSelection
  split_ifs with ht
  · have hk : max (-t) 0 = -t := max_eq_left (by linarith)
    refine ⟨⟨(false, 0), ⟨⟨trivial, by simp⟩, ?_⟩, rfl⟩, ?_⟩
    · rw [isMaxOn_iff]
      rintro ⟨b, s⟩ ⟨-, hs⟩
      rcases hs with rfl | rfl <;> cases b <;> simp [hk] <;> linarith
    · rintro x ⟨⟨b, s⟩, ⟨⟨-, hs⟩, hmax⟩, rfl⟩
      rw [isMaxOn_iff] at hmax
      have h0 := hmax (false, 0) ⟨trivial, by simp⟩
      rcases hs with rfl | rfl
      · simp
      · exfalso; cases b <;> simp [hk] at h0 <;> linarith
  · have hk : max (-t) 0 ≤ 1 := max_le (by linarith) (by norm_num)
    have hk0 : 0 ≤ max (-t) 0 := le_max_right _ _
    refine ⟨⟨(true, 1), ⟨⟨trivial, by simp⟩, ?_⟩, rfl⟩, ?_⟩
    · rw [isMaxOn_iff]
      rintro ⟨b, s⟩ ⟨-, hs⟩
      rcases hs with rfl | rfl <;> cases b <;> simp <;> linarith
    · rintro x ⟨⟨b, s⟩, ⟨⟨-, hs⟩, -⟩, rfl⟩
      rcases hs with rfl | rfl <;> simp

-- (Internal helper, not a book item.)
theorem aux_not_continuous_jumpSkillSelection : ¬ Continuous aux_jumpSkillSelection := by
  intro hc
  have h := intermediate_value_univ (-2) 0 hc
  have : (1 / 2 : ℝ) ∈ Set.Icc (aux_jumpSkillSelection (-2)) (aux_jumpSkillSelection 0) := by
    simp [aux_jumpSkillSelection]; norm_num
  obtain ⟨t, ht⟩ := h this
  unfold aux_jumpSkillSelection at ht
  split_ifs at ht <;> norm_num at ht

-- (Internal helper, not a book item.)
theorem aux_not_continuous_greatest_selected_skill_of_falling_technology_cost :
    ¬ ∀ (G H c : ℝ → ℝ) (S : Set ℝ) (k : ℝ → ℝ),
      HasIncreasingDifferencesInSkill G H → Continuous k → Antitone k →
      (∀ M : ℝ, ∃ t : ℝ, M ≤ k t) → (∃ T : ℝ, ∀ t : ℝ, T ≤ t → k t = 0) →
      ∀ σ : ℝ → ℝ,
        (∀ t : ℝ, IsGreatest (Prod.snd '' {p : Bool × ℝ | p ∈ Set.univ ×ˢ S ∧
          IsMaxOn (fun q : Bool × ℝ => cond q.1 (G q.2 - c q.2 - k t) (H q.2 - c q.2))
            (Set.univ ×ˢ S) p}) (σ t)) →
        Continuous σ := by
  intro hP
  refine aux_not_continuous_jumpSkillSelection (hP (fun s => 2 * s) (fun _ => 0) (fun s => s)
    {0, 1} (fun t => max (-t) 0) ?_ ?_ ?_ ?_ ?_ aux_jumpSkillSelection
    aux_isGreatest_jumpSkillSelection)
  · intro s s' h; simp; linarith
  · fun_prop
  · intro a b h; simp only; exact max_le_max (by linarith) le_rfl
  · intro M; exact ⟨-M, by simp⟩
  · exact ⟨0, fun t ht => max_eq_right (by linarith)⟩

set_option linter.style.longLine false in
/-- **`exams/pdf/mit-14121/MIT14121-PS6.pdf` — MIT 14.121 Problem Set 6, Question 3(b), third sentence.**

`READING: OURS — [MIT14121-PS6] p. 1 prints only the question and no formula; R is ours, not the source's.`

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS6.md`, entry
`MIT6-P3-T3`, its `— (our reading R) —` and `— (conclusion) —` rows. -/
theorem not_continuous_greatest_selected_skill_of_falling_technology_cost :
    ¬ ∀ (G H c : ℝ → ℝ) (S : Set ℝ) (k : ℝ → ℝ),
      HasIncreasingDifferencesInSkill G H → Continuous k → Antitone k →
      (∀ M : ℝ, ∃ t : ℝ, M ≤ k t) → (∃ T : ℝ, ∀ t : ℝ, T ≤ t → k t = 0) →
      ∀ σ : ℝ → ℝ,
        (∀ t : ℝ, IsGreatest (Prod.snd '' {p : Bool × ℝ | p ∈ Set.univ ×ˢ S ∧
          IsMaxOn (fun q : Bool × ℝ => cond q.1 (G q.2 - c q.2 - k t) (H q.2 - c q.2))
            (Set.univ ×ˢ S) p}) (σ t)) →
        Continuous σ :=
  aux_not_continuous_greatest_selected_skill_of_falling_technology_cost

-- (Internal helper, not a book item.)
abbrev AuxTypData := {d : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) //
  HasIncreasingDifferencesInSkill d.1 d.2.1 ∧ Continuous d.2.2.2 ∧ Antitone d.2.2.2 ∧
    (∀ M : ℝ, ∃ t : ℝ, M ≤ d.2.2.2 t) ∧ (∃ T : ℝ, ∀ t : ℝ, T ≤ t → d.2.2.2 t = 0)}

-- (Internal helper, not a book item.)
def aux_typSwitchRegion : Set AuxTypData := {d |
  d.1.2.1 1 - d.1.2.2.1 1 < d.1.2.1 0 - d.1.2.2.1 0 ∧
  d.1.1 0 - d.1.2.2.1 0 < d.1.1 1 - d.1.2.2.1 1 ∧
  d.1.2.1 0 - d.1.2.2.1 0 < d.1.1 1 - d.1.2.2.1 1}

-- (Internal helper, not a book item.)
theorem aux_isOpen_typSwitchRegion : IsOpen aux_typSwitchRegion := by
  have hG : ∀ x : ℝ, Continuous fun d : AuxTypData => d.1.1 x := fun x => by fun_prop
  have hH : ∀ x : ℝ, Continuous fun d : AuxTypData => d.1.2.1 x := fun x => by fun_prop
  have hc : ∀ x : ℝ, Continuous fun d : AuxTypData => d.1.2.2.1 x := fun x => by fun_prop
  exact (isOpen_lt ((hH 1).sub (hc 1)) ((hH 0).sub (hc 0))).inter
    ((isOpen_lt ((hG 0).sub (hc 0)) ((hG 1).sub (hc 1))).inter
      (isOpen_lt ((hH 0).sub (hc 0)) ((hG 1).sub (hc 1))))

-- (Internal helper, not a book item.)
def aux_typSwitchDatum : AuxTypData :=
  ⟨((fun s => 2 * s), (fun _ => 0), (fun s => s), (fun t => max (-t) 0)),
    by intro s s' h; simp; linarith,
    by fun_prop,
    by intro a b h; simp only; exact max_le_max (by linarith) le_rfl,
    by intro M; exact ⟨-M, by simp⟩,
    ⟨0, fun t ht => max_eq_right (by linarith)⟩⟩

-- (Internal helper, not a book item.)
theorem aux_typSwitchDatum_mem : aux_typSwitchDatum ∈ aux_typSwitchRegion := by
  simp only [aux_typSwitchRegion, aux_typSwitchDatum, Set.mem_setOf_eq]
  norm_num

-- (Internal helper, not a book item.)
noncomputable def aux_typSwitchSelection (d : AuxTypData) (t : ℝ) : ℝ :=
  if d.1.1 1 - d.1.2.2.1 1 - (d.1.2.1 0 - d.1.2.2.1 0) < d.1.2.2.2 t then 0 else 1

-- (Internal helper, not a book item.)
theorem aux_isGreatest_typSwitchSelection (d : AuxTypData) (hd : d ∈ aux_typSwitchRegion)
    (t : ℝ) :
    IsGreatest (Prod.snd '' {p : Bool × ℝ | p ∈ Set.univ ×ˢ ({0, 1} : Set ℝ) ∧
      IsMaxOn (fun q : Bool × ℝ => cond q.1 (d.1.1 q.2 - d.1.2.2.1 q.2 - d.1.2.2.2 t)
        (d.1.2.1 q.2 - d.1.2.2.1 q.2)) (Set.univ ×ˢ ({0, 1} : Set ℝ)) p})
      (aux_typSwitchSelection d t) := by
  obtain ⟨h1, h2, h3⟩ := hd
  unfold aux_typSwitchSelection
  split_ifs with hk
  · refine ⟨⟨(false, 0), ⟨⟨trivial, by simp⟩, ?_⟩, rfl⟩, ?_⟩
    · rw [isMaxOn_iff]
      rintro ⟨b, s⟩ ⟨-, hs⟩
      rcases hs with rfl | rfl <;> cases b <;> simp <;> linarith
    · rintro x ⟨⟨b, s⟩, ⟨⟨-, hs⟩, hmax⟩, rfl⟩
      rw [isMaxOn_iff] at hmax
      have h0 := hmax (false, 0) ⟨trivial, by simp⟩
      rcases hs with rfl | rfl
      · simp
      · exfalso; cases b <;> simp at h0 <;> linarith
  · have hk' := not_lt.mp hk
    refine ⟨⟨(true, 1), ⟨⟨trivial, by simp⟩, ?_⟩, rfl⟩, ?_⟩
    · rw [isMaxOn_iff]
      rintro ⟨b, s⟩ ⟨-, hs⟩
      rcases hs with rfl | rfl <;> cases b <;> simp <;> linarith
    · rintro x ⟨⟨b, s⟩, ⟨⟨-, hs⟩, -⟩, rfl⟩
      rcases hs with rfl | rfl <;> simp

-- (Internal helper, not a book item.)
theorem aux_not_continuous_typSwitchSelection (d : AuxTypData)
    (hd : d ∈ aux_typSwitchRegion) : ¬ Continuous (aux_typSwitchSelection d) := by
  intro hcont
  obtain ⟨-, -, h3⟩ := hd
  obtain ⟨-, -, -, hM, T, hT⟩ := d.2
  obtain ⟨t0, ht0⟩ := hM (d.1.1 1 - d.1.2.2.1 1 - (d.1.2.1 0 - d.1.2.2.1 0) + 1)
  have hs0 : aux_typSwitchSelection d t0 = 0 := by
    unfold aux_typSwitchSelection; rw [if_pos (by linarith)]
  have hs1 : aux_typSwitchSelection d T = 1 := by
    unfold aux_typSwitchSelection; rw [if_neg (by rw [hT T le_rfl]; linarith)]
  have h := intermediate_value_univ t0 T hcont
  have hhalf : (1 / 2 : ℝ) ∈
      Set.Icc (aux_typSwitchSelection d t0) (aux_typSwitchSelection d T) := by
    rw [hs0, hs1]; norm_num
  obtain ⟨t, ht⟩ := h hhalf
  unfold aux_typSwitchSelection at ht
  split_ifs at ht <;> norm_num at ht

-- (Internal helper, not a book item.)
theorem aux_not_generic_continuous_greatest_selected_skill_of_falling_technology_cost :
    ¬ ∀ S : Set ℝ, ∃ V : Set {d : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) //
        HasIncreasingDifferencesInSkill d.1 d.2.1 ∧ Continuous d.2.2.2 ∧ Antitone d.2.2.2 ∧
          (∀ M : ℝ, ∃ t : ℝ, M ≤ d.2.2.2 t) ∧ (∃ T : ℝ, ∀ t : ℝ, T ≤ t → d.2.2.2 t = 0)},
      IsOpen V ∧ Dense V ∧
        ∀ d ∈ V, ∀ G H c k : ℝ → ℝ, d.1 = (G, H, c, k) →
          ∀ σ : ℝ → ℝ,
            (∀ t : ℝ, IsGreatest (Prod.snd '' {p : Bool × ℝ | p ∈ Set.univ ×ˢ S ∧
              IsMaxOn (fun q : Bool × ℝ => cond q.1 (G q.2 - c q.2 - k t) (H q.2 - c q.2))
                (Set.univ ×ˢ S) p}) (σ t)) →
            Continuous σ := by
  intro hP
  obtain ⟨V, -, hVd, hV⟩ := hP {0, 1}
  obtain ⟨d, hdU, hdV⟩ :=
    hVd.inter_open_nonempty aux_typSwitchRegion aux_isOpen_typSwitchRegion
      ⟨aux_typSwitchDatum, aux_typSwitchDatum_mem⟩
  exact aux_not_continuous_typSwitchSelection d hdU
    (hV d hdV _ _ _ _ rfl (aux_typSwitchSelection d) (aux_isGreatest_typSwitchSelection d hdU))

set_option linter.style.longLine false in
/-- **`exams/pdf/mit-14121/MIT14121-PS6.pdf` — MIT 14.121 Problem Set 6, Question 3(b), third sentence.**

`READING: OURS — [MIT14121-PS6] p. 1 prints only the question and no formula; R is ours, not the source's.`

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS6.md`, entry
`MIT6-P3-T3-TYP`, its `— (our reading R) —` and `— (conclusion) —` rows. -/
theorem not_generic_continuous_greatest_selected_skill_of_falling_technology_cost :
    ¬ ∀ S : Set ℝ, ∃ V : Set {d : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) //
        HasIncreasingDifferencesInSkill d.1 d.2.1 ∧ Continuous d.2.2.2 ∧ Antitone d.2.2.2 ∧
          (∀ M : ℝ, ∃ t : ℝ, M ≤ d.2.2.2 t) ∧ (∃ T : ℝ, ∀ t : ℝ, T ≤ t → d.2.2.2 t = 0)},
      IsOpen V ∧ Dense V ∧
        ∀ d ∈ V, ∀ G H c k : ℝ → ℝ, d.1 = (G, H, c, k) →
          ∀ σ : ℝ → ℝ,
            (∀ t : ℝ, IsGreatest (Prod.snd '' {p : Bool × ℝ | p ∈ Set.univ ×ˢ S ∧
              IsMaxOn (fun q : Bool × ℝ => cond q.1 (G q.2 - c q.2 - k t) (H q.2 - c q.2))
                (Set.univ ×ˢ S) p}) (σ t)) →
            Continuous σ :=
  aux_not_generic_continuous_greatest_selected_skill_of_falling_technology_cost

end Exams.MIT14121.PS6
