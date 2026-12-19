# Coalition values and repair costs

These classifications compare the Lean statements with [the accompanying manuscript](../../papers/Shapley1953/main.tex). Historical results use the modern formulations specified there. They have no upstream review status. The source module and line, full signature, and kernel dependencies appear in [the companion TSV](../../papers/Shapley1953/assumptions.tsv).

### Balance · Papers.Shapley1953.proper

Manuscript §6 · def · line 14

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `(I : Type)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Codomain | `Finset (Finset I)` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Balance · Papers.Shapley1953.mem_proper

Manuscript §6 · theorem · line 17

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(S : Finset I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `S ∈ proper I ↔ S.Nonempty ∧ S ≠ Finset.univ` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Balance · Papers.Shapley1953.inc

Manuscript §6 · def · line 20

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(S : Finset I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(i : I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `ℝ` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Balance · Papers.Shapley1953.dot

Manuscript §6 · def · line 21

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(A : Finset (Finset I))` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(w v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `ℝ` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Balance · Papers.Shapley1953.cover

Manuscript §6 · def · line 22

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(A : Finset (Finset I))` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(w : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(i : I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `ℝ` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Balance · Papers.Shapley1953.Balanced

Manuscript §6 · def · line 23

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(A : Finset (Finset I))` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(w : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Prop` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Balance · Papers.Shapley1953.Feasible

Manuscript §6 · def · line 25

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Quantified object | `(A : Finset (Finset I))` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(b : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Prop` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Balance · Papers.Shapley1953.incidence

Manuscript §6 · theorem · line 28

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(S : Finset I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(x : I → ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `∑ i, inc S i * x i = ∑ i ∈ S, x i` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Balance · Papers.Shapley1953.accounts

Manuscript §6 · theorem · line 32

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(A : Finset (Finset I))` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(w : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(x : I → ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `∑ S ∈ A, w S * ∑ i ∈ S, x i = ∑ i, cover A w i * x i` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Balance · Papers.Shapley1953.necessity

Manuscript §6 · theorem · line 37

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `{A : Finset (Finset I)}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `{b : ℝ}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(hf : Feasible A v b)` | FAITHFUL | Feasible A v b |
| Quantified object | `(w : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Balanced collection | `(hw : Balanced A w)` | FAITHFUL | Nonnegative weights cover each player once. |
| Conclusion | `dot A w v ≤ b` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Balance · Papers.Shapley1953.Certified

Manuscript §6 · def · line 45

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(A : Finset (Finset I))` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(b : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(r : Row I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Prop` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Balance · Papers.Shapley1953.dot_blend

Manuscript §6 · theorem · line 50

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(A : Finset (Finset I))` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(w u v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(a b : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `dot A (fun S => a * w S + b * u S) v = a * dot A w v + b * dot A u v` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Balance · Papers.Shapley1953.cert_blend

Manuscript §6 · theorem · line 55

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `{A : Finset (Finset I)}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `{b : ℝ}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(r s : Row I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(hr : Certified A v b r)` | FAITHFUL | Certified A v b r |
| Explicit premise | `(hs : Certified A v b s)` | FAITHFUL | Certified A v b s |
| Quantified object | `(a d : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(ha : 0 ≤ a)` | FAITHFUL | 0 ≤ a |
| Explicit premise | `(hd : 0 ≤ d)` | FAITHFUL | 0 ≤ d |
| Conclusion | `Certified A v b (blend a d r s)` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Balance · Papers.Shapley1953.zero_cert

Manuscript §6 · theorem · line 70

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Quantified object | `{A : Finset (Finset I)}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `{b : ℝ}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(ha : ∀ S ∈ A, S.Nonempty)` | FAITHFUL | ∀ S ∈ A, S.Nonempty |
| Balanced collection | `(h : ∀ (w : Game I), Balanced A w → dot A w v ≤ b)` | FAITHFUL | Nonnegative weights cover each player once. |
| Quantified object | `(r : Row I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(hr : Certified A v b r)` | FAITHFUL | Certified A v b r |
| Explicit premise | `(hz : ∀ (i : I), r.1 i = 0)` | FAITHFUL | ∀ (i : I), r.1 i = 0 |
| Conclusion | `r.2 ≤ 0` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Balance · Papers.Shapley1953.duality

Manuscript §6 · theorem · line 101

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Quantified object | `(A : Finset (Finset I))` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(ha : ∀ S ∈ A, S.Nonempty)` | FAITHFUL | ∀ S ∈ A, S.Nonempty |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(b : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `Feasible A v b ↔ ∀ (w : Game I), Balanced A w → dot A w v ≤ b` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Balance · Papers.Shapley1953.core_feasible

Manuscript §6 · theorem · line 130

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Zero empty worth | `(hv : Normal v)` | FAITHFUL | The game is normalized at the empty coalition. |
| Conclusion | `(∃ x, Core v x) ↔ Feasible (proper I) v (v Finset.univ)` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Balance · Papers.Shapley1953.bondareva_shapley

Manuscript §6 · theorem · line 143

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Zero empty worth | `(hv : Normal v)` | FAITHFUL | The game is normalized at the empty coalition. |
| Conclusion | `(∃ x, Core v x) ↔ ∀ (w : Game I), Balanced (proper I) w → dot (proper I) w v ≤ v Finset.univ` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Characterization · Papers.Shapley1953.unitGame

Manuscript §3 · def · line 13

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(T : Finset I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(a : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Game I` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Characterization · Papers.Shapley1953.mix

Manuscript §3 · def · line 14

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(A : Finset (Finset I))` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(c : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Game I` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Characterization · Papers.Shapley1953.triangular

Manuscript §3 · theorem · line 18

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(A : Finset (Finset I))` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `∃ c, ∀ S ∈ A, mix A c S = v S` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Characterization · Papers.Shapley1953.expansion

Manuscript §3 · theorem · line 42

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Finite player set | `[Finite I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Zero empty worth | `(hv : Normal v)` | FAITHFUL | The game is normalized at the empty coalition. |
| Conclusion | `∃ A c, (∀ T ∈ A, T.Nonempty) ∧ v = mix A c` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Characterization · Papers.Shapley1953.normal_mix

Manuscript §3 · theorem · line 58

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `{A : Finset (Finset I)}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(c : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(h : ∀ T ∈ A, T.Nonempty)` | FAITHFUL | ∀ T ∈ A, T.Nonempty |
| Conclusion | `Normal (mix A c)` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Characterization · Papers.Shapley1953.split_mix

Manuscript §3 · theorem · line 65

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `{A : Finset (Finset I)}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `{T : Finset I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(h : T ∈ A)` | FAITHFUL | T ∈ A |
| Quantified object | `(c : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `mix A c = mix (A.erase T) c + unitGame T (c T)` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Characterization · Papers.Shapley1953.outsider

Manuscript §3 · theorem · line 71

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `{T : Finset I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `{i : I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(hi : i ∉ T)` | FAITHFUL | i ∉ T |
| Quantified object | `(a : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(S : Finset I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `delta (unitGame T a) i S = 0` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Characterization · Papers.Shapley1953.local_of_add

Manuscript §3 · theorem · line 81

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `{f : Rule I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(ha : AddRule f)` | FAITHFUL | AddRule f |
| Explicit premise | `(hn : NullRule f)` | FAITHFUL | NullRule f |
| Conclusion | `LocalRule f` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Characterization · Papers.Shapley1953.local_of_mono

Manuscript §3 · theorem · line 93

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `{f : Rule I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(h : StrongMono f)` | FAITHFUL | StrongMono f |
| Conclusion | `LocalRule f` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Characterization · Papers.Shapley1953.marginality_unique

Manuscript §3 · theorem · line 98

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `{f : Rule I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(he : Efficient f)` | FAITHFUL | Efficient f |
| Explicit premise | `(hs : SymmetricRule f)` | FAITHFUL | SymmetricRule f |
| Explicit premise | `(hl : LocalRule f)` | FAITHFUL | LocalRule f |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Zero empty worth | `(hv : Normal v)` | FAITHFUL | The game is normalized at the empty coalition. |
| Conclusion | `f v = phi v` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Characterization · Papers.Shapley1953.shapley1953

Manuscript §3 · theorem · line 150

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(f : Rule I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `Efficient f ∧ SymmetricRule f ∧ NullRule f ∧ AddRule f ↔ ∀ (v : Game I), Normal v → f v = phi v` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Characterization · Papers.Shapley1953.young1985

Manuscript §3 · theorem · line 160

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(f : Rule I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `Efficient f ∧ SymmetricRule f ∧ StrongMono f ↔ ∀ (v : Game I), Normal v → f v = phi v` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Characterization · Papers.Shapley1953.unit_share

Manuscript §3 · theorem · line 167

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `{T : Finset I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(ht : T.Nonempty)` | FAITHFUL | T.Nonempty |
| Quantified object | `(a : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(i : I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `phi (unitGame T a) i = if i ∈ T then a / ↑T.card else 0` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Characterization · Papers.Shapley1953.dividend_formula

Manuscript §3 · theorem · line 190

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(A : Finset (Finset I))` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(c : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(ha : ∀ T ∈ A, T.Nonempty)` | FAITHFUL | ∀ T ∈ A, T.Nonempty |
| Quantified object | `(i : I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `phi (mix A c) i = ∑ T ∈ A, if i ∈ T then c T / ↑T.card else 0` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Convex · Papers.Shapley1953.Core

Manuscript §4–5 · def · line 14

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(x : I → ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Prop` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Convex · Papers.Shapley1953.Super

Manuscript §4–5 · def · line 15

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Prop` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Convex · Papers.Shapley1953.Vertex

Manuscript §4–5 · def · line 16

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(x : I → ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Prop` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Convex · Papers.Shapley1953.Relative

Manuscript §4–5 · def · line 19

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(x : I → ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Prop` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Convex · Papers.Shapley1953.increasing

Manuscript §4–5 · theorem · line 24

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Convexity | `(h : Super v)` | FAITHFUL | Supermodularity on every pair of coalitions. |
| Quantified object | `{S T : Finset I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `{i : I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(hs : S ⊆ T)` | FAITHFUL | S ⊆ T |
| Explicit premise | `(hi : i ∉ T)` | FAITHFUL | i ∉ T |
| Conclusion | `delta v i S ≤ delta v i T` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Convex · Papers.Shapley1953.marginal_core

Manuscript §4–5 · theorem · line 38

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Zero empty worth | `(hv : Normal v)` | FAITHFUL | The game is normalized at the empty coalition. |
| Convexity | `(h : Super v)` | FAITHFUL | Supermodularity on every pair of coalitions. |
| Quantified object | `(p : Equiv.Perm I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `Core v (marginal v p)` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Convex · Papers.Shapley1953.phi_sum

Manuscript §4–5 · theorem · line 53

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(S : Finset I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `∑ i ∈ S, phi v i = (∑ p, ∑ i ∈ S, marginal v p i) / count I` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Convex · Papers.Shapley1953.phi_core

Manuscript §4–5 · theorem · line 58

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Zero empty worth | `(hv : Normal v)` | FAITHFUL | The game is normalized at the empty coalition. |
| Convexity | `(h : Super v)` | FAITHFUL | Supermodularity on every pair of coalitions. |
| Conclusion | `Core v (phi v)` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Convex · Papers.Shapley1953.sort_rank

Manuscript §4–5 · theorem · line 65

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Finite player set | `[Finite I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Quantified object | `{B : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Order of scores | `[LinearOrder B]` | FAITHFUL | Comparison of the ranking keys in the sorting lemma. |
| Quantified object | `(f : I → B)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `∃ p, ∀ (i j : I), p i ≤ p j → f i ≤ f j` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Convex · Papers.Shapley1953.prefix_order

Manuscript §4–5 · theorem · line 76

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(S : Finset I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `∃ p, Initial p S` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Convex · Papers.Shapley1953.strict_iff

Manuscript §4–5 · theorem · line 83

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Zero empty worth | `(hv : Normal v)` | FAITHFUL | The game is normalized at the empty coalition. |
| Convexity | `(h : Super v)` | FAITHFUL | Supermodularity on every pair of coalitions. |
| Quantified object | `(S : Finset I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `v S < ∑ i ∈ S, phi v i ↔ v S + v Sᶜ < v Finset.univ` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Convex · Papers.Shapley1953.marginal_vertex

Manuscript §4–5 · theorem · line 97

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Zero empty worth | `(hv : Normal v)` | FAITHFUL | The game is normalized at the empty coalition. |
| Convexity | `(h : Super v)` | FAITHFUL | Supermodularity on every pair of coalitions. |
| Quantified object | `(p : Equiv.Perm I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `Vertex v (marginal v p)` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Convex · Papers.Shapley1953.extend_segment

Manuscript §4–5 · theorem · line 124

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `{x y : I → ℝ}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(hx : Core v x)` | FAITHFUL | Core v x |
| Explicit premise | `(hy : Core v y)` | FAITHFUL | Core v y |
| Explicit premise | `(h : ∀ (S : Finset I), ∑ i ∈ S, x i = v S → ∑ i ∈ S, y i = v S)` | FAITHFUL | ∀ (S : Finset I), ∑ i ∈ S, x i = v S → ∑ i ∈ S, y i = v S |
| Conclusion | `∃ z, Core v z ∧ ∃ t, 0 < t ∧ t < 1 ∧ ∀ (i : I), x i = t * y i + (1 - t) * z i` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Convex · Papers.Shapley1953.phi_relative

Manuscript §4–5 · theorem · line 165

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Zero empty worth | `(hv : Normal v)` | FAITHFUL | The game is normalized at the empty coalition. |
| Convexity | `(h : Super v)` | FAITHFUL | Supermodularity on every pair of coalitions. |
| Conclusion | `Relative v (phi v)` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Convex · Papers.Shapley1953.greedy

Manuscript §4–5 · theorem · line 171

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Zero empty worth | `(hv : Normal v)` | FAITHFUL | The game is normalized at the empty coalition. |
| Quantified object | `{x : I → ℝ}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(hx : Core v x)` | FAITHFUL | Core v x |
| Quantified object | `(w : I → ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(p : Equiv.Perm I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(hp : ∀ (i j : I), p i ≤ p j → w j ≤ w i)` | FAITHFUL | ∀ (i j : I), p i ≤ p j → w j ≤ w i |
| Quantified object | `(S : Finset I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(hs : Initial p S)` | FAITHFUL | Initial p S |
| Explicit premise | `(hn : ∀ i ∈ S, 0 ≤ w i)` | FAITHFUL | ∀ i ∈ S, 0 ≤ w i |
| Conclusion | `∑ i ∈ S, w i * marginal v p i ≤ ∑ i ∈ S, w i * x i` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Convex · Papers.Shapley1953.vertex_order

Manuscript §4–5 · theorem · line 196

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Zero empty worth | `(hv : Normal v)` | FAITHFUL | The game is normalized at the empty coalition. |
| Convexity | `(h : Super v)` | FAITHFUL | Supermodularity on every pair of coalitions. |
| Quantified object | `{x : I → ℝ}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(hx : Vertex v x)` | FAITHFUL | Vertex v x |
| Conclusion | `∃ p, marginal v p = x` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Convex · Papers.Shapley1953.vertex_iff

Manuscript §4–5 · theorem · line 221

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Zero empty worth | `(hv : Normal v)` | FAITHFUL | The game is normalized at the empty coalition. |
| Convexity | `(h : Super v)` | FAITHFUL | Supermodularity on every pair of coalitions. |
| Quantified object | `(x : I → ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `Vertex v x ↔ ∃ p, marginal v p = x` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Convex · Papers.Shapley1953.vertex_barycenter

Manuscript §4–5 · theorem · line 228

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Zero empty worth | `(hv : Normal v)` | FAITHFUL | The game is normalized at the empty coalition. |
| Convexity | `(h : Super v)` | FAITHFUL | Supermodularity on every pair of coalitions. |
| Quantified object | `(i : I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `∃ V, (∀ (x : I → ℝ), x ∈ V ↔ Vertex v x) ∧ phi v i = (∑ x ∈ V, ↑{p \| marginal v p = x}.card * x i) / count I` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Elimination · Papers.Shapley1953.Row

Manuscript §6 · abbrev · line 12

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `(I : Type)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Type` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Elimination · Papers.Shapley1953.blend

Manuscript §6 · def · line 13

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(a b : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(r s : Row I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Row I` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Elimination · Papers.Shapley1953.rhs

Manuscript §6 · def · line 15

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(J : Finset I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(x : I → ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(r : Row I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `ℝ` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Elimination · Papers.Shapley1953.rhs_blend

Manuscript §6 · theorem · line 18

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(J : Finset I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(x : I → ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(r s : Row I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(a b : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `rhs J x (blend a b r s) = a * rhs J x r + b * rhs J x s` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Elimination · Papers.Shapley1953.interval

Manuscript §6 · theorem · line 24

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{R : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(A : Finset R)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(a b : R → ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(hz : ∀ r ∈ A, a r = 0 → b r ≤ 0)` | FAITHFUL | ∀ r ∈ A, a r = 0 → b r ≤ 0 |
| Explicit premise | `(hp : ∀ r ∈ A, ∀ s ∈ A, 0 < a r → a s < 0 → b r / a r ≤ b s / a s)` | FAITHFUL | ∀ r ∈ A, ∀ s ∈ A, 0 < a r → a s < 0 → b r / a r ≤ b s / a s |
| Conclusion | `∃ t, ∀ r ∈ A, b r ≤ a r * t` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Elimination · Papers.Shapley1953.eliminate

Manuscript §6 · theorem · line 48

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(P : Row I → Prop)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(hc : ∀ (r s : Row I), P r → P s → ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → P (blend a b r s))` | FAITHFUL | ∀ (r s : Row I), P r → P s → ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → P (blend a b r s) |
| Explicit premise | `(hz : ∀ (r : Row I), P r → (∀ (i : I), r.1 i = 0) → r.2 ≤ 0)` | FAITHFUL | ∀ (r : Row I), P r → (∀ (i : I), r.1 i = 0) → r.2 ≤ 0 |
| Quantified object | `(J : Finset I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(A : Finset (Row I))` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(ha : ∀ r ∈ A, P r)` | FAITHFUL | ∀ r ∈ A, P r |
| Explicit premise | `(hs : ∀ r ∈ A, ∀ i ∉ J, r.1 i = 0)` | FAITHFUL | ∀ r ∈ A, ∀ i ∉ J, r.1 i = 0 |
| Conclusion | `∃ x, ∀ r ∈ A, r.2 ≤ ∑ j ∈ J, r.1 j * x j` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Frontier · Papers.Shapley1953.Anonymous

Manuscript §9–10 · def · line 13

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Prop` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Frontier · Papers.Shapley1953.cheap_subset

Manuscript §9–10 · theorem · line 16

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(x : I → ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(b : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(S : Finset I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(k : ℕ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(hk : k ≤ S.card)` | FAITHFUL | k ≤ S.card |
| Explicit premise | `(h : ∑ i ∈ S, x i ≤ ↑S.card * b)` | FAITHFUL | ∑ i ∈ S, x i ≤ ↑S.card * b |
| Conclusion | `∃ T, T.card = k ∧ ∑ i ∈ T, x i ≤ ↑T.card * b` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Frontier · Papers.Shapley1953.anonymous_iff

Manuscript §9–10 · theorem · line 34

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Anonymity | `(ha : Anonymous v)` | FAITHFUL | Worth depends only on cardinality. |
| Quantified object | `(s t : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `Repair v s t ↔ ∀ S ∈ proper I, v S - ↑S.card * (v Finset.univ / pop I) ≤ t + ↑S.card * s` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Frontier · Papers.Shapley1953.Cap

Manuscript §9–10 · def · line 62

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `(I : Type)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Quantified object | `(c e s t : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Game I` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Frontier · Papers.Shapley1953.Endpoints

Manuscript §9–10 · def · line 66

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `(I : Type)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Quantified object | `(c e : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Prop` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Frontier · Papers.Shapley1953.cap_anon

Manuscript §9–10 · theorem · line 70

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Quantified object | `(c e s t : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `Anonymous (Cap I c e s t)` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Frontier · Papers.Shapley1953.cap_normal

Manuscript §9–10 · theorem · line 75

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Quantified object | `{c e s t : ℝ}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Admissible prices | `(h : Endpoints I c e)` | FAITHFUL | 0 ≤ c ≤ e ≤ (n−1)c in per capita subsidy units. |
| Explicit premise | `(ht : 0 ≤ t)` | FAITHFUL | 0 ≤ t |
| Conclusion | `Normal (Cap I c e s t)` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Frontier · Papers.Shapley1953.cap_eval

Manuscript §9–10 · theorem · line 80

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(c e s t : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `{S : Finset I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(hs : S ∈ proper I)` | FAITHFUL | S ∈ proper I |
| Conclusion | `Cap I c e s t S = min (min (↑S.card * c) e) (t + ↑S.card * s)` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Frontier · Papers.Shapley1953.cap_iff

Manuscript §9–10 · theorem · line 86

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Quantified object | `(c e s t a b : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `Repair (Cap I c e s t) a b ↔ ∀ S ∈ proper I, min (min (↑S.card * c) e) (t + ↑S.card * s) ≤ b + ↑S.card * a` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Frontier · Papers.Shapley1953.proper_size

Manuscript §9–10 · theorem · line 94

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `{k : ℕ}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(hk : 0 < k)` | FAITHFUL | 0 < k |
| Explicit premise | `(hn : k < Fintype.card I)` | FAITHFUL | k < Fintype.card I |
| Conclusion | `∃ S ∈ proper I, S.card = k` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Frontier · Papers.Shapley1953.cap_endpoints

Manuscript §9–10 · theorem · line 102

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Explicit premise | `(hn : 2 ≤ Fintype.card I)` | FAITHFUL | 2 ≤ Fintype.card I |
| Quantified object | `{c e s t : ℝ}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Admissible prices | `(h : Endpoints I c e)` | FAITHFUL | 0 ≤ c ≤ e ≤ (n−1)c in per capita subsidy units. |
| Explicit premise | `(hc : c ≤ s + t)` | FAITHFUL | c ≤ s + t |
| Explicit premise | `(he : e ≤ t + (pop I - 1) * s)` | FAITHFUL | e ≤ t + (pop I - 1) * s |
| Conclusion | `subsidy (Cap I c e s t) = c ∧ tax (Cap I c e s t) = e ∧ Repair (Cap I c e s t) s t` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Frontier · Papers.Shapley1953.possible_pair

Manuscript §9–10 · theorem · line 126

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Explicit premise | `(hn : 2 ≤ Fintype.card I)` | FAITHFUL | 2 ≤ Fintype.card I |
| Quantified object | `{c e s t : ℝ}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Admissible prices | `(h : Endpoints I c e)` | FAITHFUL | 0 ≤ c ≤ e ≤ (n−1)c in per capita subsidy units. |
| Explicit premise | `(hs : 0 ≤ s)` | FAITHFUL | 0 ≤ s |
| Explicit premise | `(ht : 0 ≤ t)` | FAITHFUL | 0 ≤ t |
| Conclusion | `(∃ v, Normal v ∧ Anonymous v ∧ subsidy v = c ∧ tax v = e ∧ Repair v s t) ↔ c ≤ s + t ∧ e ≤ t + (pop I - 1) * s` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Frontier · Papers.Shapley1953.anonymous_limit

Manuscript §9–10 · theorem · line 136

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Anonymity | `(ha : Anonymous v)` | FAITHFUL | Worth depends only on cardinality. |
| Quantified object | `(S : Finset I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(hs : S ∈ proper I)` | FAITHFUL | S ∈ proper I |
| Conclusion | `v S - ↑S.card * (v Finset.univ / pop I) ≤ min (↑S.card * subsidy v) (tax v)` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Frontier · Papers.Shapley1953.guaranteed_pair

Manuscript §9–10 · theorem · line 142

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Explicit premise | `(hn : 2 ≤ Fintype.card I)` | FAITHFUL | 2 ≤ Fintype.card I |
| Quantified object | `{c e : ℝ}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Admissible prices | `(h : Endpoints I c e)` | FAITHFUL | 0 ≤ c ≤ e ≤ (n−1)c in per capita subsidy units. |
| Quantified object | `(s t : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `(∀ (v : Game I), Normal v → Anonymous v → subsidy v = c → tax v = e → Repair v s t) ↔ ∀ S ∈ proper I, min (↑S.card * c) e ≤ t + ↑S.card * s` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Frontier · Papers.Shapley1953.attainable_distance

Manuscript §9–10 · theorem · line 159

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Explicit premise | `(hn : 2 ≤ Fintype.card I)` | FAITHFUL | 2 ≤ Fintype.card I |
| Quantified object | `{c e d : ℝ}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Admissible prices | `(h : Endpoints I c e)` | FAITHFUL | 0 ≤ c ≤ e ≤ (n−1)c in per capita subsidy units. |
| Conclusion | `(∃ v, Normal v ∧ Anonymous v ∧ subsidy v = c ∧ tax v = e ∧ distance v = d) ↔ 0 ≤ d ∧ c ≤ d / pop I + d ∧ e ≤ d + (pop I - 1) * (d / pop I) ∧ ∃ S ∈ proper I, d + ↑S.card * (d / pop I) ≤ min (↑S.card * c) e` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Nucleolus · Papers.Shapley1953.excess

Manuscript §11 · def · line 13

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(x : I → ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(S : Finset I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `ℝ` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Nucleolus · Papers.Shapley1953.IR

Manuscript §11 · def · line 14

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(x : I → ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Prop` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Nucleolus · Papers.Shapley1953.domain

Manuscript §11 · def · line 15

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(protect : Prop)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(x : I → ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Prop` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Nucleolus · Papers.Shapley1953.multiplicity

Manuscript §11 · def · line 17

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(x : I → ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(r : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `ℕ` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Nucleolus · Papers.Shapley1953.Better

Manuscript §11 · def · line 19

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(y x : I → ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Prop` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Nucleolus · Papers.Shapley1953.Nucleolus

Manuscript §11 · def · line 22

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(protect : Prop)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(x : I → ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Prop` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Nucleolus · Papers.Shapley1953.BoundedAt

Manuscript §11 · def · line 24

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(x : I → ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(r : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Prop` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Nucleolus · Papers.Shapley1953.first_stage

Manuscript §11 · theorem · line 26

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `{p : Prop}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `{x y : I → ℝ}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `{r : ℝ}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Lexicographic optimality | `(hx : Nucleolus v p x)` | FAITHFUL | The Boolean proposition selects protection of singleton payoffs. |
| Explicit premise | `(hy : domain v p y)` | FAITHFUL | domain v p y |
| Explicit premise | `(hr : BoundedAt v y r)` | FAITHFUL | BoundedAt v y r |
| Conclusion | `BoundedAt v x r` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Nucleolus · Papers.Shapley1953.tax_witness

Manuscript §11 · theorem · line 42

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(r : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `Repair v 0 r ↔ ∃ x, ∑ i, x i = v Finset.univ ∧ BoundedAt v x r` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Nucleolus · Papers.Shapley1953.pre_bound

Manuscript §11 · theorem · line 48

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `{x : I → ℝ}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Lexicographic optimality | `(hx : Nucleolus v False x)` | FAITHFUL | The Boolean proposition selects protection of singleton payoffs. |
| Quantified object | `(r : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `tax v ≤ r ↔ 0 ≤ r ∧ BoundedAt v x r` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Nucleolus · Papers.Shapley1953.floor_adjust

Manuscript §11 · theorem · line 56

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Explicit premise | `(hn : 2 ≤ Fintype.card I)` | FAITHFUL | 2 ≤ Fintype.card I |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `{x z : I → ℝ}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `{r : ℝ}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(hr : 0 ≤ r)` | FAITHFUL | 0 ≤ r |
| Explicit premise | `(hx : ∑ i, x i = v Finset.univ)` | FAITHFUL | ∑ i, x i = v Finset.univ |
| Explicit premise | `(hb : BoundedAt v x r)` | FAITHFUL | BoundedAt v x r |
| Explicit premise | `(hz : domain v True z)` | FAITHFUL | domain v True z |
| Conclusion | `∃ y, domain v True y ∧ BoundedAt v y ((pop I - 1) * r)` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Nucleolus · Papers.Shapley1953.nucleolus_bound

Manuscript §11 · theorem · line 113

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Explicit premise | `(hn : 2 ≤ Fintype.card I)` | FAITHFUL | 2 ≤ Fintype.card I |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `{z : I → ℝ}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Lexicographic optimality | `(hz : Nucleolus v True z)` | FAITHFUL | The Boolean proposition selects protection of singleton payoffs. |
| Conclusion | `BoundedAt v z ((pop I - 1) * tax v)` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Nucleolus · Papers.Shapley1953.sharp_floor

Manuscript §11 · theorem · line 120

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Explicit premise | `(hn : 3 ≤ Fintype.card I)` | FAITHFUL | 3 ≤ Fintype.card I |
| Conclusion | `∃ v S, Normal v ∧ S ∈ proper I ∧ tax v = 1 ∧ Nucleolus v True 0 ∧ excess v 0 S = pop I - 1` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.pop

Manuscript §7–8 · def · line 14

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `(I : Type)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Codomain | `ℝ` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.mass

Manuscript §7–8 · def · line 15

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(w : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `ℝ` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.gap

Manuscript §7–8 · def · line 16

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(v w : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `ℝ` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.Repair

Manuscript §7–8 · def · line 18

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(s t : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Prop` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.sizes

Manuscript §7–8 · theorem · line 21

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `{S : Finset I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(hs : S ∈ proper I)` | FAITHFUL | S ∈ proper I |
| Conclusion | `1 ≤ ↑S.card ∧ ↑S.card ≤ pop I - 1` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.mass_bounds

Manuscript §7–8 · theorem · line 31

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `{w : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Balanced collection | `(hw : Balanced (proper I) w)` | FAITHFUL | Nonnegative weights cover each player once. |
| Conclusion | `mass w ≤ pop I ∧ pop I ≤ (pop I - 1) * mass w` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.pop_one

Manuscript §7–8 · theorem · line 47

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Conclusion | `1 ≤ pop I` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.pop_pos

Manuscript §7–8 · theorem · line 52

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Conclusion | `0 < pop I` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.mass_one

Manuscript §7–8 · theorem · line 54

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Quantified object | `{w : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Balanced collection | `(hw : Balanced (proper I) w)` | FAITHFUL | Nonnegative weights cover each player once. |
| Conclusion | `1 ≤ mass w` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.repair_iff

Manuscript §7–8 · theorem · line 60

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(s t : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `Repair v s t ↔ ∀ (w : Game I), Balanced (proper I) w → gap v w ≤ pop I * s + mass w * t` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.quotes

Manuscript §7–8 · def · line 73

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(a b : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Set ℝ` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.price

Manuscript §7–8 · def · line 75

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(a b : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `ℝ` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.Direction

Manuscript §7–8 · def · line 76

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `(a b : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Prop` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.slope

Manuscript §7–8 · theorem · line 78

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Quantified object | `{w : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Balanced collection | `(hw : Balanced (proper I) w)` | FAITHFUL | Nonnegative weights cover each player once. |
| Quantified object | `{a b : ℝ}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Repair units | `(hd : Direction a b)` | FAITHFUL | Nonnegative instruments with sum of coefficients at least one. |
| Conclusion | `1 ≤ pop I * a + mass w * b` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.upper_iff

Manuscript §7–8 · theorem · line 83

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `{a b : ℝ}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Repair units | `(hd : Direction a b)` | FAITHFUL | Nonnegative instruments with sum of coefficients at least one. |
| Quantified object | `(r : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `r ∈ upperBounds (quotes v a b) ↔ 0 ≤ r ∧ Repair v (a * r) (b * r)` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.quotes_bounded

Manuscript §7–8 · theorem · line 98

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `{a b : ℝ}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Repair units | `(hd : Direction a b)` | FAITHFUL | Nonnegative instruments with sum of coefficients at least one. |
| Conclusion | `BddAbove (quotes v a b)` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.price_iff

Manuscript §7–8 · theorem · line 116

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `{a b : ℝ}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Repair units | `(hd : Direction a b)` | FAITHFUL | Nonnegative instruments with sum of coefficients at least one. |
| Quantified object | `(r : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `price v a b ≤ r ↔ 0 ≤ r ∧ Repair v (a * r) (b * r)` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.subsidy

Manuscript §7–8 · def · line 122

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `ℝ` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.tax

Manuscript §7–8 · def · line 123

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `ℝ` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.distance

Manuscript §7–8 · def · line 124

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `ℝ` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.subsidy_iff

Manuscript §7–8 · theorem · line 126

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(r : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `subsidy v ≤ r ↔ 0 ≤ r ∧ Repair v r 0` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.tax_iff

Manuscript §7–8 · theorem · line 129

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(r : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `tax v ≤ r ↔ 0 ≤ r ∧ Repair v 0 r` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.distance_iff

Manuscript §7–8 · theorem · line 132

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(r : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `distance v ≤ r ↔ 0 ≤ r ∧ Repair v (r / pop I) r` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.no_tax

Manuscript §7–8 · theorem · line 138

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Zero empty worth | `(hv : Normal v)` | FAITHFUL | The game is normalized at the empty coalition. |
| Conclusion | `tax v = 0 ↔ ∃ x, Core v x` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.Near

Manuscript §7–8 · def · line 144

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(r : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(fixed : Prop)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Prop` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.near_iff

Manuscript §7–8 · theorem · line 147

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Zero empty worth | `(hv : Normal v)` | FAITHFUL | The game is normalized at the empty coalition. |
| Quantified object | `(r d : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(fixed : Prop)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(hd : fixed ∧ d = 0 ∨ ¬fixed ∧ d = r)` | FAITHFUL | fixed ∧ d = 0 ∨ ¬fixed ∧ d = r |
| Conclusion | `Near v r fixed ↔ 0 ≤ r ∧ Repair v (d / pop I) r` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.full_distance

Manuscript §7–8 · theorem · line 186

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Zero empty worth | `(hv : Normal v)` | FAITHFUL | The game is normalized at the empty coalition. |
| Quantified object | `(r : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `distance v ≤ r ↔ Near v r False` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.fixed_distance

Manuscript §7–8 · theorem · line 190

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Zero empty worth | `(hv : Normal v)` | FAITHFUL | The game is normalized at the empty coalition. |
| Quantified object | `(r : ℝ)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `tax v ≤ r ↔ Near v r True` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.necessary_pair

Manuscript §7–8 · theorem · line 196

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `{s t : ℝ}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(hs : 0 ≤ s)` | FAITHFUL | 0 ≤ s |
| Explicit premise | `(ht : 0 ≤ t)` | FAITHFUL | 0 ≤ t |
| Explicit premise | `(h : Repair v s t)` | FAITHFUL | Repair v s t |
| Conclusion | `subsidy v ≤ s + t ∧ tax v ≤ t + (pop I - 1) * s` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.endpoint_bounds

Manuscript §7–8 · theorem · line 207

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `subsidy v ≤ tax v ∧ tax v ≤ (pop I - 1) * subsidy v` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.sufficient_pair

Manuscript §7–8 · theorem · line 213

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `{s t : ℝ}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(hs : 0 ≤ s)` | FAITHFUL | 0 ≤ s |
| Explicit premise | `(ht : 0 ≤ t)` | FAITHFUL | 0 ≤ t |
| Explicit premise | `(hc : 0 < subsidy v)` | FAITHFUL | 0 < subsidy v |
| Explicit premise | `(h : subsidy v * tax v ≤ s * tax v + t * subsidy v)` | FAITHFUL | subsidy v * tax v ≤ s * tax v + t * subsidy v |
| Conclusion | `Repair v s t` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Repair · Papers.Shapley1953.distance_bounds

Manuscript §7–8 · theorem · line 229

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| At least one player | `[Nonempty I]` | FAITHFUL | Required for the budget or a positive population. Redundant when a larger size is assumed. |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(hc : 0 < subsidy v)` | FAITHFUL | 0 < subsidy v |
| Conclusion | `pop I * subsidy v / (pop I + 1) ≤ distance v ∧ pop I * tax v / (2 * pop I - 1) ≤ distance v ∧ distance v ≤ pop I * subsidy v * tax v / (tax v + pop I * subsidy v)` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Value · Papers.Shapley1953.Game

Manuscript §2 · abbrev · line 19

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `(I : Type)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Type` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Value · Papers.Shapley1953.Rule

Manuscript §2 · abbrev · line 20

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `(I : Type)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Type` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Value · Papers.Shapley1953.Normal

Manuscript §2 · def · line 22

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Prop` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Value · Papers.Shapley1953.delta

Manuscript §2 · def · line 23

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(i : I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(S : Finset I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `ℝ` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Value · Papers.Shapley1953.pred

Manuscript §2 · def · line 24

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(p : Equiv.Perm I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(i : I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Finset I` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Value · Papers.Shapley1953.marginal

Manuscript §2 · def · line 25

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(p : Equiv.Perm I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(i : I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `ℝ` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Value · Papers.Shapley1953.count

Manuscript §2 · def · line 26

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `(I : Type)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Codomain | `ℝ` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Value · Papers.Shapley1953.phi

Manuscript §2 · def · line 27

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(i : I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `ℝ` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Value · Papers.Shapley1953.Efficient

Manuscript §2 · def · line 28

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Quantified object | `(f : Rule I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Prop` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Value · Papers.Shapley1953.Twins

Manuscript §2 · def · line 29

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(i j : I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Prop` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Value · Papers.Shapley1953.SymmetricRule

Manuscript §2 · def · line 31

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(f : Rule I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Prop` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Value · Papers.Shapley1953.NullRule

Manuscript §2 · def · line 32

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(f : Rule I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Prop` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Value · Papers.Shapley1953.AddRule

Manuscript §2 · def · line 33

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(f : Rule I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Prop` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Value · Papers.Shapley1953.StrongMono

Manuscript §2 · def · line 34

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(f : Rule I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Prop` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Value · Papers.Shapley1953.LocalRule

Manuscript §2 · def · line 36

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(f : Rule I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Prop` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Value · Papers.Shapley1953.count_pos

Manuscript §2 · theorem · line 39

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Conclusion | `0 < count I` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Value · Papers.Shapley1953.pred_mem

Manuscript §2 · theorem · line 41

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(p : Equiv.Perm I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(i j : I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `j ∈ pred p i ↔ p j < p i` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Value · Papers.Shapley1953.max_erase

Manuscript §2 · theorem · line 44

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `{p : Equiv.Perm I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `{S : Finset I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `{i : I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(h : ∀ j ∈ S, p j ≤ p i)` | FAITHFUL | ∀ j ∈ S, p j ≤ p i |
| Conclusion | `S.erase i ⊆ pred p i` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Value · Papers.Shapley1953.Initial

Manuscript §2 · def · line 50

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(p : Equiv.Perm I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(S : Finset I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Codomain | `Prop` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Value · Papers.Shapley1953.telescope

Manuscript §2 · theorem · line 52

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `{v : Game I}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Zero empty worth | `(hv : Normal v)` | FAITHFUL | The game is normalized at the empty coalition. |
| Quantified object | `(p : Equiv.Perm I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(S : Finset I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(hs : Initial p S)` | FAITHFUL | Initial p S |
| Conclusion | `∑ i ∈ S, marginal v p i = v S` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Value · Papers.Shapley1953.phi_efficient

Manuscript §2 · theorem · line 72

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Conclusion | `Efficient phi` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Value · Papers.Shapley1953.phi_strong

Manuscript §2 · theorem · line 79

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Conclusion | `StrongMono phi` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Value · Papers.Shapley1953.phi_null

Manuscript §2 · theorem · line 83

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Conclusion | `NullRule phi` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Value · Papers.Shapley1953.delta_add

Manuscript §2 · theorem · line 89

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(v w : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(i : I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(S : Finset I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `delta (v + w) i S = delta v i S + delta w i S` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Value · Papers.Shapley1953.phi_add

Manuscript §2 · theorem · line 94

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Conclusion | `AddRule phi` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Value · Papers.Shapley1953.swap_marginal

Manuscript §2 · theorem · line 98

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Quantified object | `(v : Game I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Quantified object | `(i j : I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Explicit premise | `(h : Twins v i j)` | FAITHFUL | Twins v i j |
| Quantified object | `(p : Equiv.Perm I)` | FAITHFUL | Parameter of the displayed model or proof step. |
| Conclusion | `marginal v p i = marginal v (p * Equiv.swap i j) j` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |

### Value · Papers.Shapley1953.phi_symmetric

Manuscript §2 · theorem · line 130

| Book hypothesis (manuscript) | Lean binder or result | Status | Reason |
|---|---|---|---|
| Quantified object | `{I : Type}` | FAITHFUL | Parameter of the displayed model or proof step. |
| Finite player set | `[Fintype I]` | FAITHFUL | Finite sums, permutations or coalition families. |
| Player labels | `[LinearOrder I]` | LEAN-ONLY | Provides ranks and decidable membership. All permutations are included. |
| Conclusion | `SymmetricRule phi` | FAITHFUL | Elaborated result. See the cited module for the defining expression or proof. |
