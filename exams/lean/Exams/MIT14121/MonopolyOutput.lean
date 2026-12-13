/-
`exams/pdf/mit-14121/MIT14121-PS5.pdf` (sha256 `2404d780…`) — MIT 14.121 Problem Set 5,
Question 4 — the output of a monopolist as its unit cost varies. Externally authored problem
set; not a Rubinstein book item.

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS5.md`, entry
`MIT5-P4-T1`.
-/

import Mathlib.Order.Filter.Extr
import Mathlib.Data.Real.Basic

namespace Exams.MIT14121.PS5

/-- (Internal helper, not a book item.) -/
theorem aux_monopoly_exchange {X : Type*} (f g : X → ℝ) {S : Set X} {a b : ℝ} {u v : X}
    (hu : u ∈ S) (hv : v ∈ S) (hmu : IsMaxOn (fun z => f z - a * g z) S u)
    (hmv : IsMaxOn (fun z => f z - b * g z) S v) :
    0 ≤ (b - a) * (g u - g v) := by
  have h1 : f v - a * g v ≤ f u - a * g u := (isMaxOn_iff.mp hmu) v hv
  have h2 : f u - b * g u ≤ f v - b * g v := (isMaxOn_iff.mp hmv) u hu
  grind

/-- **The monopolist's output is weakly decreasing in its unit cost** — sub-target `T1` of
`MIT5-P4`: for every demand curve `D`, a set of price–quantity points `(p, x)`, and every
choice `q` of an output at each unit cost `c`, `q` is weakly decreasing (Mathlib's
`AntitoneOn`) on the unit costs `c` at which `q c` is the quantity of a point of `D` that
maximizes the profit `p * x - c * x` over `D` (Mathlib's `IsMaxOn`, the point's membership in
`D` written separately).

Printed text and hypothesis correspondence: `ledger/exam-reference/MIT14121-PS5.md`, entry
`MIT5-P4-T1`; the elections of this rendering are disclosed at that entry's `D`, `q` and
`— (conclusion) —` rows. -/
theorem monopolyOutput_antitoneOn_unitCost (D : Set (ℝ × ℝ)) (q : ℝ → ℝ) :
    AntitoneOn q
      {c | ∃ p, (p, q c) ∈ D ∧ IsMaxOn (fun z : ℝ × ℝ => z.1 * z.2 - c * z.2) D (p, q c)} := by
  refine antitoneOn_iff_forall_lt.mpr ?_
  rintro a ⟨pa, hDa, hMa⟩ b ⟨pb, hDb, hMb⟩ hab
  have key : 0 ≤ (b - a) * (q a - q b) :=
    aux_monopoly_exchange (fun z : ℝ × ℝ => z.1 * z.2) Prod.snd hDa hDb hMa hMb
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right key (sub_pos.mpr hab))

end Exams.MIT14121.PS5
