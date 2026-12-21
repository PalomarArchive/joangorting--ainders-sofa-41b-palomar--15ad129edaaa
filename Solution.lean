/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import C41b.Defs
import C41b.Main

/-!
# Solution: Proof of `C41b.C_41b ≤ 178 / 100`

Proves the two target theorems of `Challenge.lean` without importing `Challenge.lean`.
-/

@[expose] public section

namespace C41b

/-- Main upper bound `C_{41b} ≤ 178 / 100` on the ambidextrous moving sofa constant. -/
theorem upper_bound : C_41b ≤ (178 : ℝ) / 100 :=
  c41b_le_178_div_100

/-- Combined lower and upper bounds `1 ≤ C_{41b} ≤ 178 / 100 < 2 * √2 - 1`. -/
theorem c41b_ambidextrous_sofa_upper_bound :
    (1 : ℝ) ≤ C_41b ∧
    C_41b ≤ (178 : ℝ) / 100 ∧
    C_41b < 2 * Real.sqrt 2 - 1 :=
  c41b_main_bounds

end C41b
