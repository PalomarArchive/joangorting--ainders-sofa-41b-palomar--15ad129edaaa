/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import C41b.MotionReduction5D
import C41b.DisconnectedTail
import C41b.Cert.Master

/-!
# Main Theorem Assembly: `1 ≤ C_41b ≤ 178 / 100 < 2 * √2 - 1`

Combines the unrestricted continuous rigid-motion reduction (`MotionReduction5D`),
the analytic disconnected-tail out-of-box bound (`DisconnectedTail`), `x`-reflection
symmetry (`Region5D`), and the exact-integer 5D binary-split certificate (`Cert.Master`)
to establish `C_41b ≤ 178 / 100` unconditionally without assuming connectedness,
compactness, measurability, or monotone rotation.
-/

@[expose] public section

namespace C41b

open MeasureTheory

/-- Global 5D upper bound: for every `p : Param5D`, `volume (Region5D p) ≤ ENNReal.ofReal (178 / 100)`. -/
theorem volume_Region5D_le (p : Param5D) :
    volume (Region5D p) ≤ ENNReal.ofReal ((178 : ℝ) / 100) := by
  by_cases hbox : InRootBox p
  · by_cases hsym : p.x1 + p.x2 ≤ 0
    · exact volume_Region5D_le_inRootBox_sym hbox hsym
    · push Not at hsym
      rw [volume_Region5D_reflectX]
      exact volume_Region5D_le_inRootBox_sym (inRootBox_reflectParam hbox)
        (by dsimp [reflectParam]; linarith)
  · exact volume_Region5D_le_of_not_inRootBox hbox

/-- Every unrestricted ambidextrous moving sofa has planar area at most `178 / 100`. -/
theorem area_le_178_div_100 {S : Set (ℝ × ℝ)} (hS : IsAmbidextrousSofa S) :
    area S ≤ (178 : ℝ) / 100 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨p, hvol⟩ := exists_param5D_volume_le_of_gt hS hgt
  have hle := le_trans hvol (volume_Region5D_le p)
  have harea := volume_le_toReal_le (by norm_num : (0 : ℝ) ≤ (178 : ℝ) / 100) hle
  linarith

/-- Main upper bound: `C_41b ≤ 178 / 100`. -/
theorem c41b_le_178_div_100 : C_41b ≤ (178 : ℝ) / 100 := by
  let A : Set ℝ := { a : ℝ | ∃ S : Set (ℝ × ℝ), IsAmbidextrousSofa S ∧ a = area S }
  have hne : A.Nonempty :=
    ⟨1, Set.Icc 0 1 ×ˢ Set.Icc 0 1, unit_square_isAmbidextrousSofa, area_unit_square.symm⟩
  refine csSup_le hne ?_
  rintro _ ⟨S, hS, rfl⟩
  exact area_le_178_div_100 hS

/-- Combined lower and upper bounds: `1 ≤ C_41b ≤ 178 / 100 < 2 * √2 - 1`. -/
theorem c41b_main_bounds :
    (1 : ℝ) ≤ C_41b ∧
    C_41b ≤ (178 : ℝ) / 100 ∧
    C_41b < 2 * Real.sqrt 2 - 1 := by
  let A : Set ℝ := { a : ℝ | ∃ S : Set (ℝ × ℝ), IsAmbidextrousSofa S ∧ a = area S }
  have hbdd : BddAbove A := by
    refine ⟨(178 : ℝ) / 100, ?_⟩
    rintro _ ⟨S, hS, rfl⟩
    exact area_le_178_div_100 hS
  have hge1 : (1 : ℝ) ≤ C_41b :=
    le_csSup hbdd ⟨Set.Icc 0 1 ×ˢ Set.Icc 0 1, unit_square_isAmbidextrousSofa, area_unit_square.symm⟩
  have hle : C_41b ≤ (178 : ℝ) / 100 := c41b_le_178_div_100
  have hlt : C_41b < 2 * Real.sqrt 2 - 1 := by
    have hs2_gt : (141 : ℝ) / 100 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  exact ⟨hge1, hle, hlt⟩

end C41b
