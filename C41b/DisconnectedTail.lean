/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import C41b.TrapQuadMeasure
public import C41b.Region5D
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Analytic Out-of-Box Bound for `Region5D` (No Connectedness Required)

Proves `volume_Region5D_le_of_not_inRootBox`: whenever `p : Param5D` lies outside the
compact root box
`B₀ = [-qPlus, 1] × [-17/4, 37/16] × [0, 31/8] × [-37/16, 17/4] × [0, 31/8]`,
we have `volume (Region5D p) ≤ ENNReal.ofReal (178 / 100)`.

All ten faces reduce by `x`-reflection symmetry to six elementary cases:
1. `h₀ > 1` (empty),
2. `h₁ < 0` or `h₂ < 0` (empty),
3. `h₀ < -qPlus` (disconnected `C₀`, closed via a 3-case symmetric bound on `(t₁, t₂)`),
4. `h₁ > 31/8` or `h₂ > 31/8` with `h₀ ≥ -qPlus` (pointwise horizontal slice width `≤ 185/104`),
5. `x₁ < -17/4` or `x₂ > 17/4` with `h₀ ≥ -qPlus` and `h₁ ≥ 0` (`185/104 + 0.0009 < 178/100`),
6. `x₁ > 37/16` or `x₂ < -37/16` with `h₀ ≥ -qPlus` (`185/153 + 0.23 < 178/100`).
-/

@[expose] public section

namespace C41b

open MeasureTheory

/-! ### Helper Lemmas -/

private lemma volume_HStrip_split {A : Set (ℝ × ℝ)} (hH : A ⊆ HStrip) {c : ℝ}
    (_hc0 : 0 ≤ c) (_hc1 : c ≤ 1) :
    volume A ≤ volume (A ∩ (Set.univ ×ˢ Set.Icc (0 : ℝ) c)) +
               volume (A ∩ (Set.univ ×ˢ Set.Icc c 1)) := by
  have hsub : A ⊆ (A ∩ (Set.univ ×ˢ Set.Icc (0 : ℝ) c)) ∪
                  (A ∩ (Set.univ ×ˢ Set.Icc c 1)) := by
    intro p hp
    have hy := hH hp
    rcases le_total p.2 c with h | h
    · exact Or.inl ⟨hp, trivial, hy.1, h⟩
    · exact Or.inr ⟨hp, trivial, h, hy.2⟩
  exact le_trans (measure_mono hsub) (measure_union_le _ _)

private lemma volume_HStrip_strip_le {c s a b : ℝ} (hc : 0 < c) (hab : a ≤ b) :
    volume { p : ℝ × ℝ | (0 ≤ p.2 ∧ p.2 ≤ 1) ∧ a ≤ c * p.1 + s * p.2 ∧ c * p.1 + s * p.2 ≤ b } ≤
      ENNReal.ofReal ((b - a) / c) := by
  let A : Set (ℝ × ℝ) :=
    { p : ℝ × ℝ | (0 ≤ p.2 ∧ p.2 ≤ 1) ∧ a ≤ c * p.1 + s * p.2 ∧ c * p.1 + s * p.2 ≤ b }
  have heq : A = A ∩ (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := by
    ext p; simp only [A, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Icc,
      Set.mem_ofPred_eq, iff_self_and]; exact fun h => h.1
  rw [show { p : ℝ × ℝ | (0 ≤ p.2 ∧ p.2 ≤ 1) ∧ a ≤ c * p.1 + s * p.2 ∧ c * p.1 + s * p.2 ≤ b } = A from rfl, heq]
  have h := volume_slab_const_le (A := A) (y₀ := 0) (y₁ := 1)
    (mL := -s / c) (bL := a / c) (mR := -s / c) (bR := b / c)
    (w₀ := (b - a) / c) (w₁ := (b - a) / c)
    (by norm_num) (div_nonneg (sub_nonneg.mpr hab) hc.le) (div_nonneg (sub_nonneg.mpr hab) hc.le)
    (by field_simp [hc.ne']; ring_nf; linarith)
    (by field_simp [hc.ne']; ring_nf; linarith)
    (fun p hp _ => by
      rcases hp with ⟨_, h1, h2⟩
      constructor
      · rw [show -s / c * p.2 + a / c = (a - s * p.2) / c by ring, div_le_iff₀ hc]; linarith
      · rw [show -s / c * p.2 + b / c = (b - s * p.2) / c by ring, le_div_iff₀ hc]; linarith)
  refine le_trans h (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  ring

private lemma volume_HStrip_C1U_le (x1 h1 : ℝ) :
    volume { p : ℝ × ℝ | p ∈ HStrip ∧
      -153 * p.1 + 104 * p.2 ≤ -153 * x1 + 104 * h1 ∧
      153 * p.1 - 104 * p.2 ≤ 185 + 153 * x1 - 104 * h1 } ≤
      ENNReal.ofReal ((185 : ℝ) / 153) := by
  have hsub :
      { p : ℝ × ℝ | p ∈ HStrip ∧
        -153 * p.1 + 104 * p.2 ≤ -153 * x1 + 104 * h1 ∧
        153 * p.1 - 104 * p.2 ≤ 185 + 153 * x1 - 104 * h1 } ⊆
      { p : ℝ × ℝ | (0 ≤ p.2 ∧ p.2 ≤ 1) ∧
        (153 * x1 - 104 * h1) ≤ 153 * p.1 + (-104) * p.2 ∧
        153 * p.1 + (-104) * p.2 ≤ 185 + 153 * x1 - 104 * h1 } := by
    rintro p ⟨hH, h1p, h2p⟩; exact ⟨hH, by linarith, by linarith⟩
  refine le_trans (measure_mono hsub) ?_
  have h := volume_HStrip_strip_le (c := 153) (s := -104)
    (a := 153 * x1 - 104 * h1) (b := 185 + 153 * x1 - 104 * h1) (by norm_num) (by linarith)
  refine le_trans h (ENNReal.ofReal_le_ofReal (le_of_eq ?_)); ring

private lemma volume_HStrip_C1V_le (x1 h1 : ℝ) :
    volume { p : ℝ × ℝ | p ∈ HStrip ∧
      104 * p.1 + 153 * p.2 ≤ 104 * x1 + 153 * h1 ∧
      -104 * p.1 - 153 * p.2 ≤ 185 - 104 * x1 - 153 * h1 } ≤
      ENNReal.ofReal ((185 : ℝ) / 104) := by
  have hsub :
      { p : ℝ × ℝ | p ∈ HStrip ∧
        104 * p.1 + 153 * p.2 ≤ 104 * x1 + 153 * h1 ∧
        -104 * p.1 - 153 * p.2 ≤ 185 - 104 * x1 - 153 * h1 } ⊆
      { p : ℝ × ℝ | (0 ≤ p.2 ∧ p.2 ≤ 1) ∧
        (104 * x1 + 153 * h1 - 185) ≤ 104 * p.1 + 153 * p.2 ∧
        104 * p.1 + 153 * p.2 ≤ 104 * x1 + 153 * h1 } := by
    rintro p ⟨hH, h1p, h2p⟩; exact ⟨hH, by linarith, by linarith⟩
  refine le_trans (measure_mono hsub) ?_
  have h := volume_HStrip_strip_le (c := 104) (s := 153)
    (a := 104 * x1 + 153 * h1 - 185) (b := 104 * x1 + 153 * h1) (by norm_num) (by linarith)
  refine le_trans h (ENNReal.ofReal_le_ofReal (le_of_eq ?_)); ring

/-! ### Face 1 & 2: Empty Faces (`h₀ > 1`, `h₁ < 0`, `h₂ < 0`) -/

private lemma volume_Region5D_of_h0_gt_one {p : Param5D} (hh : 1 < p.h0) :
    volume (Region5D p) ≤ ENNReal.ofReal ((178 : ℝ) / 100) := by
  have hemp : Region5D p = ∅ := by
    ext q
    simp only [Region5D, HStrip, C0, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨⟨⟨_, hq1⟩, hc1, hc2, _⟩, _⟩, _⟩
    linarith
  rw [hemp, measure_empty]; exact zero_le

private lemma volume_Region5D_of_h1_lt_zero {p : Param5D} (hh : p.h1 < 0) :
    volume (Region5D p) ≤ ENNReal.ofReal ((178 : ℝ) / 100) := by
  have hemp : Region5D p = ∅ := by
    ext q
    simp only [Region5D, HStrip, C1, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨⟨⟨hq0, _⟩, _⟩, hc1, hc2, _⟩, _⟩
    linarith
  rw [hemp, measure_empty]; exact zero_le

/-! ### Face 4: Large `h₁ > 31 / 8` (assuming `h₀ ≥ -qPlus`) -/

private lemma volume_Region5D_of_h1_gt {p : Param5D} (hh0 : -qPlus ≤ p.h0)
    (hh1 : (31 : ℝ) / 8 < p.h1) :
    volume (Region5D p) ≤ ENNReal.ofReal ((178 : ℝ) / 100) := by
  let A : Set (ℝ × ℝ) :=
    { q | (0 ≤ q.2 ∧ q.2 ≤ 1) ∧
          (-qPlus - q.2 ≤ q.1 ∧ q.1 ≤ qPlus + q.2) ∧
          ((153 * p.x1 - 104 * p.h1 + 104 * q.2 ≤ 153 * q.1 ∧
            153 * q.1 ≤ 185 + 153 * p.x1 - 104 * p.h1 + 104 * q.2) ∨
           (104 * p.x1 + 153 * p.h1 - 185 - 153 * q.2 ≤ 104 * q.1 ∧
            104 * q.1 ≤ 104 * p.x1 + 153 * p.h1 - 153 * q.2)) }
  have hsub : Region5D p ⊆ A := by
    rintro q ⟨⟨⟨hH, hc0a, hc0b, _⟩, hc1a, hc1b, hc1c⟩, _⟩
    refine ⟨hH, ⟨by linarith, by linarith⟩, ?_⟩
    rcases hc1c with hu | hv
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  have hA_meas : MeasurableSet A := by
    have h1 : MeasurableSet { q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 1 } :=
      (isClosed_le continuous_const continuous_snd).measurableSet.inter
      (isClosed_le continuous_snd continuous_const).measurableSet
    have h2 : MeasurableSet { q : ℝ × ℝ | -qPlus - q.2 ≤ q.1 ∧ q.1 ≤ qPlus + q.2 } :=
      (isClosed_le (continuous_const.sub continuous_snd) continuous_fst).measurableSet.inter
      (isClosed_le continuous_fst (continuous_const.add continuous_snd)).measurableSet
    have h3 : MeasurableSet { q : ℝ × ℝ |
        153 * p.x1 - 104 * p.h1 + 104 * q.2 ≤ 153 * q.1 ∧
        153 * q.1 ≤ 185 + 153 * p.x1 - 104 * p.h1 + 104 * q.2 } :=
      (isClosed_le (continuous_const.add (continuous_const.mul continuous_snd))
        (continuous_const.mul continuous_fst)).measurableSet.inter
      (isClosed_le (continuous_const.mul continuous_fst)
        (continuous_const.add (continuous_const.mul continuous_snd))).measurableSet
    have h4 : MeasurableSet { q : ℝ × ℝ |
        104 * p.x1 + 153 * p.h1 - 185 - 153 * q.2 ≤ 104 * q.1 ∧
        104 * q.1 ≤ 104 * p.x1 + 153 * p.h1 - 153 * q.2 } :=
      (isClosed_le (continuous_const.sub (continuous_const.mul continuous_snd))
        (continuous_const.mul continuous_fst)).measurableSet.inter
      (isClosed_le (continuous_const.mul continuous_fst)
        (continuous_const.sub (continuous_const.mul continuous_snd))).measurableSet
    exact h1.inter (h2.inter (h3.union h4))
  have hvolA : volume A ≤ ENNReal.ofReal ((185 : ℝ) / 104) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hA_meas]
    calc ∫⁻ y, volume ((fun x => (x, y)) ⁻¹' A)
        ≤ ∫⁻ y, (Set.Icc (0 : ℝ) 1).indicator (fun _ => ENNReal.ofReal ((185 : ℝ) / 104)) y := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
          · rw [Set.indicator_of_mem hy]
            let aU := (153 * p.x1 - 104 * p.h1 + 104 * y) / 153
            let bU := (185 + 153 * p.x1 - 104 * p.h1 + 104 * y) / 153
            let aV := (104 * p.x1 + 153 * p.h1 - 185 - 153 * y) / 104
            let bV := (104 * p.x1 + 153 * p.h1 - 153 * y) / 104
            let IU := Set.Icc (max (-qPlus - y) aU) (min (qPlus + y) bU)
            let IV := Set.Icc (max (-qPlus - y) aV) (min (qPlus + y) bV)
            have hslice : (fun x => (x, y)) ⁻¹' A ⊆ IU ∪ IV := by
              intro x hx
              rcases hx with ⟨_, ⟨hxL, hxR⟩, ⟨hu1, hu2⟩ | ⟨hv1, hv2⟩⟩
              · exact Or.inl ⟨max_le hxL (by dsimp [aU]; linarith), le_min hxR (by dsimp [bU]; linarith)⟩
              · exact Or.inr ⟨max_le hxL (by dsimp [aV]; linarith), le_min hxR (by dsimp [bV]; linarith)⟩
            have hgap : (314 : ℝ) / 100 < aV - bU := by
              dsimp only [aV, bU]
              have hy1 : y ≤ 1 := hy.2
              linarith
            have hU_len : min (qPlus + y) bU - max (-qPlus - y) aU ≤ (185 : ℝ) / 153 := by
              have : bU - aU = (185 : ℝ) / 153 := by dsimp [aU, bU]; ring
              have h1 := min_le_right (qPlus + y) bU
              have h2 := le_max_right (-qPlus - y) aU
              linarith
            have hV_len : min (qPlus + y) bV - max (-qPlus - y) aV ≤ (185 : ℝ) / 104 := by
              have : bV - aV = (185 : ℝ) / 104 := by dsimp [aV, bV]; ring
              have h1 := min_le_right (qPlus + y) bV
              have h2 := le_max_right (-qPlus - y) aV
              linarith
            calc volume ((fun x => (x, y)) ⁻¹' A)
                ≤ volume (IU ∪ IV) := measure_mono hslice
              _ ≤ volume IU + volume IV := measure_union_le _ _
              _ = ENNReal.ofReal (min (qPlus + y) bU - max (-qPlus - y) aU) +
                  ENNReal.ofReal (min (qPlus + y) bV - max (-qPlus - y) aV) := by
                  rw [Real.volume_Icc, Real.volume_Icc]
              _ ≤ ENNReal.ofReal ((185 : ℝ) / 104) := by
                  by_cases hUe : min (qPlus + y) bU ≤ max (-qPlus - y) aU
                  · rw [ENNReal.ofReal_of_nonpos (by linarith), zero_add]
                    exact ENNReal.ofReal_le_ofReal hV_len
                  · by_cases hVe : min (qPlus + y) bV ≤ max (-qPlus - y) aV
                    · have hV0 : ENNReal.ofReal (min (qPlus + y) bV - max (-qPlus - y) aV) = 0 :=
                        ENNReal.ofReal_of_nonpos (by linarith)
                      rw [hV0, add_zero]
                      exact ENNReal.ofReal_le_ofReal (by linarith)
                    · push Not at hUe hVe
                      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
                      refine ENNReal.ofReal_le_ofReal ?_
                      have h1 : -qPlus - y ≤ max (-qPlus - y) aU := le_max_left _ _
                      have h2 : min (qPlus + y) bU ≤ bU := min_le_right _ _
                      have h3 : aV ≤ max (-qPlus - y) aV := le_max_right _ _
                      have h4 : min (qPlus + y) bV ≤ qPlus + y := min_le_left _ _
                      have hqp : qPlus = (23171 : ℝ) / 16384 := rfl
                      have hy1 : y ≤ 1 := hy.2
                      linarith
          · rw [Set.indicator_of_notMem hy]
            have hemp : (fun x => (x, y)) ⁻¹' A = ∅ := by
              ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, A,
                Set.mem_ofPred_eq]
              rintro ⟨h, _⟩; exact hy h
            rw [hemp, measure_empty]
      _ = ENNReal.ofReal ((185 : ℝ) / 104) * volume (Set.Icc (0 : ℝ) 1) :=
            lintegral_indicator_const measurableSet_Icc _
      _ = ENNReal.ofReal ((185 : ℝ) / 104) := by
            rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
  exact le_trans (measure_mono hsub) (le_trans hvolA (ENNReal.ofReal_le_ofReal (by norm_num)))

/-! ### Face 5: `x₁ < -17 / 4` (assuming `h₀ ≥ -qPlus` and `h₁ ≥ 0`) -/

private lemma volume_Region5D_of_x1_lt {p : Param5D} (hh0 : -qPlus ≤ p.h0)
    (hh1 : 0 ≤ p.h1) (hx1 : p.x1 < -(17 : ℝ) / 4) :
    volume (Region5D p) ≤ ENNReal.ofReal ((178 : ℝ) / 100) := by
  let AU : Set (ℝ × ℝ) :=
    { q | q ∈ HStrip ∧ -qPlus - q.2 ≤ q.1 ∧
          153 * q.1 ≤ 185 + 153 * (-(17 : ℝ) / 4) + 104 * q.2 }
  let AV : Set (ℝ × ℝ) :=
    { q | q ∈ HStrip ∧ 104 * q.1 + 153 * q.2 ≤ 104 * p.x1 + 153 * p.h1 ∧
          -104 * q.1 - 153 * q.2 ≤ 185 - 104 * p.x1 - 153 * p.h1 }
  have hsub : Region5D p ⊆ AU ∪ AV := by
    rintro q ⟨⟨⟨hH, _, hc0b, _⟩, _, hc1b, hc1c⟩, _⟩
    rcases hc1c with hu | hv
    · exact Or.inl ⟨hH, by linarith, by linarith⟩
    · exact Or.inr ⟨hH, hc1b, hv⟩
  have hAU_vol : volume AU ≤ ENNReal.ofReal ((9 : ℝ) / 10000) := by
    have hAU_H : AU ⊆ HStrip := fun q hq => hq.1
    have hsplit := volume_HStrip_split hAU_H (c := (968 : ℝ) / 1000) (by norm_num) (by norm_num)
    have hbot : volume (AU ∩ (Set.univ ×ˢ Set.Icc (0 : ℝ) ((968 : ℝ) / 1000))) ≤ ENNReal.ofReal 0 := by
      refine volume_slab_empty (by norm_num) (mL := -1) (bL := -qPlus)
        (mR := (104 : ℝ) / 153) (bR := (185 + 153 * (-(17 : ℝ) / 4)) / 153)
        (by unfold qPlus; norm_num) (by unfold qPlus; norm_num) ?_
      rintro q ⟨_, h1, h2⟩ _; exact ⟨by linarith, by linarith⟩
    have htop : volume (AU ∩ (Set.univ ×ˢ Set.Icc ((968 : ℝ) / 1000) 1)) ≤
        ENNReal.ofReal ((9 : ℝ) / 10000) := by
      have h := volume_slab_const_le (A := AU) (y₀ := (968 : ℝ) / 1000) (y₁ := 1)
        (mL := -1) (bL := -qPlus)
        (mR := (104 : ℝ) / 153) (bR := (185 + 153 * (-(17 : ℝ) / 4)) / 153)
        (w₀ := (1 : ℝ) / 1000) (w₁ := (54 : ℝ) / 1000)
        (by norm_num) (by norm_num) (by norm_num)
        (by unfold qPlus; norm_num) (by unfold qPlus; norm_num)
        (fun q hq _ => ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩)
      exact le_trans h (ENNReal.ofReal_le_ofReal (by norm_num))
    calc volume AU
        ≤ volume (AU ∩ (Set.univ ×ˢ Set.Icc (0 : ℝ) ((968 : ℝ) / 1000))) +
          volume (AU ∩ (Set.univ ×ˢ Set.Icc ((968 : ℝ) / 1000) 1)) := hsplit
      _ ≤ ENNReal.ofReal 0 + ENNReal.ofReal ((9 : ℝ) / 10000) := add_le_add hbot htop
      _ = ENNReal.ofReal ((9 : ℝ) / 10000) := by simp
  calc volume (Region5D p)
      ≤ volume (AU ∪ AV) := measure_mono hsub
    _ ≤ volume AU + volume AV := measure_union_le _ _
    _ ≤ ENNReal.ofReal ((9 : ℝ) / 10000) + ENNReal.ofReal ((185 : ℝ) / 104) :=
        add_le_add hAU_vol (volume_HStrip_C1V_le p.x1 p.h1)
    _ = ENNReal.ofReal ((9 : ℝ) / 10000 + (185 : ℝ) / 104) :=
        (ENNReal.ofReal_add (by norm_num) (by norm_num)).symm
    _ ≤ ENNReal.ofReal ((178 : ℝ) / 100) := ENNReal.ofReal_le_ofReal (by norm_num)

/-! ### Face 6: `x₁ > 37 / 16` (assuming `h₀ ≥ -qPlus`) -/

private lemma volume_Region5D_of_x1_gt {p : Param5D} (hh0 : -qPlus ≤ p.h0)
    (hx1 : (37 : ℝ) / 16 < p.x1) :
    volume (Region5D p) ≤ ENNReal.ofReal ((178 : ℝ) / 100) := by
  let AU : Set (ℝ × ℝ) :=
    { q | q ∈ HStrip ∧ -153 * q.1 + 104 * q.2 ≤ -153 * p.x1 + 104 * p.h1 ∧
          153 * q.1 - 104 * q.2 ≤ 185 + 153 * p.x1 - 104 * p.h1 }
  let AV : Set (ℝ × ℝ) :=
    { q | q ∈ HStrip ∧ (37 : ℝ) / 16 - (104 : ℝ) / 185 ≤ q.1 ∧ q.1 ≤ qPlus + q.2 }
  have hsub : Region5D p ⊆ AU ∪ AV := by
    rintro q ⟨⟨⟨hH, hc0a, _, _⟩, hc1a, _, hc1c⟩, _⟩
    rcases hc1c with hu | hv
    · exact Or.inl ⟨hH, hc1a, hu⟩
    · -- 153 * (-153 q.1 + 104 q.2) + 104 * (-104 q.1 - 153 q.2) = -34225 * q.1 ≤ 104*185 - 34225*p.x1
      refine Or.inr ⟨hH, ?_, by linarith⟩
      linarith
  have hAV_vol : volume AV ≤ ENNReal.ofReal ((23 : ℝ) / 100) := by
    have hAV_H : AV ⊆ HStrip := fun q hq => hq.1
    have hsplit := volume_HStrip_split hAV_H (c := (33 : ℝ) / 100) (by norm_num) (by norm_num)
    have hbot : volume (AV ∩ (Set.univ ×ˢ Set.Icc (0 : ℝ) ((33 : ℝ) / 100))) ≤ ENNReal.ofReal 0 := by
      refine volume_slab_empty (by norm_num) (mL := 0) (bL := (37 : ℝ) / 16 - (104 : ℝ) / 185)
        (mR := 1) (bR := qPlus) (by unfold qPlus; norm_num) (by unfold qPlus; norm_num) ?_
      rintro q ⟨_, h1, h2⟩ _; exact ⟨by linarith, by linarith⟩
    have htop : volume (AV ∩ (Set.univ ×ˢ Set.Icc ((33 : ℝ) / 100) 1)) ≤
        ENNReal.ofReal ((23 : ℝ) / 100) := by
      have h := volume_slab_const_le (A := AV) (y₀ := (33 : ℝ) / 100) (y₁ := 1)
        (mL := 0) (bL := (37 : ℝ) / 16 - (104 : ℝ) / 185)
        (mR := 1) (bR := qPlus)
        (w₀ := 0) (w₁ := (67 : ℝ) / 100)
        (by norm_num) (by norm_num) (by norm_num)
        (by unfold qPlus; norm_num) (by unfold qPlus; norm_num)
        (fun q hq _ => ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩)
      exact le_trans h (ENNReal.ofReal_le_ofReal (by norm_num))
    calc volume AV
        ≤ volume (AV ∩ (Set.univ ×ˢ Set.Icc (0 : ℝ) ((33 : ℝ) / 100))) +
          volume (AV ∩ (Set.univ ×ˢ Set.Icc ((33 : ℝ) / 100) 1)) := hsplit
      _ ≤ ENNReal.ofReal 0 + ENNReal.ofReal ((23 : ℝ) / 100) := add_le_add hbot htop
      _ = ENNReal.ofReal ((23 : ℝ) / 100) := by simp
  calc volume (Region5D p)
      ≤ volume (AU ∪ AV) := measure_mono hsub
    _ ≤ volume AU + volume AV := measure_union_le _ _
    _ ≤ ENNReal.ofReal ((185 : ℝ) / 153) + ENNReal.ofReal ((23 : ℝ) / 100) :=
        add_le_add (volume_HStrip_C1U_le p.x1 p.h1) hAV_vol
    _ = ENNReal.ofReal ((185 : ℝ) / 153 + (23 : ℝ) / 100) :=
        (ENNReal.ofReal_add (by norm_num) (by norm_num)).symm
    _ ≤ ENNReal.ofReal ((178 : ℝ) / 100) := ENNReal.ofReal_le_ofReal (by norm_num)

/-! ### Face 3: Disconnected `C₀` (`h₀ < -qPlus`) -/

/-- Symmetric tent function bounding the horizontal slice width of `C0- ∩ C1_U`. -/
private noncomputable def tentFn (u : ℝ) : ℝ :=
  max (0 : ℝ) (min ((185 : ℝ) / 153) ((185 + 153 * qPlus) / 306 - (257 : ℝ) / 153 * |u|))

private lemma tentFn_cont : Continuous tentFn := by
  unfold tentFn; fun_prop

private lemma tentFn_nonneg (u : ℝ) : 0 ≤ tentFn u := le_max_left 0 _

private lemma tentFn_even (u : ℝ) : tentFn (-u) = tentFn u := by
  unfold tentFn; rw [abs_neg]

private lemma tentFn_anti_abs {u v : ℝ} (h : |u| ≤ |v|) : tentFn v ≤ tentFn u := by
  unfold tentFn
  apply max_le_max le_rfl
  apply min_le_min le_rfl
  linarith

/-- Unimodal shift monotonicity: for `1/2 ≤ c₀ ≤ c`, shifting the unit interval `[-c, 1-c]`
further away from `0` decreases the integral of the symmetric unimodal tent `tentFn`. -/
private lemma integral_tentFn_shift_le {c₀ c : ℝ} (hc0 : (1 : ℝ) / 2 ≤ c₀) (hcc : c₀ ≤ c) :
    ∫ u in (-c)..(1 - c), tentFn u ≤ ∫ u in (-c₀)..(1 - c₀), tentFn u := by
  have hint : ∀ a b : ℝ, IntervalIntegrable tentFn volume a b := fun a b =>
    tentFn_cont.intervalIntegrable a b
  have h1 : ∫ u in (-c)..(1 - c₀), tentFn u =
      (∫ u in (-c)..(1 - c), tentFn u) + ∫ u in (1 - c)..(1 - c₀), tentFn u :=
    (intervalIntegral.integral_add_adjacent_intervals (hint (-c) (1 - c)) (hint (1 - c) (1 - c₀))).symm
  have h2 : ∫ u in (-c)..(1 - c₀), tentFn u =
      (∫ u in (-c)..(-c₀), tentFn u) + ∫ u in (-c₀)..(1 - c₀), tentFn u :=
    (intervalIntegral.integral_add_adjacent_intervals (hint (-c) (-c₀)) (hint (-c₀) (1 - c₀))).symm
  have hcomp : ∫ u in (-c)..(-c₀), tentFn u = ∫ u in (1 - c)..(1 - c₀), tentFn (u - 1) := by
    have hs := intervalIntegral.integral_comp_sub_right tentFn (1 : ℝ) (a := 1 - c) (b := 1 - c₀)
    have ha : 1 - c - 1 = -c := by ring
    have hb : 1 - c₀ - 1 = -c₀ := by ring
    rw [ha, hb] at hs
    exact hs.symm
  have hle : ∫ u in (-c)..(-c₀), tentFn u ≤ ∫ u in (1 - c)..(1 - c₀), tentFn u := by
    rw [hcomp]
    refine intervalIntegral.integral_mono_on (by linarith)
      ((tentFn_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)
      (hint _ _) fun u hu => ?_
    refine tentFn_anti_abs ?_
    have hu_le : u ≤ 1 / 2 := by linarith [hu.2]
    rw [abs_of_nonpos (by linarith : u - 1 ≤ 0)]
    rw [abs_le]
    constructor <;> linarith
  linarith

/-- Explicit 3-piece elementary upper bound on `∫ u in (-c₀)..(1 - c₀), tentFn u`
for any `c₀ ∈ [1/2, 75/100]`. -/
private lemma integral_tentFn_piecewise_le {c₀ : ℝ} (hc0_lo : (1 : ℝ) / 2 ≤ c₀)
    (hc0_hi : c₀ ≤ (75 : ℝ) / 100) :
    ∫ u in (-c₀)..(1 - c₀), tentFn u ≤
      ((185 + 153 * qPlus) / 306) * (c₀ - (3 : ℝ) / 50) +
        ((257 : ℝ) / 153) * (((-(3 : ℝ) / 50) ^ 2 - (-c₀) ^ 2) / 2) +
      ((185 : ℝ) / 153) * ((6 : ℝ) / 50) +
      ((185 + 153 * qPlus) / 306) * ((1 - c₀) - (3 : ℝ) / 50) -
        ((257 : ℝ) / 153) * (((1 - c₀) ^ 2 - ((3 : ℝ) / 50) ^ 2) / 2) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable tentFn volume a b := fun a b =>
    tentFn_cont.intervalIntegrable a b
  have hsplit1 : ∫ u in (-c₀)..(1 - c₀), tentFn u =
      (∫ u in (-c₀)..(-(3 : ℝ) / 50), tentFn u) +
      (∫ u in (-(3 : ℝ) / 50)..((3 : ℝ) / 50), tentFn u) +
      (∫ u in ((3 : ℝ) / 50)..(1 - c₀), tentFn u) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
        intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  rw [hsplit1]
  have h1 : ∫ u in (-c₀)..(-(3 : ℝ) / 50), tentFn u ≤
      ((185 + 153 * qPlus) / 306) * (c₀ - (3 : ℝ) / 50) +
        ((257 : ℝ) / 153) * (((-(3 : ℝ) / 50) ^ 2 - (-c₀) ^ 2) / 2) := by
    have hmono : ∫ u in (-c₀)..(-(3 : ℝ) / 50), tentFn u ≤
        ∫ u in (-c₀)..(-(3 : ℝ) / 50), ((185 + 153 * qPlus) / 306 + (257 : ℝ) / 153 * u) := by
      refine intervalIntegral.integral_mono_on (by linarith) (hint _ _)
        ((by fun_prop : Continuous (fun u : ℝ => (185 + 153 * qPlus) / 306 + (257 : ℝ) / 153 * u)).intervalIntegrable _ _)
        fun u hu => ?_
      have hneg : u ≤ 0 := by linarith [hu.2]
      have hnn : 0 ≤ (185 + 153 * qPlus) / 306 + (257 : ℝ) / 153 * u := by
        unfold qPlus; linarith [hu.1]
      unfold tentFn
      rw [abs_of_nonpos hneg]
      exact max_le hnn (le_trans (min_le_right _ _) (by linarith))
    refine le_trans hmono (le_of_eq ?_)
    rw [intervalIntegral.integral_add intervalIntegrable_const
          ((by fun_prop : Continuous (fun u : ℝ => (257 : ℝ) / 153 * u)).intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
        smul_eq_mul]
    ring
  have h2 : ∫ u in (-(3 : ℝ) / 50)..((3 : ℝ) / 50), tentFn u ≤ ((185 : ℝ) / 153) * ((6 : ℝ) / 50) := by
    have hmono : ∫ u in (-(3 : ℝ) / 50)..((3 : ℝ) / 50), tentFn u ≤
        ∫ _ in (-(3 : ℝ) / 50)..((3 : ℝ) / 50), ((185 : ℝ) / 153) := by
      refine intervalIntegral.integral_mono_on (by norm_num) (hint _ _) intervalIntegrable_const
        fun u _ => max_le (by norm_num) (min_le_left _ _)
    refine le_trans hmono (le_of_eq ?_)
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have h3 : ∫ u in ((3 : ℝ) / 50)..(1 - c₀), tentFn u ≤
      ((185 + 153 * qPlus) / 306) * ((1 - c₀) - (3 : ℝ) / 50) -
        ((257 : ℝ) / 153) * (((1 - c₀) ^ 2 - ((3 : ℝ) / 50) ^ 2) / 2) := by
    have hmono : ∫ u in ((3 : ℝ) / 50)..(1 - c₀), tentFn u ≤
        ∫ u in ((3 : ℝ) / 50)..(1 - c₀), ((185 + 153 * qPlus) / 306 - (257 : ℝ) / 153 * u) := by
      refine intervalIntegral.integral_mono_on (by linarith) (hint _ _)
        ((by fun_prop : Continuous (fun u : ℝ => (185 + 153 * qPlus) / 306 - (257 : ℝ) / 153 * u)).intervalIntegrable _ _)
        fun u hu => ?_
      have hpos : 0 ≤ u := by linarith [hu.1]
      have hnn : 0 ≤ (185 + 153 * qPlus) / 306 - (257 : ℝ) / 153 * u := by
        unfold qPlus; linarith [hu.2]
      unfold tentFn
      rw [abs_of_nonneg hpos]
      exact max_le hnn (le_trans (min_le_right _ _) (by linarith))
    refine le_trans hmono (le_of_eq ?_)
    rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((by fun_prop : Continuous (fun u : ℝ => (257 : ℝ) / 153 * u)).intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
        smul_eq_mul]
    ring
  linarith

/-- Two-strip intersection volume bound for `C0-(d) ∩ C1_U(A)`. -/
private lemma volume_C0minus_C1U_le (d A : ℝ) :
    volume { q : ℝ × ℝ | q ∈ HStrip ∧
      (-qPlus - d - q.2 ≤ q.1 ∧ q.1 ≤ -d - q.2) ∧
      (-153 * q.1 + 104 * q.2 ≤ A ∧ 153 * q.1 - 104 * q.2 ≤ 185 - A) } ≤
      ENNReal.ofReal (∫ u in (-((2 * (A - 153 * d) - 185 - 153 * qPlus) / 514))..
        (1 - (2 * (A - 153 * d) - 185 - 153 * qPlus) / 514), tentFn u) := by
  let S : Set (ℝ × ℝ) :=
    { q | q ∈ HStrip ∧ (-qPlus - d - q.2 ≤ q.1 ∧ q.1 ≤ -d - q.2) ∧
          (-153 * q.1 + 104 * q.2 ≤ A ∧ 153 * q.1 - 104 * q.2 ≤ 185 - A) }
  let c : ℝ := (2 * (A - 153 * d) - 185 - 153 * qPlus) / 514
  have heq : S = S ∩ (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := by
    ext q; simp only [S, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Icc,
      Set.mem_ofPred_eq, iff_self_and]; exact fun h => h.1
  change volume S ≤ ENNReal.ofReal (∫ u in (-c)..(1 - c), tentFn u)
  rw [heq]
  let l : ℝ → ℝ := fun y => max (-qPlus - d - y) ((104 * y - A) / 153)
  let r : ℝ → ℝ := fun y => min (-d - y) ((104 * y - A + 185) / 153)
  have h1 := volume_slab_le_integral_max (A := S) (y₀ := 0) (y₁ := 1) (by norm_num)
    (l := l) (r := r) (by unfold l; fun_prop) (by unfold r; fun_prop)
    (fun q hq _ => by
      rcases hq with ⟨_, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨max_le h1 (by linarith), le_min h2 (by linarith)⟩)
  refine le_trans h1 (ENNReal.ofReal_le_ofReal ?_)
  have hmono : ∫ y in (0 : ℝ)..1, max (0 : ℝ) (r y - l y) ≤ ∫ y in (0 : ℝ)..1, tentFn (y - c) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_const.max (by unfold r l; fun_prop)).intervalIntegrable 0 1)
      ((tentFn_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 1)
      fun y _ => ?_
    unfold tentFn
    apply max_le_max le_rfl
    have hr1 : r y ≤ -d - y := min_le_left _ _
    have hr2 : r y ≤ (104 * y - A + 185) / 153 := min_le_right _ _
    have hl1 : -qPlus - d - y ≤ l y := le_max_left _ _
    have hl2 : (104 * y - A) / 153 ≤ l y := le_max_right _ _
    refine le_min (by linarith) ?_
    rcases le_or_gt 0 (y - c) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      have : (-d - y) - (104 * y - A) / 153 =
          (185 + 153 * qPlus) / 306 - (257 : ℝ) / 153 * (y - c) := by dsimp [c]; ring
      linarith
    · rw [abs_of_neg hneg]
      have : (104 * y - A + 185) / 153 - (-qPlus - d - y) =
          (185 + 153 * qPlus) / 306 - (257 : ℝ) / 153 * -(y - c) := by dsimp [c]; ring
      linarith
  refine le_trans hmono (le_of_eq ?_)
  have hs := intervalIntegral.integral_comp_sub_right tentFn c (a := (0 : ℝ)) (b := 1)
  rwa [zero_sub] at hs

private lemma integral_tentFn_le_of_all (c : ℝ) :
    ∫ u in (-c)..(1 - c), tentFn u ≤ (8856 : ℝ) / 10000 := by
  have hhalf : ∫ u in (-(1 / 2 : ℝ))..(1 - (1 / 2 : ℝ)), tentFn u ≤ (8856 : ℝ) / 10000 := by
    have h := integral_tentFn_piecewise_le (c₀ := 1 / 2) (by norm_num) (by norm_num)
    refine le_trans h ?_
    unfold qPlus; norm_num
  rcases le_or_gt ((1 : ℝ) / 2) c with hge | hlt
  · exact le_trans (integral_tentFn_shift_le le_rfl hge) hhalf
  · have hsym : ∫ u in (-c)..(1 - c), tentFn u = ∫ u in (-(1 - c))..(1 - (1 - c)), tentFn u := by
      have hcomp := intervalIntegral.integral_comp_neg tentFn (a := -(1 - c)) (b := 1 - (1 - c))
      simp_rw [tentFn_even] at hcomp
      have ha : -(1 - (1 - c)) = -c := by ring
      have hb : -(-(1 - c)) = 1 - c := by ring
      rw [ha, hb] at hcomp
      exact hcomp.symm
    rw [hsym]
    exact le_trans (integral_tentFn_shift_le le_rfl (by linarith)) hhalf

private lemma integral_tentFn_le_of_ge_55 (c : ℝ) (hc : (55 : ℝ) / 100 ≤ c) :
    ∫ u in (-c)..(1 - c), tentFn u ≤ (8815 : ℝ) / 10000 := by
  refine le_trans (integral_tentFn_shift_le (c₀ := (55 : ℝ) / 100) (by norm_num) hc) ?_
  have h := integral_tentFn_piecewise_le (c₀ := (55 : ℝ) / 100) (by norm_num) (by norm_num)
  refine le_trans h ?_
  unfold qPlus; norm_num

private lemma integral_tentFn_le_of_ge_69 (c : ℝ) (hc : (69 : ℝ) / 100 ≤ c) :
    ∫ u in (-c)..(1 - c), tentFn u ≤ (825 : ℝ) / 1000 := by
  refine le_trans (integral_tentFn_shift_le (c₀ := (69 : ℝ) / 100) (by norm_num) hc) ?_
  have h := integral_tentFn_piecewise_le (c₀ := (69 : ℝ) / 100) (by norm_num) (by norm_num)
  refine le_trans h ?_
  unfold qPlus; norm_num

/-- Upper bound on the positive-`C0` piece `C0+ ∩ C1` inside `HStrip` for `t ≤ 23/20`. -/
private lemma volume_C0plus_C1_le {d x1 h1 : ℝ} (hd : 0 ≤ d) {t : ℝ}
    (ht_def : 104 * x1 + 153 * h1 + 104 * d = 185 * t)
    (ht_hi : t ≤ (23 : ℝ) / 20) :
    volume { q : ℝ × ℝ | q ∈ HStrip ∧
      (d + q.2 ≤ q.1 ∧ q.1 ≤ qPlus + d + q.2) ∧ q ∈ C1 x1 h1 } ≤
      ENNReal.ofReal (if t ≤ 0 then 0 else 185 ^ 2 * t ^ 2 / (2 * 104 * 257)) := by
  let S : Set (ℝ × ℝ) := { q | q ∈ HStrip ∧ (d + q.2 ≤ q.1 ∧ q.1 ≤ qPlus + d + q.2) ∧ q ∈ C1 x1 h1 }
  have hS_H : S ⊆ HStrip := fun q hq => hq.1
  by_cases ht0 : t ≤ 0
  · simp only [ht0, ↓reduceIte]
    have heq : S = S ∩ (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := by
      ext q; simp only [S, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Icc,
        Set.mem_ofPred_eq, iff_self_and]; exact fun h => h.1
    change volume S ≤ ENNReal.ofReal 0
    rw [heq]
    refine volume_slab_empty (by norm_num) (mL := 1) (bL := d)
      (mR := -(153 : ℝ) / 104) (bR := (104 * x1 + 153 * h1) / 104)
      (by linarith) (by linarith) ?_
    rintro q ⟨_, ⟨h1, _⟩, _, hc1b, _⟩ _; exact ⟨by linarith, by linarith⟩
  · push Not at ht0
    simp only [not_le.mpr ht0, ↓reduceIte]
    set yz : ℝ := 185 * t / 257
    have hyz0 : 0 ≤ yz := by dsimp [yz]; positivity
    have hyz1 : yz ≤ 1 := by dsimp [yz]; linarith
    have hsplit := volume_HStrip_split hS_H hyz0 hyz1
    have htop : volume (S ∩ (Set.univ ×ˢ Set.Icc yz 1)) ≤ ENNReal.ofReal 0 := by
      refine volume_slab_empty hyz1 (mL := 1) (bL := d)
        (mR := -(153 : ℝ) / 104) (bR := (104 * x1 + 153 * h1) / 104)
        (by dsimp [yz]; linarith) (by linarith) ?_
      rintro q ⟨_, ⟨h1, _⟩, _, hc1b, _⟩ _; exact ⟨by linarith, by linarith⟩
    have hbot : volume (S ∩ (Set.univ ×ˢ Set.Icc (0 : ℝ) yz)) ≤
        ENNReal.ofReal (185 ^ 2 * t ^ 2 / (2 * 104 * 257)) := by
      have h := volume_slab_const_le (A := S) (y₀ := 0) (y₁ := yz)
        (mL := 1) (bL := d) (mR := -(153 : ℝ) / 104) (bR := (104 * x1 + 153 * h1) / 104)
        (w₀ := 185 * t / 104) (w₁ := 0)
        hyz0 (by positivity) le_rfl
        (by linarith) (by dsimp [yz]; linarith)
        (fun q hq _ => ⟨by linarith [hq.2.1.1], by linarith [hq.2.2.2.1]⟩)
      refine le_trans h (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      dsimp [yz]; ring
    calc volume S
        ≤ volume (S ∩ (Set.univ ×ˢ Set.Icc (0 : ℝ) yz)) +
          volume (S ∩ (Set.univ ×ˢ Set.Icc yz 1)) := hsplit
      _ ≤ ENNReal.ofReal (185 ^ 2 * t ^ 2 / (2 * 104 * 257)) + ENNReal.ofReal 0 :=
          add_le_add hbot htop
      _ = ENNReal.ofReal (185 ^ 2 * t ^ 2 / (2 * 104 * 257)) := by simp

/-- Upper bound on `C0-(d) ∩ C1_V` as a function of `t ∈ [3/4, 23/20]`. -/
private lemma volume_C0minus_C1V_le {d x1 h1 t : ℝ}
    (ht_def : 104 * x1 + 153 * h1 + 104 * d = 185 * t)
    (_ht_lo : (3 : ℝ) / 4 ≤ t) (ht_hi : t ≤ (23 : ℝ) / 20) :
    volume { q : ℝ × ℝ | q ∈ HStrip ∧
      (-qPlus - d - q.2 ≤ q.1 ∧ q.1 ≤ -d - q.2) ∧
      -104 * q.1 - 153 * q.2 ≤ 185 - 104 * x1 - 153 * h1 } ≤
      ENNReal.ofReal (if t ≤ 1 then (185 * (1 - t) + 49 / 2) / 104
                      else (234 - 185 * t) ^ 2 / (2 * 104 * 49)) := by
  let S : Set (ℝ × ℝ) := { q | q ∈ HStrip ∧ (-qPlus - d - q.2 ≤ q.1 ∧ q.1 ≤ -d - q.2) ∧
      -104 * q.1 - 153 * q.2 ≤ 185 - 104 * x1 - 153 * h1 }
  have hS_H : S ⊆ HStrip := fun q hq => hq.1
  by_cases ht1 : t ≤ 1
  · simp only [ht1, ↓reduceIte]
    have heq : S = S ∩ (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := by
      ext q; simp only [S, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Icc,
        Set.mem_ofPred_eq, iff_self_and]; exact fun h => h.1
    change volume S ≤ _
    rw [heq]
    have h := volume_slab_const_le (A := S) (y₀ := 0) (y₁ := 1)
      (mL := -(153 : ℝ) / 104) (bL := (104 * x1 + 153 * h1 - 185) / 104)
      (mR := -1) (bR := -d)
      (w₀ := 185 * (1 - t) / 104) (w₁ := (185 * (1 - t) + 49) / 104)
      (by norm_num) (by linarith) (by linarith)
      (by linarith) (by linarith)
      (fun q hq _ => ⟨by linarith [hq.2.2], by linarith [hq.2.1.2]⟩)
    refine le_trans h (ENNReal.ofReal_le_ofReal (le_of_eq ?_)); ring
  · push Not at ht1
    simp only [not_le.mpr ht1, ↓reduceIte]
    set yz : ℝ := 185 * (t - 1) / 49
    have hyz0 : 0 ≤ yz := by dsimp [yz]; linarith
    have hyz1 : yz ≤ 1 := by dsimp [yz]; linarith
    have hsplit := volume_HStrip_split hS_H hyz0 hyz1
    have hbot : volume (S ∩ (Set.univ ×ˢ Set.Icc (0 : ℝ) yz)) ≤ ENNReal.ofReal 0 := by
      refine volume_slab_empty hyz0
        (mL := -(153 : ℝ) / 104) (bL := (104 * x1 + 153 * h1 - 185) / 104)
        (mR := -1) (bR := -d)
        (by linarith) (by dsimp [yz]; linarith) ?_
      rintro q ⟨_, ⟨_, h2⟩, h3⟩ _; exact ⟨by linarith, by linarith⟩
    have htop : volume (S ∩ (Set.univ ×ˢ Set.Icc yz 1)) ≤
        ENNReal.ofReal ((234 - 185 * t) ^ 2 / (2 * 104 * 49)) := by
      have h := volume_slab_const_le (A := S) (y₀ := yz) (y₁ := 1)
        (mL := -(153 : ℝ) / 104) (bL := (104 * x1 + 153 * h1 - 185) / 104)
        (mR := -1) (bR := -d)
        (w₀ := 0) (w₁ := (234 - 185 * t) / 104)
        hyz1 le_rfl (by linarith)
        (by dsimp [yz]; linarith) (by linarith)
        (fun q hq _ => ⟨by linarith [hq.2.2], by linarith [hq.2.1.2]⟩)
      refine le_trans h (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      dsimp [yz]; ring
    calc volume S
        ≤ volume (S ∩ (Set.univ ×ˢ Set.Icc (0 : ℝ) yz)) +
          volume (S ∩ (Set.univ ×ˢ Set.Icc yz 1)) := hsplit
      _ ≤ ENNReal.ofReal 0 + ENNReal.ofReal ((234 - 185 * t) ^ 2 / (2 * 104 * 49)) :=
          add_le_add hbot htop
      _ = ENNReal.ofReal ((234 - 185 * t) ^ 2 / (2 * 104 * 49)) := by simp

/-- Perpendicular rectangle bound for `C0-(d) ∩ (C1_U \ C1_V)` via rotation by `arcsin(104/185)`. -/
private lemma volume_C0minus_C1U_sub_C1V_rect {d x1 h1 t : ℝ}
    (ht_def : 104 * x1 + 153 * h1 + 104 * d = 185 * t)
    (ht_lo : (3 : ℝ) / 4 ≤ t) :
    volume { q : ℝ × ℝ | q ∈ HStrip ∧
      (-qPlus - d - q.2 ≤ q.1 ∧ q.1 ≤ -d - q.2) ∧
      (-153 * q.1 + 104 * q.2 ≤ -153 * x1 + 104 * h1 ∧
       153 * q.1 - 104 * q.2 ≤ 185 + 153 * x1 - 104 * h1) ∧
      104 * q.1 + 153 * q.2 ≤ 104 * x1 + 153 * h1 - 185 } ≤
      ENNReal.ofReal (t - 1 + (104 : ℝ) / 185 * qPlus) := by
  let S : Set (ℝ × ℝ) := { q | q ∈ HStrip ∧ (-qPlus - d - q.2 ≤ q.1 ∧ q.1 ≤ -d - q.2) ∧
      (-153 * q.1 + 104 * q.2 ≤ -153 * x1 + 104 * h1 ∧
       153 * q.1 - 104 * q.2 ≤ 185 + 153 * x1 - 104 * h1) ∧
      104 * q.1 + 153 * q.2 ≤ 104 * x1 + 153 * h1 - 185 }
  let θ : ℝ := Real.arcsin ((104 : ℝ) / 185)
  have hsin : Real.sin θ = (104 : ℝ) / 185 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hcos : Real.cos θ = (153 : ℝ) / 185 := by
    dsimp [θ]; rw [Real.cos_arcsin]
    rw [show (1 : ℝ) - ((104 : ℝ) / 185) ^ 2 = ((153 : ℝ) / 185) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  let A : ℝ := -153 * x1 + 104 * h1
  let R : Set (ℝ × ℝ) :=
    Set.Icc (-A / 185) ((185 - A) / 185) ×ˢ
    Set.Icc (-(104 : ℝ) / 185 * qPlus - (104 : ℝ) / 185 * d) (t - 1 - (104 : ℝ) / 185 * d)
  have himg : rot2 θ '' S ⊆ R := by
    rintro _ ⟨q, ⟨⟨hq0, _⟩, ⟨hql, _⟩, ⟨hu1, hu2⟩, hv⟩, rfl⟩
    simp only [rot2, hcos, hsin, R, Set.mem_prod, Set.mem_Icc]
    refine ⟨⟨by dsimp [A]; linarith, by dsimp [A]; linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hlen : 0 ≤ t - 1 + (104 : ℝ) / 185 * qPlus := by unfold qPlus; linarith
  calc volume S
      = volume (rot2 θ '' S) := (volume_rot2_image θ S).symm
    _ ≤ volume R := measure_mono himg
    _ = ENNReal.ofReal ((185 - A) / 185 - (-A / 185)) *
        ENNReal.ofReal ((t - 1 - (104 : ℝ) / 185 * d) - (-(104 : ℝ) / 185 * qPlus - (104 : ℝ) / 185 * d)) := by
        dsimp [R]; rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    _ = ENNReal.ofReal (t - 1 + (104 : ℝ) / 185 * qPlus) := by
        have h1 : (185 - A) / 185 - -A / 185 = 1 := by ring
        have h2 : (t - 1 - (104 : ℝ) / 185 * d) - (-(104 : ℝ) / 185 * qPlus - (104 : ℝ) / 185 * d) =
            t - 1 + (104 : ℝ) / 185 * qPlus := by ring
        rw [h1, h2, ENNReal.ofReal_one, one_mul]

/-- Case 1 of `h₀ < -qPlus`: when `t₁ ≤ 23 / 20`, `HStrip ∩ C₀ ∩ C₁` alone has area `≤ 178 / 100`. -/
private lemma volume_C0_C1_of_h0_lt_of_t1_le {p : Param5D} (hh0 : p.h0 < -qPlus)
    (ht1 : (104 * p.x1 + 153 * p.h1 - 104 * (p.h0 + qPlus)) / 185 ≤ (23 : ℝ) / 20) :
    volume (Region5D p) ≤ ENNReal.ofReal ((178 : ℝ) / 100) := by
  set d : ℝ := -(p.h0 + qPlus)
  have hd : 0 ≤ d := by dsimp [d]; linarith
  set t : ℝ := (104 * p.x1 + 153 * p.h1 + 104 * d) / 185
  have ht_def : 104 * p.x1 + 153 * p.h1 + 104 * d = 185 * t := by dsimp [t]; ring
  have ht_hi : t ≤ (23 : ℝ) / 20 := by dsimp [t, d]; linarith
  let Sm : Set (ℝ × ℝ) := { q | q ∈ HStrip ∧ (-qPlus - d - q.2 ≤ q.1 ∧ q.1 ≤ -d - q.2) ∧ q ∈ C1 p.x1 p.h1 }
  let Sp : Set (ℝ × ℝ) := { q | q ∈ HStrip ∧ (d + q.2 ≤ q.1 ∧ q.1 ≤ qPlus + d + q.2) ∧ q ∈ C1 p.x1 p.h1 }
  have hsub : Region5D p ⊆ Sm ∪ Sp := by
    rintro q ⟨⟨⟨hH, hc0a, hc0b, hc0c⟩, hc1⟩, _⟩
    rcases hc0c with ha | hb
    · exact Or.inr ⟨hH, ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩, hc1⟩
    · exact Or.inl ⟨hH, ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩, hc1⟩
  have hSp := volume_C0plus_C1_le hd ht_def ht_hi
  by_cases ht_34 : t ≤ (3 : ℝ) / 4
  · -- Subcase 1a: t ≤ 3/4 ⇒ vol(Sm) ≤ qPlus, vol(Sp) ≤ g(3/4) ≈ 0.3601, sum ≤ 1.775 < 1.78
    have hSm : volume Sm ≤ ENNReal.ofReal qPlus := by
      have hsubm : Sm ⊆ { q : ℝ × ℝ | (0 ≤ q.2 ∧ q.2 ≤ 1) ∧ -qPlus - d ≤ 1 * q.1 + 1 * q.2 ∧
          1 * q.1 + 1 * q.2 ≤ -d } := by
        rintro q ⟨hH, ⟨h1, h2⟩, _⟩; exact ⟨hH, by linarith, by linarith⟩
      refine le_trans (measure_mono hsubm) ?_
      have h := volume_HStrip_strip_le (c := 1) (s := 1) (a := -qPlus - d) (b := -d)
        (by norm_num) (by unfold qPlus; linarith)
      refine le_trans h (ENNReal.ofReal_le_ofReal (le_of_eq ?_)); ring
    have hSp' : volume Sp ≤ ENNReal.ofReal ((361 : ℝ) / 1000) := by
      refine le_trans hSp (ENNReal.ofReal_le_ofReal ?_)
      split_ifs with h0
      · norm_num
      · push Not at h0; nlinarith
    calc volume (Region5D p)
        ≤ volume (Sm ∪ Sp) := measure_mono hsub
      _ ≤ volume Sm + volume Sp := measure_union_le _ _
      _ ≤ ENNReal.ofReal qPlus + ENNReal.ofReal ((361 : ℝ) / 1000) := add_le_add hSm hSp'
      _ = ENNReal.ofReal (qPlus + (361 : ℝ) / 1000) :=
          (ENNReal.ofReal_add (by unfold qPlus; positivity) (by norm_num)).symm
      _ ≤ ENNReal.ofReal ((178 : ℝ) / 100) := ENNReal.ofReal_le_ofReal (by unfold qPlus; norm_num)
  · push Not at ht_34
    -- Split Sm into (Sm ∩ C1_V) ∪ (Sm ∩ (C1_U \ C1_V))
    let SmV : Set (ℝ × ℝ) := { q | q ∈ HStrip ∧ (-qPlus - d - q.2 ≤ q.1 ∧ q.1 ≤ -d - q.2) ∧
        -104 * q.1 - 153 * q.2 ≤ 185 - 104 * p.x1 - 153 * p.h1 }
    let SmU : Set (ℝ × ℝ) := { q | q ∈ HStrip ∧ (-qPlus - d - q.2 ≤ q.1 ∧ q.1 ≤ -d - q.2) ∧
        (-153 * q.1 + 104 * q.2 ≤ -153 * p.x1 + 104 * p.h1 ∧
         153 * q.1 - 104 * q.2 ≤ 185 + 153 * p.x1 - 104 * p.h1) ∧
        104 * q.1 + 153 * q.2 ≤ 104 * p.x1 + 153 * p.h1 - 185 }
    have hSm_sub : Sm ⊆ SmV ∪ SmU := by
      rintro q ⟨hH, hC0m, hc1a, _, hc1c⟩
      by_cases hv : -104 * q.1 - 153 * q.2 ≤ 185 - 104 * p.x1 - 153 * p.h1
      · exact Or.inl ⟨hH, hC0m, hv⟩
      · push Not at hv
        rcases hc1c with hu | hv'
        · exact Or.inr ⟨hH, hC0m, ⟨hc1a, hu⟩, by linarith⟩
        · exfalso; linarith
    have hSmV := volume_C0minus_C1V_le ht_def ht_34.le ht_hi
    have hSp' : volume Sp ≤ ENNReal.ofReal (185 ^ 2 * t ^ 2 / (2 * 104 * 257)) := by
      have hnt : ¬ t ≤ 0 := by linarith
      simp only [hnt, ↓reduceIte] at hSp
      exact hSp
    by_cases ht_11 : t ≤ (11 : ℝ) / 10
    · -- Subcase 1b: 3/4 < t ≤ 11/10: use perpendicular rectangle bound for SmU!
      have hSmU := volume_C0minus_C1U_sub_C1V_rect ht_def ht_34.le
      have hlen_nn : 0 ≤ t - 1 + (104 : ℝ) / 185 * qPlus := by unfold qPlus; linarith
      have hg_nn : 0 ≤ 185 ^ 2 * t ^ 2 / (2 * 104 * 257) := by positivity
      calc volume (Region5D p)
          ≤ volume (Sm ∪ Sp) := measure_mono hsub
        _ ≤ volume Sm + volume Sp := measure_union_le _ _
        _ ≤ (volume SmV + volume SmU) + volume Sp :=
            add_le_add (le_trans (measure_mono hSm_sub) (measure_union_le _ _)) le_rfl
        _ ≤ (ENNReal.ofReal (if t ≤ 1 then (185 * (1 - t) + 49 / 2) / 104
              else (234 - 185 * t) ^ 2 / (2 * 104 * 49)) +
             ENNReal.ofReal (t - 1 + (104 : ℝ) / 185 * qPlus)) +
            ENNReal.ofReal (185 ^ 2 * t ^ 2 / (2 * 104 * 257)) :=
            add_le_add (add_le_add hSmV hSmU) hSp'
        _ ≤ ENNReal.ofReal ((178 : ℝ) / 100) := by
            split_ifs with ht1
            · rw [← ENNReal.ofReal_add (by linarith) hlen_nn,
                  ← ENNReal.ofReal_add (by linarith) hg_nn]
              refine ENNReal.ofReal_le_ofReal ?_
              -- Convex quadratic on [3/4, 1]: max at endpoints ≤ 1.671 < 1.78
              have hq : t ^ 2 ≤ (7 : ℝ) / 4 * t - (3 : ℝ) / 4 := by nlinarith
              unfold qPlus; nlinarith
            · push Not at ht1
              rw [← ENNReal.ofReal_add (by positivity) hlen_nn,
                  ← ENNReal.ofReal_add (by positivity) hg_nn]
              refine ENNReal.ofReal_le_ofReal ?_
              -- Convex quadratic on [1, 11/10]: max at t=1.1 is ≈ 1.761006 < 1.78
              have hq : (t - 1) * (t - 11 / 10) ≤ 0 := by nlinarith
              unfold qPlus; nlinarith
    · -- Subcase 1c: 11/10 < t ≤ 23/20: use 2-strip tent bound ≤ 0.8856 for SmU!
      push Not at ht_11
      have hSmU : volume SmU ≤ ENNReal.ofReal ((8856 : ℝ) / 10000) := by
        have hsubU : SmU ⊆ { q : ℝ × ℝ | q ∈ HStrip ∧
            (-qPlus - d - q.2 ≤ q.1 ∧ q.1 ≤ -d - q.2) ∧
            (-153 * q.1 + 104 * q.2 ≤ (-153 * p.x1 + 104 * p.h1) ∧
             153 * q.1 - 104 * q.2 ≤ 185 - (-153 * p.x1 + 104 * p.h1)) } := by
          rintro q ⟨hH, hC0m, ⟨h1, h2⟩, _⟩; exact ⟨hH, hC0m, h1, by linarith⟩
        exact le_trans (measure_mono hsubU)
          (le_trans (volume_C0minus_C1U_le d (-153 * p.x1 + 104 * p.h1))
            (ENNReal.ofReal_le_ofReal (integral_tentFn_le_of_all _)))
      have hSmV' : volume SmV ≤ ENNReal.ofReal ((234 - 185 * t) ^ 2 / (2 * 104 * 49)) := by
        have hnt : ¬ t ≤ 1 := by linarith
        simp only [hnt, ↓reduceIte] at hSmV
        exact hSmV
      have hg_nn : 0 ≤ 185 ^ 2 * t ^ 2 / (2 * 104 * 257) := by positivity
      calc volume (Region5D p)
          ≤ volume (Sm ∪ Sp) := measure_mono hsub
        _ ≤ volume Sm + volume Sp := measure_union_le _ _
        _ ≤ (volume SmV + volume SmU) + volume Sp :=
            add_le_add (le_trans (measure_mono hSm_sub) (measure_union_le _ _)) le_rfl
        _ ≤ (ENNReal.ofReal ((234 - 185 * t) ^ 2 / (2 * 104 * 49)) +
             ENNReal.ofReal ((8856 : ℝ) / 10000)) +
            ENNReal.ofReal (185 ^ 2 * t ^ 2 / (2 * 104 * 257)) :=
            add_le_add (add_le_add hSmV' hSmU) hSp'
        _ = ENNReal.ofReal ((234 - 185 * t) ^ 2 / (2 * 104 * 49) +
            (8856 : ℝ) / 10000 + 185 ^ 2 * t ^ 2 / (2 * 104 * 257)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by norm_num),
                ← ENNReal.ofReal_add (by positivity) hg_nn]
        _ ≤ ENNReal.ofReal ((178 : ℝ) / 100) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hq : (t - 11 / 10) * (t - 23 / 20) ≤ 0 := by nlinarith
            nlinarith

/-- One-arm bound for Case 3 (`h₀ < -qPlus`, `t₁ ≥ 23 / 20`): `vol(C0-(d) ∩ C1) ≤ 89 / 100`. -/
private lemma volume_C0minus_C1_of_t1_ge {d x1 h1 : ℝ}
    (ht1 : (23 : ℝ) / 20 ≤ (104 * x1 + 153 * h1 + 104 * d) / 185) :
    volume { q : ℝ × ℝ | q ∈ HStrip ∧
      (-qPlus - d - q.2 ≤ q.1 ∧ q.1 ≤ -d - q.2) ∧ q ∈ C1 x1 h1 } ≤
      ENNReal.ofReal ((89 : ℝ) / 100) := by
  let Sm : Set (ℝ × ℝ) := { q | q ∈ HStrip ∧ (-qPlus - d - q.2 ≤ q.1 ∧ q.1 ≤ -d - q.2) ∧ q ∈ C1 x1 h1 }
  let A : ℝ := -153 * x1 + 104 * h1
  let A' : ℝ := A - 153 * d
  let SU : Set (ℝ × ℝ) := { q | q ∈ HStrip ∧ (-qPlus - d - q.2 ≤ q.1 ∧ q.1 ≤ -d - q.2) ∧
      (-153 * q.1 + 104 * q.2 ≤ A ∧ 153 * q.1 - 104 * q.2 ≤ 185 - A) }
  let SV : Set (ℝ × ℝ) := { q | q ∈ HStrip ∧ (-qPlus - d - q.2 ≤ q.1 ∧ q.1 ≤ -d - q.2) ∧
      -153 * q.1 + 104 * q.2 ≤ A - 185 ∧
      -104 * q.1 - 153 * q.2 ≤ 185 - 104 * x1 - 153 * h1 }
  have hsub : Sm ⊆ SU ∪ SV := by
    rintro q ⟨hH, hC0m, hc1a, _, hc1c⟩
    by_cases hu : 153 * q.1 - 104 * q.2 ≤ 185 - A
    · exact Or.inl ⟨hH, hC0m, hc1a, hu⟩
    · push Not at hu
      rcases hc1c with hu' | hv
      · exfalso; dsimp [A] at hu; linarith
      · exact Or.inr ⟨hH, hC0m, by linarith, hv⟩
  have hSV_H : SV ⊆ HStrip := fun q hq => hq.1
  -- Helper: SV has volume bounded by triangle on [y_lo, y_hi] where y_lo = 185*3/980, y_hi = min 1 ((A'-185)/257)
  have hSV_tri : ∀ yhi : ℝ, (111 : ℝ) / 196 ≤ yhi → yhi ≤ 1 →
      (∀ q ∈ SV, q.2 ≤ yhi) →
      volume SV ≤ ENNReal.ofReal ((49 : ℝ) / (2 * 104) * (yhi - (111 : ℝ) / 196) ^ 2) := by
    intro yhi hyhi_lo hyhi_hi hq_hi
    have hsplit1 := volume_HStrip_split hSV_H (c := (111 : ℝ) / 196) (by norm_num) (by norm_num)
    have hbot : volume (SV ∩ (Set.univ ×ˢ Set.Icc (0 : ℝ) ((111 : ℝ) / 196))) ≤ ENNReal.ofReal 0 := by
      refine volume_slab_empty (by norm_num)
        (mL := -(153 : ℝ) / 104) (bL := (104 * x1 + 153 * h1 - 185) / 104)
        (mR := -1) (bR := -d) (by linarith) (by linarith) ?_
      rintro q ⟨_, ⟨_, h2⟩, _, h4⟩ _; exact ⟨by linarith, by linarith⟩
    have htop_sub : SV ∩ (Set.univ ×ˢ Set.Icc ((111 : ℝ) / 196) 1) ⊆
        SV ∩ (Set.univ ×ˢ Set.Icc ((111 : ℝ) / 196) yhi) := by
      rintro q ⟨hq, _, hy0, _⟩; exact ⟨hq, trivial, hy0, hq_hi q hq⟩
    have hmid : volume (SV ∩ (Set.univ ×ˢ Set.Icc ((111 : ℝ) / 196) yhi)) ≤
        ENNReal.ofReal ((49 : ℝ) / (2 * 104) * (yhi - (111 : ℝ) / 196) ^ 2) := by
      have h := volume_slab_const_le (A := SV) (y₀ := (111 : ℝ) / 196) (y₁ := yhi)
        (mL := -(153 : ℝ) / 104) (bL := (104 * x1 + 153 * h1 - 185) / 104)
        (mR := -1) (bR := -d)
        (w₀ := 0) (w₁ := (49 : ℝ) / 104 * (yhi - (111 : ℝ) / 196))
        hyhi_lo le_rfl (by linarith)
        (by linarith) (by linarith)
        (fun q hq _ => ⟨by linarith [hq.2.2.2], by linarith [hq.2.1.2]⟩)
      refine le_trans h (ENNReal.ofReal_le_ofReal (le_of_eq ?_)); ring
    calc volume SV
        ≤ volume (SV ∩ (Set.univ ×ˢ Set.Icc (0 : ℝ) ((111 : ℝ) / 196))) +
          volume (SV ∩ (Set.univ ×ˢ Set.Icc ((111 : ℝ) / 196) 1)) := hsplit1
      _ ≤ ENNReal.ofReal 0 + volume (SV ∩ (Set.univ ×ˢ Set.Icc ((111 : ℝ) / 196) yhi)) :=
          add_le_add hbot (measure_mono htop_sub)
      _ ≤ ENNReal.ofReal 0 + ENNReal.ofReal ((49 : ℝ) / (2 * 104) * (yhi - (111 : ℝ) / 196) ^ 2) :=
          add_le_add le_rfl hmid
      _ = ENNReal.ofReal ((49 : ℝ) / (2 * 104) * (yhi - (111 : ℝ) / 196) ^ 2) := by simp
  have hSV_yhi : ∀ q ∈ SV, 257 * q.2 ≤ A' - 185 := by
    rintro q ⟨_, ⟨_, h2⟩, h3, _⟩
    dsimp [A', A] at *; linarith
  by_cases hA1 : A' ≤ (185 : ℝ) * (185 / 100)
  · -- Band 1: A'/185 ≤ 1.85
    have hSU := le_trans (volume_C0minus_C1U_le d A)
      (ENNReal.ofReal_le_ofReal (integral_tentFn_le_of_all _))
    have hSV : volume SV ≤ ENNReal.ofReal ((6 : ℝ) / 10000) := by
      have h := hSV_tri ((185 * (185 / 100) - 185) / 257) (by norm_num) (by norm_num)
        (fun q hq => by have := hSV_yhi q hq; linarith)
      exact le_trans h (ENNReal.ofReal_le_ofReal (by norm_num))
    calc volume Sm
        ≤ volume (SU ∪ SV) := measure_mono hsub
      _ ≤ volume SU + volume SV := measure_union_le _ _
      _ ≤ ENNReal.ofReal ((8856 : ℝ) / 10000) + ENNReal.ofReal ((6 : ℝ) / 10000) :=
          add_le_add hSU hSV
      _ = ENNReal.ofReal ((8856 : ℝ) / 10000 + (6 : ℝ) / 10000) :=
          (ENNReal.ofReal_add (by norm_num) (by norm_num)).symm
      _ ≤ ENNReal.ofReal ((89 : ℝ) / 100) := ENNReal.ofReal_le_ofReal (by norm_num)
  · push Not at hA1
    by_cases hA2 : A' ≤ (185 : ℝ) * (205 / 100)
    · -- Band 2: 1.85 < A'/185 ≤ 2.05
      have hc55 : (55 : ℝ) / 100 ≤ (2 * (A - 153 * d) - 185 - 153 * qPlus) / 514 := by
        dsimp [A'] at hA1; unfold qPlus; linarith
      have hSU := le_trans (volume_C0minus_C1U_le d A)
        (ENNReal.ofReal_le_ofReal (integral_tentFn_le_of_ge_55 _ hc55))
      have hSV : volume SV ≤ ENNReal.ofReal ((85 : ℝ) / 10000) := by
        have h := hSV_tri ((185 * (205 / 100) - 185) / 257) (by norm_num) (by norm_num)
          (fun q hq => by have := hSV_yhi q hq; linarith)
        exact le_trans h (ENNReal.ofReal_le_ofReal (by norm_num))
      calc volume Sm
          ≤ volume (SU ∪ SV) := measure_mono hsub
        _ ≤ volume SU + volume SV := measure_union_le _ _
        _ ≤ ENNReal.ofReal ((8815 : ℝ) / 10000) + ENNReal.ofReal ((85 : ℝ) / 10000) :=
            add_le_add hSU hSV
        _ = ENNReal.ofReal ((8815 : ℝ) / 10000 + (85 : ℝ) / 10000) :=
            (ENNReal.ofReal_add (by norm_num) (by norm_num)).symm
        _ ≤ ENNReal.ofReal ((89 : ℝ) / 100) := ENNReal.ofReal_le_ofReal (by norm_num)
    · -- Band 3: A'/185 > 2.05
      push Not at hA2
      have hc69 : (69 : ℝ) / 100 ≤ (2 * (A - 153 * d) - 185 - 153 * qPlus) / 514 := by
        dsimp [A'] at hA2; unfold qPlus; linarith
      have hSU := le_trans (volume_C0minus_C1U_le d A)
        (ENNReal.ofReal_le_ofReal (integral_tentFn_le_of_ge_69 _ hc69))
      have hSV : volume SV ≤ ENNReal.ofReal ((45 : ℝ) / 1000) := by
        have h := hSV_tri 1 (by norm_num) le_rfl (fun q hq => hq.1.2)
        exact le_trans h (ENNReal.ofReal_le_ofReal (by norm_num))
      calc volume Sm
          ≤ volume (SU ∪ SV) := measure_mono hsub
        _ ≤ volume SU + volume SV := measure_union_le _ _
        _ ≤ ENNReal.ofReal ((825 : ℝ) / 1000) + ENNReal.ofReal ((45 : ℝ) / 1000) :=
            add_le_add hSU hSV
        _ = ENNReal.ofReal ((825 : ℝ) / 1000 + (45 : ℝ) / 1000) :=
            (ENNReal.ofReal_add (by norm_num) (by norm_num)).symm
        _ ≤ ENNReal.ofReal ((89 : ℝ) / 100) := ENNReal.ofReal_le_ofReal (by norm_num)

/-- Complete analytic bound for Face 3 (`h₀ < -qPlus`). -/
private lemma volume_Region5D_of_h0_lt {p : Param5D} (hh0 : p.h0 < -qPlus) :
    volume (Region5D p) ≤ ENNReal.ofReal ((178 : ℝ) / 100) := by
  by_cases ht1 : (104 * p.x1 + 153 * p.h1 - 104 * (p.h0 + qPlus)) / 185 ≤ (23 : ℝ) / 20
  · exact volume_C0_C1_of_h0_lt_of_t1_le hh0 ht1
  · by_cases ht2 : (104 * (-p.x2) + 153 * p.h2 - 104 * (p.h0 + qPlus)) / 185 ≤ (23 : ℝ) / 20
    · rw [volume_Region5D_reflectX]
      exact volume_C0_C1_of_h0_lt_of_t1_le (p := reflectParam p) hh0 ht2
    · push Not at ht1 ht2
      set d : ℝ := -(p.h0 + qPlus)
      let Sm : Set (ℝ × ℝ) := { q | q ∈ HStrip ∧ (-qPlus - d - q.2 ≤ q.1 ∧ q.1 ≤ -d - q.2) ∧ q ∈ C1 p.x1 p.h1 }
      let Sp : Set (ℝ × ℝ) := { q | q ∈ HStrip ∧ (d + q.2 ≤ q.1 ∧ q.1 ≤ qPlus + d + q.2) ∧ q ∈ C2 p.x2 p.h2 }
      have hsub : Region5D p ⊆ Sm ∪ Sp := by
        rintro q ⟨⟨⟨hH, hc0a, hc0b, hc0c⟩, hc1⟩, hc2⟩
        rcases hc0c with ha | hb
        · exact Or.inr ⟨hH, ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩, hc2⟩
        · exact Or.inl ⟨hH, ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩, hc1⟩
      have hSm : volume Sm ≤ ENNReal.ofReal ((89 : ℝ) / 100) :=
        volume_C0minus_C1_of_t1_ge (by dsimp [d]; linarith)
      have hSp : volume Sp ≤ ENNReal.ofReal ((89 : ℝ) / 100) := by
        have himg : (fun q : ℝ × ℝ => (-q.1, q.2)) '' Sp =
            { q | q ∈ HStrip ∧ (-qPlus - d - q.2 ≤ q.1 ∧ q.1 ≤ -d - q.2) ∧ q ∈ C1 (-p.x2) p.h2 } := by
          ext ⟨x, y⟩
          simp only [Set.mem_image, Sp, HStrip, C1, C2, Set.mem_ofPred_eq, Prod.exists, Prod.mk.injEq]
          constructor
          · rintro ⟨a, b, ⟨⟨hb0, hb1⟩, ⟨h1, h2⟩, ⟨hc1, hc2, hc3⟩⟩, rfl, rfl⟩
            refine ⟨⟨hb0, hb1⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith, ?_⟩⟩
            rcases hc3 with ha | hb
            · exact Or.inr (by linarith)
            · exact Or.inl (by linarith)
          · rintro ⟨⟨hb0, hb1⟩, ⟨h1, h2⟩, ⟨hc1, hc2, hc3⟩⟩
            refine ⟨-x, y, ⟨⟨hb0, hb1⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith, ?_⟩⟩,
              by ring, rfl⟩
            rcases hc3 with ha | hb
            · exact Or.inr (by linarith)
            · exact Or.inl (by linarith)
        rw [← volume_reflectX_image Sp, himg]
        exact volume_C0minus_C1_of_t1_ge (by dsimp [d]; linarith)
      calc volume (Region5D p)
          ≤ volume (Sm ∪ Sp) := measure_mono hsub
        _ ≤ volume Sm + volume Sp := measure_union_le _ _
        _ ≤ ENNReal.ofReal ((89 : ℝ) / 100) + ENNReal.ofReal ((89 : ℝ) / 100) := add_le_add hSm hSp
        _ = ENNReal.ofReal ((178 : ℝ) / 100) := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-! ### Master Out-of-Box Theorem -/

/-- Every parameter tuple `p` outside the compact root box `InRootBox` satisfies
`volume (Region5D p) ≤ ENNReal.ofReal (178 / 100)` without any connectedness assumption. -/
theorem volume_Region5D_le_of_not_inRootBox {p : Param5D} (hnot : ¬ InRootBox p) :
    volume (Region5D p) ≤ ENNReal.ofReal ((178 : ℝ) / 100) := by
  by_cases hh0l : p.h0 < -qPlus
  · exact volume_Region5D_of_h0_lt hh0l
  push Not at hh0l
  by_cases hh0u : 1 < p.h0
  · exact volume_Region5D_of_h0_gt_one hh0u
  push Not at hh0u
  by_cases hh1l : p.h1 < 0
  · exact volume_Region5D_of_h1_lt_zero hh1l
  push Not at hh1l
  by_cases hh2l : p.h2 < 0
  · rw [volume_Region5D_reflectX]
    exact volume_Region5D_of_h1_lt_zero (p := reflectParam p) hh2l
  push Not at hh2l
  by_cases hh1u : (31 : ℝ) / 8 < p.h1
  · exact volume_Region5D_of_h1_gt hh0l hh1u
  push Not at hh1u
  by_cases hh2u : (31 : ℝ) / 8 < p.h2
  · rw [volume_Region5D_reflectX]
    exact volume_Region5D_of_h1_gt (p := reflectParam p) hh0l hh2u
  push Not at hh2u
  by_cases hx1l : p.x1 < -(17 : ℝ) / 4
  · exact volume_Region5D_of_x1_lt hh0l hh1l hx1l
  push Not at hx1l
  by_cases hx1u : (37 : ℝ) / 16 < p.x1
  · exact volume_Region5D_of_x1_gt hh0l hx1u
  push Not at hx1u
  by_cases hx2l : p.x2 < -(37 : ℝ) / 16
  · rw [volume_Region5D_reflectX]
    exact volume_Region5D_of_x1_gt (p := reflectParam p) hh0l (by dsimp [reflectParam]; linarith)
  push Not at hx2l
  by_cases hx2u : (17 : ℝ) / 4 < p.x2
  · rw [volume_Region5D_reflectX]
    exact volume_Region5D_of_x1_lt (p := reflectParam p) hh0l hh2l (by dsimp [reflectParam]; linarith)
  push Not at hx2u
  exfalso
  exact hnot ⟨⟨hh0l, hh0u⟩, ⟨hx1l, hx1u⟩, ⟨hh1l, hh1u⟩, ⟨hx2l, hx2u⟩, ⟨hh2l, hh2u⟩⟩

end C41b
