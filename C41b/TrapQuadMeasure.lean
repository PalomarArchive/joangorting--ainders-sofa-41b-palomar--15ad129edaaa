/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import C41b.MeasureTools
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Elementary Trapezoid and Quadratic Horizontal-Slab Volume Bounds

Provides elementary Lebesgue outer-measure bounds on horizontal slabs
`A ∩ (Set.univ ×ˢ Set.Icc y₀ y₁)` without requiring `MeasurableSet A`, convex geometry,
polygon clipping, or Brunn-Minkowski:
- `volume_slab_le_integral_max`: general continuous left/right boundary integral bound,
- `volume_slab_empty`: empty slab criterion when `r(y) ≤ l(y)` at both endpoints,
- `volume_slab_const_le`: trapezoid bound `((max 0 w₀ + max 0 w₁) / 2) * (y₁ - y₀)`,
- `volume_trap_quad_le`: quadratic perturbation bound `a₀ + δ Δy + (δ Δy)² / (4 a₀)`
  valid for all `δ ∈ ℝ`, plus the `δ`-safe linear case `volume_trap_lin_le` when
  `w₀ + δ ≥ 0` and `w₁ + δ ≥ 0`.
-/

@[expose] public section

namespace C41b

open MeasureTheory

/-- Helper: volume of a closed horizontal trapezoid `{ (x, y) | y₀ ≤ y ≤ y₁ ∧ l(y) ≤ x ≤ r(y) }`
is bounded by the exact integral of `max 0 (r y - l y)` over `[y₀, y₁]`. -/
lemma volume_slab_le_integral_max {A : Set (ℝ × ℝ)} {y₀ y₁ : ℝ} (hy : y₀ ≤ y₁)
    {l r : ℝ → ℝ} (hl : Continuous l) (hr : Continuous r)
    (hsub : ∀ p ∈ A, y₀ ≤ p.2 ∧ p.2 ≤ y₁ → l p.2 ≤ p.1 ∧ p.1 ≤ r p.2) :
    volume (A ∩ (Set.univ ×ˢ Set.Icc y₀ y₁)) ≤
      ENNReal.ofReal (∫ y in y₀..y₁, max 0 (r y - l y)) := by
  let T : Set (ℝ × ℝ) := { p | y₀ ≤ p.2 ∧ p.2 ≤ y₁ ∧ l p.2 ≤ p.1 ∧ p.1 ≤ r p.2 }
  have hT_sub : A ∩ (Set.univ ×ˢ Set.Icc y₀ y₁) ⊆ T := by
    rintro ⟨x, y⟩ ⟨hA, _, hy0, hy1⟩
    exact ⟨hy0, hy1, hsub (x, y) hA ⟨hy0, hy1⟩⟩
  have hT_meas : MeasurableSet T := by
    have h1 : MeasurableSet { p : ℝ × ℝ | y₀ ≤ p.2 } :=
      (isClosed_le continuous_const continuous_snd).measurableSet
    have h2 : MeasurableSet { p : ℝ × ℝ | p.2 ≤ y₁ } :=
      (isClosed_le continuous_snd continuous_const).measurableSet
    have h3 : MeasurableSet { p : ℝ × ℝ | l p.2 ≤ p.1 } :=
      (isClosed_le (hl.comp continuous_snd) continuous_fst).measurableSet
    have h4 : MeasurableSet { p : ℝ × ℝ | p.1 ≤ r p.2 } :=
      (isClosed_le continuous_fst (hr.comp continuous_snd)).measurableSet
    exact h1.inter (h2.inter (h3.inter h4))
  calc volume (A ∩ (Set.univ ×ˢ Set.Icc y₀ y₁))
      ≤ volume T := measure_mono hT_sub
    _ = ∫⁻ y, volume ((fun x => (x, y)) ⁻¹' T) := by
          rw [Measure.volume_eq_prod, Measure.prod_apply_symm hT_meas]
    _ = ∫⁻ y in Set.Ioc y₀ y₁, ENNReal.ofReal (max 0 (r y - l y)) := by
          have hIcc_ae : (Set.Icc y₀ y₁ : Set ℝ) =ᵐ[volume] Set.Ioc y₀ y₁ :=
            Ioc_ae_eq_Icc.symm
          have hstep : ∀ y, volume ((fun x => (x, y)) ⁻¹' T) =
              (Set.Icc y₀ y₁).indicator (fun y => ENNReal.ofReal (max 0 (r y - l y))) y := by
            intro y
            by_cases hyI : y ∈ Set.Icc y₀ y₁
            · rw [Set.indicator_of_mem hyI]
              have heq : (fun x => (x, y)) ⁻¹' T = Set.Icc (l y) (r y) := by
                ext x; simp [T, hyI.1, hyI.2]
              rw [heq, Real.volume_Icc]
              by_cases hlr : r y - l y ≤ 0
              · rw [max_eq_left hlr, ENNReal.ofReal_of_nonpos hlr, ENNReal.ofReal_zero]
              · push Not at hlr
                rw [max_eq_right hlr.le]
            · rw [Set.indicator_of_notMem hyI]
              have hemp : (fun x => (x, y)) ⁻¹' T = ∅ := by
                ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, T, Set.mem_ofPred_eq]
                rintro ⟨h1, h2, _⟩; exact hyI ⟨h1, h2⟩
              rw [hemp, measure_empty]
          simp_rw [hstep]
          rw [← lintegral_indicator measurableSet_Ioc]
          refine lintegral_congr_ae ?_
          filter_upwards [hIcc_ae] with y hy_eq
          by_cases h1 : y ∈ Set.Icc y₀ y₁
          · have h2 : y ∈ Set.Ioc y₀ y₁ := by rwa [← hy_eq]
            rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
          · have h2 : y ∉ Set.Ioc y₀ y₁ := by rwa [← hy_eq]
            rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    _ = ENNReal.ofReal (∫ y in Set.Ioc y₀ y₁, max 0 (r y - l y)) := by
          have hcont : Continuous (fun y => max (0 : ℝ) (r y - l y)) :=
            continuous_const.max (hr.sub hl)
          have hint : IntegrableOn (fun y => max (0 : ℝ) (r y - l y)) (Set.Ioc y₀ y₁) volume :=
            hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
          exact (ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun y => le_max_left 0 _)).symm
    _ = ENNReal.ofReal (∫ y in y₀..y₁, max 0 (r y - l y)) := by
          rw [intervalIntegral.integral_of_le hy]

/-- Empty slab criterion: if the affine right bound lies at or to the left of the affine left
bound at both endpoints `y₀` and `y₁`, then the slab has zero Lebesgue measure. -/
theorem volume_slab_empty {A : Set (ℝ × ℝ)} {y₀ y₁ mL bL mR bR : ℝ} (hy : y₀ ≤ y₁)
    (h0 : mR * y₀ + bR ≤ mL * y₀ + bL)
    (h1 : mR * y₁ + bR ≤ mL * y₁ + bL)
    (hsub : ∀ p ∈ A, y₀ ≤ p.2 ∧ p.2 ≤ y₁ →
      mL * p.2 + bL ≤ p.1 ∧ p.1 ≤ mR * p.2 + bR) :
    volume (A ∩ (Set.univ ×ˢ Set.Icc y₀ y₁)) ≤ ENNReal.ofReal 0 := by
  have hv := volume_slab_le_integral_max hy
    (l := fun y => mL * y + bL) (r := fun y => mR * y + bR)
    (by fun_prop) (by fun_prop) hsub
  refine le_trans hv (ENNReal.ofReal_le_ofReal ?_)
  have hzero : ∫ y in y₀..y₁, max (0 : ℝ) ((mR * y + bR) - (mL * y + bL)) =
      ∫ _ in y₀..y₁, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun y hyI => ?_
    rw [Set.uIcc_of_le hy] at hyI
    apply max_eq_left
    rcases eq_or_lt_of_le hy with rfl | hlt
    · have : y = y₀ := le_antisymm hyI.2 hyI.1
      rw [this]; linarith
    · have hdy : 0 < y₁ - y₀ := sub_pos.mpr hlt
      set t : ℝ := (y - y₀) / (y₁ - y₀)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hyI.1) hdy.le
      have ht1 : t ≤ 1 := (div_le_one hdy).mpr (sub_le_sub_right hyI.2 y₀)
      have hy_eq : y = (1 - t) * y₀ + t * y₁ := by dsimp [t]; field_simp [hdy.ne']; ring
      have hlhs : (mR * y + bR) - (mL * y + bL) =
          (1 - t) * ((mR * y₀ + bR) - (mL * y₀ + bL)) +
          t * ((mR * y₁ + bR) - (mL * y₁ + bL)) := by rw [hy_eq]; ring
      rw [hlhs]; nlinarith
  rw [hzero, intervalIntegral.integral_zero]

/-- Affine trapezoid slab bound: for affine left/right bounds with endpoint non-negative widths
`w₀, w₁ ≥ 0`, the slab volume is at most `((w₀ + w₁) / 2) * (y₁ - y₀)`. -/
theorem volume_slab_const_le {A : Set (ℝ × ℝ)} {y₀ y₁ mL bL mR bR w₀ w₁ : ℝ}
    (hy : y₀ ≤ y₁)
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hb₀ : (mR * y₀ + bR) - (mL * y₀ + bL) ≤ w₀)
    (hb₁ : (mR * y₁ + bR) - (mL * y₁ + bL) ≤ w₁)
    (hsub : ∀ p ∈ A, y₀ ≤ p.2 ∧ p.2 ≤ y₁ →
      mL * p.2 + bL ≤ p.1 ∧ p.1 ≤ mR * p.2 + bR) :
    volume (A ∩ (Set.univ ×ˢ Set.Icc y₀ y₁)) ≤
      ENNReal.ofReal (((w₀ + w₁) / 2) * (y₁ - y₀)) := by
  rcases eq_or_lt_of_le hy with rfl | hlt
  · have hsub0 : A ∩ (Set.univ ×ˢ Set.Icc y₀ y₀) ⊆ (Set.univ : Set ℝ) ×ˢ ({y₀} : Set ℝ) := by
      rintro ⟨x, y⟩ ⟨_, _, h1, h2⟩; exact ⟨trivial, le_antisymm h2 h1⟩
    have hvol0 : volume ((Set.univ : Set ℝ) ×ˢ ({y₀} : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    have : volume (A ∩ (Set.univ ×ˢ Set.Icc y₀ y₀)) = 0 :=
      le_antisymm (by rw [← hvol0]; exact measure_mono hsub0) zero_le
    rw [this]; exact zero_le
  · have hdy : 0 < y₁ - y₀ := sub_pos.mpr hlt
    have hv := volume_slab_le_integral_max hy
      (l := fun y => mL * y + bL) (r := fun y => mR * y + bR)
      (by fun_prop) (by fun_prop) hsub
    refine le_trans hv (ENNReal.ofReal_le_ofReal ?_)
    have hmono : ∫ y in y₀..y₁, max (0 : ℝ) ((mR * y + bR) - (mL * y + bL)) ≤
        ∫ y in y₀..y₁, (w₀ + (w₁ - w₀) / (y₁ - y₀) * (y - y₀)) := by
      refine intervalIntegral.integral_mono_on hy
        ((continuous_const.max (by fun_prop)).intervalIntegrable y₀ y₁)
        ((by fun_prop : Continuous (fun y => w₀ + (w₁ - w₀) / (y₁ - y₀) * (y - y₀))).intervalIntegrable y₀ y₁)
        fun y hyI => ?_
      set t : ℝ := (y - y₀) / (y₁ - y₀)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hyI.1) hdy.le
      have ht1 : t ≤ 1 := (div_le_one hdy).mpr (sub_le_sub_right hyI.2 y₀)
      have hy_eq : y = (1 - t) * y₀ + t * y₁ := by dsimp [t]; field_simp [hdy.ne']; ring
      have hrhs : w₀ + (w₁ - w₀) / (y₁ - y₀) * (y - y₀) = (1 - t) * w₀ + t * w₁ := by
        dsimp [t]; field_simp [hdy.ne']; ring
      have hlhs : (mR * y + bR) - (mL * y + bL) =
          (1 - t) * ((mR * y₀ + bR) - (mL * y₀ + bL)) +
          t * ((mR * y₁ + bR) - (mL * y₁ + bL)) := by rw [hy_eq]; ring
      rw [hrhs]
      exact max_le (by nlinarith) (by rw [hlhs]; nlinarith)
    refine le_trans hmono (le_of_eq ?_)
    have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun y => w₀ + (w₁ - w₀) / (y₁ - y₀) * (y - y₀))
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := y₁ - y₀) (d := y₀) hdy.ne'
    simp only [mul_zero, zero_add, mul_one, add_sub_cancel_right] at hcomp
    have hsimp : ∀ t : ℝ, w₀ + (w₁ - w₀) / (y₁ - y₀) * ((y₁ - y₀) * t) =
        w₀ + (w₁ - w₀) * t := fun t => by field_simp [hdy.ne']
    simp_rw [hsimp] at hcomp
    rw [show y₁ - y₀ + y₀ = y₁ by ring] at hcomp
    have hlin : ∫ t in (0 : ℝ)..1, (w₀ + (w₁ - w₀) * t) = (w₀ + w₁) / 2 := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
            ((by fun_prop : Continuous (fun t : ℝ => (w₁ - w₀) * t)).intervalIntegrable 0 1),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
          smul_eq_mul]
      ring
    rw [hlin] at hcomp
    have hres : (y₁ - y₀) * ((w₀ + w₁) / 2) = ∫ y in y₀..y₁, (w₀ + (w₁ - w₀) / (y₁ - y₀) * (y - y₀)) := by
      rw [hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hdy.ne', one_mul]
    rw [← hres]; ring

/-- Elementary 1D integral of `max 0 (w₀ + (w₁ - w₀) * t + δ)` on `[0, 1]` is bounded by the
exact trapezoid quadratic formula `a0 + δ + δ² / (4 * a0)` for all `δ ∈ ℝ`. -/
lemma integral_max_affine_quad_unit {w₀ w₁ δ : ℝ}
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (ha0 : 0 < (w₀ + w₁) / 2) :
    ∫ t in (0 : ℝ)..1, max (0 : ℝ) (w₀ + (w₁ - w₀) * t + δ) ≤
      (w₀ + w₁) / 2 + δ + δ ^ 2 / (4 * ((w₀ + w₁) / 2)) := by
  set a0 : ℝ := (w₀ + w₁) / 2
  have ha0_ne : a0 ≠ 0 := ha0.ne'
  let f : ℝ → ℝ := fun t => w₀ + (w₁ - w₀) * t + δ
  have hf_cont : Continuous f := by fun_prop
  have hbound_nonneg : 0 ≤ a0 + δ + δ ^ 2 / (4 * a0) := by
    have : a0 + δ + δ ^ 2 / (4 * a0) = (2 * a0 + δ) ^ 2 / (4 * a0) := by field_simp; ring
    rw [this]; positivity
  by_cases hboth_pos : 0 ≤ w₀ + δ ∧ 0 ≤ w₁ + δ
  · have hfn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t := fun t ht => by
      dsimp [f]; nlinarith [ht.1, ht.2, hboth_pos.1, hboth_pos.2]
    have heq : ∫ t in (0 : ℝ)..1, max (0 : ℝ) (f t) = ∫ t in (0 : ℝ)..1, f t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact max_eq_right (hfn t ht)
    rw [heq]
    have hint : ∫ t in (0 : ℝ)..1, f t = a0 + δ := by
      have hfn' : ∀ t, f t = (w₀ + δ) + (w₁ - w₀) * t := fun t => by dsimp [f]; ring
      simp_rw [hfn']
      rw [intervalIntegral.integral_add intervalIntegrable_const
            ((by fun_prop : Continuous (fun t : ℝ => (w₁ - w₀) * t)).intervalIntegrable 0 1),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
          smul_eq_mul]
      dsimp [a0]; ring
    rw [hint]
    have hq : 0 ≤ δ ^ 2 / (4 * a0) := by positivity
    linarith
  by_cases hboth_neg : w₀ + δ ≤ 0 ∧ w₁ + δ ≤ 0
  · have hfn : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ 0 := fun t ht => by
      dsimp [f]; nlinarith [ht.1, ht.2, hboth_neg.1, hboth_neg.2]
    have heq : ∫ t in (0 : ℝ)..1, max (0 : ℝ) (f t) = ∫ t in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact max_eq_left (hfn t ht)
    rw [heq, intervalIntegral.integral_zero]
    exact hbound_nonneg
  have hcross : (w₀ + δ < 0 ∧ 0 < w₁ + δ) ∨ (0 < w₀ + δ ∧ w₁ + δ < 0) := by
    by_contra hc
    push Not at hc hboth_pos hboth_neg
    rcases le_or_gt 0 (w₀ + δ) with h0 | h0
    · have h1 := hboth_pos h0
      rcases lt_or_eq_of_le h0 with h0' | h0'
      · exact absurd h1 (not_lt.mpr (hc.2 h0'))
      · exact absurd (by linarith : w₁ + δ ≤ 0) (not_le.mpr (hboth_neg (by linarith)))
    · rcases le_or_gt (w₁ + δ) 0 with h1 | h1
      · exact absurd h1 (not_le.mpr (hboth_neg h0.le))
      · exact absurd h1 (not_lt.mpr (hc.1 h0))
  rcases hcross with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hdiff : 0 < w₁ - w₀ := by linarith
    set c : ℝ := -(w₀ + δ) / (w₁ - w₀)
    have hc0 : 0 < c := div_pos (by linarith) hdiff
    have hc1 : c < 1 := by rw [div_lt_one hdiff]; linarith
    have hfc : f c = 0 := by dsimp [f, c]; field_simp [hdiff.ne']; ring
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_const (y := (0 : ℝ))).max hf_cont |>.intervalIntegrable (μ := volume) 0 c)
      ((continuous_const (y := (0 : ℝ))).max hf_cont |>.intervalIntegrable (μ := volume) c 1)).symm
    rw [hsplit]
    have hleft : ∫ t in (0 : ℝ)..c, max (0 : ℝ) (f t) = 0 := by
      have : ∫ t in (0 : ℝ)..c, max (0 : ℝ) (f t) = ∫ t in (0 : ℝ)..c, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hc0.le] at ht
        apply max_eq_left
        have : f t = f c + (w₁ - w₀) * (t - c) := by dsimp [f]; ring
        rw [this, hfc]; nlinarith [ht.2, hdiff]
      rw [this, intervalIntegral.integral_zero]
    have hright : ∫ t in c..1, max (0 : ℝ) (f t) = (w₁ + δ) ^ 2 / (2 * (w₁ - w₀)) := by
      have : ∫ t in c..1, max (0 : ℝ) (f t) = ∫ t in c..1, f t := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hc1.le] at ht
        apply max_eq_right
        have : f t = f c + (w₁ - w₀) * (t - c) := by dsimp [f]; ring
        rw [this, hfc]; nlinarith [ht.1, hdiff]
      rw [this]
      have hfn' : ∀ t, f t = (w₀ + δ) + (w₁ - w₀) * t := fun t => by dsimp [f]; ring
      simp_rw [hfn']
      rw [intervalIntegral.integral_add intervalIntegrable_const
            ((by fun_prop : Continuous (fun t : ℝ => (w₁ - w₀) * t)).intervalIntegrable c 1),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
          smul_eq_mul]
      dsimp [c]; field_simp [hdiff.ne']; ring
    rw [hleft, zero_add, hright]
    rw [show a0 + δ + δ ^ 2 / (4 * a0) = (2 * a0 + δ) ^ 2 / (4 * a0) by field_simp; ring]
    rw [div_le_div_iff₀ (by linarith : 0 < 2 * (w₁ - w₀)) (by linarith : 0 < 4 * a0)]
    have hid : (2 * ((w₀ + w₁) / 2) + δ) ^ 2 * (2 * (w₁ - w₀)) -
        (w₁ + δ) ^ 2 * (4 * ((w₀ + w₁) / 2)) =
        2 * ((w₁ - w₀) * w₀ ^ 2 + 2 * w₀ * (-(w₀ + δ)) * (w₁ + δ)) := by ring
    have hnn1 : 0 ≤ (w₁ - w₀) * w₀ ^ 2 := mul_nonneg hdiff.le (sq_nonneg w₀)
    have hnn2 : 0 ≤ w₀ * (-(w₀ + δ)) * (w₁ + δ) :=
      mul_nonneg (mul_nonneg hw₀ (by linarith)) h1.le
    dsimp [a0]; linarith
  · have hdiff : 0 < w₀ - w₁ := by linarith
    set c : ℝ := (w₀ + δ) / (w₀ - w₁)
    have hc0 : 0 < c := div_pos h0 hdiff
    have hc1 : c < 1 := by rw [div_lt_one hdiff]; linarith
    have hfc : f c = 0 := by dsimp [f, c]; field_simp [hdiff.ne']; ring
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_const (y := (0 : ℝ))).max hf_cont |>.intervalIntegrable (μ := volume) 0 c)
      ((continuous_const (y := (0 : ℝ))).max hf_cont |>.intervalIntegrable (μ := volume) c 1)).symm
    rw [hsplit]
    have hright : ∫ t in c..1, max (0 : ℝ) (f t) = 0 := by
      have : ∫ t in c..1, max (0 : ℝ) (f t) = ∫ t in c..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hc1.le] at ht
        apply max_eq_left
        have : f t = f c - (w₀ - w₁) * (t - c) := by dsimp [f]; ring
        rw [this, hfc]; nlinarith [ht.1, hdiff]
      rw [this, intervalIntegral.integral_zero]
    have hleft : ∫ t in (0 : ℝ)..c, max (0 : ℝ) (f t) = (w₀ + δ) ^ 2 / (2 * (w₀ - w₁)) := by
      have : ∫ t in (0 : ℝ)..c, max (0 : ℝ) (f t) = ∫ t in (0 : ℝ)..c, f t := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hc0.le] at ht
        apply max_eq_right
        have : f t = f c - (w₀ - w₁) * (t - c) := by dsimp [f]; ring
        rw [this, hfc]; nlinarith [ht.2, hdiff]
      rw [this]
      have hfn' : ∀ t, f t = (w₀ + δ) + (w₁ - w₀) * t := fun t => by dsimp [f]; ring
      simp_rw [hfn']
      rw [intervalIntegral.integral_add intervalIntegrable_const
            ((by fun_prop : Continuous (fun t : ℝ => (w₁ - w₀) * t)).intervalIntegrable 0 c),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
          smul_eq_mul]
      dsimp [c]; field_simp [hdiff.ne']; ring
    rw [hright, add_zero, hleft]
    rw [show a0 + δ + δ ^ 2 / (4 * a0) = (2 * a0 + δ) ^ 2 / (4 * a0) by field_simp; ring]
    rw [div_le_div_iff₀ (by linarith : 0 < 2 * (w₀ - w₁)) (by linarith : 0 < 4 * a0)]
    have hid : (2 * ((w₀ + w₁) / 2) + δ) ^ 2 * (2 * (w₀ - w₁)) -
        (w₀ + δ) ^ 2 * (4 * ((w₀ + w₁) / 2)) =
        2 * ((w₀ - w₁) * w₁ ^ 2 + 2 * w₁ * (-(w₁ + δ)) * (w₀ + δ)) := by ring
    have hnn1 : 0 ≤ (w₀ - w₁) * w₁ ^ 2 := mul_nonneg hdiff.le (sq_nonneg w₁)
    have hnn2 : 0 ≤ w₁ * (-(w₁ + δ)) * (w₀ + δ) :=
      mul_nonneg (mul_nonneg hw₁ (by linarith)) h0.le
    dsimp [a0]; linarith

/-- Elementary trapezoid quadratic volume bound on any horizontal slab `[y₀, y₁]`. -/
theorem volume_trap_quad_le {A : Set (ℝ × ℝ)} {y₀ y₁ mL bL mR bR δ w₀ w₁ : ℝ}
    (hy : y₀ < y₁)
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (ha0 : 0 < (w₀ + w₁) / 2)
    (hbound₀ : (mR * y₀ + bR) - (mL * y₀ + bL) ≤ w₀)
    (hbound₁ : (mR * y₁ + bR) - (mL * y₁ + bL) ≤ w₁)
    (hsub : ∀ p ∈ A, y₀ ≤ p.2 ∧ p.2 ≤ y₁ →
      mL * p.2 + bL ≤ p.1 ∧ p.1 ≤ mR * p.2 + bR + δ) :
    volume (A ∩ (Set.univ ×ˢ Set.Icc y₀ y₁)) ≤
      ENNReal.ofReal (((w₀ + w₁) / 2) * (y₁ - y₀) +
        δ * (y₁ - y₀) + (δ * (y₁ - y₀)) ^ 2 / (4 * (((w₀ + w₁) / 2) * (y₁ - y₀)))) := by
  have hdy : 0 < y₁ - y₀ := sub_pos.mpr hy
  have h1 := volume_slab_le_integral_max hy.le
    (l := fun y => mL * y + bL) (r := fun y => mR * y + bR + δ)
    (by fun_prop) (by fun_prop) hsub
  refine le_trans h1 (ENNReal.ofReal_le_ofReal ?_)
  have hmono : ∫ y in y₀..y₁, max (0 : ℝ) ((mR * y + bR + δ) - (mL * y + bL)) ≤
      ∫ y in y₀..y₁, max (0 : ℝ) (w₀ + (w₁ - w₀) / (y₁ - y₀) * (y - y₀) + δ) := by
    refine intervalIntegral.integral_mono_on hy.le
      ((continuous_const.max (by fun_prop)).intervalIntegrable y₀ y₁)
      ((continuous_const.max (by fun_prop)).intervalIntegrable y₀ y₁)
      fun y hyI => ?_
    apply max_le_max le_rfl
    have ht0 : 0 ≤ (y - y₀) / (y₁ - y₀) := div_nonneg (sub_nonneg.mpr hyI.1) hdy.le
    have ht1 : (y - y₀) / (y₁ - y₀) ≤ 1 := (div_le_one hdy).mpr (sub_le_sub_right hyI.2 y₀)
    set t : ℝ := (y - y₀) / (y₁ - y₀)
    have hy_eq : y = (1 - t) * y₀ + t * y₁ := by dsimp [t]; field_simp [hdy.ne']; ring
    have hlhs : (mR * y + bR + δ) - (mL * y + bL) =
        (1 - t) * ((mR * y₀ + bR) - (mL * y₀ + bL)) +
        t * ((mR * y₁ + bR) - (mL * y₁ + bL)) + δ := by rw [hy_eq]; ring
    have hrhs : w₀ + (w₁ - w₀) / (y₁ - y₀) * (y - y₀) + δ =
        (1 - t) * w₀ + t * w₁ + δ := by dsimp [t]; field_simp [hdy.ne']; ring
    rw [hlhs, hrhs]
    nlinarith [hbound₀, hbound₁, ht0, ht1]
  have hcomp : ∫ y in y₀..y₁, max (0 : ℝ) (w₀ + (w₁ - w₀) / (y₁ - y₀) * (y - y₀) + δ) =
      (y₁ - y₀) * ∫ t in (0 : ℝ)..1, max (0 : ℝ) (w₀ + (w₁ - w₀) * t + δ) := by
    have hsub_int := intervalIntegral.integral_comp_mul_add
      (f := fun y => max (0 : ℝ) (w₀ + (w₁ - w₀) / (y₁ - y₀) * (y - y₀) + δ))
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := y₁ - y₀) (d := y₀) hdy.ne'
    simp only [mul_zero, zero_add, mul_one, add_sub_cancel_right] at hsub_int
    have hsimp : ∀ t : ℝ,
        w₀ + (w₁ - w₀) / (y₁ - y₀) * ((y₁ - y₀) * t) + δ =
        w₀ + (w₁ - w₀) * t + δ := fun t => by field_simp [hdy.ne']
    simp_rw [hsimp] at hsub_int
    rw [show y₁ - y₀ + y₀ = y₁ by ring] at hsub_int
    rw [hsub_int, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hdy.ne', one_mul]
  refine le_trans hmono ?_
  rw [hcomp]
  have hunit := integral_max_affine_quad_unit hw₀ hw₁ ha0 (δ := δ)
  have hmul := mul_le_mul_of_nonneg_left hunit hdy.le
  refine le_trans hmul ?_
  have hdy_ne : y₁ - y₀ ≠ 0 := hdy.ne'
  have ha0_ne : (w₀ + w₁) / 2 ≠ 0 := ha0.ne'
  apply le_of_eq
  field_simp [hdy_ne, ha0_ne]

/-- Exact linear trapezoid bound when both perturbed endpoint widths remain non-negative
(so the quadratic correction `qInt = 0` is valid without needing `4 * a0 * q ≥ (δ Δy)²`). -/
theorem volume_trap_lin_le {A : Set (ℝ × ℝ)} {y₀ y₁ mL bL mR bR δ w₀ w₁ : ℝ}
    (hy : y₀ ≤ y₁)
    (h0_nn : 0 ≤ w₀ + δ) (h1_nn : 0 ≤ w₁ + δ)
    (hbound₀ : (mR * y₀ + bR) - (mL * y₀ + bL) ≤ w₀)
    (hbound₁ : (mR * y₁ + bR) - (mL * y₁ + bL) ≤ w₁)
    (hsub : ∀ p ∈ A, y₀ ≤ p.2 ∧ p.2 ≤ y₁ →
      mL * p.2 + bL ≤ p.1 ∧ p.1 ≤ mR * p.2 + bR + δ) :
    volume (A ∩ (Set.univ ×ˢ Set.Icc y₀ y₁)) ≤
      ENNReal.ofReal (((w₀ + w₁) / 2) * (y₁ - y₀) + δ * (y₁ - y₀)) := by
  have h := volume_slab_const_le hy h0_nn h1_nn
    (mL := mL) (bL := bL) (mR := mR) (bR := bR + δ)
    (by linarith) (by linarith)
    (fun p hp hyI => by
      have := hsub p hp hyI
      exact ⟨this.1, by linarith⟩)
  refine le_trans h (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  ring

end C41b
