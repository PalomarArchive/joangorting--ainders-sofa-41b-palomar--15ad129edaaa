/-
Copyright (c) 2026 G. Du, Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
Adapted from math-optimization-problems/c41b-ambidextrous-sofa (commit 91ce06d2a370,
PALOMAR-2026-12-19-000269 v1): generalizes the IVT motion reduction from a single angle
π/4 to the three angles π/4, arcsin(104/185), and arcsin(153/185) using 185/104 < 178/100.
-/
module

public import C41b.Region5D
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Unrestricted Continuous Rigid-Motion Reduction to the 5D Relaxation

Proves that any unrestricted continuous ambidextrous moving sofa `S` (without assuming
connectedness, compactness, measurability, or monotone rotation) with `area S > 178 / 100`
has a rigid-motion copy contained in `Region5D p` for some `p : Param5D`.
Also supplies the unit-square lower bound `IsAmbidextrousSofa ([0, 1] × [0, 1])`.
-/

@[expose] public section

namespace C41b

open MeasureTheory

private def L1Origin : Set (ℝ × ℝ) :=
  { p | p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ (0 ≤ p.1 ∨ p.2 ≤ 1) }

private def L2Exit (M : ℝ) : Set (ℝ × ℝ) :=
  { p | 0 ≤ p.1 ∧ p.2 ≤ M + 1 ∧ (p.1 ≤ 1 ∨ M ≤ p.2) }

private lemma entry_union_mid_sub_L1 (M : ℝ) : EntryArm ∪ MidArm M ⊆ L1Origin := by
  rintro p (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, _⟩)
  · exact ⟨by linarith, h2, Or.inr (by linarith)⟩
  · exact ⟨by linarith, h3, Or.inl h1⟩

private lemma mid_union_exit_sub_L2 (M : ℝ) : MidArm M ∪ ExitArm M ⊆ L2Exit M := by
  rintro p (⟨h1, h2, _, h4⟩ | ⟨h1, h2, h3⟩)
  · exact ⟨h1, h4, Or.inl (by linarith)⟩
  · exact ⟨h1, h3, Or.inr h2⟩

lemma volume_le_toReal_le {S : Set (ℝ × ℝ)} {c : ℝ} (hc : 0 ≤ c)
    (h : volume S ≤ ENNReal.ofReal c) : area S ≤ c := by
  unfold area
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_ofReal hc] at h1

private noncomputable def alpha1 : ℝ := Real.arcsin ((104 : ℝ) / 185)
private noncomputable def alpha2 : ℝ := Real.arcsin ((153 : ℝ) / 185)

private lemma sin_alpha1 : Real.sin alpha1 = (104 : ℝ) / 185 :=
  Real.sin_arcsin (by norm_num) (by norm_num)

private lemma cos_alpha1 : Real.cos alpha1 = (153 : ℝ) / 185 := by
  unfold alpha1
  rw [Real.cos_arcsin]
  have h : (1 : ℝ) - ((104 : ℝ) / 185) ^ 2 = ((153 : ℝ) / 185) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

private lemma sin_alpha2 : Real.sin alpha2 = (153 : ℝ) / 185 :=
  Real.sin_arcsin (by norm_num) (by norm_num)

private lemma cos_alpha2 : Real.cos alpha2 = (104 : ℝ) / 185 := by
  unfold alpha2
  rw [Real.cos_arcsin]
  have h : (1 : ℝ) - ((153 : ℝ) / 185) ^ 2 = ((104 : ℝ) / 185) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

private lemma alpha1_pos : 0 < alpha1 := by
  unfold alpha1
  exact Real.arcsin_pos.mpr (by norm_num)

private lemma alpha1_lt_pi_div_four : alpha1 < Real.pi / 4 := by
  have h1 : Real.sin alpha1 < Real.sin (Real.pi / 4) := by
    rw [sin_alpha1, Real.sin_pi_div_four]
    have hsq : ((104 : ℝ) / 185) ^ 2 < (Real.sqrt 2 / 2) ^ 2 := by
      have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    nlinarith [Real.sqrt_nonneg 2]
  by_contra hge
  push Not at hge
  have ha1_le : alpha1 ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) ha1_le hge
  linarith

private lemma pi_div_four_lt_alpha2 : Real.pi / 4 < alpha2 := by
  have h1 : Real.sin (Real.pi / 4) < Real.sin alpha2 := by
    rw [sin_alpha2, Real.sin_pi_div_four]
    have hsq : (Real.sqrt 2 / 2) ^ 2 < ((153 : ℝ) / 185) ^ 2 := by
      have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    nlinarith [Real.sqrt_nonneg 2]
  by_contra hle
  push Not at hle
  have ha2_ge : -(Real.pi / 2) ≤ alpha2 := Real.neg_pi_div_two_le_arcsin _
  have := Real.sin_le_sin_of_le_of_le_pi_div_two ha2_ge (by linarith [Real.pi_pos]) hle
  linarith

private lemma alpha2_lt_pi_div_two : alpha2 < Real.pi / 2 := by
  unfold alpha2
  exact Real.arcsin_lt_pi_div_two.mpr (by norm_num)

private lemma cos_ge_104_div_185 {θ : ℝ} (hlo : -(Real.pi / 4) ≤ θ) (hhi : θ ≤ alpha2) :
    (104 : ℝ) / 185 ≤ Real.cos θ := by
  by_cases h0 : 0 ≤ θ
  · rw [← cos_alpha2]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [alpha2_lt_pi_div_two, Real.pi_pos]) hhi
  · have hcos_ge_s2 : Real.sqrt 2 / 2 ≤ Real.cos θ := by
      rw [← Real.cos_neg θ, ← Real.cos_pi_div_four]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
    have hsq : ((104 : ℝ) / 185) ^ 2 < (Real.sqrt 2 / 2) ^ 2 := by
      have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    nlinarith [Real.sqrt_nonneg 2]

private lemma sin_ge_104_div_185 {θ : ℝ} (hlo : alpha1 ≤ θ) (hhi : θ ≤ 3 * Real.pi / 4) :
    (104 : ℝ) / 185 ≤ Real.sin θ := by
  have hsin_eq : Real.sin θ = Real.cos (θ - Real.pi / 2) := (Real.cos_sub_pi_div_two θ).symm
  rw [hsin_eq]
  by_cases h0 : 0 ≤ θ - Real.pi / 2
  · have hcos_ge_s2 : Real.sqrt 2 / 2 ≤ Real.cos (θ - Real.pi / 2) := by
      rw [← Real.cos_pi_div_four]
      exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) (by linarith)
    have hsq : ((104 : ℝ) / 185) ^ 2 < (Real.sqrt 2 / 2) ^ 2 := by
      have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    nlinarith [Real.sqrt_nonneg 2]
  · rw [← Real.cos_neg (θ - Real.pi / 2)]
    have hcos_a1 : Real.cos (Real.pi / 2 - alpha1) = (104 : ℝ) / 185 := by
      rw [Real.cos_pi_div_two_sub, sin_alpha1]
    rw [← hcos_a1]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
      (by linarith [alpha1_pos, Real.pi_pos]) (by linarith)

/-- Core 5D reduction theorem: if `S` is an ambidextrous moving sofa with `area S > 178 / 100`,
then there exists `p : Param5D` such that `volume S ≤ volume (Region5D p)`. -/
theorem exists_param5D_volume_le_of_gt {S : Set (ℝ × ℝ)} (hS : IsAmbidextrousSofa S)
    (hgt : (178 : ℝ) / 100 < area S) :
    ∃ p : Param5D, volume S ≤ volume (Region5D p) := by
  have hs2_lt_178 : Real.sqrt 2 < (178 : ℝ) / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h] at hgt
    simp [area] at hgt; linarith
  rcases hS with ⟨M, hM1, hdiam, θ₀, v₀, hθ₀_cont, hv₀_cont, hZ₀, h0₀, h1₀⟩
  let S₀ : Set (ℝ × ℝ) := rigidMotion (θ₀ 0) (v₀ 0) '' S
  let θ : ℝ → ℝ := fun t => θ₀ t - θ₀ 0
  let v : ℝ → ℝ × ℝ := fun t => v₀ t - rot2 (θ t) (v₀ 0)
  have hvol_S0 : volume S = volume S₀ := (volume_rigidMotion_image _ _ S).symm
  have harea_eq : area S = area S₀ := by unfold area; rw [hvol_S0]
  rw [harea_eq] at hgt
  have hθ_cont : Continuous θ := hθ₀_cont.sub continuous_const
  have hv_cont : Continuous v := by
    refine hv₀_cont.sub ?_
    unfold rot2
    exact Continuous.prodMk
      ((continuous_const.mul (Real.continuous_cos.comp hθ_cont)).sub
       (continuous_const.mul (Real.continuous_sin.comp hθ_cont)))
      ((continuous_const.mul (Real.continuous_sin.comp hθ_cont)).add
       (continuous_const.mul (Real.continuous_cos.comp hθ_cont)))
  have hmotion_eq : ∀ t : ℝ, rigidMotion (θ t) (v t) '' S₀ = rigidMotion (θ₀ t) (v₀ t) '' S := by
    intro t
    ext q
    simp only [Set.mem_image, S₀]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨p, hp, ?_⟩
      simp only [rigidMotion, v, rot2_add_vec, rot2_add, θ, sub_add_cancel]
      ext <;> simp
    · rintro ⟨p, hp, rfl⟩
      refine ⟨rigidMotion (θ₀ 0) (v₀ 0) p, ⟨p, hp, rfl⟩, ?_⟩
      simp only [rigidMotion, v, rot2_add_vec, rot2_add, θ, sub_add_cancel]
      ext <;> simp
  have hθ0 : θ 0 = 0 := sub_self _
  have hS₀_entry : S₀ ⊆ EntryArm := h0₀
  have hS₀_H : S₀ ⊆ HStrip := fun p hp => (hS₀_entry hp).2
  have hS₀_Z : ∀ t ∈ Set.Icc (0 : ℝ) 1, rigidMotion (θ t) (v t) '' S₀ ⊆ ZCorridor M := fun t ht => by
    rw [hmotion_eq t]; exact hZ₀ t ht
  have hS₀_exit : rigidMotion (θ 1) (v 1) '' S₀ ⊆ ExitArm M := by
    rw [hmotion_eq 1]; exact h1₀
  have hdiam₀ : ∀ p ∈ S₀, ∀ q ∈ S₀, sqDist p q < ((M - 1) / 2) ^ 2 := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    rw [sqDist_rigidMotion]; exact hdiam p hp q hq
  have hgt_s2 : Real.sqrt 2 < area S₀ := by linarith
  have hθ_range : ∀ t ∈ Set.Icc (0 : ℝ) 1, -(Real.pi / 4) < θ t ∧ θ t < 3 * Real.pi / 4 := by
    intro t ht
    constructor
    · by_contra hle; push Not at hle
      have hmem : -(Real.pi / 4) ∈ Set.Icc (θ t) (θ 0) := ⟨hle, by rw [hθ0]; linarith [Real.pi_pos]⟩
      obtain ⟨s, hs, hθs⟩ := intermediate_value_Icc' ht.1 hθ_cont.continuousOn hmem
      have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 ht.2⟩
      have hsub : S₀ ⊆ HStrip ∩ rigidMotion (θ s) (v s) ⁻¹' ZCorridor M :=
        fun p hp => ⟨hS₀_H hp, hS₀_Z s hsI ⟨p, hp, rfl⟩⟩
      have hle_vol := le_trans (measure_mono hsub)
        (volume_HStrip_inter_preimage_ZCorridor_diag (by linarith : 0 ≤ M) (Or.inl hθs) (v s))
      have := volume_le_toReal_le hs2_pos.le hle_vol
      linarith
    · by_contra hge; push Not at hge
      have hmem : 3 * Real.pi / 4 ∈ Set.Icc (θ 0) (θ t) := ⟨by rw [hθ0]; linarith [Real.pi_pos], hge⟩
      obtain ⟨s, hs, hθs⟩ := intermediate_value_Icc ht.1 hθ_cont.continuousOn hmem
      have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 ht.2⟩
      have hsub : S₀ ⊆ HStrip ∩ rigidMotion (θ s) (v s) ⁻¹' ZCorridor M :=
        fun p hp => ⟨hS₀_H hp, hS₀_Z s hsI ⟨p, hp, rfl⟩⟩
      have hle_vol := le_trans (measure_mono hsub)
        (volume_HStrip_inter_preimage_ZCorridor_diag (by linarith : 0 ≤ M) (Or.inr hθs) (v s))
      have := volume_le_toReal_le hs2_pos.le hle_vol
      linarith
  obtain ⟨p_raw, hp_raw⟩ := hne
  let p₀ : ℝ × ℝ := rigidMotion (θ₀ 0) (v₀ 0) p_raw
  have hp₀ : p₀ ∈ S₀ := ⟨p_raw, hp_raw, rfl⟩
  let M₁ : ℝ := (M + 1) / 2
  let f : ℝ → ℝ := fun t => (rigidMotion (θ t) (v t) p₀).2
  have hf_cont : Continuous f := by
    unfold f rigidMotion rot2
    exact ((continuous_const.mul (Real.continuous_sin.comp hθ_cont)).add
           (continuous_const.mul (Real.continuous_cos.comp hθ_cont))).add (continuous_snd.comp hv_cont)
  have hf0 : f 0 ≤ 1 := by
    have hv0 : v 0 = (0, 0) := by
      dsimp only [v]; rw [hθ0, rot2_zero]; exact sub_self _
    have hp0' : rigidMotion (θ 0) (v 0) p₀ = p₀ := by
      simp only [rigidMotion, hθ0, rot2_zero, hv0]; ext <;> simp
    dsimp only [f]; rw [hp0']; exact (hS₀_entry hp₀).2.2
  have hf1 : M ≤ f 1 := (hS₀_exit ⟨p₀, hp₀, rfl⟩).2.1
  let K : Set ℝ := { t ∈ Set.Icc (0 : ℝ) 1 | f t = M₁ }
  have hK_ne : K.Nonempty := by
    have hmem : M₁ ∈ Set.Icc (f 0) (f 1) := ⟨by dsimp [M₁]; linarith, by dsimp [M₁]; linarith⟩
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hf_cont.continuousOn hmem
    exact ⟨t, ht, hft⟩
  have hK_closed : IsClosed K := isClosed_Icc.inter (isClosed_eq hf_cont continuous_const)
  have hK_bddBelow : BddBelow K := ⟨0, fun _ h => h.1.1⟩
  have hK_bddAbove : BddAbove K := ⟨1, fun _ h => h.1.2⟩
  let t₁ : ℝ := sInf K
  let t₂ : ℝ := sSup K
  have ht₁_mem : t₁ ∈ K := hK_closed.csInf_mem hK_ne hK_bddBelow
  have ht₂_mem : t₂ ∈ K := hK_closed.csSup_mem hK_ne hK_bddAbove
  have hy_sep : ∀ t : ℝ, ∀ q ∈ S₀, |(rigidMotion (θ t) (v t) q).2 - f t| < (M - 1) / 2 := by
    intro t q hq
    have hsq := hdiam₀ q hq p₀ hp₀
    rw [← sqDist_rigidMotion (θ t) (v t)] at hsq
    unfold sqDist at hsq
    have hysq : ((rigidMotion (θ t) (v t) q).2 - f t) ^ 2 < ((M - 1) / 2) ^ 2 := by
      dsimp only [f]; nlinarith [sq_nonneg ((rigidMotion (θ t) (v t) q).1 - (rigidMotion (θ t) (v t) p₀).1)]
    have habs : |(rigidMotion (θ t) (v t) q).2 - f t| < |(M - 1) / 2| := sq_lt_sq.mp hysq
    rwa [abs_of_pos (by linarith : 0 < (M - 1) / 2)] at habs
  have hAtK_V : ∀ t ∈ K, rigidMotion (θ t) (v t) '' S₀ ⊆ VStrip := by
    intro t ht
    rintro _ ⟨q, hq, rfl⟩
    have hZ := hS₀_Z t ht.1 ⟨q, hq, rfl⟩
    have hsep := abs_lt.mp (hy_sep t q hq)
    rw [ht.2] at hsep
    have hy_gt1 : 1 < (rigidMotion (θ t) (v t) q).2 := by dsimp [M₁] at hsep; linarith
    have hy_ltM : (rigidMotion (θ t) (v t) q).2 < M := by dsimp [M₁] at hsep; linarith
    rcases hZ with (⟨_, _, h⟩ | ⟨hx0, hx1, _, _⟩) | ⟨_, h, _⟩
    · exfalso; linarith
    · exact ⟨hx0, hx1⟩
    · exfalso; linarith
  have hOn0t₁_L1 : ∀ t ∈ Set.Icc 0 t₁, rigidMotion (θ t) (v t) '' S₀ ⊆ L1Origin := by
    intro t ht
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, le_trans ht.2 ht₁_mem.1.2⟩
    have hft_le : f t ≤ M₁ := by
      by_contra hgtM; push Not at hgtM
      have hmem : M₁ ∈ Set.Icc (f 0) (f t) := ⟨by dsimp [M₁]; linarith, hgtM.le⟩
      obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc ht.1 hf_cont.continuousOn hmem
      have hsK : s ∈ K := ⟨⟨hs.1, le_trans hs.2 htI.2⟩, hfs⟩
      have ht₁_le : t₁ ≤ s := csInf_le hK_bddBelow hsK
      have hst : s < t := lt_of_le_of_ne hs.2 (fun heq => by rw [heq] at hfs; linarith)
      linarith [ht.2]
    rintro _ ⟨q, hq, rfl⟩
    have hZ := hS₀_Z t htI ⟨q, hq, rfl⟩
    have hsep := abs_lt.mp (hy_sep t q hq)
    have hy_ltM : (rigidMotion (θ t) (v t) q).2 < M := by dsimp [M₁] at hft_le; linarith
    rcases hZ with hEM | ⟨_, h, _⟩
    · exact entry_union_mid_sub_L1 M hEM
    · exfalso; linarith
  have hOnt₂1_L2 : ∀ t ∈ Set.Icc t₂ 1, rigidMotion (θ t) (v t) '' S₀ ⊆ L2Exit M := by
    intro t ht
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht₂_mem.1.1 ht.1, ht.2⟩
    have hft_ge : M₁ ≤ f t := by
      by_contra hltM; push Not at hltM
      have hmem : M₁ ∈ Set.Icc (f t) (f 1) := ⟨hltM.le, by dsimp [M₁]; linarith⟩
      obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc ht.2 hf_cont.continuousOn hmem
      have hsK : s ∈ K := ⟨⟨le_trans htI.1 hs.1, hs.2⟩, hfs⟩
      have hs_le : s ≤ t₂ := le_csSup hK_bddAbove hsK
      have hts : t < s := lt_of_le_of_ne hs.1 (fun heq => by rw [← heq] at hfs; linarith)
      linarith [ht.1]
    rintro _ ⟨q, hq, rfl⟩
    have hZ := hS₀_Z t htI ⟨q, hq, rfl⟩
    have hsep := abs_lt.mp (hy_sep t q hq)
    have hy_gt1 : 1 < (rigidMotion (θ t) (v t) q).2 := by dsimp [M₁] at hft_ge; linarith
    rcases hZ with (⟨_, _, h⟩ | hMid) | hEx
    · exfalso; linarith
    · exact mid_union_exit_sub_L2 M (Or.inl hMid)
    · exact mid_union_exit_sub_L2 M (Or.inr hEx)
  have hθ_gt_atK : ∀ t ∈ K, alpha2 < θ t := by
    intro t ht
    by_contra hle; push Not at hle
    have hlo := (hθ_range t ht.1).1
    have hcos_ge : (104 : ℝ) / 185 ≤ Real.cos (θ t) := cos_ge_104_div_185 hlo.le hle
    have hcos_pos : 0 < Real.cos (θ t) := by linarith
    have hinv_le : 1 / |Real.cos (θ t)| ≤ (185 : ℝ) / 104 := by
      rw [abs_of_pos hcos_pos, div_le_iff₀ hcos_pos]
      linarith
    have hsub : S₀ ⊆ HStrip ∩ rigidMotion (θ t) (v t) ⁻¹' VStrip :=
      fun p hp => ⟨hS₀_H hp, hAtK_V t ht ⟨p, hp, rfl⟩⟩
    have hvol := le_trans (measure_mono hsub)
      (le_trans (volume_HStrip_inter_preimage_VStrip hcos_pos.ne' (v t))
        (ENNReal.ofReal_le_ofReal hinv_le))
    have := volume_le_toReal_le (by norm_num : (0 : ℝ) ≤ (185 : ℝ) / 104) hvol
    linarith
  have hθ1_lt : θ 1 < alpha1 := by
    by_contra hge; push Not at hge
    have hhi := (hθ_range 1 ⟨by norm_num, le_rfl⟩).2
    have hsin_ge : (104 : ℝ) / 185 ≤ Real.sin (θ 1) := sin_ge_104_div_185 hge hhi.le
    have hsin_pos : 0 < Real.sin (θ 1) := by linarith
    have hinv_le : 1 / |Real.sin (θ 1)| ≤ (185 : ℝ) / 104 := by
      rw [abs_of_pos hsin_pos, div_le_iff₀ hsin_pos]
      linarith
    have hsub : S₀ ⊆ HStrip ∩ rigidMotion (θ 1) (v 1) ⁻¹' { p | M ≤ p.2 ∧ p.2 ≤ M + 1 } :=
      fun p hp => ⟨hS₀_H hp, (hS₀_exit ⟨p, hp, rfl⟩).2⟩
    have hvol := le_trans (measure_mono hsub)
      (le_trans (volume_HStrip_inter_preimage_HShift hsin_pos.ne' (v 1))
        (ENNReal.ofReal_le_ofReal hinv_le))
    have := volume_le_toReal_le (by norm_num : (0 : ℝ) ≤ (185 : ℝ) / 104) hvol
    linarith
  -- Apply IVT to obtain s₀ ∈ [0, t₁] at π/4 and s₁, s₂ ∈ [t₂, 1] at alpha1, alpha2
  obtain ⟨s₀, hs₀, hθs₀⟩ := intermediate_value_Icc ht₁_mem.1.1 hθ_cont.continuousOn
    ⟨by rw [hθ0]; linarith [Real.pi_pos],
     le_trans pi_div_four_lt_alpha2.le (hθ_gt_atK t₁ ht₁_mem).le⟩
  obtain ⟨s₁, hs₁, hθs₁⟩ := intermediate_value_Icc' ht₂_mem.1.2 hθ_cont.continuousOn
    ⟨hθ1_lt.le,
     le_trans alpha1_lt_pi_div_four.le (le_trans pi_div_four_lt_alpha2.le (hθ_gt_atK t₂ ht₂_mem).le)⟩
  obtain ⟨s₂, hs₂, hθs₂⟩ := intermediate_value_Icc' ht₂_mem.1.2 hθ_cont.continuousOn
    ⟨le_trans hθ1_lt.le (le_trans alpha1_lt_pi_div_four.le pi_div_four_lt_alpha2.le),
     (hθ_gt_atK t₂ ht₂_mem).le⟩
  -- Horizontally translate S₀ so that the 45° corridor C0 is centered at x₀ = 0
  let a0 : ℝ := (v s₀).1
  let b0 : ℝ := (v s₀).2
  let xShift : ℝ := (Real.sqrt 2 * (1 - a0) - Real.sqrt 2 * b0) / 2
  let h0 : ℝ := -(Real.sqrt 2 * (1 - a0) + Real.sqrt 2 * b0) / 2
  let S₁ : Set (ℝ × ℝ) := (· + (-xShift, 0)) '' S₀
  let w1 : ℝ × ℝ := rot2 alpha1 (xShift, 0) + v s₁
  let w2 : ℝ × ℝ := rot2 alpha2 (xShift, 0) + v s₂
  let x1 : ℝ := (104 * (M + 1 - w1.2) - 153 * w1.1) / 185
  let h1 : ℝ := (153 * (M + 1 - w1.2) + 104 * w1.1) / 185
  let x2 : ℝ := (153 * (M + 1 - w2.2) - 104 * w2.1) / 185
  let h2 : ℝ := (104 * (M + 1 - w2.2) + 153 * w2.1) / 185
  refine ⟨⟨h0, x1, h1, x2, h2⟩, ?_⟩
  have hvol_eq : volume S = volume S₁ := by
    rw [hvol_S0]; exact (volume_add_right_image (-xShift, 0) S₀).symm
  rw [hvol_eq]
  refine measure_mono ?_
  rintro _ ⟨q, hq, rfl⟩
  have hH : q + (-xShift, 0) ∈ HStrip := by
    have := hS₀_H hq
    simpa [HStrip] using this
  have hC0 : q + (-xShift, 0) ∈ C0 h0 := by
    have hL1 := hOn0t₁_L1 s₀ hs₀ ⟨q, hq, rfl⟩
    rw [hθs₀] at hL1
    rcases hL1 with ⟨h1x, h1y, h1or⟩
    simp only [rigidMotion, rot2, Real.cos_pi_div_four, Real.sin_pi_div_four,
      Prod.fst_add, Prod.snd_add] at h1x h1y h1or
    have hmul_x : q.1 - q.2 ≤ Real.sqrt 2 * (1 - a0) := by
      have h1 := mul_le_mul_of_nonneg_left h1x hs2_pos.le
      have heq : Real.sqrt 2 * (q.1 * (Real.sqrt 2 / 2) - q.2 * (Real.sqrt 2 / 2) + (v s₀).1) =
          q.1 - q.2 + Real.sqrt 2 * a0 := by
        dsimp only [a0]
        calc Real.sqrt 2 * (q.1 * (Real.sqrt 2 / 2) - q.2 * (Real.sqrt 2 / 2) + (v s₀).1)
            = (q.1 - q.2) * (Real.sqrt 2 * Real.sqrt 2) / 2 + Real.sqrt 2 * (v s₀).1 := by ring
          _ = q.1 - q.2 + Real.sqrt 2 * (v s₀).1 := by rw [hs2_sq]; ring
      rw [heq] at h1; linarith
    have hmul_y : -q.1 - q.2 ≤ Real.sqrt 2 * b0 := by
      have h1 := mul_le_mul_of_nonneg_left h1y hs2_pos.le
      have heq : Real.sqrt 2 * (q.1 * (Real.sqrt 2 / 2) + q.2 * (Real.sqrt 2 / 2) + (v s₀).2) =
          q.1 + q.2 + Real.sqrt 2 * b0 := by
        dsimp only [b0]
        calc Real.sqrt 2 * (q.1 * (Real.sqrt 2 / 2) + q.2 * (Real.sqrt 2 / 2) + (v s₀).2)
            = (q.1 + q.2) * (Real.sqrt 2 * Real.sqrt 2) / 2 + Real.sqrt 2 * (v s₀).2 := by ring
          _ = q.1 + q.2 + Real.sqrt 2 * (v s₀).2 := by rw [hs2_sq]; ring
      rw [heq] at h1; linarith
    simp only [C0, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, add_zero]
    have hqp := sqrt_two_le_qPlus
    refine ⟨by dsimp only [xShift, h0]; linarith, by dsimp only [xShift, h0]; linarith, ?_⟩
    rcases h1or with hl | hr
    · have h1 := mul_le_mul_of_nonneg_left hl hs2_pos.le
      have heq : Real.sqrt 2 * (q.1 * (Real.sqrt 2 / 2) - q.2 * (Real.sqrt 2 / 2) + (v s₀).1) =
          q.1 - q.2 + Real.sqrt 2 * a0 := by
        dsimp only [a0]
        calc Real.sqrt 2 * (q.1 * (Real.sqrt 2 / 2) - q.2 * (Real.sqrt 2 / 2) + (v s₀).1)
            = (q.1 - q.2) * (Real.sqrt 2 * Real.sqrt 2) / 2 + Real.sqrt 2 * (v s₀).1 := by ring
          _ = q.1 - q.2 + Real.sqrt 2 * (v s₀).1 := by rw [hs2_sq]; ring
      rw [heq] at h1
      exact Or.inl (by dsimp only [xShift, h0]; linarith)
    · have h1 := mul_le_mul_of_nonneg_left hr hs2_pos.le
      have heq : Real.sqrt 2 * (q.1 * (Real.sqrt 2 / 2) + q.2 * (Real.sqrt 2 / 2) + (v s₀).2) =
          q.1 + q.2 + Real.sqrt 2 * b0 := by
        dsimp only [b0]
        calc Real.sqrt 2 * (q.1 * (Real.sqrt 2 / 2) + q.2 * (Real.sqrt 2 / 2) + (v s₀).2)
            = (q.1 + q.2) * (Real.sqrt 2 * Real.sqrt 2) / 2 + Real.sqrt 2 * (v s₀).2 := by ring
          _ = q.1 + q.2 + Real.sqrt 2 * (v s₀).2 := by rw [hs2_sq]; ring
      rw [heq] at h1
      exact Or.inr (by dsimp only [xShift, h0]; linarith)
  have hC1 : q + (-xShift, 0) ∈ C1 x1 h1 := by
    have hL2 := hOnt₂1_L2 s₁ hs₁ ⟨q, hq, rfl⟩
    rw [hθs₁] at hL2
    rcases hL2 with ⟨h2x, h2y, h2or⟩
    have hshift : rigidMotion alpha1 (v s₁) q = rigidMotion alpha1 w1 (q + (-xShift, 0)) := by
      simp only [rigidMotion, w1, rot2_add_vec]
      ext <;> simp [rot2]
    rw [hshift] at h2x h2y h2or
    simp only [rigidMotion, rot2, cos_alpha1, sin_alpha1, Prod.fst_add, Prod.snd_add] at h2x h2y h2or
    have hA : -153 * x1 + 104 * h1 = 185 * w1.1 := by dsimp only [x1, h1]; ring
    have hB : 104 * x1 + 153 * h1 = 185 * (M + 1 - w1.2) := by dsimp only [x1, h1]; ring
    simp only [C1, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, add_zero]
    refine ⟨by linarith, by linarith, ?_⟩
    rcases h2or with hl | hr
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hC2 : q + (-xShift, 0) ∈ C2 x2 h2 := by
    have hL2 := hOnt₂1_L2 s₂ hs₂ ⟨q, hq, rfl⟩
    rw [hθs₂] at hL2
    rcases hL2 with ⟨h2x, h2y, h2or⟩
    have hshift : rigidMotion alpha2 (v s₂) q = rigidMotion alpha2 w2 (q + (-xShift, 0)) := by
      simp only [rigidMotion, w2, rot2_add_vec]
      ext <;> simp [rot2]
    rw [hshift] at h2x h2y h2or
    simp only [rigidMotion, rot2, cos_alpha2, sin_alpha2, Prod.fst_add, Prod.snd_add] at h2x h2y h2or
    have hA : -104 * x2 + 153 * h2 = 185 * w2.1 := by dsimp only [x2, h2]; ring
    have hB : 153 * x2 + 104 * h2 = 185 * (M + 1 - w2.2) := by dsimp only [x2, h2]; ring
    simp only [C2, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, add_zero]
    refine ⟨by linarith, by linarith, ?_⟩
    rcases h2or with hl | hr
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  exact ⟨⟨⟨hH, hC0⟩, hC1⟩, hC2⟩

/-- The unit square `[0, 1] × [0, 1]` is an ambidextrous moving sofa. -/
lemma unit_square_isAmbidextrousSofa :
    IsAmbidextrousSofa (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  refine ⟨10, by norm_num, ?_, fun _ => 0, fun t => (0, 10 * t),
    continuous_const, Continuous.prodMk continuous_const (continuous_const.mul continuous_id),
    ?_, ?_, ?_⟩
  · rintro ⟨x₁, y₁⟩ ⟨⟨hx10, hx11⟩, ⟨hy10, hy11⟩⟩ ⟨x₂, y₂⟩ ⟨⟨hx20, hx21⟩, ⟨hy20, hy21⟩⟩
    unfold sqDist; nlinarith
  · intro t ht
    rintro _ ⟨⟨x, y⟩, ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, rfl⟩
    refine Or.inl (Or.inr ?_)
    simp only [rigidMotion, rot2_zero, MidArm, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add]
    exact ⟨by linarith, by linarith, by nlinarith [ht.1], by nlinarith [ht.2]⟩
  · rintro _ ⟨⟨x, y⟩, ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, rfl⟩
    simp only [rigidMotion, rot2_zero, EntryArm, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro _ ⟨⟨x, y⟩, ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, rfl⟩
    simp only [rigidMotion, rot2_zero, ExitArm, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add]
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The unit square has planar area `1`. -/
lemma area_unit_square : area (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1 := by
  unfold area
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one, mul_one, ENNReal.toReal_one]

end C41b
