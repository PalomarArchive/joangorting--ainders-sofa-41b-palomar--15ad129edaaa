/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import C41b.MeasureTools

/-!
# 5D Ambidextrous Sofa Relaxation Region (`C₀ ∩ C₁ ∩ C₂`)

Defines the 5-parameter relaxation region
`Region5D p := HStrip ∩ C0 p.h0 ∩ C1 p.x1 p.h1 ∩ C2 p.x2 p.h2`
with:
- `C0 h₀`: dyadic outer `45°` L-corridor `L̃(45°; h₀)` of width `qPlus = 23171 / 16384 > √2`,
- `C1 x₁ h₁`: exact Pythagorean `(153, 104, 185)` L-corridor at angle `arcsin(104/185)`,
- `C2 x₂ h₂`: exact Pythagorean `(104, 153, 185)` L-corridor at angle `arcsin(153/185)`.

Also establishes `x`-reflection measure invariance
`volume (Region5D ⟨h₀, x₁, h₁, x₂, h₂⟩) = volume (Region5D ⟨h₀, -x₂, h₂, -x₁, h₁⟩)`,
the compact root box `InRootBox`, and the disjoint 2-piece covers used by `DisjointFat`
and `TrapQ (cm = 7)`.
-/

@[expose] public section

namespace C41b

open MeasureTheory

/-- Dyadic rational upper bound on `√2`: `23171 / 16384 = 1.41424560546875 > √2`. -/
noncomputable def qPlus : ℝ := (23171 : ℝ) / 16384

lemma sqrt_two_le_qPlus : Real.sqrt 2 ≤ qPlus := by
  rw [Real.sqrt_le_left (by unfold qPlus; positivity)]
  unfold qPlus; norm_num

/-- Five-dimensional relaxation parameter tuple `(h₀, x₁, h₁, x₂, h₂)`. -/
structure Param5D where
  h0 : ℝ
  x1 : ℝ
  h1 : ℝ
  x2 : ℝ
  h2 : ℝ

/-- Dyadic `45°` L-corridor `L̃(45°; h₀)` of arm width `qPlus > √2`. -/
def C0 (h0 : ℝ) : Set (ℝ × ℝ) :=
  { p | p.1 - p.2 ≤ -h0 ∧ -p.1 - p.2 ≤ -h0 ∧
        (-p.1 + p.2 ≤ h0 + qPlus ∨ p.1 + p.2 ≤ h0 + qPlus) }

/-- Pythagorean `(153, 104, 185)` L-corridor at angle `arcsin(104/185)`. -/
def C1 (x1 h1 : ℝ) : Set (ℝ × ℝ) :=
  { p | -153 * p.1 + 104 * p.2 ≤ -153 * x1 + 104 * h1 ∧
        104 * p.1 + 153 * p.2 ≤ 104 * x1 + 153 * h1 ∧
        (153 * p.1 - 104 * p.2 ≤ 185 + 153 * x1 - 104 * h1 ∨
         -104 * p.1 - 153 * p.2 ≤ 185 - 104 * x1 - 153 * h1) }

/-- Pythagorean `(104, 153, 185)` L-corridor at angle `arcsin(153/185)`. -/
def C2 (x2 h2 : ℝ) : Set (ℝ × ℝ) :=
  { p | -104 * p.1 + 153 * p.2 ≤ -104 * x2 + 153 * h2 ∧
        153 * p.1 + 104 * p.2 ≤ 153 * x2 + 104 * h2 ∧
        (104 * p.1 - 153 * p.2 ≤ 185 + 104 * x2 - 153 * h2 ∨
         -153 * p.1 - 104 * p.2 ≤ 185 - 153 * x2 - 104 * h2) }

/-- Full 5D intersection region `HStrip ∩ C0 ∩ C1 ∩ C2`. -/
def Region5D (p : Param5D) : Set (ℝ × ℝ) :=
  HStrip ∩ C0 p.h0 ∩ C1 p.x1 p.h1 ∩ C2 p.x2 p.h2

/-- Horizontal reflection of parameters: `(h₀, x₁, h₁, x₂, h₂) ↦ (h₀, -x₂, h₂, -x₁, h₁)`. -/
def reflectParam (p : Param5D) : Param5D :=
  ⟨p.h0, -p.x2, p.h2, -p.x1, p.h1⟩

/-- Horizontal reflection `(x, y) ↦ (-x, y)` maps `Region5D p` bijectively onto
`Region5D (reflectParam p)`. -/
lemma reflectX_image_Region5D (p : Param5D) :
    (fun q : ℝ × ℝ => (-q.1, q.2)) '' Region5D p = Region5D (reflectParam p) := by
  ext ⟨x, y⟩
  simp only [Set.mem_image, Region5D, reflectParam, HStrip, C0, C1, C2,
    Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, ⟨⟨⟨⟨hb0, hb1⟩, hc0a, hc0b, hc0c⟩, hc1a, hc1b, hc1c⟩, hc2a, hc2b, hc2c⟩, rfl, rfl⟩
    refine ⟨⟨⟨⟨hb0, hb1⟩, by linarith, by linarith, ?_⟩, by linarith, by linarith, ?_⟩,
      by linarith, by linarith, ?_⟩
    · rcases hc0c with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rcases hc2c with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rcases hc1c with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
  · rintro ⟨⟨⟨⟨hb0, hb1⟩, hc0a, hc0b, hc0c⟩, hc1a, hc1b, hc1c⟩, hc2a, hc2b, hc2c⟩
    refine ⟨-x, y, ⟨⟨⟨⟨hb0, hb1⟩, by linarith, by linarith, ?_⟩, by linarith, by linarith, ?_⟩,
      by linarith, by linarith, ?_⟩, by ring, rfl⟩
    · rcases hc0c with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rcases hc2c with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rcases hc1c with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)

/-- Volume invariance of `Region5D` under `x`-reflection. -/
lemma volume_Region5D_reflectX (p : Param5D) :
    volume (Region5D p) = volume (Region5D (reflectParam p)) := by
  rw [← reflectX_image_Region5D, volume_reflectX_image]

/-- Compact 5D root box `B₀ = [-q_+, 1] × [-17/4, 37/16] × [0, 31/8] × [-37/16, 17/4] × [0, 31/8]`. -/
def InRootBox (p : Param5D) : Prop :=
  (-qPlus ≤ p.h0 ∧ p.h0 ≤ 1) ∧
  (-(17 : ℝ) / 4 ≤ p.x1 ∧ p.x1 ≤ (37 : ℝ) / 16) ∧
  (0 ≤ p.h1 ∧ p.h1 ≤ (31 : ℝ) / 8) ∧
  (-(37 : ℝ) / 16 ≤ p.x2 ∧ p.x2 ≤ (17 : ℝ) / 4) ∧
  (0 ≤ p.h2 ∧ p.h2 ≤ (31 : ℝ) / 8)

lemma inRootBox_reflectParam {p : Param5D} (hp : InRootBox p) :
    InRootBox (reflectParam p) := by
  rcases hp with ⟨⟨h0l, h0u⟩, ⟨x1l, x1u⟩, ⟨h1l, h1u⟩, ⟨x2l, x2u⟩, ⟨h2l, h2u⟩⟩
  dsimp only [InRootBox, reflectParam]
  exact ⟨⟨h0l, h0u⟩, ⟨by linarith, by linarith⟩, ⟨h2l, h2u⟩, ⟨by linarith, by linarith⟩, ⟨h1l, h1u⟩⟩

/-! ### Disjoint `TrapQ (cm = 7)` Piece Decomposition -/

/-- First piece (`b = 0`) of `C0 h0` under the `w`-cut (`cm` bit 0). -/
def C0Piece0 (h0 : ℝ) : Set (ℝ × ℝ) :=
  { p | p.1 - p.2 ≤ -h0 ∧ -p.1 - p.2 ≤ -h0 ∧ p.1 + p.2 ≤ h0 + qPlus }

/-- Second piece (`b = 1`) of `C0 h0` under the `w`-cut (`cm` bit 0). -/
def C0Piece1 (h0 : ℝ) : Set (ℝ × ℝ) :=
  { p | -p.1 + p.2 ≤ h0 + qPlus ∧ p.1 - p.2 ≤ -h0 ∧ -p.1 - p.2 ≤ -h0 - qPlus }

lemma C0_subset_pieces (h0 : ℝ) : C0 h0 ⊆ C0Piece0 h0 ∪ C0Piece1 h0 := by
  rintro p ⟨h1, h2, h3⟩
  by_cases hcut : p.1 + p.2 ≤ h0 + qPlus
  · exact Or.inl ⟨h1, h2, hcut⟩
  · push Not at hcut
    rcases h3 with ha | hb
    · exact Or.inr ⟨ha, h1, by linarith⟩
    · exfalso; linarith

/-- First piece (`b = 0`) of `C1 x1 h1` under the `w`-cut (`cm` bit 1). -/
def C1Piece0 (x1 h1 : ℝ) : Set (ℝ × ℝ) :=
  { p | -153 * p.1 + 104 * p.2 ≤ -153 * x1 + 104 * h1 ∧
        -104 * p.1 - 153 * p.2 ≤ 185 - 104 * x1 - 153 * h1 ∧
        104 * p.1 + 153 * p.2 ≤ 104 * x1 + 153 * h1 }

/-- Second piece (`b = 1`) of `C1 x1 h1` under the `w`-cut (`cm` bit 1). -/
def C1Piece1 (x1 h1 : ℝ) : Set (ℝ × ℝ) :=
  { p | -153 * p.1 + 104 * p.2 ≤ -153 * x1 + 104 * h1 ∧
        153 * p.1 - 104 * p.2 ≤ 185 + 153 * x1 - 104 * h1 ∧
        104 * p.1 + 153 * p.2 ≤ -185 + 104 * x1 + 153 * h1 }

lemma C1_subset_pieces (x1 h1 : ℝ) : C1 x1 h1 ⊆ C1Piece0 x1 h1 ∪ C1Piece1 x1 h1 := by
  rintro p ⟨hp1, hp2, hp3⟩
  by_cases hcut : -104 * p.1 - 153 * p.2 ≤ 185 - 104 * x1 - 153 * h1
  · exact Or.inl ⟨hp1, hcut, hp2⟩
  · push Not at hcut
    rcases hp3 with ha | hb
    · exact Or.inr ⟨hp1, ha, by linarith⟩
    · exfalso; linarith

/-- First piece (`b = 0`) of `C2 x2 h2` under the `w`-cut (`cm` bit 2). -/
def C2Piece0 (x2 h2 : ℝ) : Set (ℝ × ℝ) :=
  { p | -104 * p.1 + 153 * p.2 ≤ -104 * x2 + 153 * h2 ∧
        -153 * p.1 - 104 * p.2 ≤ 185 - 153 * x2 - 104 * h2 ∧
        153 * p.1 + 104 * p.2 ≤ 153 * x2 + 104 * h2 }

/-- Second piece (`b = 1`) of `C2 x2 h2` under the `w`-cut (`cm` bit 2). -/
def C2Piece1 (x2 h2 : ℝ) : Set (ℝ × ℝ) :=
  { p | -104 * p.1 + 153 * p.2 ≤ -104 * x2 + 153 * h2 ∧
        104 * p.1 - 153 * p.2 ≤ 185 + 104 * x2 - 153 * h2 ∧
        153 * p.1 + 104 * p.2 ≤ -185 + 153 * x2 + 104 * h2 }

lemma C2_subset_pieces (x2 h2 : ℝ) : C2 x2 h2 ⊆ C2Piece0 x2 h2 ∪ C2Piece1 x2 h2 := by
  rintro p ⟨hp1, hp2, hp3⟩
  by_cases hcut : -153 * p.1 - 104 * p.2 ≤ 185 - 153 * x2 - 104 * h2
  · exact Or.inl ⟨hp1, hcut, hp2⟩
  · push Not at hcut
    rcases hp3 with ha | hb
    · exact Or.inr ⟨hp1, ha, by linarith⟩
    · exfalso; linarith

/-! ### Disjoint Fattened Box Cover (`DisjointFat`) -/

def C0Fat0 (l0 h0 : ℝ) : Set (ℝ × ℝ) :=
  { p | -p.1 + p.2 ≤ h0 + qPlus ∧ p.1 - p.2 ≤ -l0 ∧ -p.1 - p.2 ≤ -l0 }

def C0Fat1 (l0 h0 : ℝ) : Set (ℝ × ℝ) :=
  { p | p.1 - p.2 ≤ -h0 - qPlus ∧ p.1 + p.2 ≤ h0 + qPlus ∧ -p.1 - p.2 ≤ -l0 }

lemma C0_subset_fat {h0 l0 hi0 : ℝ} (hlo : l0 ≤ h0) (hhi : h0 ≤ hi0) :
    C0 h0 ⊆ C0Fat0 l0 hi0 ∪ C0Fat1 l0 hi0 := by
  rintro p ⟨h1, h2, h3⟩
  by_cases hcut : -p.1 + p.2 ≤ hi0 + qPlus
  · exact Or.inl ⟨hcut, by linarith, by linarith⟩
  · push Not at hcut
    rcases h3 with ha | hb
    · exfalso; linarith
    · exact Or.inr ⟨by linarith, by linarith, by linarith⟩

def C1Fat0 (lx hx lh hh : ℝ) : Set (ℝ × ℝ) :=
  { p | 153 * p.1 - 104 * p.2 ≤ 185 + 153 * hx - 104 * lh ∧
        -153 * p.1 + 104 * p.2 ≤ -153 * lx + 104 * hh ∧
        104 * p.1 + 153 * p.2 ≤ 104 * hx + 153 * hh }

def C1Fat1 (lx hx lh hh : ℝ) : Set (ℝ × ℝ) :=
  { p | -153 * p.1 + 104 * p.2 ≤ -185 - 153 * hx + 104 * lh ∧
        -104 * p.1 - 153 * p.2 ≤ 185 - 104 * lx - 153 * lh ∧
        104 * p.1 + 153 * p.2 ≤ 104 * hx + 153 * hh }

lemma C1_subset_fat {x1 h1 lx hx lh hh : ℝ}
    (hxl : lx ≤ x1) (hxh : x1 ≤ hx) (hhl : lh ≤ h1) (hhh : h1 ≤ hh) :
    C1 x1 h1 ⊆ C1Fat0 lx hx lh hh ∪ C1Fat1 lx hx lh hh := by
  rintro p ⟨h1, h2, h3⟩
  by_cases hcut : 153 * p.1 - 104 * p.2 ≤ 185 + 153 * hx - 104 * lh
  · exact Or.inl ⟨hcut, by linarith, by linarith⟩
  · push Not at hcut
    rcases h3 with ha | hb
    · exfalso; linarith
    · exact Or.inr ⟨by linarith, by linarith, by linarith⟩

def C2Fat0 (lx hx lh hh : ℝ) : Set (ℝ × ℝ) :=
  { p | 104 * p.1 - 153 * p.2 ≤ 185 + 104 * hx - 153 * lh ∧
        -104 * p.1 + 153 * p.2 ≤ -104 * lx + 153 * hh ∧
        153 * p.1 + 104 * p.2 ≤ 153 * hx + 104 * hh }

def C2Fat1 (lx hx lh hh : ℝ) : Set (ℝ × ℝ) :=
  { p | -104 * p.1 + 153 * p.2 ≤ -185 - 104 * hx + 153 * lh ∧
        -153 * p.1 - 104 * p.2 ≤ 185 - 153 * lx - 104 * lh ∧
        153 * p.1 + 104 * p.2 ≤ 153 * hx + 104 * hh }

lemma C2_subset_fat {x2 h2 lx hx lh hh : ℝ}
    (hxl : lx ≤ x2) (hxh : x2 ≤ hx) (hhl : lh ≤ h2) (hhh : h2 ≤ hh) :
    C2 x2 h2 ⊆ C2Fat0 lx hx lh hh ∪ C2Fat1 lx hx lh hh := by
  rintro p ⟨h1, h2, h3⟩
  by_cases hcut : 104 * p.1 - 153 * p.2 ≤ 185 + 104 * hx - 153 * lh
  · exact Or.inl ⟨hcut, by linarith, by linarith⟩
  · push Not at hcut
    rcases h3 with ha | hb
    · exfalso; linarith
    · exact Or.inr ⟨by linarith, by linarith, by linarith⟩

end C41b
