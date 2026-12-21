/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import C41b.TrapQuadMeasure
public import C41b.Region5D
public import C41b.CertChecker

/-!
# Soundness Bridge for the 5D Pure-Enum Certificate Verifier

Formally proves `checkTree_sound`: if the kernel-computable binary-split verifier
`checkTree l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 t` returns `true` on a valid box inside the
root box `B₀`, then every `p : Param5D` in that box satisfying `p.x1 + p.x2 ≤ 0` obeys
`volume (Region5D p) ≤ ENNReal.ofReal (178 / 100)`.
-/

@[expose] public section

namespace C41b

open MeasureTheory

/-! ### Coordinates, Box Predicates, and Scaling Constants -/

noncomputable def coordReal (n : Nat) : ℝ := ((n : ℝ) - 524288) / 65536

def InBox (l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat) (p : Param5D) : Prop :=
  (coordReal l0 ≤ p.h0 ∧ p.h0 ≤ coordReal h0) ∧
  (coordReal l1 ≤ p.x1 ∧ p.x1 ≤ coordReal h1) ∧
  (coordReal l2 ≤ p.h1 ∧ p.h1 ≤ coordReal h2) ∧
  (coordReal l3 ≤ p.x2 ∧ p.x2 ≤ coordReal h3) ∧
  (coordReal l4 ≤ p.h2 ∧ p.h2 ≤ coordReal h4)

def ValidBox (l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat) : Prop :=
  431604 ≤ l0 ∧ l0 ≤ h0 ∧ h0 ≤ 589824 ∧
  245760 ≤ l1 ∧ l1 ≤ h1 ∧ h1 ≤ 675840 ∧
  524288 ≤ l2 ∧ l2 ≤ h2 ∧ h2 ≤ 778240 ∧
  372736 ≤ l3 ∧ l3 ≤ h3 ∧ h3 ≤ 802816 ∧
  524288 ≤ l4 ∧ l4 ≤ h4 ∧ h4 ≤ 778240

lemma validBox_root :
    ValidBox 431604 245760 524288 372736 524288 589824 675840 778240 802816 778240 := by
  unfold ValidBox; omega

lemma inBox_root_of_inRootBox {p : Param5D} (hp : InRootBox p) :
    InBox 431604 245760 524288 372736 524288 589824 675840 778240 802816 778240 p := by
  rcases hp with ⟨⟨h0l, h0u⟩, ⟨x1l, x1u⟩, ⟨h1l, h1u⟩, ⟨x2l, x2u⟩, ⟨h2l, h2u⟩⟩
  unfold InBox coordReal
  unfold qPlus at h0l
  refine ⟨⟨by norm_num at *; linarith, by norm_num at *; linarith⟩,
          ⟨by norm_num at *; linarith, by norm_num at *; linarith⟩,
          ⟨by norm_num at *; linarith, by norm_num at *; linarith⟩,
          ⟨by norm_num at *; linarith, by norm_num at *; linarith⟩,
          ⟨by norm_num at *; linarith, by norm_num at *; linarith⟩⟩

private noncomputable def SC_X : ℝ := 133479530496
private noncomputable def SC_A : ℝ := 34170759806976

private lemma SC_X_pos : (0 : ℝ) < SC_X := by unfold SC_X; norm_num
private lemma SC_A_pos : (0 : ℝ) < SC_A := by unfold SC_A; norm_num
private lemma SC_A_eq : SC_A = 2 * 128 * SC_X := by unfold SC_A SC_X; norm_num
private lemma T_SCALED_div_le : (T_SCALED : ℝ) / SC_A ≤ (178 : ℝ) / 100 := by
  unfold T_SCALED SC_A; norm_num

private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl

private lemma nat_lt_of_ble_false {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  by_contra hle
  push Not at hle
  rw [Nat.ble_eq_true_of_le hle] at h
  exact Bool.noConfusion h

private lemma nat_sub_cast_eq {a b : Nat} (h : b ≤ a) :
    (((a - b : Nat) : ℝ)) = (a : ℝ) - (b : ℝ) := by
  exact Nat.cast_sub h

private lemma cast_add_sub {a b c : Nat} (h : b ≤ a) :
    (((a - b + c : Nat) : ℝ)) = (a : ℝ) - (b : ℝ) + (c : ℝ) := by
  rw [Nat.cast_add, Nat.cast_sub h]

private lemma cast_sub_sub {a b c : Nat} (h1 : b ≤ a) (h2 : c ≤ a - b) :
    (((a - b - c : Nat) : ℝ)) = (a : ℝ) - (b : ℝ) - (c : ℝ) := by
  rw [Nat.cast_sub h2, Nat.cast_sub h1]

private lemma nat_sub_cast_ge (a b : Nat) :
    (a : ℝ) - (b : ℝ) ≤ (((a - b : Nat) : ℝ)) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h]
  · push Not at h
    have h0 : a - b = 0 := Nat.sub_eq_zero_of_le h.le
    rw [h0, Nat.cast_zero]
    have : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr h
    linarith

private lemma natDiffAbs_cast (a b : Nat) :
    ((natDiffAbs a b : Nat) : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  unfold natDiffAbs
  simp only [nat_add_eq, nat_sub_eq]
  rcases le_total b a with h | h
  · have h0 : b - a = 0 := Nat.sub_eq_zero_of_le h
    rw [h0, Nat.add_zero, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · have h0 : a - b = 0 := Nat.sub_eq_zero_of_le h
    rw [h0, Nat.zero_add, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]
    ring

/-! ### Piece Sets for `DisjointFat` and `TrapQ (cm = 7)` -/

private def sgBit0 : Sg → Bool
  | .s1 | .s3 | .s5 | .s7 => true | _ => false

private def sgBit1 : Sg → Bool
  | .s2 | .s3 | .s6 | .s7 => true | _ => false

private def sgBit2 : Sg → Bool
  | .s4 | .s5 | .s6 | .s7 => true | _ => false

private noncomputable def fatPieceSet (l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat) (sg : Sg) : Set (ℝ × ℝ) :=
  HStrip ∩
  (if sgBit0 sg then C0Fat1 (coordReal l0) (coordReal h0) else C0Fat0 (coordReal l0) (coordReal h0)) ∩
  (if sgBit1 sg then C1Fat1 (coordReal l1) (coordReal h1) (coordReal l2) (coordReal h2)
                else C1Fat0 (coordReal l1) (coordReal h1) (coordReal l2) (coordReal h2)) ∩
  (if sgBit2 sg then C2Fat1 (coordReal l3) (coordReal h3) (coordReal l4) (coordReal h4)
                else C2Fat0 (coordReal l3) (coordReal h3) (coordReal l4) (coordReal h4))

private def trapPieceSet (p : Param5D) (sg : Sg) : Set (ℝ × ℝ) :=
  HStrip ∩
  (if sgBit0 sg then C0Piece1 p.h0 else C0Piece0 p.h0) ∩
  (if sgBit1 sg then C1Piece1 p.x1 p.h1 else C1Piece0 p.x1 p.h1) ∩
  (if sgBit2 sg then C2Piece1 p.x2 p.h2 else C2Piece0 p.x2 p.h2)

private lemma Region5D_subset_fatPieces {l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat} {p : Param5D}
    (hp : InBox l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 p) :
    Region5D p ⊆ ⋃ sg ∈ allSgs, fatPieceSet l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 sg := by
  rintro q ⟨⟨⟨hH, hC0⟩, hC1⟩, hC2⟩
  rcases hp with ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩, ⟨h2l, h2u⟩, ⟨h3l, h3u⟩, ⟨h4l, h4u⟩⟩
  have h0' := C0_subset_fat h0l h0u hC0
  have h1' := C1_subset_fat h1l h1u h2l h2u hC1
  have h2' := C2_subset_fat h3l h3u h4l h4u hC2
  simp only [Set.mem_iUnion, exists_prop]
  rcases h0' with h0a | h0b <;> rcases h1' with h1a | h1b <;> rcases h2' with h2a | h2b
  · exact ⟨.s0, by simp [allSgs], ⟨⟨⟨hH, h0a⟩, h1a⟩, h2a⟩⟩
  · exact ⟨.s4, by simp [allSgs], ⟨⟨⟨hH, h0a⟩, h1a⟩, h2b⟩⟩
  · exact ⟨.s2, by simp [allSgs], ⟨⟨⟨hH, h0a⟩, h1b⟩, h2a⟩⟩
  · exact ⟨.s6, by simp [allSgs], ⟨⟨⟨hH, h0a⟩, h1b⟩, h2b⟩⟩
  · exact ⟨.s1, by simp [allSgs], ⟨⟨⟨hH, h0b⟩, h1a⟩, h2a⟩⟩
  · exact ⟨.s5, by simp [allSgs], ⟨⟨⟨hH, h0b⟩, h1a⟩, h2b⟩⟩
  · exact ⟨.s3, by simp [allSgs], ⟨⟨⟨hH, h0b⟩, h1b⟩, h2a⟩⟩
  · exact ⟨.s7, by simp [allSgs], ⟨⟨⟨hH, h0b⟩, h1b⟩, h2b⟩⟩

private lemma Region5D_subset_trapPieces (p : Param5D) :
    Region5D p ⊆ ⋃ sg ∈ allSgs, trapPieceSet p sg := by
  rintro q ⟨⟨⟨hH, hC0⟩, hC1⟩, hC2⟩
  have h0' := C0_subset_pieces p.h0 hC0
  have h1' := C1_subset_pieces p.x1 p.h1 hC1
  have h2' := C2_subset_pieces p.x2 p.h2 hC2
  simp only [Set.mem_iUnion, exists_prop]
  rcases h0' with h0a | h0b <;> rcases h1' with h1a | h1b <;> rcases h2' with h2a | h2b
  · exact ⟨.s0, by simp [allSgs], ⟨⟨⟨hH, h0a⟩, h1a⟩, h2a⟩⟩
  · exact ⟨.s4, by simp [allSgs], ⟨⟨⟨hH, h0a⟩, h1a⟩, h2b⟩⟩
  · exact ⟨.s2, by simp [allSgs], ⟨⟨⟨hH, h0a⟩, h1b⟩, h2a⟩⟩
  · exact ⟨.s6, by simp [allSgs], ⟨⟨⟨hH, h0a⟩, h1b⟩, h2b⟩⟩
  · exact ⟨.s1, by simp [allSgs], ⟨⟨⟨hH, h0b⟩, h1a⟩, h2a⟩⟩
  · exact ⟨.s5, by simp [allSgs], ⟨⟨⟨hH, h0b⟩, h1a⟩, h2b⟩⟩
  · exact ⟨.s3, by simp [allSgs], ⟨⟨⟨hH, h0b⟩, h1b⟩, h2a⟩⟩
  · exact ⟨.s7, by simp [allSgs], ⟨⟨⟨hH, h0b⟩, h1b⟩, h2b⟩⟩

/-! ### Half-Plane Membership Predicates (`18` cases instead of `72`) -/

private def FatHpHolds (l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat) (id : HpId) (q : ℝ × ℝ) : Prop :=
  match id with
  | .h0  => -q.1 + q.2 ≤ coordReal h0 + qPlus
  | .h1  => q.1 - q.2 ≤ -coordReal l0
  | .h2  => -q.1 - q.2 ≤ -coordReal l0
  | .h3  => q.1 - q.2 ≤ -coordReal h0 - qPlus
  | .h4  => q.1 + q.2 ≤ coordReal h0 + qPlus
  | .h5  => -q.1 - q.2 ≤ -coordReal l0
  | .h6  => 153 * q.1 - 104 * q.2 ≤ 185 + 153 * coordReal h1 - 104 * coordReal l2
  | .h7  => -153 * q.1 + 104 * q.2 ≤ -153 * coordReal l1 + 104 * coordReal h2
  | .h8  => 104 * q.1 + 153 * q.2 ≤ 104 * coordReal h1 + 153 * coordReal h2
  | .h9  => -153 * q.1 + 104 * q.2 ≤ -185 - 153 * coordReal h1 + 104 * coordReal l2
  | .h10 => -104 * q.1 - 153 * q.2 ≤ 185 - 104 * coordReal l1 - 153 * coordReal l2
  | .h11 => 104 * q.1 + 153 * q.2 ≤ 104 * coordReal h1 + 153 * coordReal h2
  | .h12 => 104 * q.1 - 153 * q.2 ≤ 185 + 104 * coordReal h3 - 153 * coordReal l4
  | .h13 => -104 * q.1 + 153 * q.2 ≤ -104 * coordReal l3 + 153 * coordReal h4
  | .h14 => 153 * q.1 + 104 * q.2 ≤ 153 * coordReal h3 + 104 * coordReal h4
  | .h15 => -104 * q.1 + 153 * q.2 ≤ -185 - 104 * coordReal h3 + 153 * coordReal l4
  | .h16 => -153 * q.1 - 104 * q.2 ≤ 185 - 153 * coordReal l3 - 104 * coordReal l4
  | .h17 => 153 * q.1 + 104 * q.2 ≤ 153 * coordReal h3 + 104 * coordReal h4

private lemma fatPieceSet_imp_FatHpHolds {l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat}
    {sg : Sg} {idx : HpIdx} {q : ℝ × ℝ}
    (hq : q ∈ fatPieceSet l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 sg) :
    FatHpHolds l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 (hpId sg idx) q := by
  rcases hq with ⟨⟨⟨_, h0'⟩, h1'⟩, h2'⟩
  cases idx <;> cases sg <;>
    simp only [hpId, FatHpHolds, sgBit0, sgBit1, sgBit2, ↓reduceIte, Bool.false_eq_true] at * <;>
    first | exact h0'.1 | exact h0'.2.1 | exact h0'.2.2
          | exact h1'.1 | exact h1'.2.1 | exact h1'.2.2
          | exact h2'.1 | exact h2'.2.1 | exact h2'.2.2

private def TrapHpHolds (p : Param5D) (id : HpId) (q : ℝ × ℝ) : Prop :=
  match id with
  | .h0  => q.1 - q.2 ≤ -p.h0
  | .h1  => -q.1 - q.2 ≤ -p.h0
  | .h2  => q.1 + q.2 ≤ p.h0 + qPlus
  | .h3  => -q.1 + q.2 ≤ p.h0 + qPlus
  | .h4  => q.1 - q.2 ≤ -p.h0
  | .h5  => -q.1 - q.2 ≤ -p.h0 - qPlus
  | .h6  => -153 * q.1 + 104 * q.2 ≤ -153 * p.x1 + 104 * p.h1
  | .h7  => -104 * q.1 - 153 * q.2 ≤ 185 - 104 * p.x1 - 153 * p.h1
  | .h8  => 104 * q.1 + 153 * q.2 ≤ 104 * p.x1 + 153 * p.h1
  | .h9  => -153 * q.1 + 104 * q.2 ≤ -153 * p.x1 + 104 * p.h1
  | .h10 => 153 * q.1 - 104 * q.2 ≤ 185 + 153 * p.x1 - 104 * p.h1
  | .h11 => 104 * q.1 + 153 * q.2 ≤ -185 + 104 * p.x1 + 153 * p.h1
  | .h12 => -104 * q.1 + 153 * q.2 ≤ -104 * p.x2 + 153 * p.h2
  | .h13 => -153 * q.1 - 104 * q.2 ≤ 185 - 153 * p.x2 - 104 * p.h2
  | .h14 => 153 * q.1 + 104 * q.2 ≤ 153 * p.x2 + 104 * p.h2
  | .h15 => -104 * q.1 + 153 * q.2 ≤ -104 * p.x2 + 153 * p.h2
  | .h16 => 104 * q.1 - 153 * q.2 ≤ 185 + 104 * p.x2 - 153 * p.h2
  | .h17 => 153 * q.1 + 104 * q.2 ≤ -185 + 153 * p.x2 + 104 * p.h2

private lemma trapPieceSet_imp_TrapHpHolds {p : Param5D} {sg : Sg} {idx : HpIdx} {q : ℝ × ℝ}
    (hq : q ∈ trapPieceSet p sg) :
    TrapHpHolds p (hpId sg idx) q := by
  rcases hq with ⟨⟨⟨_, h0'⟩, h1'⟩, h2'⟩
  cases idx <;> cases sg <;>
    simp only [hpId, TrapHpHolds, sgBit0, sgBit1, sgBit2, ↓reduceIte, Bool.false_eq_true] at * <;>
    first | exact h0'.1 | exact h0'.2.1 | exact h0'.2.2
          | exact h1'.1 | exact h1'.2.1 | exact h1'.2.2
          | exact h2'.1 | exact h2'.2.1 | exact h2'.2.2

/-! ### Exact Evaluation Soundness for `fatEval01`, `mkTrapMaxTbl`, and `mkTrapTbl` -/

private lemma fatEval01_spec {l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat}
    (hv : ValidBox l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) (id : HpId)
    {y0 y1 : Nat} (hy0 : y0 ≤ 128) (hy1 : y1 ≤ 128) :
    let r := fatEval01 (mkFatTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) id y0 y1
    ∃ m b : ℝ,
      ((r.2.1 : ℝ) - BX) / SC_X = m * ((y0 : ℝ) / 128) + b ∧
      ((r.2.2 : ℝ) - BX) / SC_X = m * ((y1 : ℝ) / 128) + b ∧
      (∀ q : ℝ × ℝ, FatHpHolds l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 id q →
        if r.1 then q.1 ≤ m * q.2 + b else m * q.2 + b ≤ q.1) := by
  rcases hv with ⟨hl0, hle0, hh0, hl1, hle1, hh1, hl2, hle2, hh2, hl3, hle3, hh3, hl4, hle4, hh4⟩
  cases id
  · refine ⟨1, -coordReal h0 - qPlus, ?_, ?_, fun q hq => by simp [fatEval01, FatHpHolds] at hq ⊢; linarith⟩
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal qPlus; ring
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal qPlus; ring
  · refine ⟨1, -coordReal l0, ?_, ?_, fun q hq => by simp [fatEval01, FatHpHolds] at hq ⊢; linarith⟩
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨-1, coordReal l0, ?_, ?_, fun q hq => by simp [fatEval01, FatHpHolds] at hq ⊢; linarith⟩
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨1, -coordReal h0 - qPlus, ?_, ?_, fun q hq => by simp [fatEval01, FatHpHolds] at hq ⊢; linarith⟩
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal qPlus; ring
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal qPlus; ring
  · refine ⟨-1, coordReal h0 + qPlus, ?_, ?_, fun q hq => by simp [fatEval01, FatHpHolds] at hq ⊢; linarith⟩
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal qPlus; ring
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal qPlus; ring
  · refine ⟨-1, coordReal l0, ?_, ?_, fun q hq => by simp [fatEval01, FatHpHolds] at hq ⊢; linarith⟩
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨(104 : ℝ) / 153, (185 + 153 * coordReal h1 - 104 * coordReal l2) / 153,
      ?_, ?_, fun q hq => by simp [fatEval01, FatHpHolds] at hq ⊢; linarith⟩
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨(104 : ℝ) / 153, (153 * coordReal l1 - 104 * coordReal h2) / 153,
      ?_, ?_, fun q hq => by simp [fatEval01, FatHpHolds] at hq ⊢; linarith⟩
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨-(153 : ℝ) / 104, (104 * coordReal h1 + 153 * coordReal h2) / 104,
      ?_, ?_, fun q hq => by simp [fatEval01, FatHpHolds] at hq ⊢; linarith⟩
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨(104 : ℝ) / 153, (185 + 153 * coordReal h1 - 104 * coordReal l2) / 153,
      ?_, ?_, fun q hq => by simp [fatEval01, FatHpHolds] at hq ⊢; linarith⟩
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨-(153 : ℝ) / 104, (104 * coordReal l1 + 153 * coordReal l2 - 185) / 104,
      ?_, ?_, fun q hq => by simp [fatEval01, FatHpHolds] at hq ⊢; linarith⟩
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨-(153 : ℝ) / 104, (104 * coordReal h1 + 153 * coordReal h2) / 104,
      ?_, ?_, fun q hq => by simp [fatEval01, FatHpHolds] at hq ⊢; linarith⟩
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨(153 : ℝ) / 104, (185 + 104 * coordReal h3 - 153 * coordReal l4) / 104,
      ?_, ?_, fun q hq => by simp [fatEval01, FatHpHolds] at hq ⊢; linarith⟩
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨(153 : ℝ) / 104, (104 * coordReal l3 - 153 * coordReal h4) / 104,
      ?_, ?_, fun q hq => by simp [fatEval01, FatHpHolds] at hq ⊢; linarith⟩
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨-(104 : ℝ) / 153, (153 * coordReal h3 + 104 * coordReal h4) / 153,
      ?_, ?_, fun q hq => by simp [fatEval01, FatHpHolds] at hq ⊢; linarith⟩
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨(153 : ℝ) / 104, (185 + 104 * coordReal h3 - 153 * coordReal l4) / 104,
      ?_, ?_, fun q hq => by simp [fatEval01, FatHpHolds] at hq ⊢; linarith⟩
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨-(104 : ℝ) / 153, (153 * coordReal l3 + 104 * coordReal l4 - 185) / 153,
      ?_, ?_, fun q hq => by simp [fatEval01, FatHpHolds] at hq ⊢; linarith⟩
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨-(104 : ℝ) / 153, (153 * coordReal h3 + 104 * coordReal h4) / 153,
      ?_, ?_, fun q hq => by simp [fatEval01, FatHpHolds] at hq ⊢; linarith⟩
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [fatEval01, mkFatTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring

private lemma trapMaxEval01_spec {l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat} {p : Param5D}
    (hv : ValidBox l0 l1 l2 l3 l4 h0 h1 h2 h3 h4)
    (hp : InBox l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 p) (id : HpId)
    {y0 y1 : Nat} (hy0 : y0 ≤ 128) (hy1 : y1 ≤ 128) :
    let r := trapEval01 (mkTrapMaxTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) id y0 y1
    ∃ m b : ℝ,
      ((r.2.1 : ℝ) - BX) / SC_X = m * ((y0 : ℝ) / 128) + b ∧
      ((r.2.2 : ℝ) - BX) / SC_X = m * ((y1 : ℝ) / 128) + b ∧
      (∀ q : ℝ × ℝ, TrapHpHolds p id q →
        if r.1 then q.1 ≤ m * q.2 + b else m * q.2 + b ≤ q.1) := by
  rcases hv with ⟨hl0, hle0, hh0, hl1, hle1, hh1, hl2, hle2, hh2, hl3, hle3, hh3, hl4, hle4, hh4⟩
  rcases hp with ⟨⟨p0l, p0u⟩, ⟨p1l, p1u⟩, ⟨p2l, p2u⟩, ⟨p3l, p3u⟩, ⟨p4l, p4u⟩⟩
  cases id
  · refine ⟨1, -coordReal l0, ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨-1, coordReal l0, ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨-1, coordReal h0 + qPlus, ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal qPlus; ring
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal qPlus; ring
  · refine ⟨1, -coordReal h0 - qPlus, ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal qPlus; ring
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal qPlus; ring
  · refine ⟨1, -coordReal l0, ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨-1, coordReal l0 + qPlus, ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal qPlus; ring
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal qPlus; ring
  · refine ⟨(104 : ℝ) / 153, (153 * coordReal l1 - 104 * coordReal h2) / 153,
      ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨-(153 : ℝ) / 104, (104 * coordReal l1 + 153 * coordReal l2 - 185) / 104,
      ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨-(153 : ℝ) / 104, (104 * coordReal h1 + 153 * coordReal h2) / 104,
      ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨(104 : ℝ) / 153, (153 * coordReal l1 - 104 * coordReal h2) / 153,
      ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨(104 : ℝ) / 153, (185 + 153 * coordReal h1 - 104 * coordReal l2) / 153,
      ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨-(153 : ℝ) / 104, (104 * coordReal h1 + 153 * coordReal h2 - 185) / 104,
      ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨(153 : ℝ) / 104, (104 * coordReal l3 - 153 * coordReal h4) / 104,
      ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨-(104 : ℝ) / 153, (153 * coordReal l3 + 104 * coordReal l4 - 185) / 153,
      ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨-(104 : ℝ) / 153, (153 * coordReal h3 + 104 * coordReal h4) / 153,
      ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨(153 : ℝ) / 104, (104 * coordReal l3 - 153 * coordReal h4) / 104,
      ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨(153 : ℝ) / 104, (185 + 104 * coordReal h3 - 153 * coordReal l4) / 104,
      ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨-(104 : ℝ) / 153, (153 * coordReal h3 + 104 * coordReal h4 - 185) / 153,
      ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapMaxTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring

private noncomputable def gxShift (id : HpId) (dp0 dp1 dp2 dp3 dp4 : ℝ) : ℝ :=
  let (g0, g1, g2, g3, g4) := gx5 id
  (((g0 : ℝ) - 20000) * dp0 + ((g1 : ℝ) - 20000) * dp1 +
   ((g2 : ℝ) - 30000) * dp2 + ((g3 : ℝ) - 20000) * dp3 +
   ((g4 : ℝ) - 30000) * dp4) / 15912

private lemma trapCenterEval01_spec {p0 p1 p2 p3 p4 : Nat} {p : Param5D}
    (hp0 : 431604 ≤ p0 ∧ p0 ≤ 589824)
    (hp1 : 245760 ≤ p1 ∧ p1 ≤ 675840)
    (hp2 : 524288 ≤ p2 ∧ p2 ≤ 778240)
    (hp3 : 372736 ≤ p3 ∧ p3 ≤ 802816)
    (hp4 : 524288 ≤ p4 ∧ p4 ≤ 778240)
    (id : HpId) {y0 y1 : Nat} (hy0 : y0 ≤ 128) (hy1 : y1 ≤ 128) :
    let r := trapEval01 (mkTrapTbl p0 p1 p2 p3 p4) id y0 y1
    let dp0 := p.h0 - coordReal p0
    let dp1 := p.x1 - coordReal p1
    let dp2 := p.h1 - coordReal p2
    let dp3 := p.x2 - coordReal p3
    let dp4 := p.h2 - coordReal p4
    ∃ m b : ℝ,
      ((r.2.1 : ℝ) - BX) / SC_X = m * ((y0 : ℝ) / 128) + b ∧
      ((r.2.2 : ℝ) - BX) / SC_X = m * ((y1 : ℝ) / 128) + b ∧
      (∀ q : ℝ × ℝ, TrapHpHolds p id q →
        let sh := gxShift id dp0 dp1 dp2 dp3 dp4
        if r.1 then q.1 ≤ m * q.2 + b + sh else m * q.2 + b + sh ≤ q.1) := by
  cases id
  · refine ⟨1, -coordReal p0, ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds, gxShift, gx5] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨-1, coordReal p0, ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds, gxShift, gx5] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨-1, coordReal p0 + qPlus, ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds, gxShift, gx5] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal qPlus; ring
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal qPlus; ring
  · refine ⟨1, -coordReal p0 - qPlus, ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds, gxShift, gx5] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal qPlus; ring
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal qPlus; ring
  · refine ⟨1, -coordReal p0, ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds, gxShift, gx5] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨-1, coordReal p0 + qPlus, ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds, gxShift, gx5] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal qPlus; ring
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal qPlus; ring
  · refine ⟨(104 : ℝ) / 153, (153 * coordReal p1 - 104 * coordReal p2) / 153,
      ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds, gxShift, gx5] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨-(153 : ℝ) / 104, (104 * coordReal p1 + 153 * coordReal p2 - 185) / 104,
      ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds, gxShift, gx5] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨-(153 : ℝ) / 104, (104 * coordReal p1 + 153 * coordReal p2) / 104,
      ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds, gxShift, gx5] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨(104 : ℝ) / 153, (153 * coordReal p1 - 104 * coordReal p2) / 153,
      ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds, gxShift, gx5] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨(104 : ℝ) / 153, (185 + 153 * coordReal p1 - 104 * coordReal p2) / 153,
      ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds, gxShift, gx5] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨-(153 : ℝ) / 104, (104 * coordReal p1 + 153 * coordReal p2 - 185) / 104,
      ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds, gxShift, gx5] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨(153 : ℝ) / 104, (104 * coordReal p3 - 153 * coordReal p4) / 104,
      ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds, gxShift, gx5] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨-(104 : ℝ) / 153, (153 * coordReal p3 + 104 * coordReal p4 - 185) / 153,
      ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds, gxShift, gx5] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨-(104 : ℝ) / 153, (153 * coordReal p3 + 104 * coordReal p4) / 153,
      ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds, gxShift, gx5] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨(153 : ℝ) / 104, (104 * coordReal p3 - 153 * coordReal p4) / 104,
      ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds, gxShift, gx5] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨(153 : ℝ) / 104, (185 + 104 * coordReal p3 - 153 * coordReal p4) / 104,
      ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds, gxShift, gx5] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_add_sub (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
  · refine ⟨-(104 : ℝ) / 153, (153 * coordReal p3 + 104 * coordReal p4 - 185) / 153,
      ?_, ?_, fun q hq => by simp [trapEval01, TrapHpHolds, gxShift, gx5] at hq ⊢; linarith⟩
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring
    · dsimp only [trapEval01, mkTrapTbl]; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      rw [cast_sub_sub (by unfold BX; omega) (by unfold BX; omega)]
      push_cast; unfold BX SC_X coordReal; ring

/-! ### `DisjointFat` Checker Soundness -/

private lemma checkFatSlabsE_sound {l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat}
    (hv : ValidBox l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) (sg : Sg) :
    ∀ (slabs : List SlabE) (curY acc : Nat),
      curY ≤ 128 →
      checkFatSlabsE (mkFatTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) sg curY acc slabs < FAIL →
      acc ≤ checkFatSlabsE (mkFatTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) sg curY acc slabs ∧
      volume (fatPieceSet l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 sg ∩
        (Set.univ ×ˢ Set.Icc ((curY : ℝ) / 128) 1)) ≤
        ENNReal.ofReal
          (((checkFatSlabsE (mkFatTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) sg curY acc slabs - acc : Nat) : ℝ) / SC_A) := by
  intro slabs
  induction slabs with
  | nil =>
    intro curY acc hcur hlt
    simp only [checkFatSlabsE] at hlt ⊢
    by_cases h128 : Nat.beq curY 128 = true
    · simp only [h128, ↓reduceIte] at hlt ⊢
      have hcur_eq : curY = 128 := Nat.eq_of_beq_eq_true h128
      subst hcur_eq
      refine ⟨le_rfl, ?_⟩
      have hsub : fatPieceSet l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 sg ∩
          (Set.univ ×ˢ Set.Icc ((128 : ℝ) / 128) 1) ⊆ (Set.univ : Set ℝ) ×ˢ ({(1 : ℝ)} : Set ℝ) := by
        rintro ⟨x, y⟩ ⟨_, _, hy0, hy1⟩
        exact ⟨trivial, le_antisymm hy1 (by norm_num at hy0; exact hy0)⟩
      have hvol0 : volume ((Set.univ : Set ℝ) ×ˢ ({(1 : ℝ)} : Set ℝ)) = 0 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
      exact le_trans (measure_mono hsub) (by rw [hvol0]; exact zero_le)
    · simp only [h128, Bool.false_eq_true, ↓reduceIte] at hlt
      omega
  | cons sl rest ih =>
    intro curY acc hcur hlt
    simp only [checkFatSlabsE] at hlt ⊢
    set y0 := Nat.mod sl.yq 256
    set y1 := Nat.mod (Nat.div sl.yq 256) 256
    by_cases hcond : (!(Nat.beq y0 curY) || Nat.ble y1 y0 || !(Nat.ble y1 128)) = true
    · simp only [hcond, ↓reduceIte] at hlt; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
    have hy0_eq : y0 = curY := by
      have : Nat.beq y0 curY = true := by
        cases h : Nat.beq y0 curY
        · simp [h] at hcond
        · rfl
      exact Nat.eq_of_beq_eq_true this
    have hy0_lt_y1 : y0 < y1 := by
      have : Nat.ble y1 y0 = false := by
        cases h : Nat.ble y1 y0
        · rfl
        · simp [h] at hcond
      exact nat_lt_of_ble_false this
    have hy1_le : y1 ≤ 128 := by
      have : Nat.ble y1 128 = true := by
        cases h : Nat.ble y1 128
        · simp [h] at hcond
        · rfl
      exact Nat.le_of_ble_eq_true this
    have hy0_le : y0 ≤ 128 := le_trans hy0_lt_y1.le hy1_le
    set rL := fatEval01 (mkFatTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) (hpId sg sl.li) y0 y1
    set rR := fatEval01 (mkFatTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) (hpId sg sl.ri) y0 y1
    by_cases hlr : (rL.1 || !rR.1) = true
    · simp only [hlr, ↓reduceIte] at hlt; omega
    simp only [hlr, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
    have hrL_f : rL.1 = false := by cases h : rL.1 <;> simp [h] at hlr ⊢
    have hrR_t : rR.1 = true := by cases h : rR.1 <;> simp [h] at hlr ⊢
    obtain ⟨mL, bL, hL0, hL1, hLsub⟩ := fatEval01_spec hv (hpId sg sl.li) hy0_le hy1_le
    obtain ⟨mR, bR, hR0, hR1, hRsub⟩ := fatEval01_spec hv (hpId sg sl.ri) hy0_le hy1_le
    have hLsub' : ∀ q ∈ fatPieceSet l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 sg, mL * q.2 + bL ≤ q.1 := by
      intro q hq
      have := hLsub q (fatPieceSet_imp_FatHpHolds (idx := sl.li) hq)
      simpa [rL, hrL_f] using this
    have hRsub' : ∀ q ∈ fatPieceSet l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 sg, q.1 ≤ mR * q.2 + bR := by
      intro q hq
      have := hRsub q (fatPieceSet_imp_FatHpHolds (idx := sl.ri) hq)
      simpa [rR, hrR_t] using this
    have hsplit_set :
        fatPieceSet l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 sg ∩ (Set.univ ×ˢ Set.Icc ((curY : ℝ) / 128) 1) ⊆
        (fatPieceSet l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 sg ∩
          (Set.univ ×ˢ Set.Icc ((y0 : ℝ) / 128) ((y1 : ℝ) / 128))) ∪
        (fatPieceSet l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 sg ∩
          (Set.univ ×ˢ Set.Icc ((y1 : ℝ) / 128) 1)) := by
      rintro q ⟨hq, _, hya, hyb⟩
      rw [← hy0_eq] at hya
      rcases le_total q.2 ((y1 : ℝ) / 128) with h | h
      · exact Or.inl ⟨hq, trivial, hya, h⟩
      · exact Or.inr ⟨hq, trivial, h, hyb⟩
    cases hsk : sl.sk
    · -- empty slab
      simp only [hsk] at hlt ⊢
      by_cases hemp : (Nat.ble rR.2.1 rL.2.1 && Nat.ble rR.2.2 rL.2.2) = true
      · simp only [hemp, ↓reduceIte] at hlt ⊢
        have hle0 : rR.2.1 ≤ rL.2.1 := Nat.le_of_ble_eq_true (Bool.and_eq_true _ _ |>.mp hemp).1
        have hle1 : rR.2.2 ≤ rL.2.2 := Nat.le_of_ble_eq_true (Bool.and_eq_true _ _ |>.mp hemp).2
        have h0_le : mR * ((y0 : ℝ) / 128) + bR ≤ mL * ((y0 : ℝ) / 128) + bL := by
          rw [← hR0, ← hL0]
          exact div_le_div_of_nonneg_right (sub_le_sub_right (Nat.cast_le.mpr hle0) _) SC_X_pos.le
        have h1_le : mR * ((y1 : ℝ) / 128) + bR ≤ mL * ((y1 : ℝ) / 128) + bL := by
          rw [← hR1, ← hL1]
          exact div_le_div_of_nonneg_right (sub_le_sub_right (Nat.cast_le.mpr hle1) _) SC_X_pos.le
        have hv0 := volume_slab_empty
          (A := fatPieceSet l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 sg)
          (by have : (y0 : ℝ) ≤ (y1 : ℝ) := Nat.cast_le.mpr hy0_lt_y1.le; linarith)
          h0_le h1_le (fun q hq _ => ⟨hLsub' q hq, hRsub' q hq⟩)
        obtain ⟨hacc, hvrest⟩ := ih y1 acc hy1_le hlt
        refine ⟨hacc, ?_⟩
        calc volume (fatPieceSet l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 sg ∩
              (Set.univ ×ˢ Set.Icc ((curY : ℝ) / 128) 1))
            ≤ volume _ + volume _ := le_trans (measure_mono hsplit_set) (measure_union_le _ _)
          _ ≤ ENNReal.ofReal 0 + ENNReal.ofReal _ := add_le_add hv0 hvrest
          _ = ENNReal.ofReal _ := by simp
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hlt; omega
    all_goals
      simp only [hsk] at hlt ⊢
      set a := Nat.mul (Nat.add (Nat.sub rR.2.1 rL.2.1) (Nat.sub rR.2.2 rL.2.2)) (Nat.sub y1 y0)
      obtain ⟨hacc, hvrest⟩ := ih y1 (Nat.add acc a) hy1_le hlt
      have hacc_le : acc ≤ checkFatSlabsE (mkFatTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) sg y1 (Nat.add acc a) rest :=
        le_trans (Nat.le_add_right acc a) hacc
      refine ⟨hacc_le, ?_⟩
      have hw0 : ((mR * ((y0 : ℝ) / 128) + bR) - (mL * ((y0 : ℝ) / 128) + bL)) ≤
          ((Nat.sub rR.2.1 rL.2.1 : Nat) : ℝ) / SC_X := by
        rw [← hR0, ← hL0, show ((rR.2.1 : ℝ) - BX) / SC_X - ((rL.2.1 : ℝ) - BX) / SC_X =
          ((rR.2.1 : ℝ) - (rL.2.1 : ℝ)) / SC_X by ring]
        rw [nat_sub_eq]; exact div_le_div_of_nonneg_right (nat_sub_cast_ge rR.2.1 rL.2.1) SC_X_pos.le
      have hw1 : ((mR * ((y1 : ℝ) / 128) + bR) - (mL * ((y1 : ℝ) / 128) + bL)) ≤
          ((Nat.sub rR.2.2 rL.2.2 : Nat) : ℝ) / SC_X := by
        rw [← hR1, ← hL1, show ((rR.2.2 : ℝ) - BX) / SC_X - ((rL.2.2 : ℝ) - BX) / SC_X =
          ((rR.2.2 : ℝ) - (rL.2.2 : ℝ)) / SC_X by ring]
        rw [nat_sub_eq]; exact div_le_div_of_nonneg_right (nat_sub_cast_ge rR.2.2 rL.2.2) SC_X_pos.le
      have hvs := volume_slab_const_le
        (A := fatPieceSet l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 sg)
        (by have : (y0 : ℝ) ≤ (y1 : ℝ) := Nat.cast_le.mpr hy0_lt_y1.le; linarith)
        (div_nonneg (Nat.cast_nonneg _) SC_X_pos.le)
        (div_nonneg (Nat.cast_nonneg _) SC_X_pos.le) hw0 hw1
        (fun q hq _ => ⟨hLsub' q hq, hRsub' q hq⟩)
      have ha_eq : ((((Nat.sub rR.2.1 rL.2.1 : Nat) : ℝ) / SC_X +
          ((Nat.sub rR.2.2 rL.2.2 : Nat) : ℝ) / SC_X) / 2) *
          ((y1 : ℝ) / 128 - (y0 : ℝ) / 128) = (a : ℝ) / SC_A := by
        dsimp only [a]
        simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hy0_lt_y1.le, SC_A_eq]
        have hne : SC_X ≠ 0 := SC_X_pos.ne'
        field_simp [hne]
      rw [ha_eq] at hvs
      have hsum_eq : (a : ℝ) / SC_A +
          (((checkFatSlabsE (mkFatTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) sg y1 (Nat.add acc a) rest -
            Nat.add acc a : Nat) : ℝ) / SC_A) =
          (((checkFatSlabsE (mkFatTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) sg y1 (Nat.add acc a) rest -
            acc : Nat) : ℝ) / SC_A) := by
        have hacc1 : Nat.add acc a ≤
            checkFatSlabsE (mkFatTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) sg y1 (Nat.add acc a) rest := hacc
        have hnat : a + (checkFatSlabsE (mkFatTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) sg y1 (Nat.add acc a) rest -
            Nat.add acc a) =
            checkFatSlabsE (mkFatTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) sg y1 (Nat.add acc a) rest - acc := by
          rw [nat_add_eq] at hacc1 ⊢; omega
        rw [← add_div, ← Nat.cast_add, hnat]
      calc volume (fatPieceSet l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 sg ∩
            (Set.univ ×ˢ Set.Icc ((curY : ℝ) / 128) 1))
          ≤ volume _ + volume _ := le_trans (measure_mono hsplit_set) (measure_union_le _ _)
        _ ≤ ENNReal.ofReal ((a : ℝ) / SC_A) + ENNReal.ofReal _ := add_le_add hvs hvrest
        _ = ENNReal.ofReal _ := by
            rw [← ENNReal.ofReal_add (div_nonneg (Nat.cast_nonneg _) SC_A_pos.le)
              (div_nonneg (Nat.cast_nonneg _) SC_A_pos.le), hsum_eq]

private lemma checkFatPiecesE_sound {l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat}
    (hv : ValidBox l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) :
    ∀ (sgs : List Sg) (ps : List (List SlabE)) (acc : Nat),
      checkFatPiecesE (mkFatTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) acc sgs ps < FAIL →
      acc ≤ checkFatPiecesE (mkFatTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) acc sgs ps ∧
      volume (⋃ sg ∈ sgs, fatPieceSet l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 sg) ≤
        ENNReal.ofReal
          (((checkFatPiecesE (mkFatTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) acc sgs ps - acc : Nat) : ℝ) / SC_A) := by
  intro sgs
  induction sgs with
  | nil =>
    intro ps acc hlt
    cases ps with
    | nil =>
      simp only [checkFatPiecesE, List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty, measure_empty]
      exact ⟨le_rfl, zero_le⟩
    | cons _ _ =>
      simp only [checkFatPiecesE] at hlt; omega
  | cons sg sgs ih =>
    intro ps acc hlt
    cases ps with
    | nil =>
      simp only [checkFatPiecesE] at hlt; omega
    | cons sls rest =>
      simp only [checkFatPiecesE] at hlt ⊢
      set acc' := checkFatSlabsE (mkFatTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) sg 0 acc sls
      by_cases hfail : Nat.ble FAIL acc' = true
      · simp only [hfail, ↓reduceIte] at hlt; omega
      simp only [hfail, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
      have hacc'_lt : acc' < FAIL := nat_lt_of_ble_false (Bool.eq_false_iff.mpr hfail)
      obtain ⟨hacc1, hv1⟩ := checkFatSlabsE_sound hv sg sls 0 acc (by omega) hacc'_lt
      obtain ⟨hacc2, hv2⟩ := ih rest acc' hlt
      have hpiece_eq : fatPieceSet l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 sg =
          fatPieceSet l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 sg ∩ (Set.univ ×ˢ Set.Icc ((0 : Nat) / (128 : ℝ)) 1) := by
        ext q; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Icc,
          Nat.cast_zero, zero_div, iff_self_and]
        exact fun hq => hq.1.1.1
      rw [← hpiece_eq] at hv1
      have hunion : (⋃ s ∈ sg :: sgs, fatPieceSet l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 s) =
          fatPieceSet l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 sg ∪
          (⋃ s ∈ sgs, fatPieceSet l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 s) := by
        ext q; simp
      have hsum : (((acc' - acc : Nat) : ℝ) / SC_A) +
          (((checkFatPiecesE (mkFatTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) acc' sgs rest - acc' : Nat) : ℝ) / SC_A) =
          (((checkFatPiecesE (mkFatTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) acc' sgs rest - acc : Nat) : ℝ) / SC_A) := by
        have hnat : (acc' - acc) + (checkFatPiecesE (mkFatTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) acc' sgs rest - acc') =
            checkFatPiecesE (mkFatTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) acc' sgs rest - acc := by omega
        rw [← add_div, ← Nat.cast_add, hnat]
      refine ⟨le_trans hacc1 hacc2, ?_⟩
      rw [hunion]
      calc volume (fatPieceSet l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 sg ∪ _)
          ≤ volume (fatPieceSet l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 sg) + volume _ := measure_union_le _ _
        _ ≤ ENNReal.ofReal (((acc' - acc : Nat) : ℝ) / SC_A) + ENNReal.ofReal _ := add_le_add hv1 hv2
        _ = ENNReal.ofReal _ := by rw [← ENNReal.ofReal_add (div_nonneg (Nat.cast_nonneg _) SC_A_pos.le) (div_nonneg (Nat.cast_nonneg _) SC_A_pos.le), hsum]

/-! ### `TrapQ (cm = 7)` Checker Soundness -/

/-- Proof-side accumulator state for `TrapQ` slab induction. -/
private structure QState where
  c : Nat
  g0 : Nat
  g1 : Nat
  g2 : Nat
  g3 : Nat
  g4 : Nat

/-- Signed real linear-form state evaluated at box displacement `dp = p - p_center`. -/
private noncomputable def stateVal (st : QState) (dp0 dp1 dp2 dp3 dp4 : ℝ) : ℝ :=
  ((st.c : ℝ) +
    ((st.g0 : ℝ) - BG) * (65536 * dp0) +
    ((st.g1 : ℝ) - BG) * (65536 * dp1) +
    ((st.g2 : ℝ) - BG) * (65536 * dp2) +
    ((st.g3 : ℝ) - BG) * (65536 * dp3) +
    ((st.g4 : ℝ) - BG) * (65536 * dp4)) / SC_A

/-- Invariant guaranteeing `st.g_d` stays safely bounded near `BG = 10^15` (zero `Nat.sub` underflow). -/
private def StateSafe (usedDy : Nat) (st : QState) : Prop :=
  usedDy ≤ 1024 ∧
  (BG - 15000000 * usedDy ≤ st.g0 ∧ st.g0 ≤ BG + 15000000 * usedDy) ∧
  (BG - 15000000 * usedDy ≤ st.g1 ∧ st.g1 ≤ BG + 15000000 * usedDy) ∧
  (BG - 15000000 * usedDy ≤ st.g2 ∧ st.g2 ≤ BG + 15000000 * usedDy) ∧
  (BG - 15000000 * usedDy ≤ st.g3 ∧ st.g3 ≤ BG + 15000000 * usedDy) ∧
  (BG - 15000000 * usedDy ≤ st.g4 ∧ st.g4 ≤ BG + 15000000 * usedDy)

private lemma gx5_bounds (id : HpId) :
    let (g0, g1, g2, g3, g4) := gx5 id
    g0 ≤ 40000 ∧ g1 ≤ 40000 ∧ g2 ≤ 55000 ∧ g3 ≤ 40000 ∧ g4 ≤ 45000 := by
  cases id <;> simp [gx5]

private lemma mul_dy_bound {dy g : Nat} (hg : g ≤ 55000) :
    Nat.mul (Nat.mul 256 dy) g ≤ 15000000 * dy := by
  simp only [nat_mul_eq]
  calc 256 * dy * g = (256 * g) * dy := by ring
    _ ≤ 15000000 * dy := Nat.mul_le_mul_right dy (by omega)

private lemma checkTrapSlabsE_sound {l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat} {p : Param5D}
    (hv : ValidBox l0 l1 l2 l3 l4 h0 h1 h2 h3 h4)
    (hp : InBox l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 p) (sg : Sg) :
    let p0 := Nat.add l0 (Nat.div (Nat.sub h0 l0) 2)
    let p1 := Nat.add l1 (Nat.div (Nat.sub h1 l1) 2)
    let p2 := Nat.add l2 (Nat.div (Nat.sub h2 l2) 2)
    let p3 := Nat.add l3 (Nat.div (Nat.sub h3 l3) 2)
    let p4 := Nat.add l4 (Nat.div (Nat.sub h4 l4) 2)
    let ctx : QCtx := {
      tc := mkTrapTbl p0 p1 p2 p3 p4,
      tm := mkTrapMaxTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4,
      r0 := Nat.div (Nat.add (Nat.sub h0 l0) 1) 2,
      r1 := Nat.div (Nat.add (Nat.sub h1 l1) 1) 2,
      r2 := Nat.div (Nat.add (Nat.sub h2 l2) 1) 2,
      r3 := Nat.div (Nat.add (Nat.sub h3 l3) 1) 2,
      r4 := Nat.div (Nat.add (Nat.sub h4 l4) 1) 2
    }
    let dp0 := p.h0 - coordReal p0
    let dp1 := p.x1 - coordReal p1
    let dp2 := p.h1 - coordReal p2
    let dp3 := p.x2 - coordReal p3
    let dp4 := p.h2 - coordReal p4
    ∀ (slabs : List SlabE) (curY usedDy : Nat) (st : QState)
      (k : Nat → Nat → Nat → Nat → Nat → Nat → Bool),
      curY ≤ 128 →
      usedDy + (128 - curY) ≤ 1024 →
      StateSafe usedDy st →
      checkTrapSlabsE ctx sg curY st.c st.g0 st.g1 st.g2 st.g3 st.g4 k slabs = true →
      ∃ res : QState,
        k res.c res.g0 res.g1 res.g2 res.g3 res.g4 = true ∧
        StateSafe (usedDy + (128 - curY)) res ∧
        0 ≤ stateVal res dp0 dp1 dp2 dp3 dp4 - stateVal st dp0 dp1 dp2 dp3 dp4 ∧
        volume (trapPieceSet p sg ∩ (Set.univ ×ˢ Set.Icc ((curY : ℝ) / 128) 1)) ≤
          ENNReal.ofReal (stateVal res dp0 dp1 dp2 dp3 dp4 - stateVal st dp0 dp1 dp2 dp3 dp4) := by
  intro p0 p1 p2 p3 p4 ctx dp0 dp1 dp2 dp3 dp4 slabs
  have hv' := hv
  rcases hv' with ⟨hl0, hle0, hh0, hl1, hle1, hh1, hl2, hle2, hh2, hl3, hle3, hh3, hl4, hle4, hh4⟩
  have hp0_bnd : 431604 ≤ p0 ∧ p0 ≤ 589824 := by dsimp [p0]; simp only [nat_div_eq]; omega
  have hp1_bnd : 245760 ≤ p1 ∧ p1 ≤ 675840 := by dsimp [p1]; simp only [nat_div_eq]; omega
  have hp2_bnd : 524288 ≤ p2 ∧ p2 ≤ 778240 := by dsimp [p2]; simp only [nat_div_eq]; omega
  have hp3_bnd : 372736 ≤ p3 ∧ p3 ≤ 802816 := by dsimp [p3]; simp only [nat_div_eq]; omega
  have hp4_bnd : 524288 ≤ p4 ∧ p4 ≤ 778240 := by dsimp [p4]; simp only [nat_div_eq]; omega
  have hdp_rad : |dp0| ≤ (ctx.r0 : ℝ) / 65536 ∧ |dp1| ≤ (ctx.r1 : ℝ) / 65536 ∧
      |dp2| ≤ (ctx.r2 : ℝ) / 65536 ∧ |dp3| ≤ (ctx.r3 : ℝ) / 65536 ∧
      |dp4| ≤ (ctx.r4 : ℝ) / 65536 := by
    rcases hp with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩⟩
    have mk_abs : ∀ {lo hi : Nat} {x : ℝ}, lo ≤ hi → coordReal lo ≤ x → x ≤ coordReal hi →
        |x - coordReal (Nat.add lo (Nat.div (Nat.sub hi lo) 2))| ≤
          ((Nat.div (Nat.add (Nat.sub hi lo) 1) 2 : Nat) : ℝ) / 65536 := by
      intro lo hi x hle hx1 hx2
      set mid := Nat.add lo (Nat.div (Nat.sub hi lo) 2)
      set rad := Nat.div (Nat.add (Nat.sub hi lo) 1) 2
      have hlo_m : mid - rad ≤ lo := by dsimp [mid, rad]; simp only [nat_div_eq]; omega
      have hhi_m : hi ≤ mid + rad := by dsimp [mid, rad]; simp only [nat_div_eq]; omega
      have hm_le : lo ≤ mid := by dsimp [mid]; simp only [nat_div_eq]; omega
      have h1 : ((mid : ℝ) - (rad : ℝ)) ≤ (lo : ℝ) := by
        have : (mid : ℝ) ≤ (lo : ℝ) + (rad : ℝ) := by exact_mod_cast (show mid ≤ lo + rad by omega)
        linarith
      have h2 : (hi : ℝ) ≤ (mid : ℝ) + (rad : ℝ) := by exact_mod_cast hhi_m
      unfold coordReal at hx1 hx2 ⊢
      rw [abs_le]
      constructor <;> linarith
    exact ⟨mk_abs hle0 a0 b0, mk_abs hle1 a1 b1, mk_abs hle2 a2 b2, mk_abs hle3 a3 b3, mk_abs hle4 a4 b4⟩
  induction slabs with
  | nil =>
    intro curY usedDy st k hcur hdy_le hsafe hlt
    simp only [checkTrapSlabsE] at hlt
    by_cases h128 : Nat.beq curY 128 = true
    · simp only [h128, ↓reduceIte] at hlt
      have hcur_eq : curY = 128 := Nat.eq_of_beq_eq_true h128
      subst hcur_eq
      refine ⟨st, hlt, by simpa using hsafe, by linarith, ?_⟩
      have hsub : trapPieceSet p sg ∩ (Set.univ ×ˢ Set.Icc ((128 : ℝ) / 128) 1) ⊆
          (Set.univ : Set ℝ) ×ˢ ({(1 : ℝ)} : Set ℝ) := by
        rintro ⟨x, y⟩ ⟨_, _, hy0, hy1⟩
        exact ⟨trivial, le_antisymm hy1 (by norm_num at hy0; exact hy0)⟩
      have hvol0 : volume ((Set.univ : Set ℝ) ×ˢ ({(1 : ℝ)} : Set ℝ)) = 0 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
      exact le_trans (measure_mono hsub) (by rw [hvol0]; exact zero_le)
    · simp only [h128, Bool.false_eq_true, ↓reduceIte] at hlt
  | cons sl rest ih =>
    intro curY usedDy st k hcur hdy_le hsafe hlt
    simp only [checkTrapSlabsE] at hlt
    set y0 := Nat.mod sl.yq 256
    set p_div := Nat.div sl.yq 256
    set y1 := Nat.mod p_div 256
    set qInt := Nat.div p_div 256
    by_cases hcond : (!(Nat.beq y0 curY) || Nat.ble y1 y0 || !(Nat.ble y1 128)) = true
    · simp only [hcond, ↓reduceIte] at hlt; exact absurd hlt (by decide)
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hlt
    have hy0_eq : y0 = curY := by
      have : Nat.beq y0 curY = true := by cases h : Nat.beq y0 curY <;> simp [h] at hcond ⊢
      exact Nat.eq_of_beq_eq_true this
    have hy0_lt_y1 : y0 < y1 := by
      have : Nat.ble y1 y0 = false := by cases h : Nat.ble y1 y0 <;> simp [h] at hcond ⊢
      exact nat_lt_of_ble_false this
    have hy1_le : y1 ≤ 128 := by
      have : Nat.ble y1 128 = true := by cases h : Nat.ble y1 128 <;> simp [h] at hcond ⊢
      exact Nat.le_of_ble_eq_true this
    have hy0_le : y0 ≤ 128 := le_trans hy0_lt_y1.le hy1_le
    set idL := hpId sg sl.li
    set idR := hpId sg sl.ri
    set dy := Nat.sub y1 y0
    have hsplit_set :
        trapPieceSet p sg ∩ (Set.univ ×ˢ Set.Icc ((curY : ℝ) / 128) 1) ⊆
        (trapPieceSet p sg ∩ (Set.univ ×ˢ Set.Icc ((y0 : ℝ) / 128) ((y1 : ℝ) / 128))) ∪
        (trapPieceSet p sg ∩ (Set.univ ×ˢ Set.Icc ((y1 : ℝ) / 128) 1)) := by
      rintro q ⟨hq, _, hya, hyb⟩
      rw [← hy0_eq] at hya
      rcases le_total q.2 ((y1 : ℝ) / 128) with h | h
      · exact Or.inl ⟨hq, trivial, hya, h⟩
      · exact Or.inr ⟨hq, trivial, h, hyb⟩
    have hsafe_mono : StateSafe (usedDy + dy) st := by
      rcases hsafe with ⟨hu, g0s, g1s, g2s, g3s, g4s⟩
      refine ⟨by dsimp [dy]; omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
        exact ⟨by omega, by omega⟩
    have hused_eq : (usedDy + dy) + (128 - y1) = usedDy + (128 - curY) := by dsimp [dy]; omega
    cases hsk : sl.sk
    · -- empty slab
      simp only [hsk] at hlt
      set rL := trapEval01 ctx.tm idL y0 y1
      set rR := trapEval01 ctx.tm idR y0 y1
      by_cases hlr : (rL.1 || !rR.1) = true
      · simp only [hlr, ↓reduceIte] at hlt; exact absurd hlt (by decide)
      simp only [hlr, Bool.false_eq_true, ↓reduceIte] at hlt
      have hrL_f : rL.1 = false := by cases h : rL.1 <;> simp [h] at hlr ⊢
      have hrR_t : rR.1 = true := by cases h : rR.1 <;> simp [h] at hlr ⊢
      by_cases hemp : (Nat.ble rR.2.1 rL.2.1 && Nat.ble rR.2.2 rL.2.2) = true
      · simp only [hemp, ↓reduceIte] at hlt
        obtain ⟨mL, bL, hL0, hL1, hLsub⟩ := trapMaxEval01_spec hv hp idL hy0_le hy1_le
        obtain ⟨mR, bR, hR0, hR1, hRsub⟩ := trapMaxEval01_spec hv hp idR hy0_le hy1_le
        have hle0 : rR.2.1 ≤ rL.2.1 := Nat.le_of_ble_eq_true (Bool.and_eq_true _ _ |>.mp hemp).1
        have hle1 : rR.2.2 ≤ rL.2.2 := Nat.le_of_ble_eq_true (Bool.and_eq_true _ _ |>.mp hemp).2
        have h0_le : mR * ((y0 : ℝ) / 128) + bR ≤ mL * ((y0 : ℝ) / 128) + bL := by
          rw [← hR0, ← hL0]
          exact div_le_div_of_nonneg_right (sub_le_sub_right (Nat.cast_le.mpr hle0) _) SC_X_pos.le
        have h1_le : mR * ((y1 : ℝ) / 128) + bR ≤ mL * ((y1 : ℝ) / 128) + bL := by
          rw [← hR1, ← hL1]
          exact div_le_div_of_nonneg_right (sub_le_sub_right (Nat.cast_le.mpr hle1) _) SC_X_pos.le
        have hv0 := volume_slab_empty (A := trapPieceSet p sg)
          (by have : (y0 : ℝ) ≤ (y1 : ℝ) := Nat.cast_le.mpr hy0_lt_y1.le; linarith)
          h0_le h1_le (fun q hq _ =>
            ⟨by have := hLsub q (trapPieceSet_imp_TrapHpHolds (idx := sl.li) hq); simp only [show (trapEval01 (mkTrapMaxTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) idL y0 y1).1 = false from hrL_f, Bool.false_eq_true, ↓reduceIte] at this; exact this,
             by have := hRsub q (trapPieceSet_imp_TrapHpHolds (idx := sl.ri) hq); simp only [show (trapEval01 (mkTrapMaxTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) idR y0 y1).1 = true from hrR_t, ↓reduceIte] at this; exact this⟩)
        obtain ⟨res, hk_res, hs_res, hnn_res, hv_rest⟩ := ih y1 (usedDy + dy) st k hy1_le (by omega) hsafe_mono hlt
        rw [hused_eq] at hs_res
        refine ⟨res, hk_res, hs_res, hnn_res, ?_⟩
        calc volume (trapPieceSet p sg ∩ (Set.univ ×ˢ Set.Icc ((curY : ℝ) / 128) 1))
            ≤ volume _ + volume _ := le_trans (measure_mono hsplit_set) (measure_union_le _ _)
          _ ≤ ENNReal.ofReal 0 + ENNReal.ofReal _ := add_le_add hv0 hv_rest
          _ = ENNReal.ofReal _ := by simp
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hlt
    · -- fat slab inside trap
      simp only [hsk] at hlt
      set rL := trapEval01 ctx.tm idL y0 y1
      set rR := trapEval01 ctx.tm idR y0 y1
      by_cases hlr : (rL.1 || !rR.1) = true
      · simp only [hlr, ↓reduceIte] at hlt; exact absurd hlt (by decide)
      simp only [hlr, Bool.false_eq_true, ↓reduceIte] at hlt
      have hrL_f : rL.1 = false := by cases h : rL.1 <;> simp [h] at hlr ⊢
      have hrR_t : rR.1 = true := by cases h : rR.1 <;> simp [h] at hlr ⊢
      obtain ⟨mL, bL, hL0, hL1, hLsub⟩ := trapMaxEval01_spec hv hp idL hy0_le hy1_le
      obtain ⟨mR, bR, hR0, hR1, hRsub⟩ := trapMaxEval01_spec hv hp idR hy0_le hy1_le
      set a := Nat.mul (Nat.add (Nat.sub rR.2.1 rL.2.1) (Nat.sub rR.2.2 rL.2.2)) dy
      set st' : QState := { st with c := Nat.add st.c a }
      have hw0 : ((mR * ((y0 : ℝ) / 128) + bR) - (mL * ((y0 : ℝ) / 128) + bL)) ≤
          ((Nat.sub rR.2.1 rL.2.1 : Nat) : ℝ) / SC_X := by
        rw [← hR0, ← hL0, show ((rR.2.1 : ℝ) - BX) / SC_X - ((rL.2.1 : ℝ) - BX) / SC_X =
          ((rR.2.1 : ℝ) - (rL.2.1 : ℝ)) / SC_X by ring]
        rw [nat_sub_eq]; exact div_le_div_of_nonneg_right (nat_sub_cast_ge rR.2.1 rL.2.1) SC_X_pos.le
      have hw1 : ((mR * ((y1 : ℝ) / 128) + bR) - (mL * ((y1 : ℝ) / 128) + bL)) ≤
          ((Nat.sub rR.2.2 rL.2.2 : Nat) : ℝ) / SC_X := by
        rw [← hR1, ← hL1, show ((rR.2.2 : ℝ) - BX) / SC_X - ((rL.2.2 : ℝ) - BX) / SC_X =
          ((rR.2.2 : ℝ) - (rL.2.2 : ℝ)) / SC_X by ring]
        rw [nat_sub_eq]; exact div_le_div_of_nonneg_right (nat_sub_cast_ge rR.2.2 rL.2.2) SC_X_pos.le
      have hvs := volume_slab_const_le (A := trapPieceSet p sg)
        (by have : (y0 : ℝ) ≤ (y1 : ℝ) := Nat.cast_le.mpr hy0_lt_y1.le; linarith)
        (div_nonneg (Nat.cast_nonneg _) SC_X_pos.le)
        (div_nonneg (Nat.cast_nonneg _) SC_X_pos.le) hw0 hw1
        (fun q hq _ =>
          ⟨by have := hLsub q (trapPieceSet_imp_TrapHpHolds (idx := sl.li) hq); simp only [show (trapEval01 (mkTrapMaxTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) idL y0 y1).1 = false from hrL_f, Bool.false_eq_true, ↓reduceIte] at this; exact this,
           by have := hRsub q (trapPieceSet_imp_TrapHpHolds (idx := sl.ri) hq); simp only [show (trapEval01 (mkTrapMaxTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) idR y0 y1).1 = true from hrR_t, ↓reduceIte] at this; exact this⟩)
      have ha_eq : ((((Nat.sub rR.2.1 rL.2.1 : Nat) : ℝ) / SC_X +
          ((Nat.sub rR.2.2 rL.2.2 : Nat) : ℝ) / SC_X) / 2) *
          ((y1 : ℝ) / 128 - (y0 : ℝ) / 128) = (a : ℝ) / SC_A := by
        dsimp only [a, dy]
        simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hy0_lt_y1.le, SC_A_eq]
        have hne : SC_X ≠ 0 := SC_X_pos.ne'
        field_simp [hne]
      rw [ha_eq] at hvs
      have hdiff_st : stateVal st' dp0 dp1 dp2 dp3 dp4 - stateVal st dp0 dp1 dp2 dp3 dp4 = (a : ℝ) / SC_A := by
        dsimp only [stateVal, st']; rw [nat_add_eq, Nat.cast_add]; ring
      have hsafe' : StateSafe (usedDy + dy) st' := hsafe_mono
      obtain ⟨res, hk_res, hs_res, hnn_res, hv_rest⟩ := ih y1 (usedDy + dy) st' k hy1_le (by omega) hsafe' hlt
      rw [hused_eq] at hs_res
      have ha_nn : (0 : ℝ) ≤ (a : ℝ) / SC_A := div_nonneg (Nat.cast_nonneg _) SC_A_pos.le
      refine ⟨res, hk_res, hs_res, by linarith only [hnn_res, hdiff_st, ha_nn], ?_⟩
      calc volume (trapPieceSet p sg ∩ (Set.univ ×ˢ Set.Icc ((curY : ℝ) / 128) 1))
          ≤ volume _ + volume _ := le_trans (measure_mono hsplit_set) (measure_union_le _ _)
        _ ≤ ENNReal.ofReal ((a : ℝ) / SC_A) + ENNReal.ofReal _ := add_le_add hvs hv_rest
        _ = ENNReal.ofReal _ := by
            rw [← ENNReal.ofReal_add ha_nn hnn_res]
            congr 1; linarith only [hdiff_st]
    · -- trq (elementary trapezoid quadratic) slab
      simp only [hsk] at hlt
      set rL := trapEval01 ctx.tc idL y0 y1
      set rR := trapEval01 ctx.tc idR y0 y1
      by_cases hlr : (rL.1 || !rR.1) = true
      · simp only [hlr, ↓reduceIte] at hlt; exact absurd hlt (by decide)
      simp only [hlr, Bool.false_eq_true, ↓reduceIte] at hlt
      have hrL_f : rL.1 = false := by cases h : rL.1 <;> simp [h] at hlr ⊢
      have hrR_t : rR.1 = true := by cases h : rR.1 <;> simp [h] at hlr ⊢
      set a0 := Nat.mul (Nat.add (Nat.sub rR.2.1 rL.2.1) (Nat.sub rR.2.2 rL.2.2)) dy
      by_cases ha0_z : Nat.beq a0 0 = true
      · simp only [ha0_z, ↓reduceIte] at hlt; exact absurd hlt (by decide)
      simp only [ha0_z, Bool.false_eq_true, ↓reduceIte] at hlt
      have ha0_pos : 0 < a0 := Nat.pos_of_ne_zero (fun h => by simp [h] at ha0_z)
      set gl := gx5 idL
      set gr := gx5 idR
      set gabsW := Nat.mul 128
        (Nat.add (Nat.mul (natDiffAbs gr.1 gl.1) ctx.r0)
        (Nat.add (Nat.mul (natDiffAbs gr.2.1 gl.2.1) ctx.r1)
        (Nat.add (Nat.mul (natDiffAbs gr.2.2.1 gl.2.2.1) ctx.r2)
        (Nat.add (Nat.mul (natDiffAbs gr.2.2.2.1 gl.2.2.2.1) ctx.r3)
                 (Nat.mul (natDiffAbs gr.2.2.2.2 gl.2.2.2.2) ctx.r4)))))
      set gabsA := Nat.mul 2 (Nat.mul gabsW dy)
      set quadOk := (Nat.ble (Nat.add rL.2.1 gabsW) rR.2.1 && Nat.ble (Nat.add rL.2.2 gabsW) rR.2.2) ||
                    Nat.ble (Nat.mul gabsA gabsA) (Nat.mul 4 (Nat.mul a0 qInt))
      by_cases hqok : (!quadOk) = true
      · simp only [hqok, ↓reduceIte] at hlt; exact absurd hlt (by decide)
      simp only [hqok, Bool.false_eq_true, ↓reduceIte] at hlt
      have hquad : quadOk = true := by cases h : quadOk <;> simp [h] at hqok ⊢
      set m := Nat.mul 256 dy
      set st' : QState := {
        c  := Nat.add st.c (Nat.add a0 qInt),
        g0 := Nat.sub (Nat.add st.g0 (Nat.mul m gr.1)) (Nat.mul m gl.1),
        g1 := Nat.sub (Nat.add st.g1 (Nat.mul m gr.2.1)) (Nat.mul m gl.2.1),
        g2 := Nat.sub (Nat.add st.g2 (Nat.mul m gr.2.2.1)) (Nat.mul m gl.2.2.1),
        g3 := Nat.sub (Nat.add st.g3 (Nat.mul m gr.2.2.2.1)) (Nat.mul m gl.2.2.2.1),
        g4 := Nat.sub (Nat.add st.g4 (Nat.mul m gr.2.2.2.2)) (Nat.mul m gl.2.2.2.2)
      }
      -- Verify StateSafe (usedDy + dy) st' (zero Nat.sub underflow in g0..g4)
      have hgl_b : gl.1 ≤ 40000 ∧ gl.2.1 ≤ 40000 ∧ gl.2.2.1 ≤ 55000 ∧ gl.2.2.2.1 ≤ 40000 ∧ gl.2.2.2.2 ≤ 45000 :=
        gx5_bounds idL
      have hgr_b : gr.1 ≤ 40000 ∧ gr.2.1 ≤ 40000 ∧ gr.2.2.1 ≤ 55000 ∧ gr.2.2.2.1 ≤ 40000 ∧ gr.2.2.2.2 ≤ 45000 :=
        gx5_bounds idR
      have hm_l0 : Nat.mul m gl.1 ≤ 15000000 * dy := mul_dy_bound (by omega : gl.1 ≤ 55000)
      have hm_l1 : Nat.mul m gl.2.1 ≤ 15000000 * dy := mul_dy_bound (by omega : gl.2.1 ≤ 55000)
      have hm_l2 : Nat.mul m gl.2.2.1 ≤ 15000000 * dy := mul_dy_bound (by omega : gl.2.2.1 ≤ 55000)
      have hm_l3 : Nat.mul m gl.2.2.2.1 ≤ 15000000 * dy := mul_dy_bound (by omega : gl.2.2.2.1 ≤ 55000)
      have hm_l4 : Nat.mul m gl.2.2.2.2 ≤ 15000000 * dy := mul_dy_bound (by omega : gl.2.2.2.2 ≤ 55000)
      have hm_r0 : Nat.mul m gr.1 ≤ 15000000 * dy := mul_dy_bound (by omega : gr.1 ≤ 55000)
      have hm_r1 : Nat.mul m gr.2.1 ≤ 15000000 * dy := mul_dy_bound (by omega : gr.2.1 ≤ 55000)
      have hm_r2 : Nat.mul m gr.2.2.1 ≤ 15000000 * dy := mul_dy_bound (by omega : gr.2.2.1 ≤ 55000)
      have hm_r3 : Nat.mul m gr.2.2.2.1 ≤ 15000000 * dy := mul_dy_bound (by omega : gr.2.2.2.1 ≤ 55000)
      have hm_r4 : Nat.mul m gr.2.2.2.2 ≤ 15000000 * dy := mul_dy_bound (by omega : gr.2.2.2.2 ≤ 55000)
      have hsafe' : StateSafe (usedDy + dy) st' := by
        rcases hsafe with ⟨hu, g0s, g1s, g2s, g3s, g4s⟩
        refine ⟨by dsimp [dy]; omega, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [st']; simp only [nat_add_eq, nat_sub_eq]; unfold BG at *; omega
        · dsimp only [st']; simp only [nat_add_eq, nat_sub_eq]; unfold BG at *; omega
        · dsimp only [st']; simp only [nat_add_eq, nat_sub_eq]; unfold BG at *; omega
        · dsimp only [st']; simp only [nat_add_eq, nat_sub_eq]; unfold BG at *; omega
        · dsimp only [st']; simp only [nat_add_eq, nat_sub_eq]; unfold BG at *; omega
      -- Compute exact δ and prove |δ| ≤ gabsW / SC_X
      obtain ⟨mL, bL, hL0, hL1, hLsub⟩ := trapCenterEval01_spec hp0_bnd hp1_bnd hp2_bnd hp3_bnd hp4_bnd idL hy0_le hy1_le
      obtain ⟨mR, bR, hR0, hR1, hRsub⟩ := trapCenterEval01_spec hp0_bnd hp1_bnd hp2_bnd hp3_bnd hp4_bnd idR hy0_le hy1_le
      set shL := gxShift idL dp0 dp1 dp2 dp3 dp4
      set shR := gxShift idR dp0 dp1 dp2 dp3 dp4
      set δ : ℝ := shR - shL
      have hδ_eq : δ =
          (((gr.1 : ℝ) - (gl.1 : ℝ)) * dp0 +
           ((gr.2.1 : ℝ) - (gl.2.1 : ℝ)) * dp1 +
           ((gr.2.2.1 : ℝ) - (gl.2.2.1 : ℝ)) * dp2 +
           ((gr.2.2.2.1 : ℝ) - (gl.2.2.2.1 : ℝ)) * dp3 +
           ((gr.2.2.2.2 : ℝ) - (gl.2.2.2.2 : ℝ)) * dp4) / 15912 := by
        dsimp only [δ, shR, shL, gxShift, gr, gl]; ring
      have hδ_abs : |δ| ≤ (gabsW : ℝ) / SC_X := by
        rw [hδ_eq]
        have htri :
            |(((gr.1 : ℝ) - (gl.1 : ℝ)) * dp0 +
              ((gr.2.1 : ℝ) - (gl.2.1 : ℝ)) * dp1 +
              ((gr.2.2.1 : ℝ) - (gl.2.2.1 : ℝ)) * dp2 +
              ((gr.2.2.2.1 : ℝ) - (gl.2.2.2.1 : ℝ)) * dp3 +
              ((gr.2.2.2.2 : ℝ) - (gl.2.2.2.2 : ℝ)) * dp4)| ≤
            |(gr.1 : ℝ) - (gl.1 : ℝ)| * |dp0| +
            |(gr.2.1 : ℝ) - (gl.2.1 : ℝ)| * |dp1| +
            |(gr.2.2.1 : ℝ) - (gl.2.2.1 : ℝ)| * |dp2| +
            |(gr.2.2.2.1 : ℝ) - (gl.2.2.2.1 : ℝ)| * |dp3| +
            |(gr.2.2.2.2 : ℝ) - (gl.2.2.2.2 : ℝ)| * |dp4| := by
          have t1 := abs_add_le
            (((gr.1 : ℝ) - (gl.1 : ℝ)) * dp0 + ((gr.2.1 : ℝ) - (gl.2.1 : ℝ)) * dp1 +
             ((gr.2.2.1 : ℝ) - (gl.2.2.1 : ℝ)) * dp2 + ((gr.2.2.2.1 : ℝ) - (gl.2.2.2.1 : ℝ)) * dp3)
            (((gr.2.2.2.2 : ℝ) - (gl.2.2.2.2 : ℝ)) * dp4)
          have t2 := abs_add_le
            (((gr.1 : ℝ) - (gl.1 : ℝ)) * dp0 + ((gr.2.1 : ℝ) - (gl.2.1 : ℝ)) * dp1 +
             ((gr.2.2.1 : ℝ) - (gl.2.2.1 : ℝ)) * dp2)
            (((gr.2.2.2.1 : ℝ) - (gl.2.2.2.1 : ℝ)) * dp3)
          have t3 := abs_add_le
            (((gr.1 : ℝ) - (gl.1 : ℝ)) * dp0 + ((gr.2.1 : ℝ) - (gl.2.1 : ℝ)) * dp1)
            (((gr.2.2.1 : ℝ) - (gl.2.2.1 : ℝ)) * dp2)
          have t4 := abs_add_le
            (((gr.1 : ℝ) - (gl.1 : ℝ)) * dp0)
            (((gr.2.1 : ℝ) - (gl.2.1 : ℝ)) * dp1)
          simp only [abs_mul] at t1 t2 t3 t4
          linarith
        have hstep :
            |(gr.1 : ℝ) - (gl.1 : ℝ)| * |dp0| +
            |(gr.2.1 : ℝ) - (gl.2.1 : ℝ)| * |dp1| +
            |(gr.2.2.1 : ℝ) - (gl.2.2.1 : ℝ)| * |dp2| +
            |(gr.2.2.2.1 : ℝ) - (gl.2.2.2.1 : ℝ)| * |dp3| +
            |(gr.2.2.2.2 : ℝ) - (gl.2.2.2.2 : ℝ)| * |dp4| ≤
            |(gr.1 : ℝ) - (gl.1 : ℝ)| * ((ctx.r0 : ℝ) / 65536) +
            |(gr.2.1 : ℝ) - (gl.2.1 : ℝ)| * ((ctx.r1 : ℝ) / 65536) +
            |(gr.2.2.1 : ℝ) - (gl.2.2.1 : ℝ)| * ((ctx.r2 : ℝ) / 65536) +
            |(gr.2.2.2.1 : ℝ) - (gl.2.2.2.1 : ℝ)| * ((ctx.r3 : ℝ) / 65536) +
            |(gr.2.2.2.2 : ℝ) - (gl.2.2.2.2 : ℝ)| * ((ctx.r4 : ℝ) / 65536) := by
          gcongr
          · exact hdp_rad.1
          · exact hdp_rad.2.1
          · exact hdp_rad.2.2.1
          · exact hdp_rad.2.2.2.1
          · exact hdp_rad.2.2.2.2
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 15912)]
        refine le_trans (div_le_div_of_nonneg_right (le_trans htri hstep) (by norm_num)) (le_of_eq ?_)
        dsimp only [gabsW]
        simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, natDiffAbs_cast]
        unfold SC_X; ring
      -- Compute exact stateVal difference for this trq slab
      have hdiff_st : stateVal st' dp0 dp1 dp2 dp3 dp4 - stateVal st dp0 dp1 dp2 dp3 dp4 =
          ((a0 : ℝ) + (qInt : ℝ)) / SC_A + δ * ((y1 : ℝ) / 128 - (y0 : ℝ) / 128) := by
        rcases hsafe with ⟨hu, g0s, g1s, g2s, g3s, g4s⟩
        dsimp only [stateVal, st']
        simp only [nat_add_eq]
        rw [Nat.cast_add, Nat.cast_add]
        have hg0 : ((Nat.sub (st.g0 + Nat.mul m gr.1) (Nat.mul m gl.1) : Nat) : ℝ) =
            (st.g0 : ℝ) + (m : ℝ) * (gr.1 : ℝ) - (m : ℝ) * (gl.1 : ℝ) := by
          rw [nat_sub_eq, nat_sub_cast_eq (by unfold BG at *; omega)]
          simp only [nat_mul_eq]; push_cast; ring
        have hg1 : ((Nat.sub (st.g1 + Nat.mul m gr.2.1) (Nat.mul m gl.2.1) : Nat) : ℝ) =
            (st.g1 : ℝ) + (m : ℝ) * (gr.2.1 : ℝ) - (m : ℝ) * (gl.2.1 : ℝ) := by
          rw [nat_sub_eq, nat_sub_cast_eq (by unfold BG at *; omega)]
          simp only [nat_mul_eq]; push_cast; ring
        have hg2 : ((Nat.sub (st.g2 + Nat.mul m gr.2.2.1) (Nat.mul m gl.2.2.1) : Nat) : ℝ) =
            (st.g2 : ℝ) + (m : ℝ) * (gr.2.2.1 : ℝ) - (m : ℝ) * (gl.2.2.1 : ℝ) := by
          rw [nat_sub_eq, nat_sub_cast_eq (by unfold BG at *; omega)]
          simp only [nat_mul_eq]; push_cast; ring
        have hg3 : ((Nat.sub (st.g3 + Nat.mul m gr.2.2.2.1) (Nat.mul m gl.2.2.2.1) : Nat) : ℝ) =
            (st.g3 : ℝ) + (m : ℝ) * (gr.2.2.2.1 : ℝ) - (m : ℝ) * (gl.2.2.2.1 : ℝ) := by
          rw [nat_sub_eq, nat_sub_cast_eq (by unfold BG at *; omega)]
          simp only [nat_mul_eq]; push_cast; ring
        have hg4 : ((Nat.sub (st.g4 + Nat.mul m gr.2.2.2.2) (Nat.mul m gl.2.2.2.2) : Nat) : ℝ) =
            (st.g4 : ℝ) + (m : ℝ) * (gr.2.2.2.2 : ℝ) - (m : ℝ) * (gl.2.2.2.2 : ℝ) := by
          rw [nat_sub_eq, nat_sub_cast_eq (by unfold BG at *; omega)]
          simp only [nat_mul_eq]; push_cast; ring
        rw [hg0, hg1, hg2, hg3, hg4, hδ_eq]
        have hm_cast : (m : ℝ) = 256 * ((y1 : ℝ) - (y0 : ℝ)) := by
          dsimp only [m, dy]; simp only [nat_sub_eq, nat_mul_eq]
          rw [Nat.cast_mul, Nat.cast_sub hy0_lt_y1.le]; push_cast; ring
        rw [hm_cast]
        unfold SC_A; ring
      -- Bound slab volume using EITHER volume_trap_lin_le (branch 1) OR volume_trap_quad_le (branch 2)
      set w0 : ℝ := ((Nat.sub rR.2.1 rL.2.1 : Nat) : ℝ) / SC_X
      set w1 : ℝ := ((Nat.sub rR.2.2 rL.2.2 : Nat) : ℝ) / SC_X
      have hy_lt : (y0 : ℝ) / 128 < (y1 : ℝ) / 128 := by
        have : (y0 : ℝ) < (y1 : ℝ) := Nat.cast_lt.mpr hy0_lt_y1; linarith
      have hw0_b : (mR * ((y0 : ℝ) / 128) + (bR + shL)) - (mL * ((y0 : ℝ) / 128) + (bL + shL)) ≤ w0 := by
        have : (mR * ((y0 : ℝ) / 128) + (bR + shL)) - (mL * ((y0 : ℝ) / 128) + (bL + shL)) =
            ((rR.2.1 : ℝ) - (rL.2.1 : ℝ)) / SC_X := by
          change (mR * ((y0 : ℝ) / 128) + (bR + shL)) - (mL * ((y0 : ℝ) / 128) + (bL + shL)) =
            (((trapEval01 (mkTrapTbl p0 p1 p2 p3 p4) idR y0 y1).2.1 : ℝ) -
             ((trapEval01 (mkTrapTbl p0 p1 p2 p3 p4) idL y0 y1).2.1 : ℝ)) / SC_X
          rw [show (mR * ((y0 : ℝ) / 128) + (bR + shL)) - (mL * ((y0 : ℝ) / 128) + (bL + shL)) = (mR * ((y0 : ℝ) / 128) + bR) - (mL * ((y0 : ℝ) / 128) + bL) by ring, ← hR0, ← hL0]; ring
        rw [this]; dsimp only [w0]; rw [nat_sub_eq]
        exact div_le_div_of_nonneg_right (nat_sub_cast_ge rR.2.1 rL.2.1) SC_X_pos.le
      have hw1_b : (mR * ((y1 : ℝ) / 128) + (bR + shL)) - (mL * ((y1 : ℝ) / 128) + (bL + shL)) ≤ w1 := by
        have : (mR * ((y1 : ℝ) / 128) + (bR + shL)) - (mL * ((y1 : ℝ) / 128) + (bL + shL)) =
            ((rR.2.2 : ℝ) - (rL.2.2 : ℝ)) / SC_X := by
          change (mR * ((y1 : ℝ) / 128) + (bR + shL)) - (mL * ((y1 : ℝ) / 128) + (bL + shL)) =
            (((trapEval01 (mkTrapTbl p0 p1 p2 p3 p4) idR y0 y1).2.2 : ℝ) -
             ((trapEval01 (mkTrapTbl p0 p1 p2 p3 p4) idL y0 y1).2.2 : ℝ)) / SC_X
          rw [show (mR * ((y1 : ℝ) / 128) + (bR + shL)) - (mL * ((y1 : ℝ) / 128) + (bL + shL)) = (mR * ((y1 : ℝ) / 128) + bR) - (mL * ((y1 : ℝ) / 128) + bL) by ring, ← hR1, ← hL1]; ring
        rw [this]; dsimp only [w1]; rw [nat_sub_eq]
        exact div_le_div_of_nonneg_right (nat_sub_cast_ge rR.2.2 rL.2.2) SC_X_pos.le
      have hsub_slab : ∀ q ∈ trapPieceSet p sg, (y0 : ℝ) / 128 ≤ q.2 ∧ q.2 ≤ (y1 : ℝ) / 128 →
          mL * q.2 + (bL + shL) ≤ q.1 ∧ q.1 ≤ mR * q.2 + (bR + shL) + δ := by
        intro q hq _
        have hL := hLsub q (trapPieceSet_imp_TrapHpHolds (idx := sl.li) hq)
        have hR := hRsub q (trapPieceSet_imp_TrapHpHolds (idx := sl.ri) hq)
        simp only [show (trapEval01 (mkTrapTbl p0 p1 p2 p3 p4) idL y0 y1).1 = false from hrL_f,
          Bool.false_eq_true, ↓reduceIte] at hL
        simp only [show (trapEval01 (mkTrapTbl p0 p1 p2 p3 p4) idR y0 y1).1 = true from hrR_t,
          ↓reduceIte] at hR
        exact ⟨by dsimp only [shL]; linarith only [hL], by dsimp only [δ, shR, shL]; linarith only [hR]⟩
      have ha0_eq : ((w0 + w1) / 2) * ((y1 : ℝ) / 128 - (y0 : ℝ) / 128) = (a0 : ℝ) / SC_A := by
        dsimp only [w0, w1, a0, dy]
        simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hy0_lt_y1.le, SC_A_eq]
        have hne : SC_X ≠ 0 := SC_X_pos.ne'
        field_simp [hne]
      have hslab_step : 0 ≤ ((a0 : ℝ) + (qInt : ℝ)) / SC_A + δ * ((y1 : ℝ) / 128 - (y0 : ℝ) / 128) ∧
          volume (trapPieceSet p sg ∩ (Set.univ ×ˢ Set.Icc ((y0 : ℝ) / 128) ((y1 : ℝ) / 128))) ≤
            ENNReal.ofReal (((a0 : ℝ) + (qInt : ℝ)) / SC_A + δ * ((y1 : ℝ) / 128 - (y0 : ℝ) / 128)) := by
        rcases Bool.or_eq_true _ _ |>.mp hquad with hlin_ok | hquad_ok
        · -- Branch 1: l0v + gabsW ≤ r0v ∧ l1v + gabsW ≤ r1v
          have h0_ok : rL.2.1 + gabsW ≤ rR.2.1 :=
            Nat.le_of_ble_eq_true (Bool.and_eq_true _ _ |>.mp hlin_ok).1
          have h1_ok : rL.2.2 + gabsW ≤ rR.2.2 :=
            Nat.le_of_ble_eq_true (Bool.and_eq_true _ _ |>.mp hlin_ok).2
          have hw0_g : (gabsW : ℝ) / SC_X ≤ w0 := by
            dsimp only [w0]
            rw [nat_sub_eq, Nat.cast_sub (by omega : rL.2.1 ≤ rR.2.1)]
            have hr : (rL.2.1 : ℝ) + (gabsW : ℝ) ≤ (rR.2.1 : ℝ) := by exact_mod_cast h0_ok
            exact div_le_div_of_nonneg_right (by linarith only [hr]) SC_X_pos.le
          have hw1_g : (gabsW : ℝ) / SC_X ≤ w1 := by
            dsimp only [w1]
            rw [nat_sub_eq, Nat.cast_sub (by omega : rL.2.2 ≤ rR.2.2)]
            have hr : (rL.2.2 : ℝ) + (gabsW : ℝ) ≤ (rR.2.2 : ℝ) := by exact_mod_cast h1_ok
            exact div_le_div_of_nonneg_right (by linarith only [hr]) SC_X_pos.le
          have h0_nn : 0 ≤ w0 + δ := by have hna := neg_abs_le δ; linarith only [hw0_g, hδ_abs, hna]
          have h1_nn : 0 ≤ w1 + δ := by have hna := neg_abs_le δ; linarith only [hw1_g, hδ_abs, hna]
          have hvs := volume_trap_lin_le hy_lt.le h0_nn h1_nn hw0_b hw1_b hsub_slab
          rw [ha0_eq] at hvs
          have hq : 0 ≤ (qInt : ℝ) / SC_A := div_nonneg (Nat.cast_nonneg _) SC_A_pos.le
          have hnn : 0 ≤ ((a0 : ℝ) + (qInt : ℝ)) / SC_A + δ * ((y1 : ℝ) / 128 - (y0 : ℝ) / 128) := by
            have heq_lin : (a0 : ℝ) / SC_A + δ * ((y1 : ℝ) / 128 - (y0 : ℝ) / 128) =
                ((w0 + δ) + (w1 + δ)) / 2 * ((y1 : ℝ) / 128 - (y0 : ℝ) / 128) := by
              rw [← ha0_eq]; ring
            have hbase : 0 ≤ ((w0 + δ) + (w1 + δ)) / 2 * ((y1 : ℝ) / 128 - (y0 : ℝ) / 128) :=
              mul_nonneg (by linarith only [h0_nn, h1_nn]) (sub_nonneg.mpr hy_lt.le)
            rw [add_div]; linarith only [heq_lin, hbase, hq]
          refine ⟨hnn, le_trans hvs (ENNReal.ofReal_le_ofReal ?_)⟩
          rw [add_div]; linarith only [hq]
        · -- Branch 2: gabsA * gabsA ≤ 4 * a0 * qInt
          have hqa_nat : gabsA * gabsA ≤ 4 * (a0 * qInt) := Nat.le_of_ble_eq_true hquad_ok
          have ha0_real_pos : 0 < ((w0 + w1) / 2) * ((y1 : ℝ) / 128 - (y0 : ℝ) / 128) := by
            rw [ha0_eq]; exact div_pos (Nat.cast_pos.mpr ha0_pos) SC_A_pos
          have hhalf_pos : 0 < (w0 + w1) / 2 := by
            by_contra hle; push Not at hle
            have hmle : ((w0 + w1) / 2) * ((y1 : ℝ) / 128 - (y0 : ℝ) / 128) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg hle (sub_nonneg.mpr hy_lt.le)
            linarith only [ha0_real_pos, hmle]
          have hw0_nn : 0 ≤ w0 := div_nonneg (Nat.cast_nonneg _) SC_X_pos.le
          have hw1_nn : 0 ≤ w1 := div_nonneg (Nat.cast_nonneg _) SC_X_pos.le
          have hvs := volume_trap_quad_le hy_lt hw0_nn hw1_nn hhalf_pos hw0_b hw1_b hsub_slab
          rw [ha0_eq] at hvs
          have hδdy_le : |δ * ((y1 : ℝ) / 128 - (y0 : ℝ) / 128)| ≤ (gabsA : ℝ) / SC_A := by
            rw [abs_mul, abs_of_pos (sub_pos.mpr hy_lt)]
            have h1 := mul_le_mul_of_nonneg_right hδ_abs (sub_nonneg.mpr hy_lt.le)
            refine le_trans h1 (le_of_eq ?_)
            dsimp only [gabsA, dy]
            simp only [nat_sub_eq, nat_mul_eq]
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hy0_lt_y1.le, SC_A_eq]
            have hne : SC_X ≠ 0 := SC_X_pos.ne'
            push_cast; field_simp [hne]
          have hsq_le : (δ * ((y1 : ℝ) / 128 - (y0 : ℝ) / 128)) ^ 2 / (4 * ((a0 : ℝ) / SC_A)) ≤
              (qInt : ℝ) / SC_A := by
            have ha0_rpos : (0 : ℝ) < (a0 : ℝ) / SC_A := div_pos (Nat.cast_pos.mpr ha0_pos) SC_A_pos
            rw [div_le_iff₀ (by linarith only [ha0_rpos] : 0 < 4 * ((a0 : ℝ) / SC_A))]
            have hsq1 : (δ * ((y1 : ℝ) / 128 - (y0 : ℝ) / 128)) ^ 2 ≤ ((gabsA : ℝ) / SC_A) ^ 2 := by
              rw [← sq_abs (δ * ((y1 : ℝ) / 128 - (y0 : ℝ) / 128))]
              exact pow_le_pow_left₀ (abs_nonneg _) hδdy_le 2
            have hqa_r : ((gabsA : ℝ) * (gabsA : ℝ)) ≤ 4 * ((a0 : ℝ) * (qInt : ℝ)) := by
              exact_mod_cast hqa_nat
            have hsq2 : ((gabsA : ℝ) / SC_A) ^ 2 ≤ (qInt : ℝ) / SC_A * (4 * ((a0 : ℝ) / SC_A)) := by
              have hl : ((gabsA : ℝ) / SC_A) ^ 2 = (gabsA : ℝ) * (gabsA : ℝ) / SC_A ^ 2 := by ring
              have hr : (qInt : ℝ) / SC_A * (4 * ((a0 : ℝ) / SC_A)) =
                  (4 * ((a0 : ℝ) * (qInt : ℝ))) / SC_A ^ 2 := by ring
              rw [hl, hr]
              exact div_le_div_of_nonneg_right hqa_r (sq_nonneg SC_A)
            exact le_trans hsq1 hsq2
          have hnn_quad : 0 ≤ (a0 : ℝ) / SC_A + δ * ((y1 : ℝ) / 128 - (y0 : ℝ) / 128) +
              (δ * ((y1 : ℝ) / 128 - (y0 : ℝ) / 128)) ^ 2 / (4 * ((a0 : ℝ) / SC_A)) := by
            set A := (a0 : ℝ) / SC_A
            set D := δ * ((y1 : ℝ) / 128 - (y0 : ℝ) / 128)
            have hAp : 0 < A := div_pos (Nat.cast_pos.mpr ha0_pos) SC_A_pos
            have heq_q : A + D + D ^ 2 / (4 * A) = (2 * A + D) ^ 2 / (4 * A) := by
              field_simp [hAp.ne']; ring
            rw [heq_q]; exact div_nonneg (sq_nonneg _) (by linarith only [hAp])
          refine ⟨by rw [add_div]; linarith only [hnn_quad, hsq_le], le_trans hvs (ENNReal.ofReal_le_ofReal ?_)⟩
          rw [add_div]; linarith only [hsq_le]
      obtain ⟨res, hk_res, hs_res, hnn_res, hv_rest⟩ := ih y1 (usedDy + dy) st' k hy1_le (by omega) hsafe' hlt
      rw [hused_eq] at hs_res
      refine ⟨res, hk_res, hs_res, by linarith only [hslab_step.1, hnn_res, hdiff_st], ?_⟩
      calc volume (trapPieceSet p sg ∩ (Set.univ ×ˢ Set.Icc ((curY : ℝ) / 128) 1))
          ≤ volume _ + volume _ := le_trans (measure_mono hsplit_set) (measure_union_le _ _)
        _ ≤ ENNReal.ofReal _ + ENNReal.ofReal _ := add_le_add hslab_step.2 hv_rest
        _ = ENNReal.ofReal _ := by
            rw [← ENNReal.ofReal_add hslab_step.1 hnn_res]
            congr 1; linarith only [hdiff_st]

private lemma checkTrapPiecesE_sound {l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat} {p : Param5D}
    (hv : ValidBox l0 l1 l2 l3 l4 h0 h1 h2 h3 h4)
    (hp : InBox l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 p) :
    let p0 := Nat.add l0 (Nat.div (Nat.sub h0 l0) 2)
    let p1 := Nat.add l1 (Nat.div (Nat.sub h1 l1) 2)
    let p2 := Nat.add l2 (Nat.div (Nat.sub h2 l2) 2)
    let p3 := Nat.add l3 (Nat.div (Nat.sub h3 l3) 2)
    let p4 := Nat.add l4 (Nat.div (Nat.sub h4 l4) 2)
    let ctx : QCtx := {
      tc := mkTrapTbl p0 p1 p2 p3 p4,
      tm := mkTrapMaxTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4,
      r0 := Nat.div (Nat.add (Nat.sub h0 l0) 1) 2,
      r1 := Nat.div (Nat.add (Nat.sub h1 l1) 1) 2,
      r2 := Nat.div (Nat.add (Nat.sub h2 l2) 1) 2,
      r3 := Nat.div (Nat.add (Nat.sub h3 l3) 1) 2,
      r4 := Nat.div (Nat.add (Nat.sub h4 l4) 1) 2
    }
    let dp0 := p.h0 - coordReal p0
    let dp1 := p.x1 - coordReal p1
    let dp2 := p.h1 - coordReal p2
    let dp3 := p.x2 - coordReal p3
    let dp4 := p.h2 - coordReal p4
    ∀ (sgs : List Sg) (ps : List (List SlabE)) (usedDy : Nat) (st : QState),
      usedDy + 128 * sgs.length ≤ 1024 →
      StateSafe usedDy st →
      checkTrapPiecesE ctx st.c st.g0 st.g1 st.g2 st.g3 st.g4 sgs ps = true →
      ∃ res : QState,
        Nat.add res.c
          (Nat.add (Nat.mul (natDiffAbs res.g0 BG) ctx.r0)
          (Nat.add (Nat.mul (natDiffAbs res.g1 BG) ctx.r1)
          (Nat.add (Nat.mul (natDiffAbs res.g2 BG) ctx.r2)
          (Nat.add (Nat.mul (natDiffAbs res.g3 BG) ctx.r3)
                   (Nat.mul (natDiffAbs res.g4 BG) ctx.r4))))) ≤ T_SCALED ∧
        0 ≤ stateVal res dp0 dp1 dp2 dp3 dp4 - stateVal st dp0 dp1 dp2 dp3 dp4 ∧
        volume (⋃ sg ∈ sgs, trapPieceSet p sg) ≤
          ENNReal.ofReal (stateVal res dp0 dp1 dp2 dp3 dp4 - stateVal st dp0 dp1 dp2 dp3 dp4) := by
  intro p0 p1 p2 p3 p4 ctx dp0 dp1 dp2 dp3 dp4 sgs
  induction sgs with
  | nil =>
    intro ps usedDy st _ _ hok
    cases ps with
    | nil =>
      simp only [checkTrapPiecesE] at hok
      refine ⟨st, Nat.le_of_ble_eq_true hok, by linarith, ?_⟩
      simp only [List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty, measure_empty]
      exact zero_le
    | cons _ _ =>
      simp only [checkTrapPiecesE] at hok; exact absurd hok (by decide)
  | cons sg sgs ih =>
    intro ps usedDy st hdy_le hsafe hok
    cases ps with
    | nil =>
      simp only [checkTrapPiecesE] at hok; exact absurd hok (by decide)
    | cons sls rest =>
      simp only [checkTrapPiecesE] at hok
      have hlen : (sg :: sgs).length = sgs.length + 1 := rfl
      obtain ⟨st', hok', hs', hnn1, hv1⟩ :=
        checkTrapSlabsE_sound hv hp sg sls 0 usedDy st
          (fun c' g0' g1' g2' g3' g4' => checkTrapPiecesE ctx c' g0' g1' g2' g3' g4' sgs rest)
          (by omega) (by omega) hsafe hok
      obtain ⟨res, hub, hnn2, hv2⟩ :=
        ih rest (usedDy + 128) st' (by omega) (by simpa only [Nat.sub_zero] using hs') hok'
      have hpiece_eq : trapPieceSet p sg =
          trapPieceSet p sg ∩ (Set.univ ×ˢ Set.Icc ((0 : Nat) / (128 : ℝ)) 1) := by
        ext q; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Icc,
          Nat.cast_zero, zero_div, iff_self_and]
        exact fun hq => hq.1.1.1
      rw [← hpiece_eq] at hv1
      have hunion : (⋃ s ∈ sg :: sgs, trapPieceSet p s) =
          trapPieceSet p sg ∪ (⋃ s ∈ sgs, trapPieceSet p s) := by ext q; simp
      refine ⟨res, hub, by linarith, ?_⟩
      rw [hunion]
      calc volume (trapPieceSet p sg ∪ _)
          ≤ volume (trapPieceSet p sg) + volume _ := measure_union_le _ _
        _ ≤ ENNReal.ofReal _ + ENNReal.ofReal _ := add_le_add hv1 hv2
        _ = ENNReal.ofReal _ := by rw [← ENNReal.ofReal_add hnn1 hnn2]; congr 1; linarith

/-! ### Leaf & Binary-Split Tree Soundness -/

theorem checkLeafBox_sound {k : LeafK} {l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat}
    {pieces : List (List SlabE)} {p : Param5D}
    (hv : ValidBox l0 l1 l2 l3 l4 h0 h1 h2 h3 h4)
    (hok : checkLeafBox k l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 pieces = true)
    (hp : InBox l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 p)
    (hsym : p.x1 + p.x2 ≤ 0) :
    volume (Region5D p) ≤ ENNReal.ofReal ((178 : ℝ) / 100) := by
  cases k
  · -- .symm: l1 + l3 ≥ 1048577 contradicts p.x1 + p.x2 ≤ 0
    simp only [checkLeafBox] at hok
    have hge : 1048577 ≤ l1 + l3 := Nat.le_of_ble_eq_true hok
    rcases hp with ⟨_, ⟨hx1, _⟩, _, ⟨hx2, _⟩, _⟩
    unfold coordReal at hx1 hx2
    have hr : (1048577 : ℝ) ≤ (l1 : ℝ) + (l3 : ℝ) := by exact_mod_cast hge
    exfalso; linarith
  · -- .fat: DisjointFat
    simp only [checkLeafBox] at hok
    have hle : checkFatPiecesE (mkFatTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) 0 allSgs pieces ≤ T_SCALED :=
      Nat.le_of_ble_eq_true hok
    have hlt : checkFatPiecesE (mkFatTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) 0 allSgs pieces < FAIL := by
      unfold T_SCALED FAIL at *; omega
    obtain ⟨_, hvol⟩ := checkFatPiecesE_sound hv allSgs pieces 0 hlt
    simp only [Nat.sub_zero] at hvol
    calc volume (Region5D p)
        ≤ volume (⋃ sg ∈ allSgs, fatPieceSet l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 sg) :=
          measure_mono (Region5D_subset_fatPieces hp)
      _ ≤ ENNReal.ofReal ((checkFatPiecesE (mkFatTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) 0 allSgs pieces : ℝ) / SC_A) := hvol
      _ ≤ ENNReal.ofReal ((T_SCALED : ℝ) / SC_A) :=
          ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) SC_A_pos.le)
      _ ≤ ENNReal.ofReal ((178 : ℝ) / 100) := ENNReal.ofReal_le_ofReal T_SCALED_div_le
  · -- .trq: TrapQ
    simp only [checkLeafBox] at hok
    set p0 := Nat.add l0 (Nat.div (Nat.sub h0 l0) 2)
    set p1 := Nat.add l1 (Nat.div (Nat.sub h1 l1) 2)
    set p2 := Nat.add l2 (Nat.div (Nat.sub h2 l2) 2)
    set p3 := Nat.add l3 (Nat.div (Nat.sub h3 l3) 2)
    set p4 := Nat.add l4 (Nat.div (Nat.sub h4 l4) 2)
    set ctx : QCtx := {
      tc := mkTrapTbl p0 p1 p2 p3 p4,
      tm := mkTrapMaxTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4,
      r0 := Nat.div (Nat.add (Nat.sub h0 l0) 1) 2,
      r1 := Nat.div (Nat.add (Nat.sub h1 l1) 1) 2,
      r2 := Nat.div (Nat.add (Nat.sub h2 l2) 1) 2,
      r3 := Nat.div (Nat.add (Nat.sub h3 l3) 1) 2,
      r4 := Nat.div (Nat.add (Nat.sub h4 l4) 1) 2
    }
    set st0 : QState := { c := 0, g0 := BG, g1 := BG, g2 := BG, g3 := BG, g4 := BG }
    have hsafe0 : StateSafe 0 st0 := by
      unfold StateSafe; simp [st0]
    obtain ⟨res, hub_le, _, hvol⟩ :=
      checkTrapPiecesE_sound hv hp allSgs pieces 0 st0 (by decide) hsafe0 hok
    set ub := Nat.add res.c
      (Nat.add (Nat.mul (natDiffAbs res.g0 BG) ctx.r0)
      (Nat.add (Nat.mul (natDiffAbs res.g1 BG) ctx.r1)
      (Nat.add (Nat.mul (natDiffAbs res.g2 BG) ctx.r2)
      (Nat.add (Nat.mul (natDiffAbs res.g3 BG) ctx.r3)
               (Nat.mul (natDiffAbs res.g4 BG) ctx.r4)))))
    have hst0_val : stateVal st0 (p.h0 - coordReal p0) (p.x1 - coordReal p1)
        (p.h1 - coordReal p2) (p.x2 - coordReal p3) (p.h2 - coordReal p4) = 0 := by
      simp [stateVal, st0]
    rw [hst0_val, sub_zero] at hvol
    have hval_le_ub : stateVal res (p.h0 - coordReal p0) (p.x1 - coordReal p1)
        (p.h1 - coordReal p2) (p.x2 - coordReal p3) (p.h2 - coordReal p4) ≤ (ub : ℝ) / SC_A := by
      rcases hv with ⟨_, hle0, _, _, hle1, _, _, hle2, _, _, hle3, _, _, hle4, _⟩
      rcases hp with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩⟩
      have mk_b : ∀ {lo hi : Nat} {x : ℝ}, lo ≤ hi → coordReal lo ≤ x → x ≤ coordReal hi →
          |65536 * (x - coordReal (Nat.add lo (Nat.div (Nat.sub hi lo) 2)))| ≤
            ((Nat.div (Nat.add (Nat.sub hi lo) 1) 2 : Nat) : ℝ) := by
        intro lo hi x hle hx1 hx2
        set mid := Nat.add lo (Nat.div (Nat.sub hi lo) 2)
        set rad := Nat.div (Nat.add (Nat.sub hi lo) 1) 2
        have h1 : (mid : ℝ) ≤ (lo : ℝ) + (rad : ℝ) := by exact_mod_cast (show mid ≤ lo + rad by dsimp [mid, rad]; simp only [nat_div_eq]; omega)
        have h2 : (hi : ℝ) ≤ (mid : ℝ) + (rad : ℝ) := by exact_mod_cast (show hi ≤ mid + rad by dsimp [mid, rad]; simp only [nat_div_eq]; omega)
        unfold coordReal at hx1 hx2 ⊢
        rw [abs_le]; constructor <;> linarith
      have b0' := mk_b hle0 a0 b0
      have b1' := mk_b hle1 a1 b1
      have b2' := mk_b hle2 a2 b2
      have b3' := mk_b hle3 a3 b3
      have b4' := mk_b hle4 a4 b4
      have mul_le_abs : ∀ (u v r : ℝ), |v| ≤ r → u * v ≤ |u| * r := fun u v r hvr => by
        calc u * v ≤ |u * v| := le_abs_self _
          _ = |u| * |v| := abs_mul u v
          _ ≤ |u| * r := mul_le_mul_of_nonneg_left hvr (abs_nonneg u)
      have m0 := mul_le_abs ((res.g0 : ℝ) - BG) _ (ctx.r0 : ℝ) b0'
      have m1 := mul_le_abs ((res.g1 : ℝ) - BG) _ (ctx.r1 : ℝ) b1'
      have m2 := mul_le_abs ((res.g2 : ℝ) - BG) _ (ctx.r2 : ℝ) b2'
      have m3 := mul_le_abs ((res.g3 : ℝ) - BG) _ (ctx.r3 : ℝ) b3'
      have m4 := mul_le_abs ((res.g4 : ℝ) - BG) _ (ctx.r4 : ℝ) b4'
      unfold stateVal
      refine div_le_div_of_nonneg_right ?_ SC_A_pos.le
      dsimp only [ub]
      simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, natDiffAbs_cast]
      linarith
    calc volume (Region5D p)
        ≤ volume (⋃ sg ∈ allSgs, trapPieceSet p sg) := measure_mono (Region5D_subset_trapPieces p)
      _ ≤ ENNReal.ofReal _ := hvol
      _ ≤ ENNReal.ofReal ((ub : ℝ) / SC_A) := ENNReal.ofReal_le_ofReal hval_le_ub
      _ ≤ ENNReal.ofReal ((T_SCALED : ℝ) / SC_A) :=
          ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (Nat.cast_le.mpr hub_le) SC_A_pos.le)
      _ ≤ ENNReal.ofReal ((178 : ℝ) / 100) := ENNReal.ofReal_le_ofReal T_SCALED_div_le

/-- Master recursive binary-split tree soundness theorem: every point in the box with
`x₁ + x₂ ≤ 0` satisfies `volume (Region5D p) ≤ ENNReal.ofReal (178 / 100)`. -/
theorem checkTree_sound {t : CertTree} :
    ∀ {l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat} {p : Param5D},
      ValidBox l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 →
      checkTree l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 t = true →
      InBox l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 p →
      p.x1 + p.x2 ≤ 0 →
      volume (Region5D p) ≤ ENNReal.ofReal ((178 : ℝ) / 100) := by
  induction t with
  | leaf k ps =>
    intro l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 p hv hok hp hsym
    exact checkLeafBox_sound hv hok hp hsym
  | split d left right ihl ihr =>
    intro l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 p hv hok hp hsym
    rcases hv with ⟨hl0, hle0, hh0, hl1, hle1, hh1, hl2, hle2, hh2, hl3, hle3, hh3, hl4, hle4, hh4⟩
    rcases hp with ⟨⟨p0l, p0u⟩, ⟨p1l, p1u⟩, ⟨p2l, p2u⟩, ⟨p3l, p3u⟩, ⟨p4l, p4u⟩⟩
    cases d
    · simp only [checkTree, Bool.and_eq_true] at hok
      set m := Nat.add l0 (Nat.div (Nat.sub h0 l0) 2)
      rcases le_total p.h0 (coordReal m) with hm | hm
      · exact ihl ⟨hl0, by dsimp [m]; simp only [nat_div_eq]; omega, by dsimp [m]; simp only [nat_div_eq]; omega, hl1, hle1, hh1, hl2, hle2, hh2, hl3, hle3, hh3, hl4, hle4, hh4⟩
          hok.1 ⟨⟨p0l, hm⟩, ⟨p1l, p1u⟩, ⟨p2l, p2u⟩, ⟨p3l, p3u⟩, ⟨p4l, p4u⟩⟩ hsym
      · exact ihr ⟨by dsimp [m]; simp only [nat_div_eq]; omega, by dsimp [m]; simp only [nat_div_eq]; omega, hh0, hl1, hle1, hh1, hl2, hle2, hh2, hl3, hle3, hh3, hl4, hle4, hh4⟩
          hok.2 ⟨⟨hm, p0u⟩, ⟨p1l, p1u⟩, ⟨p2l, p2u⟩, ⟨p3l, p3u⟩, ⟨p4l, p4u⟩⟩ hsym
    · simp only [checkTree, Bool.and_eq_true] at hok
      set m := Nat.add l1 (Nat.div (Nat.sub h1 l1) 2)
      rcases le_total p.x1 (coordReal m) with hm | hm
      · exact ihl ⟨hl0, hle0, hh0, hl1, by dsimp [m]; simp only [nat_div_eq]; omega, by dsimp [m]; simp only [nat_div_eq]; omega, hl2, hle2, hh2, hl3, hle3, hh3, hl4, hle4, hh4⟩
          hok.1 ⟨⟨p0l, p0u⟩, ⟨p1l, hm⟩, ⟨p2l, p2u⟩, ⟨p3l, p3u⟩, ⟨p4l, p4u⟩⟩ hsym
      · exact ihr ⟨hl0, hle0, hh0, by dsimp [m]; simp only [nat_div_eq]; omega, by dsimp [m]; simp only [nat_div_eq]; omega, hh1, hl2, hle2, hh2, hl3, hle3, hh3, hl4, hle4, hh4⟩
          hok.2 ⟨⟨p0l, p0u⟩, ⟨hm, p1u⟩, ⟨p2l, p2u⟩, ⟨p3l, p3u⟩, ⟨p4l, p4u⟩⟩ hsym
    · simp only [checkTree, Bool.and_eq_true] at hok
      set m := Nat.add l2 (Nat.div (Nat.sub h2 l2) 2)
      rcases le_total p.h1 (coordReal m) with hm | hm
      · exact ihl ⟨hl0, hle0, hh0, hl1, hle1, hh1, hl2, by dsimp [m]; simp only [nat_div_eq]; omega, by dsimp [m]; simp only [nat_div_eq]; omega, hl3, hle3, hh3, hl4, hle4, hh4⟩
          hok.1 ⟨⟨p0l, p0u⟩, ⟨p1l, p1u⟩, ⟨p2l, hm⟩, ⟨p3l, p3u⟩, ⟨p4l, p4u⟩⟩ hsym
      · exact ihr ⟨hl0, hle0, hh0, hl1, hle1, hh1, by dsimp [m]; simp only [nat_div_eq]; omega, by dsimp [m]; simp only [nat_div_eq]; omega, hh2, hl3, hle3, hh3, hl4, hle4, hh4⟩
          hok.2 ⟨⟨p0l, p0u⟩, ⟨p1l, p1u⟩, ⟨hm, p2u⟩, ⟨p3l, p3u⟩, ⟨p4l, p4u⟩⟩ hsym
    · simp only [checkTree, Bool.and_eq_true] at hok
      set m := Nat.add l3 (Nat.div (Nat.sub h3 l3) 2)
      rcases le_total p.x2 (coordReal m) with hm | hm
      · exact ihl ⟨hl0, hle0, hh0, hl1, hle1, hh1, hl2, hle2, hh2, hl3, by dsimp [m]; simp only [nat_div_eq]; omega, by dsimp [m]; simp only [nat_div_eq]; omega, hl4, hle4, hh4⟩
          hok.1 ⟨⟨p0l, p0u⟩, ⟨p1l, p1u⟩, ⟨p2l, p2u⟩, ⟨p3l, hm⟩, ⟨p4l, p4u⟩⟩ hsym
      · exact ihr ⟨hl0, hle0, hh0, hl1, hle1, hh1, hl2, hle2, hh2, by dsimp [m]; simp only [nat_div_eq]; omega, by dsimp [m]; simp only [nat_div_eq]; omega, hh3, hl4, hle4, hh4⟩
          hok.2 ⟨⟨p0l, p0u⟩, ⟨p1l, p1u⟩, ⟨p2l, p2u⟩, ⟨hm, p3u⟩, ⟨p4l, p4u⟩⟩ hsym
    · simp only [checkTree, Bool.and_eq_true] at hok
      set m := Nat.add l4 (Nat.div (Nat.sub h4 l4) 2)
      rcases le_total p.h2 (coordReal m) with hm | hm
      · exact ihl ⟨hl0, hle0, hh0, hl1, hle1, hh1, hl2, hle2, hh2, hl3, hle3, hh3, hl4, by dsimp [m]; simp only [nat_div_eq]; omega, by dsimp [m]; simp only [nat_div_eq]; omega⟩
          hok.1 ⟨⟨p0l, p0u⟩, ⟨p1l, p1u⟩, ⟨p2l, p2u⟩, ⟨p3l, p3u⟩, ⟨p4l, hm⟩⟩ hsym
      · exact ihr ⟨hl0, hle0, hh0, hl1, hle1, hh1, hl2, hle2, hh2, hl3, hle3, hh3, by dsimp [m]; simp only [nat_div_eq]; omega, by dsimp [m]; simp only [nat_div_eq]; omega, hh4⟩
          hok.2 ⟨⟨p0l, p0u⟩, ⟨p1l, p1u⟩, ⟨p2l, p2u⟩, ⟨p3l, p3u⟩, ⟨hm, p4u⟩⟩ hsym

/-- Helper for assembling modular subtree proofs into a top-level box-coverage proof. -/
lemma split_box_d0 {l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat} {p : Param5D}
    (hp : InBox l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 p)
    (hl : InBox l0 l1 l2 l3 l4 (Nat.add l0 (Nat.div (Nat.sub h0 l0) 2)) h1 h2 h3 h4 p →
      volume (Region5D p) ≤ ENNReal.ofReal ((178 : ℝ) / 100))
    (hr : InBox (Nat.add l0 (Nat.div (Nat.sub h0 l0) 2)) l1 l2 l3 l4 h0 h1 h2 h3 h4 p →
      volume (Region5D p) ≤ ENNReal.ofReal ((178 : ℝ) / 100)) :
    volume (Region5D p) ≤ ENNReal.ofReal ((178 : ℝ) / 100) := by
  rcases hp with ⟨⟨a0, b0⟩, r1, r2, r3, r4⟩
  rcases le_total p.h0 (coordReal (Nat.add l0 (Nat.div (Nat.sub h0 l0) 2))) with hm | hm
  · exact hl ⟨⟨a0, hm⟩, r1, r2, r3, r4⟩
  · exact hr ⟨⟨hm, b0⟩, r1, r2, r3, r4⟩

lemma split_box_d1 {l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat} {p : Param5D}
    (hp : InBox l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 p)
    (hl : InBox l0 l1 l2 l3 l4 h0 (Nat.add l1 (Nat.div (Nat.sub h1 l1) 2)) h2 h3 h4 p →
      volume (Region5D p) ≤ ENNReal.ofReal ((178 : ℝ) / 100))
    (hr : InBox l0 (Nat.add l1 (Nat.div (Nat.sub h1 l1) 2)) l2 l3 l4 h0 h1 h2 h3 h4 p →
      volume (Region5D p) ≤ ENNReal.ofReal ((178 : ℝ) / 100)) :
    volume (Region5D p) ≤ ENNReal.ofReal ((178 : ℝ) / 100) := by
  rcases hp with ⟨r0, ⟨a1, b1⟩, r2, r3, r4⟩
  rcases le_total p.x1 (coordReal (Nat.add l1 (Nat.div (Nat.sub h1 l1) 2))) with hm | hm
  · exact hl ⟨r0, ⟨a1, hm⟩, r2, r3, r4⟩
  · exact hr ⟨r0, ⟨hm, b1⟩, r2, r3, r4⟩

lemma split_box_d2 {l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat} {p : Param5D}
    (hp : InBox l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 p)
    (hl : InBox l0 l1 l2 l3 l4 h0 h1 (Nat.add l2 (Nat.div (Nat.sub h2 l2) 2)) h3 h4 p →
      volume (Region5D p) ≤ ENNReal.ofReal ((178 : ℝ) / 100))
    (hr : InBox l0 l1 (Nat.add l2 (Nat.div (Nat.sub h2 l2) 2)) l3 l4 h0 h1 h2 h3 h4 p →
      volume (Region5D p) ≤ ENNReal.ofReal ((178 : ℝ) / 100)) :
    volume (Region5D p) ≤ ENNReal.ofReal ((178 : ℝ) / 100) := by
  rcases hp with ⟨r0, r1, ⟨a2, b2⟩, r3, r4⟩
  rcases le_total p.h1 (coordReal (Nat.add l2 (Nat.div (Nat.sub h2 l2) 2))) with hm | hm
  · exact hl ⟨r0, r1, ⟨a2, hm⟩, r3, r4⟩
  · exact hr ⟨r0, r1, ⟨hm, b2⟩, r3, r4⟩

lemma split_box_d3 {l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat} {p : Param5D}
    (hp : InBox l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 p)
    (hl : InBox l0 l1 l2 l3 l4 h0 h1 h2 (Nat.add l3 (Nat.div (Nat.sub h3 l3) 2)) h4 p →
      volume (Region5D p) ≤ ENNReal.ofReal ((178 : ℝ) / 100))
    (hr : InBox l0 l1 l2 (Nat.add l3 (Nat.div (Nat.sub h3 l3) 2)) l4 h0 h1 h2 h3 h4 p →
      volume (Region5D p) ≤ ENNReal.ofReal ((178 : ℝ) / 100)) :
    volume (Region5D p) ≤ ENNReal.ofReal ((178 : ℝ) / 100) := by
  rcases hp with ⟨r0, r1, r2, ⟨a3, b3⟩, r4⟩
  rcases le_total p.x2 (coordReal (Nat.add l3 (Nat.div (Nat.sub h3 l3) 2))) with hm | hm
  · exact hl ⟨r0, r1, r2, ⟨a3, hm⟩, r4⟩
  · exact hr ⟨r0, r1, r2, ⟨hm, b3⟩, r4⟩

lemma split_box_d4 {l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat} {p : Param5D}
    (hp : InBox l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 p)
    (hl : InBox l0 l1 l2 l3 l4 h0 h1 h2 h3 (Nat.add l4 (Nat.div (Nat.sub h4 l4) 2)) p →
      volume (Region5D p) ≤ ENNReal.ofReal ((178 : ℝ) / 100))
    (hr : InBox l0 l1 l2 l3 (Nat.add l4 (Nat.div (Nat.sub h4 l4) 2)) h0 h1 h2 h3 h4 p →
      volume (Region5D p) ≤ ENNReal.ofReal ((178 : ℝ) / 100)) :
    volume (Region5D p) ≤ ENNReal.ofReal ((178 : ℝ) / 100) := by
  rcases hp with ⟨r0, r1, r2, r3, ⟨a4, b4⟩⟩
  rcases le_total p.h2 (coordReal (Nat.add l4 (Nat.div (Nat.sub h4 l4) 2))) with hm | hm
  · exact hl ⟨r0, r1, r2, r3, ⟨a4, hm⟩⟩
  · exact hr ⟨r0, r1, r2, r3, ⟨hm, b4⟩⟩

end C41b
