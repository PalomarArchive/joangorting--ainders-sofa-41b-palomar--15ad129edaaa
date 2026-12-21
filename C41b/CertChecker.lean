/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

/-!
# Zero-Nat-Match Pure-Enum + GMP-Nat 5D Certificate Checker (`cm = 7`, `T = 178 / 100`)

Kernel-computable binary split tree verifier for the 5D ambidextrous moving sofa
relaxation (`L̃(45°, 23171/16384)`, `R(153/185, 104/185)`, `R(104/185, 153/185)`).

Design principles for fast, low-memory kernel replay across `lean`, `leanchecker`,
`con-ron --verified`, and `nanoda_bin`:
- All finite tags (`HpId`, `Sg`, `HpIdx`, `SlabK`, `LeafK`, `Dim5`) are `inductive` enums
  whose `casesOn` reduces in O(1), avoiding `Nat` literal match chains.
- All arithmetic uses GMP-accelerated `Nat` primitives (`Nat.add`, `Nat.sub`, `Nat.mul`,
  `Nat.div`, `Nat.mod`, `Nat.ble`, `Nat.beq`) with exact integer cross-multiplication
  (`SX = 15912`, `DY = 128`, `DP = 65536`, `U = 2 * SX * DY^2 * DP = 34170759806976`,
  `T_SCALED = floor(178 * U / 100) = 60823952456417`).
- Every leaf box is derived structurally from recursive binary splits in `CertTree`,
  eliminating per-leaf box literals and guaranteeing complete box coverage by induction.
-/

@[expose] public section

namespace C41b

def BX : Nat := 1000000000000000
def BG : Nat := 1000000000000000
def T_SCALED : Nat := 60823952456417
def FAIL : Nat := 100000000000000000

inductive HpId
  | h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17

inductive Sg
  | s0 | s1 | s2 | s3 | s4 | s5 | s6 | s7

inductive HpIdx
  | i0 | i1 | i2 | i3 | i4 | i5 | i6 | i7 | i8

inductive SlabK
  | emp | fat | trq

inductive LeafK
  | symm | fat | trq

inductive Dim5
  | d0 | d1 | d2 | d3 | d4

/-- Compact slab: `(y0, y1, qInt)` packed into `yq = y0 + 256 * (y1 + 256 * qInt)`,
plus O(1) enum tags `li ri : HpIdx`, `sk : SlabK`. -/
structure SlabE where
  yq : Nat
  li : HpIdx
  ri : HpIdx
  sk : SlabK

/-- Binary space-partition certificate tree over a 5D dyadic integer box. -/
inductive CertTree
  | leaf (k : LeafK) (p : List (List SlabE))
  | split (d : Dim5) (left right : CertTree)

structure FatTbl where
  b0 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat
  b4 : Nat
  b5 : Nat
  b6 : Nat
  b7 : Nat
  b8 : Nat
  b9 : Nat
  b10 : Nat
  b11 : Nat
  b12 : Nat
  b13 : Nat
  b14 : Nat
  b15 : Nat
  b16 : Nat
  b17 : Nat

/-- O(1) enum lookup `(sg, idx) -> HpId`. -/
@[inline] def hpId (sg : Sg) (idx : HpIdx) : HpId :=
  match idx with
  | .i0 => match sg with | .s1 | .s3 | .s5 | .s7 => .h3  | _ => .h0
  | .i1 => match sg with | .s1 | .s3 | .s5 | .s7 => .h4  | _ => .h1
  | .i2 => match sg with | .s1 | .s3 | .s5 | .s7 => .h5  | _ => .h2
  | .i3 => match sg with | .s2 | .s3 | .s6 | .s7 => .h9  | _ => .h6
  | .i4 => match sg with | .s2 | .s3 | .s6 | .s7 => .h10 | _ => .h7
  | .i5 => match sg with | .s2 | .s3 | .s6 | .s7 => .h11 | _ => .h8
  | .i6 => match sg with | .s4 | .s5 | .s6 | .s7 => .h15 | _ => .h12
  | .i7 => match sg with | .s4 | .s5 | .s6 | .s7 => .h16 | _ => .h13
  | .i8 => match sg with | .s4 | .s5 | .s6 | .s7 => .h17 | _ => .h14

/-- Shifted intercepts (`+ BX`) for the 18 DisjointFat half-planes on box `[l, h]`. -/
def mkFatTbl (l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat) : FatTbl :=
  let c0a := Nat.add BX 1067836243968
  let h0q := Nat.mul 2036736 (Nat.add h0 92684)
  let l0m := Nat.mul 2036736 l0
  let c1p := Nat.add BX (Nat.mul 13312 (Nat.add 12124160 (Nat.mul 153 h1)))
  let c1n := Nat.mul 13312 (Nat.add (Nat.mul 104 l2) 25690112)
  let c1_02 := Nat.sub (Nat.add BX (Nat.mul 19584 (Nat.add (Nat.mul 104 h1) (Nat.mul 153 h2)))) 2638787641344
  let c2_00p := Nat.add BX (Nat.mul 19584 (Nat.add 37814272 (Nat.mul 104 h3)))
  let c2_00n := Nat.mul 19584 (Nat.mul 153 l4)
  let c2_02 := Nat.sub (Nat.add BX (Nat.mul 13312 (Nat.add (Nat.mul 153 h3) (Nat.mul 104 h4)))) 1793685716992
  { b0  := Nat.sub c0a h0q
    b1  := Nat.sub c0a l0m
    b2  := Nat.sub (Nat.add BX l0m) 1067836243968
    b3  := Nat.sub c0a h0q
    b4  := Nat.sub (Nat.add BX h0q) 1067836243968
    b5  := Nat.sub (Nat.add BX l0m) 1067836243968
    b6  := Nat.sub c1p c1n
    b7  := Nat.sub (Nat.add BX (Nat.mul 2036736 l1)) (Nat.mul 13312 (Nat.add (Nat.mul 104 h2) 25690112))
    b8  := c1_02
    b9  := Nat.sub c1p c1n
    b10 := Nat.sub (Nat.add BX (Nat.mul 19584 (Nat.add (Nat.mul 104 l1) (Nat.mul 153 l2)))) 2876227190784
    b11 := c1_02
    b12 := Nat.sub c2_00p c2_00n
    b13 := Nat.sub (Nat.add BX (Nat.mul 19584 (Nat.add (Nat.mul 104 l3) 25690112))) (Nat.mul 19584 (Nat.mul 153 h4))
    b14 := c2_02
    b15 := Nat.sub c2_00p c2_00n
    b16 := Nat.sub (Nat.add BX (Nat.mul 13312 (Nat.add (Nat.mul 153 l3) (Nat.mul 104 l4)))) 1955082534912
    b17 := c2_02 }

/-- Single O(1) lookup returning `(isRight, x(y0), x(y1))` for DisjointFat. -/
@[inline] def fatEval01 (t : FatTbl) (id : HpId) (y0 y1 : Nat) : Bool × Nat × Nat :=
  match id with
  | .h0  => (false, Nat.add t.b0  (Nat.mul 1042808832 y0), Nat.add t.b0  (Nat.mul 1042808832 y1))
  | .h1  => (true,  Nat.add t.b1  (Nat.mul 1042808832 y0), Nat.add t.b1  (Nat.mul 1042808832 y1))
  | .h2  => (false, Nat.sub t.b2  (Nat.mul 1042808832 y0), Nat.sub t.b2  (Nat.mul 1042808832 y1))
  | .h3  => (true,  Nat.add t.b3  (Nat.mul 1042808832 y0), Nat.add t.b3  (Nat.mul 1042808832 y1))
  | .h4  => (true,  Nat.sub t.b4  (Nat.mul 1042808832 y0), Nat.sub t.b4  (Nat.mul 1042808832 y1))
  | .h5  => (false, Nat.sub t.b5  (Nat.mul 1042808832 y0), Nat.sub t.b5  (Nat.mul 1042808832 y1))
  | .h6  => (true,  Nat.add t.b6  (Nat.mul 708837376  y0), Nat.add t.b6  (Nat.mul 708837376  y1))
  | .h7  => (false, Nat.add t.b7  (Nat.mul 708837376  y0), Nat.add t.b7  (Nat.mul 708837376  y1))
  | .h8  => (true,  Nat.sub t.b8  (Nat.mul 1534132224 y0), Nat.sub t.b8  (Nat.mul 1534132224 y1))
  | .h9  => (false, Nat.add t.b9  (Nat.mul 708837376  y0), Nat.add t.b9  (Nat.mul 708837376  y1))
  | .h10 => (false, Nat.sub t.b10 (Nat.mul 1534132224 y0), Nat.sub t.b10 (Nat.mul 1534132224 y1))
  | .h11 => (true,  Nat.sub t.b11 (Nat.mul 1534132224 y0), Nat.sub t.b11 (Nat.mul 1534132224 y1))
  | .h12 => (true,  Nat.add t.b12 (Nat.mul 1534132224 y0), Nat.add t.b12 (Nat.mul 1534132224 y1))
  | .h13 => (false, Nat.add t.b13 (Nat.mul 1534132224 y0), Nat.add t.b13 (Nat.mul 1534132224 y1))
  | .h14 => (true,  Nat.sub t.b14 (Nat.mul 708837376  y0), Nat.sub t.b14 (Nat.mul 708837376  y1))
  | .h15 => (false, Nat.add t.b15 (Nat.mul 1534132224 y0), Nat.add t.b15 (Nat.mul 1534132224 y1))
  | .h16 => (false, Nat.sub t.b16 (Nat.mul 708837376  y0), Nat.sub t.b16 (Nat.mul 708837376  y1))
  | .h17 => (true,  Nat.sub t.b17 (Nat.mul 708837376  y0), Nat.sub t.b17 (Nat.mul 708837376  y1))

def checkFatSlabsE (t : FatTbl) (sg : Sg) (curY acc : Nat) : List SlabE → Nat
  | [] => if Nat.beq curY 128 then acc else FAIL
  | sl :: rest =>
    let y0 := Nat.mod sl.yq 256
    let y1 := Nat.mod (Nat.div sl.yq 256) 256
    if !(Nat.beq y0 curY) || Nat.ble y1 y0 || !(Nat.ble y1 128) then FAIL
    else
      let (isRL, l0v, l1v) := fatEval01 t (hpId sg sl.li) y0 y1
      let (isRR, r0v, r1v) := fatEval01 t (hpId sg sl.ri) y0 y1
      if isRL || !isRR then FAIL
      else match sl.sk with
        | .emp => if Nat.ble r0v l0v && Nat.ble r1v l1v then checkFatSlabsE t sg y1 acc rest else FAIL
        | _    =>
          let a := Nat.mul (Nat.add (Nat.sub r0v l0v) (Nat.sub r1v l1v)) (Nat.sub y1 y0)
          checkFatSlabsE t sg y1 (Nat.add acc a) rest

def checkFatPiecesE (t : FatTbl) (acc : Nat) : List Sg → List (List SlabE) → Nat
  | [], [] => acc
  | sg :: sgs, sls :: rest =>
    let acc' := checkFatSlabsE t sg 0 acc sls
    if Nat.ble FAIL acc' then FAIL else checkFatPiecesE t acc' sgs rest
  | _, _ => FAIL

def allSgs : List Sg := [.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7]

/-- Shifted intercepts (`+ BX`) for the 18 `TrapQ (cm = 7, w-cut)` half-planes at center `p`. -/
def mkTrapTbl (p0 p1 p2 p3 p4 : Nat) : FatTbl :=
  let c0a := Nat.add BX 1067836243968
  let p0q := Nat.mul 2036736 (Nat.add p0 92684)
  let p0m := Nat.mul 2036736 p0
  let c1_00 := Nat.sub (Nat.add BX (Nat.mul 2036736 p1)) (Nat.mul 13312 (Nat.add (Nat.mul 104 p2) 25690112))
  let c1_01 := Nat.sub (Nat.add BX (Nat.mul 19584 (Nat.add (Nat.mul 104 p1) (Nat.mul 153 p2)))) 2876227190784
  let c1_02 := Nat.sub (Nat.add BX (Nat.mul 19584 (Nat.add (Nat.mul 104 p1) (Nat.mul 153 p2)))) 2638787641344
  let c1_11 := Nat.sub (Nat.add BX (Nat.mul 13312 (Nat.add 12124160 (Nat.mul 153 p1)))) (Nat.mul 13312 (Nat.add (Nat.mul 104 p2) 25690112))
  let c2_00 := Nat.sub (Nat.add BX (Nat.mul 19584 (Nat.add (Nat.mul 104 p3) 25690112))) (Nat.mul 19584 (Nat.mul 153 p4))
  let c2_01 := Nat.sub (Nat.add BX (Nat.mul 13312 (Nat.add (Nat.mul 153 p3) (Nat.mul 104 p4)))) 1955082534912
  let c2_02 := Nat.sub (Nat.add BX (Nat.mul 13312 (Nat.add (Nat.mul 153 p3) (Nat.mul 104 p4)))) 1793685716992
  let c2_11 := Nat.sub (Nat.add BX (Nat.mul 19584 (Nat.add 37814272 (Nat.mul 104 p3)))) (Nat.mul 19584 (Nat.mul 153 p4))
  { b0  := Nat.sub c0a p0m
    b1  := Nat.sub (Nat.add BX p0m) 1067836243968
    b2  := Nat.sub (Nat.add BX p0q) 1067836243968
    b3  := Nat.sub c0a p0q
    b4  := Nat.sub c0a p0m
    b5  := Nat.sub (Nat.add BX p0q) 1067836243968
    b6  := c1_00
    b7  := c1_01
    b8  := c1_02
    b9  := c1_00
    b10 := c1_11
    b11 := c1_01
    b12 := c2_00
    b13 := c2_01
    b14 := c2_02
    b15 := c2_00
    b16 := c2_11
    b17 := c2_01 }

/-- Outer box-fattened intercepts (`+ BX`) for the 18 `TrapQ (cm = 7, w-cut)` half-planes on `[l, h]`. -/
def mkTrapMaxTbl (l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat) : FatTbl :=
  let c0a := Nat.add BX 1067836243968
  let l0m := Nat.mul 2036736 l0
  let h0q := Nat.mul 2036736 (Nat.add h0 92684)
  let l0q := Nat.mul 2036736 (Nat.add l0 92684)
  let c1_00 := Nat.sub (Nat.add BX (Nat.mul 2036736 l1)) (Nat.mul 13312 (Nat.add (Nat.mul 104 h2) 25690112))
  let c1_01 := Nat.sub (Nat.add BX (Nat.mul 19584 (Nat.add (Nat.mul 104 l1) (Nat.mul 153 l2)))) 2876227190784
  let c1_02 := Nat.sub (Nat.add BX (Nat.mul 19584 (Nat.add (Nat.mul 104 h1) (Nat.mul 153 h2)))) 2638787641344
  let c1_11 := Nat.sub (Nat.add BX (Nat.mul 13312 (Nat.add 12124160 (Nat.mul 153 h1)))) (Nat.mul 13312 (Nat.add (Nat.mul 104 l2) 25690112))
  let c1_12 := Nat.sub (Nat.add BX (Nat.mul 19584 (Nat.add (Nat.mul 104 h1) (Nat.mul 153 h2)))) 2876227190784
  let c2_00 := Nat.sub (Nat.add BX (Nat.mul 19584 (Nat.add (Nat.mul 104 l3) 25690112))) (Nat.mul 19584 (Nat.mul 153 h4))
  let c2_01 := Nat.sub (Nat.add BX (Nat.mul 13312 (Nat.add (Nat.mul 153 l3) (Nat.mul 104 l4)))) 1955082534912
  let c2_02 := Nat.sub (Nat.add BX (Nat.mul 13312 (Nat.add (Nat.mul 153 h3) (Nat.mul 104 h4)))) 1793685716992
  let c2_11 := Nat.sub (Nat.add BX (Nat.mul 19584 (Nat.add 37814272 (Nat.mul 104 h3)))) (Nat.mul 19584 (Nat.mul 153 l4))
  let c2_12 := Nat.sub (Nat.add BX (Nat.mul 13312 (Nat.add (Nat.mul 153 h3) (Nat.mul 104 h4)))) 1955082534912
  { b0  := Nat.sub c0a l0m
    b1  := Nat.sub (Nat.add BX l0m) 1067836243968
    b2  := Nat.sub (Nat.add BX h0q) 1067836243968
    b3  := Nat.sub c0a h0q
    b4  := Nat.sub c0a l0m
    b5  := Nat.sub (Nat.add BX l0q) 1067836243968
    b6  := c1_00
    b7  := c1_01
    b8  := c1_02
    b9  := c1_00
    b10 := c1_11
    b11 := c1_12
    b12 := c2_00
    b13 := c2_01
    b14 := c2_02
    b15 := c2_00
    b16 := c2_11
    b17 := c2_12 }

/-- Single O(1) lookup returning `(isRight, x(y0), x(y1))` for `TrapQ (cm = 7)`. -/
@[inline] def trapEval01 (t : FatTbl) (id : HpId) (y0 y1 : Nat) : Bool × Nat × Nat :=
  match id with
  | .h0  => (true,  Nat.add t.b0  (Nat.mul 1042808832 y0), Nat.add t.b0  (Nat.mul 1042808832 y1))
  | .h1  => (false, Nat.sub t.b1  (Nat.mul 1042808832 y0), Nat.sub t.b1  (Nat.mul 1042808832 y1))
  | .h2  => (true,  Nat.sub t.b2  (Nat.mul 1042808832 y0), Nat.sub t.b2  (Nat.mul 1042808832 y1))
  | .h3  => (false, Nat.add t.b3  (Nat.mul 1042808832 y0), Nat.add t.b3  (Nat.mul 1042808832 y1))
  | .h4  => (true,  Nat.add t.b4  (Nat.mul 1042808832 y0), Nat.add t.b4  (Nat.mul 1042808832 y1))
  | .h5  => (false, Nat.sub t.b5  (Nat.mul 1042808832 y0), Nat.sub t.b5  (Nat.mul 1042808832 y1))
  | .h6  => (false, Nat.add t.b6  (Nat.mul 708837376  y0), Nat.add t.b6  (Nat.mul 708837376  y1))
  | .h7  => (false, Nat.sub t.b7  (Nat.mul 1534132224 y0), Nat.sub t.b7  (Nat.mul 1534132224 y1))
  | .h8  => (true,  Nat.sub t.b8  (Nat.mul 1534132224 y0), Nat.sub t.b8  (Nat.mul 1534132224 y1))
  | .h9  => (false, Nat.add t.b9  (Nat.mul 708837376  y0), Nat.add t.b9  (Nat.mul 708837376  y1))
  | .h10 => (true,  Nat.add t.b10 (Nat.mul 708837376  y0), Nat.add t.b10 (Nat.mul 708837376  y1))
  | .h11 => (true,  Nat.sub t.b11 (Nat.mul 1534132224 y0), Nat.sub t.b11 (Nat.mul 1534132224 y1))
  | .h12 => (false, Nat.add t.b12 (Nat.mul 1534132224 y0), Nat.add t.b12 (Nat.mul 1534132224 y1))
  | .h13 => (false, Nat.sub t.b13 (Nat.mul 708837376  y0), Nat.sub t.b13 (Nat.mul 708837376  y1))
  | .h14 => (true,  Nat.sub t.b14 (Nat.mul 708837376  y0), Nat.sub t.b14 (Nat.mul 708837376  y1))
  | .h15 => (false, Nat.add t.b15 (Nat.mul 1534132224 y0), Nat.add t.b15 (Nat.mul 1534132224 y1))
  | .h16 => (true,  Nat.add t.b16 (Nat.mul 1534132224 y0), Nat.add t.b16 (Nat.mul 1534132224 y1))
  | .h17 => (true,  Nat.sub t.b17 (Nat.mul 708837376  y0), Nat.sub t.b17 (Nat.mul 708837376  y1))

structure QCtx where
  tc : FatTbl
  tm : FatTbl
  r0 : Nat
  r1 : Nat
  r2 : Nat
  r3 : Nat
  r4 : Nat

@[inline] def natDiffAbs (a b : Nat) : Nat := Nat.add (Nat.sub a b) (Nat.sub b a)

/-- Shifted parameter derivatives (`+ (20000, 20000, 30000, 20000, 30000)`) of each `TrapQ (cm = 7)`
half-plane boundary `x_id(p, y)` scaled by `SX = 15912`. -/
@[inline] def gx5 (id : HpId) : Nat × Nat × Nat × Nat × Nat :=
  match id with
  | .h0  => (4088,  20000, 30000, 20000, 30000)
  | .h1  => (35912, 20000, 30000, 20000, 30000)
  | .h2  => (35912, 20000, 30000, 20000, 30000)
  | .h3  => (4088,  20000, 30000, 20000, 30000)
  | .h4  => (4088,  20000, 30000, 20000, 30000)
  | .h5  => (35912, 20000, 30000, 20000, 30000)
  | .h6  => (20000, 35912, 19184, 20000, 30000)
  | .h7  => (20000, 35912, 53409, 20000, 30000)
  | .h8  => (20000, 35912, 53409, 20000, 30000)
  | .h9  => (20000, 35912, 19184, 20000, 30000)
  | .h10 => (20000, 35912, 19184, 20000, 30000)
  | .h11 => (20000, 35912, 53409, 20000, 30000)
  | .h12 => (20000, 20000, 30000, 35912,  6591)
  | .h13 => (20000, 20000, 30000, 35912, 40816)
  | .h14 => (20000, 20000, 30000, 35912, 40816)
  | .h15 => (20000, 20000, 30000, 35912,  6591)
  | .h16 => (20000, 20000, 30000, 35912,  6591)
  | .h17 => (20000, 20000, 30000, 35912, 40816)

def checkTrapSlabsE (ctx : QCtx) (sg : Sg) (curY c g0 g1 g2 g3 g4 : Nat)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → Bool) : List SlabE → Bool
  | [] => if Nat.beq curY 128 then k c g0 g1 g2 g3 g4 else false
  | sl :: rest =>
    let y0 := Nat.mod sl.yq 256
    let p1 := Nat.div sl.yq 256
    let y1 := Nat.mod p1 256
    let qInt := Nat.div p1 256
    if !(Nat.beq y0 curY) || Nat.ble y1 y0 || !(Nat.ble y1 128) then false
    else
      let idL := hpId sg sl.li
      let idR := hpId sg sl.ri
      let dy := Nat.sub y1 y0
      match sl.sk with
      | .emp =>
        let (isRL, l0v, l1v) := trapEval01 ctx.tm idL y0 y1
        let (isRR, r0v, r1v) := trapEval01 ctx.tm idR y0 y1
        if isRL || !isRR then false
        else if Nat.ble r0v l0v && Nat.ble r1v l1v then
          checkTrapSlabsE ctx sg y1 c g0 g1 g2 g3 g4 k rest
        else false
      | .fat =>
        let (isRL, l0v, l1v) := trapEval01 ctx.tm idL y0 y1
        let (isRR, r0v, r1v) := trapEval01 ctx.tm idR y0 y1
        if isRL || !isRR then false
        else
          let a := Nat.mul (Nat.add (Nat.sub r0v l0v) (Nat.sub r1v l1v)) dy
          checkTrapSlabsE ctx sg y1 (Nat.add c a) g0 g1 g2 g3 g4 k rest
      | .trq =>
        let (isRL, l0v, l1v) := trapEval01 ctx.tc idL y0 y1
        let (isRR, r0v, r1v) := trapEval01 ctx.tc idR y0 y1
        if isRL || !isRR then false
        else
          let a0 := Nat.mul (Nat.add (Nat.sub r0v l0v) (Nat.sub r1v l1v)) dy
          if Nat.beq a0 0 then false
          else
            let (l0_, l1_, l2_, l3_, l4_) := gx5 idL
            let (r0_, r1_, r2_, r3_, r4_) := gx5 idR
            let gabsW := Nat.mul 128
              (Nat.add (Nat.mul (natDiffAbs r0_ l0_) ctx.r0)
              (Nat.add (Nat.mul (natDiffAbs r1_ l1_) ctx.r1)
              (Nat.add (Nat.mul (natDiffAbs r2_ l2_) ctx.r2)
              (Nat.add (Nat.mul (natDiffAbs r3_ l3_) ctx.r3)
                       (Nat.mul (natDiffAbs r4_ l4_) ctx.r4)))))
            let gabsA := Nat.mul 2 (Nat.mul gabsW dy)
            let quadOk := (Nat.ble (Nat.add l0v gabsW) r0v && Nat.ble (Nat.add l1v gabsW) r1v) ||
                          Nat.ble (Nat.mul gabsA gabsA) (Nat.mul 4 (Nat.mul a0 qInt))
            if !quadOk then false
            else
              let m := Nat.mul 256 dy
              checkTrapSlabsE ctx sg y1
                (Nat.add c (Nat.add a0 qInt))
                (Nat.sub (Nat.add g0 (Nat.mul m r0_)) (Nat.mul m l0_))
                (Nat.sub (Nat.add g1 (Nat.mul m r1_)) (Nat.mul m l1_))
                (Nat.sub (Nat.add g2 (Nat.mul m r2_)) (Nat.mul m l2_))
                (Nat.sub (Nat.add g3 (Nat.mul m r3_)) (Nat.mul m l3_))
                (Nat.sub (Nat.add g4 (Nat.mul m r4_)) (Nat.mul m l4_))
                k rest

def checkTrapPiecesE (ctx : QCtx) (c g0 g1 g2 g3 g4 : Nat) : List Sg → List (List SlabE) → Bool
  | [], [] =>
    let ub := Nat.add c
      (Nat.add (Nat.mul (natDiffAbs g0 BG) ctx.r0)
      (Nat.add (Nat.mul (natDiffAbs g1 BG) ctx.r1)
      (Nat.add (Nat.mul (natDiffAbs g2 BG) ctx.r2)
      (Nat.add (Nat.mul (natDiffAbs g3 BG) ctx.r3)
               (Nat.mul (natDiffAbs g4 BG) ctx.r4)))))
    Nat.ble ub T_SCALED
  | sg :: sgs, sls :: rest =>
    checkTrapSlabsE ctx sg 0 c g0 g1 g2 g3 g4
      (fun c' g0' g1' g2' g3' g4' => checkTrapPiecesE ctx c' g0' g1' g2' g3' g4' sgs rest) sls
  | _, _ => false

def checkLeafBox (kind : LeafK) (l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat)
    (pieces : List (List SlabE)) : Bool :=
  match kind with
  | .symm => Nat.ble 1048577 (Nat.add l1 l3)
  | .fat  =>
    let tbl := mkFatTbl l0 l1 l2 l3 l4 h0 h1 h2 h3 h4
    Nat.ble (checkFatPiecesE tbl 0 allSgs pieces) T_SCALED
  | .trq  =>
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
    checkTrapPiecesE ctx 0 BG BG BG BG BG allSgs pieces

/-- Recursive binary-split verifier over a 5D dyadic integer box. -/
def checkTree (l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat) : CertTree → Bool
  | .leaf k ps => checkLeafBox k l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 ps
  | .split d left right =>
    match d with
    | .d0 =>
      let m := Nat.add l0 (Nat.div (Nat.sub h0 l0) 2)
      checkTree l0 l1 l2 l3 l4 m h1 h2 h3 h4 left &&
      checkTree m l1 l2 l3 l4 h0 h1 h2 h3 h4 right
    | .d1 =>
      let m := Nat.add l1 (Nat.div (Nat.sub h1 l1) 2)
      checkTree l0 l1 l2 l3 l4 h0 m h2 h3 h4 left &&
      checkTree l0 m l2 l3 l4 h0 h1 h2 h3 h4 right
    | .d2 =>
      let m := Nat.add l2 (Nat.div (Nat.sub h2 l2) 2)
      checkTree l0 l1 l2 l3 l4 h0 h1 m h3 h4 left &&
      checkTree l0 l1 m l3 l4 h0 h1 h2 h3 h4 right
    | .d3 =>
      let m := Nat.add l3 (Nat.div (Nat.sub h3 l3) 2)
      checkTree l0 l1 l2 l3 l4 h0 h1 h2 m h4 left &&
      checkTree l0 l1 l2 m l4 h0 h1 h2 h3 h4 right
    | .d4 =>
      let m := Nat.add l4 (Nat.div (Nat.sub h4 l4) 2)
      checkTree l0 l1 l2 l3 l4 h0 h1 h2 h3 m left &&
      checkTree l0 l1 l2 l3 m h0 h1 h2 h3 h4 right

end C41b
