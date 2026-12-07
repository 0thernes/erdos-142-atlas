-- SPDX-License-Identifier: Apache-2.0

/-!
# Exact Finite `F_3^3` Combinatorial & Shifted-Cholesky Dual Data for Degree-6 SoS Cap-Set Separation

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard axioms.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Lasserre3CapSetData

/-! ## Section 1. Exact `F_3^3` Arithmetic, Lines, Coplanarity, 10 Cap Orbits & `AGL(3, 3)` -/

def add3 (x y : Nat) : Nat :=
  ((x % 3) + (y % 3)) % 3
  + 3 * (((x / 3) % 3 + (y / 3) % 3) % 3)
  + 9 * (((x / 9) % 3 + (y / 9) % 3) % 3)

def smul3 (c x : Nat) : Nat :=
  match c % 3 with
  | 0 => 0
  | 1 => x % 27
  | _ => ((3 - x % 3) % 3) + 3 * ((3 - (x / 3) % 3) % 3) + 9 * ((3 - (x / 9) % 3) % 3)

def third3 (x y : Nat) : Nat :=
  ((6 - x % 3 - y % 3) % 3)
  + 3 * ((6 - (x / 3) % 3 - (y / 3) % 3) % 3)
  + 9 * ((6 - (x / 9) % 3 - (y / 9) % 3) % 3)

def isLine3 (x y z : Nat) : Bool := third3 x y == z

def hasLine3 : List Nat → Bool
  | [] => false
  | x :: xs =>
    let rec go2 : List Nat → Bool
      | [] => false
      | y :: ys => ys.any (fun z => isLine3 x y z) || go2 ys
    go2 xs || hasLine3 xs

def det3Zero (a b c d : Nat) : Bool :=
  let ax := a % 3; let ay := (a / 3) % 3; let az := (a / 9) % 3
  let x1 := (b % 3 + 3 - ax) % 3; let y1 := ((b / 3) % 3 + 3 - ay) % 3; let z1 := ((b / 9) % 3 + 3 - az) % 3
  let x2 := (c % 3 + 3 - ax) % 3; let y2 := ((c / 3) % 3 + 3 - ay) % 3; let z2 := ((c / 9) % 3 + 3 - az) % 3
  let x3 := (d % 3 + 3 - ax) % 3; let y3 := ((d / 3) % 3 + 3 - ay) % 3; let z3 := ((d / 9) % 3 + 3 - az) % 3
  let d1 := (x1 * ((y2 * z3 + 9 - y3 * z2) % 3)) % 3
  let d2 := (y1 * ((x2 * z3 + 9 - x3 * z2) % 3)) % 3
  let d3 := (z1 * ((x2 * y3 + 9 - x3 * y2) % 3)) % 3
  (d1 + 3 - d2 + d3) % 3 == 0

def insS (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x == y then y :: ys else y :: insS x ys

def sortDedup (L : List Nat) : List Nat := L.foldr insS []

def unionS (a b : List Nat) : List Nat := a.foldr insS b

def cop4Count5 (a b c d e : Nat) : Nat :=
  (if det3Zero a b c d then 1 else 0) + (if det3Zero a b c e then 1 else 0)
  + (if det3Zero a b d e then 1 else 0) + (if det3Zero a c d e then 1 else 0)
  + (if det3Zero b c d e then 1 else 0)

def cop4Count6 (a b c d e f : Nat) : Nat :=
  (if det3Zero a b c d then 1 else 0) + (if det3Zero a b c e then 1 else 0) + (if det3Zero a b c f then 1 else 0)
  + (if det3Zero a b d e then 1 else 0) + (if det3Zero a b d f then 1 else 0) + (if det3Zero a b e f then 1 else 0)
  + (if det3Zero a c d e then 1 else 0) + (if det3Zero a c d f then 1 else 0) + (if det3Zero a c e f then 1 else 0)
  + (if det3Zero a d e f then 1 else 0) + (if det3Zero b c d e then 1 else 0) + (if det3Zero b c d f then 1 else 0)
  + (if det3Zero b c e f then 1 else 0) + (if det3Zero b d e f then 1 else 0) + (if det3Zero c d e f then 1 else 0)

def hasTripleConc6 (a b c d e f : Nat) : Bool :=
  let ts := [third3 a b, third3 a c, third3 a d, third3 a e, third3 a f,
             third3 b c, third3 b d, third3 b e, third3 b f,
             third3 c d, third3 c e, third3 c f,
             third3 d e, third3 d f, third3 e f]
  ts.any (fun t => (ts.filter (fun u => u == t)).length == 3)

def capOrb10 (u : List Nat) : Nat :=
  if hasLine3 u then 99
  else match u with
  | [_] => 0
  | [_, _] => 1
  | [_, _, _] => 2
  | [a, b, c, d] => if det3Zero a b c d then 3 else 4
  | [a, b, c, d, e] => if cop4Count5 a b c d e == 1 then 5 else 6
  | [a, b, c, d, e, f] =>
    if cop4Count6 a b c d e f == 2 then 7
    else if hasTripleConc6 a b c d e f then 9 else 8
  | _ => 99

def canonRep10 : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 1]
  | 2 => [0, 1, 3]
  | 3 => [0, 1, 3, 4]
  | 4 => [0, 1, 3, 9]
  | 5 => [0, 1, 3, 4, 9]
  | 6 => [0, 1, 3, 9, 13]
  | 7 => [0, 1, 3, 4, 9, 13]
  | 8 => [0, 1, 3, 4, 9, 10]
  | 9 => [0, 1, 3, 4, 9, 22]
  | _ => []

def applyAGL3 (q0 w1 w2 w3 x : Nat) : Nat :=
  add3 q0 (add3 (smul3 (x % 3) w1) (add3 (smul3 ((x / 3) % 3) w2) (smul3 ((x / 9) % 3) w3)))

def isLinIndep3F3 (w1 w2 w3 : Nat) : Bool :=
  w1 < 27 && w2 < 27 && w3 < 27 && !det3Zero 0 w1 w2 w3

def all5SubsetsF32HaveLine : Bool :=
  (List.range 9).all (fun m =>
    (List.range m).all (fun l =>
      (List.range l).all (fun k =>
        (List.range k).all (fun j =>
          (List.range j).all (fun i => hasLine3 [i, j, k, l, m])))))

theorem f3_2_every_5_has_line : all5SubsetsF32HaveLine = true := by decide

/-! ## Section 2. Exact Integer Dual Matrices `(Y7, YF)` & 44-Square Shifted-Cholesky Decomposition -/

def Y7Val (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => 405295020
  | 0, 1 => -34692840
  | 0, 2 => -52181064
  | 0, 3 => 15886728
  | 0, 4 => 12068316
  | 0, 5 => 2075580
  | 0, 6 => -1689363
  | 1, 0 => -34692840
  | 1, 1 => 7626294
  | 1, 2 => 2460276
  | 1, 3 => -8575866
  | 1, 4 => -2025972
  | 1, 5 => -120276
  | 1, 6 => 248508
  | 2, 0 => -52181064
  | 2, 1 => 2460276
  | 2, 2 => 16666650
  | 2, 3 => -6336954
  | 2, 4 => -878202
  | 2, 5 => -3154086
  | 2, 6 => 247572
  | 3, 0 => 15886728
  | 3, 1 => -8575866
  | 3, 2 => -6336954
  | 3, 3 => 52466625
  | 3, 4 => 415350
  | 3, 5 => 4350996
  | 3, 6 => -552006
  | 4, 0 => 12068316
  | 4, 1 => -2025972
  | 4, 2 => -878202
  | 4, 3 => 415350
  | 4, 4 => 642096
  | 4, 5 => -111033
  | 4, 6 => -62712
  | 5, 0 => 2075580
  | 5, 1 => -120276
  | 5, 2 => -3154086
  | 5, 3 => 4350996
  | 5, 4 => -111033
  | 5, 5 => 1033110
  | 5, 6 => -45864
  | 6, 0 => -1689363
  | 6, 1 => 248508
  | 6, 2 => 247572
  | 6, 3 => -552006
  | 6, 4 => -62712
  | 6, 5 => -45864
  | 6, 6 => 13104
  | _, _ => 0

def YFVal (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => 17409834
  | 0, 1 => -35748648
  | 0, 2 => 36211734
  | 1, 0 => -35748648
  | 1, 1 => 73486153
  | 1, 2 => -74437272
  | 2, 0 => 36211734
  | 2, 1 => -74437272
  | 2, 2 => 75404862
  | _, _ => 0

def sq7List : List (Int × List Int) := [
  (1, [5153664, -441168, -663552, 202016, 153464, 26392, -21482]),
  (1, [0, 552368, -238064, -856128, -117804, 6808, 12327]),
  (1, [0, 0, 771520, -628704, 21040, -243120, 6357]),
  (1, [0, 0, 0, 1506432, -60680, 88152, -11475]),
  (1, [0, 0, 0, 0, 22880, -2648, -8349]),
  (1, [0, 0, 0, 0, 0, 8624, 1423]),
  (1, [0, 0, 0, 0, 0, 0, 1144]),
  (1638, [64, 16, 0, 0, 0, 0, 0]),
  (13824, [64, 0, -16, 0, 0, 0, 0]),
  (29316, [64, 0, 0, 16, 0, 0, 0]),
  (28380, [64, 0, 0, 0, 4, 0, 0]),
  (37932, [64, 0, 0, 0, 0, 4, 0]),
  (48180, [64, 0, 0, 0, 0, 0, -1]),
  (9083, [0, 16, -16, 0, 0, 0, 0]),
  (28314, [0, 16, 0, -16, 0, 0, 0]),
  (7263, [0, 16, 0, 0, 4, 0, 0]),
  (5884, [0, 16, 0, 0, 0, 4, 0]),
  (561, [0, 16, 0, 0, 0, 0, 1]),
  (23604, [0, 0, 16, -16, 0, 0, 0]),
  (2725, [0, 0, 16, 0, -4, 0, 0]),
  (16150, [0, 0, 16, 0, 0, -4, 0]),
  (32301, [0, 0, 16, 0, 0, 0, 1]),
  (17456, [0, 0, 0, 16, 4, 0, 0]),
  (26924, [0, 0, 0, 16, 0, -4, 0]),
  (5570, [0, 0, 0, 16, 0, 0, -1]),
  (1466, [0, 0, 0, 0, 4, 4, 0]),
  (9809, [0, 0, 0, 0, 4, 0, -1]),
  (8610, [0, 0, 0, 0, 0, 4, -1]),
  (124374, [64, 0, 0, 0, 0, 0, 0]),
  (170663, [0, 16, 0, 0, 0, 0, 0]),
  (84888, [0, 0, 16, 0, 0, 0, 0]),
  (185336, [0, 0, 0, 16, 0, 0, 0]),
  (131860, [0, 0, 0, 0, 4, 0, 0]),
  (122762, [0, 0, 0, 0, 0, 4, 0]),
  (120920, [0, 0, 0, 0, 0, 0, 1])
]

def sqFList : List (Int × List Int) := [
  (1, [66748, -137106, 138883]),
  (1, [0, 3706, -3806]),
  (1, [0, 0, 746]),
  (12825, [4, -2, 0]),
  (10355, [4, 0, 1]),
  (71999, [0, 2, -1]),
  (78195, [4, 0, 0]),
  (81550, [0, 2, 0]),
  (32477, [0, 0, 1])
]

def getI (L : List Int) (i : Nat) : Int := (L[i]?).getD 0

def sumSqMat (sqs : List (Int × List Int)) (i j : Nat) : Int :=
  sqs.foldl (fun acc p => acc + p.1 * getI p.2 i * getI p.2 j) 0

theorem sq7_weights_nonneg : sq7List.all (fun p => decide (0 ≤ p.1)) = true := by decide
theorem sqF_weights_nonneg : sqFList.all (fun p => decide (0 ≤ p.1)) = true := by decide

theorem sq7_eq_Y7 :
    (List.range 7).all (fun i => (List.range 7).all (fun j =>
      decide (sumSqMat sq7List i j = 65536 * Y7Val i j))) = true := by decide

theorem sqF_eq_YF :
    (List.range 3).all (fun i => (List.range 3).all (fun j =>
      decide (sumSqMat sqFList i j = 256 * YFVal i j))) = true := by decide

/-! ## Section 3. Exact 10-Orbit Incidence Tables `B7_10`, `BF3_10` & Zero-Residual Trace Identity -/

def B7Table (k a b : Nat) : Int :=
  match k, a, b with
  | 0, 0, 0 => 1
  | 0, 1, 1 => 26
  | 1, 0, 1 => 26
  | 1, 0, 2 => 26
  | 1, 1, 0 => 26
  | 1, 1, 1 => 650
  | 1, 1, 2 => 26
  | 1, 1, 3 => 26
  | 1, 1, 4 => 624
  | 1, 2, 0 => 26
  | 1, 2, 1 => 26
  | 1, 2, 2 => 26
  | 1, 3, 1 => 26
  | 1, 3, 3 => 13
  | 1, 4, 1 => 624
  | 1, 4, 4 => 312
  | 2, 0, 4 => 312
  | 2, 0, 5 => 312
  | 2, 1, 2 => 624
  | 2, 1, 3 => 312
  | 2, 1, 4 => 7176
  | 2, 1, 5 => 624
  | 2, 1, 6 => 7488
  | 2, 2, 1 => 624
  | 2, 2, 2 => 624
  | 2, 2, 4 => 624
  | 2, 2, 5 => 624
  | 2, 3, 1 => 312
  | 2, 3, 4 => 624
  | 2, 3, 6 => 312
  | 2, 4, 0 => 312
  | 2, 4, 1 => 7176
  | 2, 4, 2 => 624
  | 2, 4, 3 => 624
  | 2, 4, 4 => 13728
  | 2, 4, 5 => 312
  | 2, 4, 6 => 7176
  | 2, 5, 0 => 312
  | 2, 5, 1 => 624
  | 2, 5, 2 => 624
  | 2, 5, 4 => 312
  | 2, 5, 5 => 312
  | 2, 6, 1 => 7488
  | 2, 6, 3 => 312
  | 2, 6, 4 => 7176
  | 2, 6, 6 => 2496
  | 3, 0, 6 => 312
  | 3, 1, 5 => 936
  | 3, 1, 6 => 7176
  | 3, 2, 4 => 936
  | 3, 2, 5 => 936
  | 3, 2, 6 => 936
  | 3, 3, 3 => 156
  | 3, 3, 4 => 312
  | 3, 3, 6 => 936
  | 3, 4, 2 => 936
  | 3, 4, 3 => 312
  | 3, 4, 4 => 9984
  | 3, 4, 5 => 1872
  | 3, 4, 6 => 20592
  | 3, 5, 1 => 936
  | 3, 5, 2 => 936
  | 3, 5, 4 => 1872
  | 3, 5, 5 => 1872
  | 3, 5, 6 => 936
  | 3, 6, 0 => 312
  | 3, 6, 1 => 7176
  | 3, 6, 2 => 936
  | 3, 6, 3 => 936
  | 3, 6, 4 => 20592
  | 3, 6, 5 => 936
  | 3, 6, 6 => 21528
  | 4, 0, 6 => 1872
  | 4, 1, 5 => 5616
  | 4, 1, 6 => 43056
  | 4, 2, 4 => 5616
  | 4, 2, 5 => 5616
  | 4, 2, 6 => 5616
  | 4, 3, 4 => 2808
  | 4, 3, 6 => 5616
  | 4, 4, 2 => 5616
  | 4, 4, 3 => 2808
  | 4, 4, 4 => 58968
  | 4, 4, 5 => 11232
  | 4, 4, 6 => 123552
  | 4, 5, 1 => 5616
  | 4, 5, 2 => 5616
  | 4, 5, 4 => 11232
  | 4, 5, 5 => 11232
  | 4, 5, 6 => 5616
  | 4, 6, 0 => 1872
  | 4, 6, 1 => 43056
  | 4, 6, 2 => 5616
  | 4, 6, 3 => 5616
  | 4, 6, 4 => 123552
  | 4, 6, 5 => 5616
  | 4, 6, 6 => 129168
  | 5, 2, 6 => 28080
  | 5, 3, 6 => 14040
  | 5, 4, 5 => 42120
  | 5, 4, 6 => 294840
  | 5, 5, 4 => 42120
  | 5, 5, 5 => 42120
  | 5, 5, 6 => 84240
  | 5, 6, 2 => 28080
  | 5, 6, 3 => 14040
  | 5, 6, 4 => 294840
  | 5, 6, 5 => 84240
  | 5, 6, 6 => 926640
  | 6, 2, 6 => 9360
  | 6, 3, 6 => 4680
  | 6, 4, 5 => 14040
  | 6, 4, 6 => 98280
  | 6, 5, 4 => 14040
  | 6, 5, 5 => 14040
  | 6, 5, 6 => 28080
  | 6, 6, 2 => 9360
  | 6, 6, 3 => 4680
  | 6, 6, 4 => 98280
  | 6, 6, 5 => 28080
  | 6, 6, 6 => 308880
  | 7, 5, 6 => 168480
  | 7, 6, 5 => 168480
  | 7, 6, 6 => 1179360
  | 8, 5, 6 => 56160
  | 8, 6, 5 => 56160
  | 8, 6, 6 => 393120
  | 9, 5, 6 => 14040
  | 9, 6, 5 => 14040
  | 9, 6, 6 => 98280
  | _, _, _ => 0

def BF3Table (k a b : Nat) : Int :=
  match k, a, b with
  | 0, 0, 0 => 9
  | 1, 0, 0 => 72
  | 1, 0, 1 => 72
  | 1, 1, 0 => 72
  | 1, 1, 1 => 36
  | 2, 0, 1 => 216
  | 2, 0, 2 => 216
  | 2, 1, 0 => 216
  | 2, 1, 1 => 432
  | 2, 1, 2 => 216
  | 2, 2, 0 => 216
  | 2, 2, 1 => 216
  | 2, 2, 2 => 72
  | 3, 0, 2 => 216
  | 3, 1, 1 => 324
  | 3, 1, 2 => 648
  | 3, 2, 0 => 216
  | 3, 2, 1 => 648
  | 3, 2, 2 => 648
  | _, _, _ => 0

def dualTrace (k : Nat) : Int :=
  ((List.range 7).foldl (fun acc a =>
      (List.range 7).foldl (fun acc2 b => acc2 + Y7Val a b * B7Table k a b) acc) 0)
  + ((List.range 3).foldl (fun acc a =>
      (List.range 3).foldl (fun acc2 b => acc2 + YFVal a b * BF3Table k a b) acc) 0)

def t1Dual : Int := 760267170
def t2Dual : Int := -2339838423

theorem dualTrace_exact :
    dualTrace 0 = t1Dual ∧ dualTrace 1 = t2Dual ∧
    (List.range 8).all (fun i => decide (dualTrace (i + 2) = 0)) = true := by decide

theorem dual_ratio_le_13_40 : 0 < t1Dual ∧ t2Dual < 0 ∧ 40 * t1Dual ≤ 13 * (-t2Dual) := by decide

/-! ## Section 4. Shallow-Depth Direct Finite Verification of `B7Table` and `BF3Table` on `F_3^3` -/

structure Vec10 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int
  c8 : Int
  c9 : Int
  deriving DecidableEq, Repr

def Vec10.zero : Vec10 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def Vec10.unit (k : Nat) : Vec10 :=
  match k with
  | 0 => ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩
  | 5 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩
  | 6 => ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩
  | 7 => ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩
  | 8 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩
  | 9 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩
  | _ => Vec10.zero

def Vec10.add (u v : Vec10) : Vec10 :=
  ⟨u.c0 + v.c0, u.c1 + v.c1, u.c2 + v.c2, u.c3 + v.c3, u.c4 + v.c4,
   u.c5 + v.c5, u.c6 + v.c6, u.c7 + v.c7, u.c8 + v.c8, u.c9 + v.c9⟩

def Vec10.scale (s : Int) (u : Vec10) : Vec10 :=
  ⟨s * u.c0, s * u.c1, s * u.c2, s * u.c3, s * u.c4,
   s * u.c5, s * u.c6, s * u.c7, s * u.c8, s * u.c9⟩

def Vec10.get (u : Vec10) : Nat → Int
  | 0 => u.c0 | 1 => u.c1 | 2 => u.c2 | 3 => u.c3 | 4 => u.c4
  | 5 => u.c5 | 6 => u.c6 | 7 => u.c7 | 8 => u.c8 | 9 => u.c9 | _ => 0

/-- Shallow recursion (`depth ≤ n`): sum `f 0 + ... + f (n-1)` without `List.foldl` stack blowup! -/
def sumVec10 : Nat → (Nat → Vec10) → Vec10
  | 0, _ => Vec10.zero
  | n + 1, f => Vec10.add (sumVec10 n f) (f n)

def countOrbSmall (rep : List Nat) (b : Nat) : Vec10 :=
  match b with
  | 0 => Vec10.unit (capOrb10 (unionS rep [0]))
  | 1 => sumVec10 26 (fun i => Vec10.unit (capOrb10 (unionS rep [i + 1])))
  | 2 => sumVec10 26 (fun i => Vec10.unit (capOrb10 (unionS rep [0, i + 1])))
  | 3 => sumVec10 26 (fun y' =>
      sumVec10 y' (fun x' =>
        if isLine3 0 (x' + 1) (y' + 1) then Vec10.unit (capOrb10 (unionS rep [x' + 1, y' + 1])) else Vec10.zero))
  | 4 => sumVec10 26 (fun y' =>
      sumVec10 y' (fun x' =>
        if !isLine3 0 (x' + 1) (y' + 1) then Vec10.unit (capOrb10 (unionS rep [x' + 1, y' + 1])) else Vec10.zero))
  | 5 => sumVec10 26 (fun y' =>
      sumVec10 y' (fun x' =>
        if !isLine3 0 (x' + 1) (y' + 1) then Vec10.unit (capOrb10 (unionS rep [0, x' + 1, y' + 1])) else Vec10.zero))
  | _ => Vec10.zero

def countOrb6Slice (rep : List Nat) (z : Nat) : Vec10 :=
  sumVec10 z (fun y =>
    if y == 0 then Vec10.zero else
    sumVec10 y (fun x =>
      if x == 0 || isLine3 x y z then Vec10.zero
      else Vec10.unit (capOrb10 (unionS rep [x, y, z]))))

def countOrb6 (rep : List Nat) : Vec10 := sumVec10 27 (countOrb6Slice rep)

def countPlaneOrb (rep : List Nat) (b : Nat) : Vec10 :=
  match b with
  | 0 => sumVec10 9 (fun i => Vec10.unit (capOrb10 (unionS rep [i])))
  | 1 => sumVec10 9 (fun j => sumVec10 j (fun i => Vec10.unit (capOrb10 (unionS rep [i, j]))))
  | 2 => sumVec10 9 (fun k => sumVec10 k (fun j => sumVec10 j (fun i =>
      if !isLine3 i j k then Vec10.unit (capOrb10 (unionS rep [i, j, k])) else Vec10.zero)))
  | _ => Vec10.zero

def B7Vec (a b : Nat) : Vec10 :=
  ⟨B7Table 0 a b, B7Table 1 a b, B7Table 2 a b, B7Table 3 a b, B7Table 4 a b,
   B7Table 5 a b, B7Table 6 a b, B7Table 7 a b, B7Table 8 a b, B7Table 9 a b⟩

def BF3Vec (a b : Nat) : Vec10 :=
  ⟨BF3Table 0 a b, BF3Table 1 a b, BF3Table 2 a b, BF3Table 3 a b, BF3Table 4 a b,
   BF3Table 5 a b, BF3Table 6 a b, BF3Table 7 a b, BF3Table 8 a b, BF3Table 9 a b⟩

theorem BF3Table_verified :
    (Vec10.scale 9 (countPlaneOrb [0] 0) = BF3Vec 0 0) ∧
    (Vec10.scale 9 (countPlaneOrb [0] 1) = BF3Vec 0 1) ∧
    (Vec10.scale 9 (countPlaneOrb [0] 2) = BF3Vec 0 2) ∧
    (Vec10.scale 36 (countPlaneOrb [0, 1] 0) = BF3Vec 1 0) ∧
    (Vec10.scale 36 (countPlaneOrb [0, 1] 1) = BF3Vec 1 1) ∧
    (Vec10.scale 36 (countPlaneOrb [0, 1] 2) = BF3Vec 1 2) ∧
    (Vec10.scale 72 (countPlaneOrb [0, 1, 3] 0) = BF3Vec 2 0) ∧
    (Vec10.scale 72 (countPlaneOrb [0, 1, 3] 1) = BF3Vec 2 1) ∧
    (Vec10.scale 72 (countPlaneOrb [0, 1, 3] 2) = BF3Vec 2 2) := by decide

theorem B7Table_symm :
    (List.range 10).all (fun k => (List.range 7).all (fun a => (List.range 7).all (fun b =>
      decide (B7Table k a b = B7Table k b a)))) = true := by decide

theorem B7Table_row0_small :
    (List.range 6).all (fun b => decide (Vec10.scale 1 (countOrbSmall [0] b) = B7Vec 0 b)) = true := by decide
theorem B7Table_row1_small :
    (List.range 6).all (fun b => decide (Vec10.scale 26 (countOrbSmall [1] b) = B7Vec 1 b)) = true := by decide
theorem B7Table_row2_small :
    (List.range 6).all (fun b => decide (Vec10.scale 26 (countOrbSmall [0, 1] b) = B7Vec 2 b)) = true := by decide
theorem B7Table_row3_small :
    (List.range 6).all (fun b => decide (Vec10.scale 13 (countOrbSmall [1, 2] b) = B7Vec 3 b)) = true := by decide
theorem B7Table_row4_small :
    (List.range 6).all (fun b => decide (Vec10.scale 312 (countOrbSmall [1, 3] b) = B7Vec 4 b)) = true := by decide
theorem B7Table_row5_small :
    (List.range 6).all (fun b => decide (Vec10.scale 312 (countOrbSmall [0, 1, 3] b) = B7Vec 5 b)) = true := by decide
theorem B7Table_row6_small :
    (List.range 6).all (fun b => decide (Vec10.add (Vec10.add (Vec10.scale 312 (countOrbSmall [1, 2, 3] b)) (Vec10.scale 312 (countOrbSmall [1, 3, 4] b))) (Vec10.scale 1872 (countOrbSmall [1, 3, 9] b)) = B7Vec 6 b)) = true := by decide

def expected6_lin (z : Nat) : Vec10 :=
  match z with
  | 2 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 3 => ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
  | 4 => ⟨0, 0, 0, 3, 0, 0, 0, 0, 0, 0⟩
  | 5 => ⟨0, 0, 0, 3, 0, 0, 0, 0, 0, 0⟩
  | 6 => ⟨0, 0, 0, 3, 0, 0, 0, 0, 0, 0⟩
  | 7 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 8 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 9 => ⟨0, 0, 0, 0, 3, 9, 0, 0, 0, 0⟩
  | 10 => ⟨0, 0, 0, 0, 3, 12, 0, 1, 2, 0⟩
  | 11 => ⟨0, 0, 0, 0, 3, 15, 0, 2, 4, 0⟩
  | 12 => ⟨0, 0, 0, 0, 3, 15, 3, 7, 5, 0⟩
  | 13 => ⟨0, 0, 0, 0, 3, 18, 3, 10, 7, 1⟩
  | 14 => ⟨0, 0, 0, 0, 3, 21, 3, 13, 9, 2⟩
  | 15 => ⟨0, 0, 0, 0, 3, 21, 6, 20, 9, 1⟩
  | 16 => ⟨0, 0, 0, 0, 3, 24, 6, 25, 12, 2⟩
  | 17 => ⟨0, 0, 0, 0, 3, 27, 6, 30, 15, 3⟩
  | 18 => ⟨0, 0, 0, 0, 3, 18, 9, 24, 3, 3⟩
  | 19 => ⟨0, 0, 0, 0, 3, 21, 9, 28, 6, 3⟩
  | 20 => ⟨0, 0, 0, 0, 3, 24, 9, 32, 9, 3⟩
  | 21 => ⟨0, 0, 0, 0, 3, 24, 12, 40, 10, 3⟩
  | 22 => ⟨0, 0, 0, 0, 3, 27, 12, 46, 13, 4⟩
  | 23 => ⟨0, 0, 0, 0, 3, 30, 12, 52, 16, 5⟩
  | 24 => ⟨0, 0, 0, 0, 3, 30, 15, 62, 16, 4⟩
  | 25 => ⟨0, 0, 0, 0, 3, 33, 15, 70, 20, 5⟩
  | 26 => ⟨0, 0, 0, 0, 3, 36, 15, 78, 24, 6⟩
  | _ => Vec10.zero

private theorem slice6_lin_c0 : countOrb6Slice [1, 2, 3] 0 = expected6_lin 0 ∧ countOrb6Slice [1, 2, 3] 1 = expected6_lin 1 ∧ countOrb6Slice [1, 2, 3] 2 = expected6_lin 2 ∧ countOrb6Slice [1, 2, 3] 3 = expected6_lin 3 ∧ countOrb6Slice [1, 2, 3] 4 = expected6_lin 4 ∧ countOrb6Slice [1, 2, 3] 5 = expected6_lin 5 ∧ countOrb6Slice [1, 2, 3] 6 = expected6_lin 6 := by decide
private theorem slice6_lin_c1 : countOrb6Slice [1, 2, 3] 7 = expected6_lin 7 ∧ countOrb6Slice [1, 2, 3] 8 = expected6_lin 8 ∧ countOrb6Slice [1, 2, 3] 9 = expected6_lin 9 ∧ countOrb6Slice [1, 2, 3] 10 = expected6_lin 10 ∧ countOrb6Slice [1, 2, 3] 11 = expected6_lin 11 := by decide
private theorem slice6_lin_c2 : countOrb6Slice [1, 2, 3] 12 = expected6_lin 12 ∧ countOrb6Slice [1, 2, 3] 13 = expected6_lin 13 ∧ countOrb6Slice [1, 2, 3] 14 = expected6_lin 14 ∧ countOrb6Slice [1, 2, 3] 15 = expected6_lin 15 ∧ countOrb6Slice [1, 2, 3] 16 = expected6_lin 16 := by decide
private theorem slice6_lin_c3 : countOrb6Slice [1, 2, 3] 17 = expected6_lin 17 ∧ countOrb6Slice [1, 2, 3] 18 = expected6_lin 18 ∧ countOrb6Slice [1, 2, 3] 19 = expected6_lin 19 ∧ countOrb6Slice [1, 2, 3] 20 = expected6_lin 20 ∧ countOrb6Slice [1, 2, 3] 21 = expected6_lin 21 := by decide
private theorem slice6_lin_c4 : countOrb6Slice [1, 2, 3] 22 = expected6_lin 22 ∧ countOrb6Slice [1, 2, 3] 23 = expected6_lin 23 ∧ countOrb6Slice [1, 2, 3] 24 = expected6_lin 24 ∧ countOrb6Slice [1, 2, 3] 25 = expected6_lin 25 ∧ countOrb6Slice [1, 2, 3] 26 = expected6_lin 26 := by decide
theorem countOrb6_lin_eq : countOrb6 [1, 2, 3] = sumVec10 27 expected6_lin := by
  unfold countOrb6
  have h0 := slice6_lin_c0; have h1 := slice6_lin_c1; have h2 := slice6_lin_c2
  have h3 := slice6_lin_c3; have h4 := slice6_lin_c4
  simp only [sumVec10,
    h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2,
    h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2,
    h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2,
    h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2,
    h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2]

def expected6_cop (z : Nat) : Vec10 :=
  match z with
  | 2 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩
  | 4 => ⟨0, 0, 1, 2, 0, 0, 0, 0, 0, 0⟩
  | 5 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 6 => ⟨0, 0, 0, 3, 0, 0, 0, 0, 0, 0⟩
  | 7 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 8 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 9 => ⟨0, 0, 0, 0, 3, 6, 0, 0, 0, 0⟩
  | 10 => ⟨0, 0, 0, 0, 3, 9, 0, 1, 1, 0⟩
  | 11 => ⟨0, 0, 0, 0, 3, 12, 0, 2, 2, 0⟩
  | 12 => ⟨0, 0, 0, 0, 3, 12, 3, 5, 3, 1⟩
  | 13 => ⟨0, 0, 0, 0, 3, 15, 3, 8, 5, 1⟩
  | 14 => ⟨0, 0, 0, 0, 3, 18, 3, 11, 7, 1⟩
  | 15 => ⟨0, 0, 0, 0, 3, 18, 6, 16, 7, 1⟩
  | 16 => ⟨0, 0, 0, 0, 3, 21, 6, 21, 9, 2⟩
  | 17 => ⟨0, 0, 0, 0, 3, 24, 6, 26, 11, 3⟩
  | 18 => ⟨0, 0, 0, 0, 3, 15, 9, 20, 3, 2⟩
  | 19 => ⟨0, 0, 0, 0, 3, 18, 9, 24, 5, 2⟩
  | 20 => ⟨0, 0, 0, 0, 3, 21, 9, 28, 7, 2⟩
  | 21 => ⟨0, 0, 0, 0, 3, 21, 12, 34, 8, 3⟩
  | 22 => ⟨0, 0, 0, 0, 3, 24, 12, 40, 11, 3⟩
  | 23 => ⟨0, 0, 0, 0, 3, 27, 12, 46, 14, 3⟩
  | 24 => ⟨0, 0, 0, 0, 3, 27, 15, 54, 14, 3⟩
  | 25 => ⟨0, 0, 0, 0, 3, 30, 15, 62, 17, 4⟩
  | 26 => ⟨0, 0, 0, 0, 3, 33, 15, 70, 20, 5⟩
  | _ => Vec10.zero

private theorem slice6_cop_c0 : countOrb6Slice [1, 3, 4] 0 = expected6_cop 0 ∧ countOrb6Slice [1, 3, 4] 1 = expected6_cop 1 ∧ countOrb6Slice [1, 3, 4] 2 = expected6_cop 2 ∧ countOrb6Slice [1, 3, 4] 3 = expected6_cop 3 ∧ countOrb6Slice [1, 3, 4] 4 = expected6_cop 4 ∧ countOrb6Slice [1, 3, 4] 5 = expected6_cop 5 ∧ countOrb6Slice [1, 3, 4] 6 = expected6_cop 6 := by decide
private theorem slice6_cop_c1 : countOrb6Slice [1, 3, 4] 7 = expected6_cop 7 ∧ countOrb6Slice [1, 3, 4] 8 = expected6_cop 8 ∧ countOrb6Slice [1, 3, 4] 9 = expected6_cop 9 ∧ countOrb6Slice [1, 3, 4] 10 = expected6_cop 10 ∧ countOrb6Slice [1, 3, 4] 11 = expected6_cop 11 := by decide
private theorem slice6_cop_c2 : countOrb6Slice [1, 3, 4] 12 = expected6_cop 12 ∧ countOrb6Slice [1, 3, 4] 13 = expected6_cop 13 ∧ countOrb6Slice [1, 3, 4] 14 = expected6_cop 14 ∧ countOrb6Slice [1, 3, 4] 15 = expected6_cop 15 ∧ countOrb6Slice [1, 3, 4] 16 = expected6_cop 16 := by decide
private theorem slice6_cop_c3 : countOrb6Slice [1, 3, 4] 17 = expected6_cop 17 ∧ countOrb6Slice [1, 3, 4] 18 = expected6_cop 18 ∧ countOrb6Slice [1, 3, 4] 19 = expected6_cop 19 ∧ countOrb6Slice [1, 3, 4] 20 = expected6_cop 20 ∧ countOrb6Slice [1, 3, 4] 21 = expected6_cop 21 := by decide
private theorem slice6_cop_c4 : countOrb6Slice [1, 3, 4] 22 = expected6_cop 22 ∧ countOrb6Slice [1, 3, 4] 23 = expected6_cop 23 ∧ countOrb6Slice [1, 3, 4] 24 = expected6_cop 24 ∧ countOrb6Slice [1, 3, 4] 25 = expected6_cop 25 ∧ countOrb6Slice [1, 3, 4] 26 = expected6_cop 26 := by decide
theorem countOrb6_cop_eq : countOrb6 [1, 3, 4] = sumVec10 27 expected6_cop := by
  unfold countOrb6
  have h0 := slice6_cop_c0; have h1 := slice6_cop_c1; have h2 := slice6_cop_c2
  have h3 := slice6_cop_c3; have h4 := slice6_cop_c4
  simp only [sumVec10,
    h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2,
    h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2,
    h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2,
    h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2,
    h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2]

def expected6_non (z : Nat) : Vec10 :=
  match z with
  | 2 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 1, 2, 0, 0, 0, 0⟩
  | 5 => ⟨0, 0, 0, 0, 1, 2, 0, 0, 0, 0⟩
  | 6 => ⟨0, 0, 0, 0, 1, 4, 0, 0, 0, 0⟩
  | 7 => ⟨0, 0, 0, 0, 1, 4, 0, 0, 0, 0⟩
  | 8 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 9 => ⟨0, 0, 1, 0, 10, 6, 0, 0, 0, 0⟩
  | 10 => ⟨0, 0, 0, 0, 3, 9, 6, 4, 2, 0⟩
  | 11 => ⟨0, 0, 0, 0, 3, 9, 6, 4, 2, 0⟩
  | 12 => ⟨0, 0, 0, 0, 3, 12, 9, 13, 2, 1⟩
  | 13 => ⟨0, 0, 0, 0, 3, 15, 9, 17, 5, 1⟩
  | 14 => ⟨0, 0, 0, 3, 0, 27, 0, 18, 9, 3⟩
  | 15 => ⟨0, 0, 0, 0, 3, 18, 9, 20, 7, 2⟩
  | 16 => ⟨0, 0, 0, 3, 0, 30, 0, 21, 12, 4⟩
  | 17 => ⟨0, 0, 0, 0, 3, 24, 9, 29, 12, 4⟩
  | 18 => ⟨0, 0, 0, 0, 3, 21, 12, 36, 7, 1⟩
  | 19 => ⟨0, 0, 0, 0, 3, 21, 12, 36, 7, 1⟩
  | 20 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 21 => ⟨0, 0, 0, 0, 3, 24, 12, 41, 10, 2⟩
  | 22 => ⟨0, 0, 0, 3, 0, 42, 0, 46, 20, 5⟩
  | 23 => ⟨0, 0, 0, 0, 3, 30, 12, 52, 17, 4⟩
  | 24 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 25 => ⟨0, 0, 0, 0, 3, 33, 12, 59, 20, 5⟩
  | 26 => ⟨0, 0, 0, 0, 3, 36, 12, 66, 24, 6⟩
  | _ => Vec10.zero

private theorem slice6_non_c0 : countOrb6Slice [1, 3, 9] 0 = expected6_non 0 ∧ countOrb6Slice [1, 3, 9] 1 = expected6_non 1 ∧ countOrb6Slice [1, 3, 9] 2 = expected6_non 2 ∧ countOrb6Slice [1, 3, 9] 3 = expected6_non 3 ∧ countOrb6Slice [1, 3, 9] 4 = expected6_non 4 ∧ countOrb6Slice [1, 3, 9] 5 = expected6_non 5 ∧ countOrb6Slice [1, 3, 9] 6 = expected6_non 6 := by decide
private theorem slice6_non_c1 : countOrb6Slice [1, 3, 9] 7 = expected6_non 7 ∧ countOrb6Slice [1, 3, 9] 8 = expected6_non 8 ∧ countOrb6Slice [1, 3, 9] 9 = expected6_non 9 ∧ countOrb6Slice [1, 3, 9] 10 = expected6_non 10 ∧ countOrb6Slice [1, 3, 9] 11 = expected6_non 11 := by decide
private theorem slice6_non_c2 : countOrb6Slice [1, 3, 9] 12 = expected6_non 12 ∧ countOrb6Slice [1, 3, 9] 13 = expected6_non 13 ∧ countOrb6Slice [1, 3, 9] 14 = expected6_non 14 ∧ countOrb6Slice [1, 3, 9] 15 = expected6_non 15 ∧ countOrb6Slice [1, 3, 9] 16 = expected6_non 16 := by decide
private theorem slice6_non_c3 : countOrb6Slice [1, 3, 9] 17 = expected6_non 17 ∧ countOrb6Slice [1, 3, 9] 18 = expected6_non 18 ∧ countOrb6Slice [1, 3, 9] 19 = expected6_non 19 ∧ countOrb6Slice [1, 3, 9] 20 = expected6_non 20 ∧ countOrb6Slice [1, 3, 9] 21 = expected6_non 21 := by decide
private theorem slice6_non_c4 : countOrb6Slice [1, 3, 9] 22 = expected6_non 22 ∧ countOrb6Slice [1, 3, 9] 23 = expected6_non 23 ∧ countOrb6Slice [1, 3, 9] 24 = expected6_non 24 ∧ countOrb6Slice [1, 3, 9] 25 = expected6_non 25 ∧ countOrb6Slice [1, 3, 9] 26 = expected6_non 26 := by decide
theorem countOrb6_non_eq : countOrb6 [1, 3, 9] = sumVec10 27 expected6_non := by
  unfold countOrb6
  have h0 := slice6_non_c0; have h1 := slice6_non_c1; have h2 := slice6_non_c2
  have h3 := slice6_non_c3; have h4 := slice6_non_c4
  simp only [sumVec10,
    h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2,
    h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2,
    h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2,
    h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2,
    h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2]

theorem B7Table_66_verified :
    Vec10.add (Vec10.add (Vec10.scale 312 (sumVec10 27 expected6_lin)) (Vec10.scale 312 (sumVec10 27 expected6_cop))) (Vec10.scale 1872 (sumVec10 27 expected6_non)) = B7Vec 6 6 := by decide

/-! ## Section 5. Exact `AGL(3, 3)` Canonicalizer Witnesses for All 17 5-Caps & 108 6-Caps Extending `{0, 1, 3, 9}` -/

def wit5Frame (u : Nat) : Nat × Nat × Nat × Nat :=
  match u with
  | 4 => (0, 1, 3, 9)
  | 5 => (0, 1, 5, 9)
  | 7 => (0, 3, 7, 9)
  | 10 => (0, 1, 9, 3)
  | 11 => (0, 1, 11, 3)
  | 12 => (0, 3, 9, 1)
  | 13 => (0, 1, 3, 9)
  | 14 => (1, 5, 11, 2)
  | 15 => (0, 3, 15, 1)
  | 16 => (1, 5, 15, 2)
  | 17 => (0, 1, 3, 17)
  | 19 => (0, 9, 19, 3)
  | 21 => (0, 9, 21, 1)
  | 22 => (1, 11, 21, 2)
  | 23 => (0, 1, 9, 23)
  | 25 => (0, 3, 9, 25)
  | 26 => (1, 5, 11, 25)
  | _ => (0, 1, 3, 9)

def wit6Frame (u v : Nat) : Nat × Nat × Nat × Nat :=
  match u, v with
  | 4, 10 => (0, 1, 3, 9)
  | 4, 11 => (0, 1, 3, 11)
  | 4, 12 => (0, 3, 1, 9)
  | 4, 13 => (0, 1, 3, 9)
  | 4, 14 => (1, 2, 3, 11)
  | 4, 15 => (0, 3, 1, 15)
  | 4, 16 => (1, 2, 3, 15)
  | 4, 17 => (0, 1, 3, 17)
  | 4, 19 => (0, 9, 19, 3)
  | 4, 21 => (0, 9, 21, 1)
  | 4, 22 => (0, 1, 3, 9)
  | 4, 23 => (1, 11, 22, 2)
  | 4, 25 => (3, 15, 22, 6)
  | 5, 10 => (0, 1, 5, 9)
  | 5, 11 => (0, 1, 5, 11)
  | 5, 12 => (0, 1, 5, 9)
  | 5, 13 => (1, 2, 5, 11)
  | 5, 14 => (0, 5, 1, 9)
  | 5, 15 => (0, 1, 5, 15)
  | 5, 16 => (0, 5, 1, 16)
  | 5, 17 => (1, 2, 5, 16)
  | 5, 19 => (0, 9, 19, 5)
  | 5, 21 => (0, 1, 5, 9)
  | 5, 22 => (1, 11, 21, 2)
  | 5, 23 => (0, 9, 23, 1)
  | 5, 26 => (3, 15, 23, 7)
  | 7, 10 => (0, 3, 7, 9)
  | 7, 11 => (0, 3, 7, 11)
  | 7, 12 => (0, 3, 7, 9)
  | 7, 13 => (3, 6, 7, 15)
  | 7, 14 => (0, 7, 3, 14)
  | 7, 15 => (0, 3, 7, 15)
  | 7, 16 => (0, 7, 3, 9)
  | 7, 17 => (3, 6, 7, 14)
  | 7, 19 => (0, 3, 7, 9)
  | 7, 21 => (0, 9, 21, 7)
  | 7, 22 => (1, 11, 21, 6)
  | 7, 25 => (0, 9, 25, 3)
  | 7, 26 => (1, 11, 25, 5)
  | 10, 12 => (0, 9, 1, 3)
  | 10, 13 => (0, 1, 9, 3)
  | 10, 14 => (1, 2, 9, 5)
  | 10, 15 => (0, 3, 15, 1)
  | 10, 16 => (0, 1, 9, 3)
  | 10, 17 => (1, 5, 16, 2)
  | 10, 21 => (0, 9, 1, 21)
  | 10, 22 => (1, 2, 9, 21)
  | 10, 23 => (0, 1, 9, 23)
  | 10, 25 => (9, 21, 16, 18)
  | 11, 12 => (0, 1, 11, 3)
  | 11, 13 => (1, 2, 11, 5)
  | 11, 14 => (0, 11, 1, 3)
  | 11, 15 => (0, 1, 11, 3)
  | 11, 16 => (1, 5, 15, 2)
  | 11, 17 => (0, 3, 17, 1)
  | 11, 21 => (0, 1, 11, 21)
  | 11, 22 => (0, 11, 1, 22)
  | 11, 23 => (1, 2, 11, 22)
  | 11, 26 => (9, 21, 17, 19)
  | 12, 13 => (0, 3, 9, 1)
  | 12, 14 => (0, 1, 14, 3)
  | 12, 16 => (3, 6, 9, 7)
  | 12, 17 => (3, 7, 14, 6)
  | 12, 19 => (0, 9, 3, 19)
  | 12, 22 => (3, 6, 9, 19)
  | 12, 23 => (9, 19, 14, 18)
  | 12, 25 => (0, 3, 9, 25)
  | 13, 14 => (1, 5, 11, 2)
  | 13, 15 => (3, 6, 15, 7)
  | 13, 16 => (3, 7, 15, 6)
  | 13, 19 => (9, 18, 19, 21)
  | 13, 21 => (9, 18, 21, 19)
  | 13, 22 => (9, 19, 21, 18)
  | 14, 15 => (3, 7, 11, 6)
  | 14, 17 => (3, 6, 14, 7)
  | 14, 19 => (0, 19, 9, 14)
  | 14, 21 => (3, 7, 11, 18)
  | 14, 23 => (9, 18, 14, 19)
  | 14, 26 => (1, 5, 11, 25)
  | 15, 16 => (0, 15, 1, 3)
  | 15, 17 => (0, 1, 17, 3)
  | 15, 19 => (0, 3, 15, 19)
  | 15, 22 => (0, 15, 3, 22)
  | 15, 25 => (3, 6, 15, 22)
  | 15, 26 => (9, 19, 17, 21)
  | 16, 17 => (1, 2, 16, 5)
  | 16, 19 => (1, 5, 15, 18)
  | 16, 21 => (0, 21, 9, 16)
  | 16, 25 => (9, 18, 16, 21)
  | 16, 26 => (3, 7, 15, 23)
  | 17, 23 => (17, 22, 23, 25)
  | 17, 25 => (17, 22, 25, 23)
  | 17, 26 => (17, 23, 25, 22)
  | 19, 21 => (0, 9, 19, 21)
  | 19, 22 => (0, 19, 3, 9)
  | 19, 23 => (9, 18, 19, 14)
  | 19, 25 => (0, 3, 25, 9)
  | 19, 26 => (1, 5, 25, 11)
  | 21, 22 => (0, 21, 1, 9)
  | 21, 23 => (0, 1, 23, 9)
  | 21, 25 => (9, 18, 21, 16)
  | 21, 26 => (3, 7, 23, 15)
  | 22, 23 => (1, 2, 22, 11)
  | 22, 25 => (3, 6, 22, 15)
  | 22, 26 => (9, 19, 21, 17)
  | 23, 25 => (23, 16, 25, 17)
  | 23, 26 => (23, 17, 25, 16)
  | 25, 26 => (25, 17, 23, 14)
  | _, _ => (0, 1, 3, 9)

theorem wit5_all_verified :
    (List.range 27).all (fun u =>
      let S := sortDedup [0, 1, 3, 9, u]
      if S.length == 5 && !hasLine3 S then
        let k := capOrb10 S
        let (q0, w1, w2, w3) := wit5Frame u
        q0 < 27 && isLinIndep3F3 w1 w2 w3 &&
        sortDedup ((canonRep10 k).map (applyAGL3 q0 w1 w2 w3)) == S
      else true) = true := by decide

theorem wit6_all_verified :
    (List.range 27).all (fun v => (List.range v).all (fun u =>
      let S := sortDedup [0, 1, 3, 9, u, v]
      if S.length == 6 && !hasLine3 S then
        let k := capOrb10 S
        let (q0, w1, w2, w3) := wit6Frame u v
        q0 < 27 && isLinIndep3F3 w1 w2 w3 &&
        sortDedup ((canonRep10 k).map (applyAGL3 q0 w1 w2 w3)) == S
      else true)) = true := by decide

end Lasserre3CapSetData
