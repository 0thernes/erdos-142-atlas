import SheraliAdams1

/-!
# Exact Block Certificates and P1 Theorem 5.10 (`SA_1(N) = 4N/7` for `N ≥ 11`)

Kernel-checked exact rational dual certificates for `N = 3..17` (from `lab/astra_sa_blocks/certificates.json`),
explicit primal witnesses for `N = 8` (`60/13`) and `N = 10` (`166/29`), and the all-length Theorem 5.10.
Zero `sorry`, zero `native_decide`, zero Mathlib, standard axioms only.
-/

namespace SheraliAdams1

set_option maxRecDepth 20000

private def dualCert_3 : List (SA1Row × Nat) :=
  [(.edge 0 1, 1)]

private theorem dualCert_3_ok : checkDual 3 true 1 2 dualCert_3 = true := by
  decide

theorem sa1_upper_3 {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1Feasible 3 D X Y) : (1 : Int) * sumX 3 X ≤ (2 : Int) * (D : Int) := by
  have hraw := dual_sound_linear h dualCert_3_ok
  omega

private def dualCert_4 : List (SA1Row × Nat) :=
  [(.edge 0 1, 1), (.hiS 3, 1)]

private theorem dualCert_4_ok : checkDual 4 true 1 3 dualCert_4 = true := by
  decide

theorem sa1_upper_4 {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1Feasible 4 D X Y) : (1 : Int) * sumX 4 X ≤ (3 : Int) * (D : Int) := by
  have hraw := dual_sound_linear h dualCert_4_ok
  omega

private def dualCert_5 : List (SA1Row × Nat) :=
  [(.edge 0 2, 1), (.hiS 1, 1), (.hiS 3, 1)]

private theorem dualCert_5_ok : checkDual 5 true 1 4 dualCert_5 = true := by
  decide

theorem sa1_upper_5 {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1Feasible 5 D X Y) : (1 : Int) * sumX 5 X ≤ (4 : Int) * (D : Int) := by
  have hraw := dual_sound_linear h dualCert_5_ok
  omega

private def dualCert_6 : List (SA1Row × Nat) :=
  [(.edge 0 1, 1), (.edge 3 1, 1)]

private theorem dualCert_6_ok : checkDual 6 true 1 4 dualCert_6 = true := by
  decide

theorem sa1_upper_6 {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1Feasible 6 D X Y) : (1 : Int) * sumX 6 X ≤ (4 : Int) * (D : Int) := by
  have hraw := dual_sound_linear h dualCert_6_ok
  omega

private def dualCert_7 : List (SA1Row × Nat) :=
  [(.cLift 0 1 3, 1), (.cLift 4 1 3, 1), (.xLift 0 3 3, 1), (.xLift 1 1 3, 1), (.xLift 3 1 3, 1)]

private theorem dualCert_7_ok : checkDual 7 true 1 4 dualCert_7 = true := by
  decide

theorem sa1_upper_7 {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1Feasible 7 D X Y) : (1 : Int) * sumX 7 X ≤ (4 : Int) * (D : Int) := by
  have hraw := dual_sound_linear h dualCert_7_ok
  omega

private def dualCert_8 : List (SA1Row × Nat) :=
  [(.cLift 0 1 3, 3), (.cLift 0 2 1, 7), (.cLift 0 2 6, 2), (.cLift 0 3 2, 2), (.cLift 2 2 1, 2), (.cLift 3 1 6, 2), (.cLift 3 1 7, 3), (.cLift 3 2 6, 2), (.cLift 4 1 7, 6), (.cLift 5 1 3, 1), (.xLift 0 1 0, 1), (.xLift 0 1 1, 4), (.xLift 0 1 2, 1), (.xLift 0 3 1, 2), (.xLift 0 3 3, 3), (.xLift 0 3 6, 2), (.xLift 1 1 2, 4), (.xLift 1 1 3, 1), (.xLift 1 3 4, 9), (.xLift 2 2 6, 4), (.xLift 3 2 5, 1), (.xLift 3 2 7, 4), (.xLift 5 1 6, 4), (.xLift 5 1 7, 4)]

private theorem dualCert_8_ok : checkDual 8 true 13 60 dualCert_8 = true := by
  decide

theorem sa1_upper_8 {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1Feasible 8 D X Y) : (13 : Int) * sumX 8 X ≤ (60 : Int) * (D : Int) := by
  have hraw := dual_sound_linear h dualCert_8_ok
  omega

private def dualCert_9 : List (SA1Row × Nat) :=
  [(.cLift 0 1 3, 1), (.cLift 0 1 4, 1), (.cLift 0 2 1, 1), (.cLift 1 2 2, 2), (.cLift 1 2 4, 1), (.cLift 2 2 0, 2), (.cLift 2 2 8, 1), (.cLift 3 2 4, 1), (.cLift 3 2 6, 2), (.cLift 4 1 8, 1), (.cLift 4 2 0, 1), (.cLift 5 1 8, 2), (.cLift 6 1 4, 2), (.xLift 0 1 0, 1), (.xLift 0 1 2, 1), (.xLift 0 2 4, 1), (.xLift 0 3 0, 1), (.xLift 0 3 6, 2), (.xLift 0 4 4, 3), (.xLift 0 4 8, 1), (.xLift 1 1 2, 2), (.xLift 1 1 3, 1), (.xLift 1 3 4, 3), (.xLift 2 3 5, 2), (.xLift 2 3 8, 1), (.xLift 3 1 4, 2), (.xLift 4 1 6, 2), (.xLift 6 1 6, 2), (.xLift 6 1 8, 2)]

private theorem dualCert_9_ok : checkDual 9 true 7 36 dualCert_9 = true := by
  decide

theorem sa1_upper_9 {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1Feasible 9 D X Y) : (7 : Int) * sumX 9 X ≤ (36 : Int) * (D : Int) := by
  have hraw := dual_sound_linear h dualCert_9_ok
  omega

private def dualCert_10 : List (SA1Row × Nat) :=
  [(.cLift 0 1 3, 38), (.cLift 0 2 1, 24), (.cLift 0 3 4, 7), (.cLift 0 4 2, 26), (.cLift 1 3 5, 23), (.cLift 1 4 3, 40), (.cLift 1 4 7, 19), (.cLift 2 1 0, 9), (.cLift 2 2 0, 5), (.cLift 2 3 4, 37), (.cLift 3 2 9, 23), (.cLift 3 3 0, 5), (.cLift 3 3 5, 23), (.cLift 4 2 0, 42), (.cLift 5 2 8, 26), (.cLift 6 1 9, 63), (.cLift 7 1 4, 5), (.xLift 0 1 0, 20), (.xLift 0 1 1, 4), (.xLift 0 1 2, 20), (.xLift 0 2 4, 63), (.xLift 0 3 0, 52), (.xLift 0 4 8, 42), (.xLift 0 4 9, 5), (.xLift 1 1 3, 38), (.xLift 1 2 3, 40), (.xLift 1 3 1, 19), (.xLift 1 3 4, 5), (.xLift 1 4 5, 23), (.xLift 2 3 8, 26), (.xLift 3 1 4, 7), (.xLift 3 1 5, 23), (.xLift 3 3 9, 63), (.xLift 4 1 4, 7), (.xLift 4 1 5, 23), (.xLift 5 2 5, 23), (.xLift 5 2 7, 19), (.xLift 7 1 7, 14), (.xLift 7 1 8, 12), (.xLift 7 1 9, 72)]

private theorem dualCert_10_ok : checkDual 10 true 145 830 dualCert_10 = true := by
  decide

theorem sa1_upper_10 {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1Feasible 10 D X Y) : (29 : Int) * sumX 10 X ≤ (166 : Int) * (D : Int) := by
  have hraw := dual_sound_linear h dualCert_10_ok
  omega

private def dualCert_11 : List (SA1Row × Nat) :=
  [(.cLift 0 1 3, 128), (.cLift 0 1 5, 9), (.cLift 0 2 1, 109), (.cLift 0 2 3, 22), (.cLift 0 2 8, 19), (.cLift 0 3 2, 12), (.cLift 0 3 5, 116), (.cLift 0 4 5, 25), (.cLift 0 5 4, 50), (.cLift 0 5 8, 3), (.cLift 1 3 5, 41), (.cLift 2 4 0, 150), (.cLift 3 2 1, 22), (.cLift 3 2 9, 97), (.cLift 4 2 7, 97), (.cLift 4 3 6, 3), (.cLift 5 2 1, 69), (.cLift 6 1 10, 10), (.cLift 6 1 4, 9), (.cLift 6 2 9, 97), (.cLift 8 1 7, 122), (.xLift 0 1 0, 86), (.xLift 0 1 1, 23), (.xLift 0 1 2, 76), (.xLift 0 3 0, 150), (.xLift 0 4 0, 22), (.xLift 0 4 4, 28), (.xLift 0 5 0, 150), (.xLift 1 1 1, 10), (.xLift 1 1 3, 140), (.xLift 1 3 1, 91), (.xLift 1 3 4, 18), (.xLift 1 4 1, 69), (.xLift 1 4 5, 72), (.xLift 2 1 3, 22), (.xLift 2 2 6, 12), (.xLift 2 3 5, 9), (.xLift 2 3 8, 19), (.xLift 3 1 5, 116), (.xLift 3 3 9, 97), (.xLift 4 3 10, 47), (.xLift 4 3 4, 3), (.xLift 4 3 7, 85), (.xLift 5 1 5, 16), (.xLift 5 1 6, 100), (.xLift 5 2 5, 25), (.xLift 6 2 10, 13), (.xLift 7 1 7, 219), (.xLift 8 1 9, 97)]

private theorem dualCert_11_ok : checkDual 11 true 385 2420 dualCert_11 = true := by
  decide

theorem sa1_upper_11 {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1Feasible 11 D X Y) : (7 : Int) * sumX 11 X ≤ (44 : Int) * (D : Int) := by
  have hraw := dual_sound_linear h dualCert_11_ok
  omega

private def dualCert_12 : List (SA1Row × Nat) :=
  [(.cLift 0 1 3, 49), (.cLift 0 1 4, 14), (.cLift 0 1 6, 6), (.cLift 0 3 5, 22), (.cLift 0 4 2, 25), (.cLift 0 4 6, 11), (.cLift 0 5 4, 59), (.cLift 0 5 6, 2), (.cLift 1 1 0, 7), (.cLift 1 2 2, 25), (.cLift 1 2 6, 5), (.cLift 1 3 3, 8), (.cLift 1 5 3, 57), (.cLift 1 5 5, 8), (.cLift 1 5 7, 14), (.cLift 2 1 0, 3), (.cLift 4 1 8, 2), (.cLift 4 2 5, 8), (.cLift 5 2 8, 30), (.cLift 6 1 9, 16), (.cLift 6 2 11, 5), (.cLift 6 2 5, 14), (.cLift 7 1 11, 51), (.cLift 7 2 10, 59), (.cLift 8 1 11, 14), (.cLift 8 1 5, 8), (.cLift 9 1 6, 6), (.xLift 0 1 1, 7), (.xLift 0 2 0, 35), (.xLift 0 2 4, 39), (.xLift 0 3 0, 19), (.xLift 0 3 3, 40), (.xLift 0 4 4, 2), (.xLift 0 5 5, 22), (.xLift 1 1 1, 18), (.xLift 1 1 3, 74), (.xLift 1 2 3, 22), (.xLift 1 3 1, 14), (.xLift 1 4 5, 8), (.xLift 1 5 6, 11), (.xLift 2 3 2, 25), (.xLift 2 4 6, 6), (.xLift 3 1 4, 8), (.xLift 3 3 6, 22), (.xLift 3 4 11, 57), (.xLift 3 4 7, 8), (.xLift 4 1 5, 59), (.xLift 4 2 6, 11), (.xLift 4 3 10, 59), (.xLift 5 3 11, 8), (.xLift 5 3 8, 62), (.xLift 6 1 7, 14), (.xLift 6 2 6, 2), (.xLift 7 1 7, 16), (.xLift 8 1 9, 46), (.xLift 9 1 10, 13), (.xLift 9 1 11, 65)]

private theorem dualCert_12_ok : checkDual 12 true 154 1056 dualCert_12 = true := by
  decide

theorem sa1_upper_12 {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1Feasible 12 D X Y) : (7 : Int) * sumX 12 X ≤ (48 : Int) * (D : Int) := by
  have hraw := dual_sound_linear h dualCert_12_ok
  omega

private def dualCert_13 : List (SA1Row × Nat) :=
  [(.cLift 0 1 5, 198), (.cLift 0 1 6, 85), (.cLift 0 2 8, 26), (.cLift 0 3 2, 351), (.cLift 0 4 5, 90), (.cLift 0 5 8, 82), (.cLift 1 1 7, 29), (.cLift 1 3 2, 317), (.cLift 1 3 5, 59), (.cLift 10 1 6, 189), (.cLift 2 2 0, 104), (.cLift 3 1 0, 10), (.cLift 3 1 2, 6), (.cLift 3 3 1, 178), (.cLift 3 3 5, 36), (.cLift 3 4 5, 172), (.cLift 3 4 6, 10), (.cLift 3 4 9, 196), (.cLift 4 4 2, 178), (.cLift 4 4 7, 168), (.cLift 5 1 1, 132), (.cLift 5 3 10, 298), (.cLift 5 3 7, 2), (.cLift 6 3 10, 247), (.cLift 6 3 8, 170), (.cLift 7 2 10, 7), (.cLift 7 2 6, 196), (.xLift 0 2 2, 455), (.xLift 0 2 4, 6), (.xLift 0 3 3, 10), (.xLift 0 4 0, 108), (.xLift 0 5 5, 298), (.xLift 0 6 6, 189), (.xLift 1 1 2, 317), (.xLift 1 2 1, 178), (.xLift 1 2 5, 33), (.xLift 1 3 7, 161), (.xLift 1 4 1, 178), (.xLift 1 5 6, 395), (.xLift 10 1 10, 187), (.xLift 2 1 2, 40), (.xLift 2 3 2, 204), (.xLift 2 4 6, 436), (.xLift 2 5 2, 178), (.xLift 2 5 7, 168), (.xLift 3 1 5, 149), (.xLift 3 2 3, 26), (.xLift 3 2 7, 1), (.xLift 3 3 9, 196), (.xLift 3 4 7, 2), (.xLift 4 3 7, 7), (.xLift 4 4 8, 26), (.xLift 5 1 6, 36), (.xLift 5 2 5, 36), (.xLift 5 2 7, 196), (.xLift 5 3 5, 172), (.xLift 6 1 6, 170), (.xLift 7 1 8, 170), (.xLift 8 1 10, 176), (.xLift 8 2 10, 60), (.xLift 8 2 8, 144), (.xLift 9 1 11, 118), (.xLift 9 1 9, 78)]

private theorem dualCert_13_ok : checkDual 13 true 952 7072 dualCert_13 = true := by
  decide

theorem sa1_upper_13 {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1Feasible 13 D X Y) : (7 : Int) * sumX 13 X ≤ (52 : Int) * (D : Int) := by
  have hraw := dual_sound_linear h dualCert_13_ok
  omega

private def dualCert_14 : List (SA1Row × Nat) :=
  [(.cLift 0 1 3, 221), (.cLift 0 1 5, 129), (.cLift 0 2 6, 380), (.cLift 0 3 1, 217), (.cLift 0 3 8, 17), (.cLift 0 5 8, 115), (.cLift 0 6 2, 103), (.cLift 1 1 7, 247), (.cLift 1 2 13, 275), (.cLift 1 2 2, 217), (.cLift 1 2 6, 48), (.cLift 1 3 6, 175), (.cLift 11 1 7, 144), (.cLift 11 1 8, 258), (.cLift 2 5 4, 103), (.cLift 3 1 7, 169), (.cLift 3 3 5, 24), (.cLift 3 5 9, 92), (.cLift 4 1 1, 116), (.cLift 4 3 8, 188), (.cLift 5 1 3, 221), (.cLift 5 1 9, 92), (.cLift 5 4 10, 68), (.cLift 6 3 11, 556), (.cLift 6 3 8, 121), (.cLift 7 2 10, 72), (.cLift 7 3 11, 474), (.cLift 7 3 5, 117), (.cLift 8 1 5, 231), (.cLift 8 2 0, 332), (.cLift 8 2 4, 276), (.cLift 9 1 5, 45), (.cLift 9 2 5, 213), (.xLift 0 1 1, 217), (.xLift 0 2 2, 103), (.xLift 0 3 3, 221), (.xLift 0 3 6, 48), (.xLift 0 4 8, 464), (.xLift 0 5 10, 332), (.xLift 0 5 5, 129), (.xLift 0 6 0, 332), (.xLift 1 1 3, 438), (.xLift 1 2 5, 245), (.xLift 1 3 1, 116), (.xLift 1 5 6, 556), (.xLift 1 6 1, 131), (.xLift 1 6 13, 144), (.xLift 10 1 11, 546), (.xLift 11 1 11, 10), (.xLift 2 2 6, 483), (.xLift 2 3 5, 346), (.xLift 2 5 2, 103), (.xLift 2 5 7, 144), (.xLift 3 2 7, 19), (.xLift 3 3 9, 92), (.xLift 3 4 7, 618), (.xLift 3 5 13, 258), (.xLift 3 5 3, 17), (.xLift 4 1 6, 72), (.xLift 4 3 10, 4), (.xLift 4 3 4, 272), (.xLift 4 4 12, 379), (.xLift 5 1 7, 175), (.xLift 5 2 7, 92), (.xLift 5 3 11, 258), (.xLift 5 4 5, 605), (.xLift 6 1 8, 138), (.xLift 7 1 8, 50), (.xLift 7 3 10, 68), (.xLift 8 1 10, 140), (.xLift 8 1 8, 163), (.xLift 9 2 11, 464), (.xLift 9 2 9, 92)]

private theorem dualCert_14_ok : checkDual 14 true 1514 12112 dualCert_14 = true := by
  decide

theorem sa1_upper_14 {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1Feasible 14 D X Y) : (1 : Int) * sumX 14 X ≤ (8 : Int) * (D : Int) := by
  have hraw := dual_sound_linear h dualCert_14_ok
  omega

private def dualCert_15 : List (SA1Row × Nat) :=
  [(.cLift 0 1 7, 7114), (.cLift 0 3 1, 4618), (.cLift 0 3 2, 4304), (.cLift 1 2 13, 3574), (.cLift 1 3 2, 435), (.cLift 1 3 5, 603), (.cLift 1 3 6, 276), (.cLift 10 2 7, 5373), (.cLift 11 1 8, 1727), (.cLift 12 1 7, 1058), (.cLift 2 2 7, 327), (.cLift 2 3 0, 2363), (.cLift 2 3 10, 4304), (.cLift 2 3 3, 279), (.cLift 2 6 4, 3726), (.cLift 3 1 0, 2547), (.cLift 3 1 9, 1102), (.cLift 3 2 4, 6787), (.cLift 3 3 4, 1162), (.cLift 3 4 8, 1233), (.cLift 3 5 5, 1620), (.cLift 4 1 9, 3714), (.cLift 4 2 3, 2547), (.cLift 4 3 12, 1363), (.cLift 5 1 11, 1620), (.cLift 5 1 9, 378), (.cLift 5 3 10, 262), (.cLift 5 3 3, 1242), (.cLift 5 4 10, 344), (.cLift 6 1 14, 683), (.cLift 6 2 14, 25), (.cLift 6 4 12, 1695), (.cLift 7 2 13, 3119), (.cLift 7 3 12, 82), (.cLift 8 3 10, 3354), (.cLift 8 3 12, 820), (.cLift 8 3 6, 2671), (.cLift 9 2 1, 603), (.cLift 9 2 10, 5029), (.cLift 9 2 12, 4685), (.cLift 9 2 14, 2252), (.xLift 0 1 0, 4618), (.xLift 0 1 2, 435), (.xLift 0 2 2, 1614), (.xLift 0 2 4, 2547), (.xLift 0 3 3, 2547), (.xLift 0 4 8, 2363), (.xLift 0 5 5, 4910), (.xLift 0 7 7, 7114), (.xLift 1 1 3, 4583), (.xLift 1 2 3, 35), (.xLift 1 3 7, 7114), (.xLift 1 4 1, 603), (.xLift 1 5 1, 603), (.xLift 1 5 6, 4291), (.xLift 1 6 13, 4177), (.xLift 10 1 10, 3140), (.xLift 10 1 11, 5505), (.xLift 12 1 12, 2515), (.xLift 12 1 13, 2252), (.xLift 2 4 2, 4304), (.xLift 2 5 7, 7876), (.xLift 3 1 3, 3106), (.xLift 3 1 4, 7390), (.xLift 3 3 9, 1102), (.xLift 3 4 11, 1242), (.xLift 3 5 3, 3574), (.xLift 3 5 8, 1727), (.xLift 4 2 6, 1438), (.xLift 4 4 4, 1363), (.xLift 4 5 4, 3726), (.xLift 4 5 9, 2252), (.xLift 5 1 7, 603), (.xLift 5 3 5, 1620), (.xLift 5 4 5, 5194), (.xLift 6 1 8, 1233), (.xLift 6 3 12, 1695), (.xLift 6 3 9, 2990), (.xLift 6 4 14, 3379), (.xLift 7 2 7, 378), (.xLift 7 3 10, 5373), (.xLift 8 1 10, 5373), (.xLift 8 2 8, 2547), (.xLift 8 3 11, 2252), (.xLift 8 3 8, 708), (.xLift 9 2 13, 3119)]

private theorem dualCert_15_ok : checkDual 15 true 21238 182040 dualCert_15 = true := by
  decide

theorem sa1_upper_15 {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1Feasible 15 D X Y) : (7 : Int) * sumX 15 X ≤ (60 : Int) * (D : Int) := by
  have hraw := dual_sound_linear h dualCert_15_ok
  omega

private def dualCert_16 : List (SA1Row × Nat) :=
  [(.cLift 0 1 3, 11006), (.cLift 0 1 7, 1781), (.cLift 0 2 1, 4951), (.cLift 0 5 2, 4990), (.cLift 0 5 7, 6449), (.cLift 1 2 2, 4750), (.cLift 1 5 3, 5503), (.cLift 1 7 3, 12494), (.cLift 10 1 6, 3661), (.cLift 10 2 6, 40105), (.cLift 11 1 10, 8916), (.cLift 11 1 8, 5801), (.cLift 11 1 9, 547), (.cLift 11 2 1, 4639), (.cLift 2 2 0, 43766), (.cLift 2 3 1, 532), (.cLift 2 3 7, 1991), (.cLift 3 1 8, 14855), (.cLift 3 1 9, 14261), (.cLift 3 5 1, 9998), (.cLift 3 6 1, 9232), (.cLift 4 1 2, 4990), (.cLift 4 2 14, 5231), (.cLift 4 5 7, 4951), (.cLift 5 1 3, 5503), (.cLift 5 3 1, 3341), (.cLift 5 4 15, 4319), (.cLift 5 4 3, 26974), (.cLift 6 1 10, 8902), (.cLift 6 2 11, 4319), (.cLift 6 3 14, 7332), (.cLift 6 3 4, 684), (.cLift 6 4 7, 897), (.cLift 7 1 12, 3772), (.cLift 7 2 13, 4319), (.cLift 7 3 9, 4583), (.cLift 7 4 13, 12099), (.cLift 7 4 14, 2382), (.cLift 7 4 3, 28741), (.cLift 8 2 13, 7332), (.cLift 9 2 14, 2382), (.cLift 9 3 10, 4319), (.xLift 0 1 1, 4951), (.xLift 0 1 2, 5282), (.xLift 0 2 0, 38484), (.xLift 0 2 2, 4990), (.xLift 0 3 3, 11006), (.xLift 0 4 4, 5282), (.xLift 0 6 6, 43766), (.xLift 0 7 7, 8230), (.xLift 1 1 3, 15756), (.xLift 1 2 3, 32477), (.xLift 1 3 4, 4951), (.xLift 1 4 1, 3873), (.xLift 1 4 9, 5359), (.xLift 1 5 11, 7980), (.xLift 1 6 13, 14637), (.xLift 1 6 7, 1781), (.xLift 1 7 1, 13871), (.xLift 10 1 10, 13235), (.xLift 11 2 13, 16418), (.xLift 12 1 12, 7332), (.xLift 13 1 14, 2382), (.xLift 2 3 5, 14730), (.xLift 2 4 2, 4990), (.xLift 2 5 7, 3772), (.xLift 3 4 3, 34244), (.xLift 3 5 13, 6379), (.xLift 3 5 3, 20595), (.xLift 3 5 8, 6754), (.xLift 3 6 3, 41235), (.xLift 4 2 4, 684), (.xLift 4 4 12, 684), (.xLift 4 4 8, 8889), (.xLift 4 5 4, 5231), (.xLift 4 5 9, 9714), (.xLift 5 1 7, 897), (.xLift 5 2 7, 7543), (.xLift 5 3 8, 125), (.xLift 5 4 9, 8902), (.xLift 5 5 15, 4319), (.xLift 6 4 6, 52668), (.xLift 7 1 7, 1991), (.xLift 7 3 10, 16248), (.xLift 8 1 10, 8902), (.xLift 8 3 11, 4764), (.xLift 8 3 8, 5231), (.xLift 9 2 9, 547), (.xLift 9 3 9, 4319)]

private theorem dualCert_16_ok : checkDual 16 true 78225 715200 dualCert_16 = true := by
  decide

theorem sa1_upper_16 {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1Feasible 16 D X Y) : (7 : Int) * sumX 16 X ≤ (64 : Int) * (D : Int) := by
  have hraw := dual_sound_linear h dualCert_16_ok
  omega

private def dualCert_17 : List (SA1Row × Nat) :=
  [(.cLift 0 1 4, 525572), (.cLift 0 1 5, 274621), (.cLift 0 2 12, 403318), (.cLift 0 2 16, 1217898), (.cLift 0 2 3, 638672), (.cLift 0 2 6, 374331), (.cLift 0 5 2, 166654), (.cLift 0 5 4, 556100), (.cLift 0 5 6, 899903), (.cLift 0 6 2, 5947), (.cLift 1 1 0, 1589574), (.cLift 1 2 13, 502566), (.cLift 1 3 2, 924373), (.cLift 1 4 7, 109349), (.cLift 1 6 11, 319000), (.cLift 1 6 9, 357340), (.cLift 10 1 15, 187769), (.cLift 11 1 9, 2272869), (.cLift 11 2 7, 1582132), (.cLift 12 2 0, 141725), (.cLift 12 2 10, 448174), (.cLift 12 2 2, 515108), (.cLift 13 1 7, 825769), (.cLift 2 1 9, 1236982), (.cLift 2 2 10, 213624), (.cLift 2 2 9, 29335), (.cLift 2 3 9, 466689), (.cLift 3 2 1, 77315), (.cLift 3 5 1, 1256599), (.cLift 4 1 7, 203096), (.cLift 4 1 9, 552369), (.cLift 4 6 14, 1818686), (.cLift 4 6 8, 759196), (.cLift 5 1 0, 684044), (.cLift 5 1 10, 705159), (.cLift 5 1 3, 815011), (.cLift 5 2 6, 246797), (.cLift 5 3 3, 502566), (.cLift 5 5 9, 1236982), (.cLift 6 1 11, 319000), (.cLift 6 1 4, 322476), (.cLift 6 5 8, 600427), (.cLift 7 2 13, 243087), (.cLift 8 1 5, 441275), (.cLift 8 3 12, 562087), (.cLift 8 4 14, 1434535), (.cLift 8 4 15, 1256599), (.xLift 0 1 0, 1589574), (.xLift 0 2 2, 172601), (.xLift 0 3 0, 1413235), (.xLift 0 3 3, 815011), (.xLift 0 4 4, 1081672), (.xLift 0 5 5, 958665), (.xLift 0 6 0, 545043), (.xLift 0 7 14, 141725), (.xLift 0 7 7, 684044), (.xLift 0 8 16, 1359623), (.xLift 1 1 1, 924373), (.xLift 1 2 3, 409541), (.xLift 1 2 5, 351936), (.xLift 1 3 4, 525572), (.xLift 1 4 9, 357340), (.xLift 1 5 11, 319000), (.xLift 1 6 13, 1759165), (.xLift 1 6 7, 186664), (.xLift 1 7 8, 1256599), (.xLift 10 2 10, 448174), (.xLift 11 1 11, 562087), (.xLift 12 2 14, 1996622), (.xLift 14 1 16, 1256599), (.xLift 2 1 2, 638672), (.xLift 2 1 4, 638672), (.xLift 2 3 5, 441275), (.xLift 2 4 2, 380278), (.xLift 2 5 2, 924373), (.xLift 2 6 14, 515108), (.xLift 2 7 2, 1733006), (.xLift 3 1 5, 556100), (.xLift 3 2 7, 312445), (.xLift 3 4 3, 502566), (.xLift 3 5 3, 502566), (.xLift 3 6 9, 1236982), (.xLift 4 1 6, 696807), (.xLift 4 4 12, 403318), (.xLift 4 5 4, 1818686), (.xLift 4 6 16, 448174), (.xLift 4 6 4, 769724), (.xLift 5 1 6, 449893), (.xLift 5 4 5, 502566), (.xLift 5 4 9, 1837409), (.xLift 5 5 10, 187769), (.xLift 6 2 8, 600427), (.xLift 6 3 9, 828501), (.xLift 6 4 10, 1818686), (.xLift 7 1 9, 466689), (.xLift 7 3 7, 705159), (.xLift 7 4 15, 187769), (.xLift 7 4 7, 2220132), (.xLift 8 2 8, 158769), (.xLift 8 3 8, 919427), (.xLift 9 1 9, 1236982), (.xLift 9 2 9, 1035887), (.xLift 9 3 12, 1444368)]

private theorem dualCert_17_ok : checkDual 17 true 6345850 61645400 dualCert_17 = true := by
  decide

theorem sa1_upper_17 {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1Feasible 17 D X Y) : (7 : Int) * sumX 17 X ≤ (68 : Int) * (D : Int) := by
  have hraw := dual_sound_linear h dualCert_17_ok
  omega

def primalVec_3 : List Int := [1, 0, 1, 0, 1, 0]

private theorem primalVec_3_ok : checkPrimalSA1 3 1 primalVec_3 = true := by
  decide

theorem sa1_primal_3 : SA1Feasible 3 1 (vecX primalVec_3) (vecY 3 primalVec_3) :=
  primal_sound_sa1 primalVec_3_ok

theorem sa1_primal_3_obj : sumX 3 (vecX primalVec_3) = 2 := by
  decide

def primalVec_4 : List Int := [1, 0, 1, 1, 0, 1, 1, 0, 0, 1]

private theorem primalVec_4_ok : checkPrimalSA1 4 1 primalVec_4 = true := by
  decide

theorem sa1_primal_4 : SA1Feasible 4 1 (vecX primalVec_4) (vecY 4 primalVec_4) :=
  primal_sound_sa1 primalVec_4_ok

theorem sa1_primal_4_obj : sumX 4 (vecX primalVec_4) = 3 := by
  decide

def primalVec_5 : List Int := [1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1]

private theorem primalVec_5_ok : checkPrimalSA1 5 1 primalVec_5 = true := by
  decide

theorem sa1_primal_5 : SA1Feasible 5 1 (vecX primalVec_5) (vecY 5 primalVec_5) :=
  primal_sound_sa1 primalVec_5_ok

theorem sa1_primal_5_obj : sumX 5 (vecX primalVec_5) = 4 := by
  decide

def primalVec_6 : List Int := [1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0]

private theorem primalVec_6_ok : checkPrimalSA1 6 1 primalVec_6 = true := by
  decide

theorem sa1_primal_6 : SA1Feasible 6 1 (vecX primalVec_6) (vecY 6 primalVec_6) :=
  primal_sound_sa1 primalVec_6_ok

theorem sa1_primal_6_obj : sumX 6 (vecX primalVec_6) = 4 := by
  decide

def primalVec_8 : List Int := [9, 8, 5, 8, 8, 5, 8, 9, 6, 3, 4, 6, 5, 4, 5, 2, 5, 4, 3, 5, 4, 3, 2, 0, 3, 5, 5, 2, 4, 6, 3, 5, 4, 2, 3, 6]

private theorem primalVec_8_ok : checkPrimalSA1 8 13 primalVec_8 = true := by
  decide

theorem sa1_primal_8 : SA1Feasible 8 13 (vecX primalVec_8) (vecY 8 primalVec_8) :=
  primal_sound_sa1 primalVec_8_ok

theorem sa1_primal_8_obj : sumX 8 (vecX primalVec_8) = 60 := by
  decide

def primalVec_10 : List Int := [22, 16, 14, 16, 14, 14, 18, 14, 16, 22, 12, 10, 10, 10, 12, 12, 12, 12, 20, 4, 8, 8, 4, 10, 8, 10, 12, 8, 4, 6, 8, 6, 8, 12, 8, 8, 6, 8, 8, 10, 6, 8, 6, 4, 12, 8, 4, 8, 10, 8, 10, 12, 4, 10, 12]

private theorem primalVec_10_ok : checkPrimalSA1 10 29 primalVec_10 = true := by
  decide

theorem sa1_primal_10 : SA1Feasible 10 29 (vecX primalVec_10) (vecY 10 primalVec_10) :=
  primal_sound_sa1 primalVec_10_ok

theorem sa1_primal_10_obj : sumX 10 (vecX primalVec_10) = 166 := by
  decide

theorem sa1_upper_1 {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1Feasible 1 D X Y) : sumX 1 X ≤ (D : Int) := by
  have h0 := h.hiS 0 (by decide)
  simp only [sumX, sumRange]; omega

theorem sa1_upper_2 {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1Feasible 2 D X Y) : sumX 2 X ≤ 2 * (D : Int) := by
  have h0 := h.hiS 0 (by decide)
  have h1 := h.hiS 1 (by decide)
  simp only [sumX, sumRange]; omega

/-- Strong induction: for every `N ≥ 11`, every `SA_1`-feasible point satisfies `7 * S ≤ 4 * N * D`. -/
theorem sa1_upper_ge_11 : ∀ N, 11 ≤ N → ∀ {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int},
    SA1Feasible N D X Y → 7 * sumX N X ≤ 4 * (N : Int) * (D : Int) := by
  intro N
  suffices hstrong : ∀ M N, N ≤ M → 11 ≤ N →
      ∀ {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int},
      SA1Feasible N D X Y → 7 * sumX N X ≤ 4 * (N : Int) * (D : Int) by
    exact hstrong N N (Nat.le_refl N)
  intro M
  induction M with
  | zero => intro N hle h11; omega
  | succ m ih =>
    intro N hle h11 D X Y hfeas
    match N with
    | 11 => simpa using sa1_upper_11 hfeas
    | 12 => simpa using sa1_upper_12 hfeas
    | 13 => simpa using sa1_upper_13 hfeas
    | 14 =>
      have h14 := sa1_upper_14 hfeas
      omega
    | 15 => simpa using sa1_upper_15 hfeas
    | 16 => simpa using sa1_upper_16 hfeas
    | 17 => simpa using sa1_upper_17 hfeas
    | k + 18 =>
      have hsplit : k + 18 = 7 + (k + 11) := by omega
      have hfeas' : SA1Feasible (7 + (k + 11)) D X Y := hsplit ▸ hfeas
      have hL := sa1_upper_7 hfeas'.restrictLeft
      have hR := ih (k + 11) (by omega) (by omega) hfeas'.restrictRight
      have hsum : sumX (k + 18) X = sumX 7 X + sumX (k + 11) (fun i => X (7 + i)) := by
        unfold sumX; rw [hsplit, sumRange_add]
      rw [hsum]
      have hcast : ((k + 18 : Nat) : Int) = 7 + ((k + 11 : Nat) : Int) := by omega
      rw [hcast, Int.mul_add 7, Int.mul_add 4, Int.add_mul]
      omega

/-- **P1 Theorem 5.10 (full statement).**
    (1) For every `N ≥ 11`, `SA_1(N) = 4N/7`: every feasible point satisfies `7 S ≤ 4 N D`,
        and the uniform witness attains `4N/7`.
    (2) At `N = 10`, `SA_1(10) = 166/29`: every feasible point satisfies `29 S ≤ 166 D`,
        and an explicit rational witness attains `166/29`. -/
theorem thm_5_10 :
    (∀ N, 11 ≤ N →
      (∀ {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int},
        SA1Feasible N D X Y → 7 * sumX N X ≤ 4 * (N : Int) * (D : Int)) ∧
      (∃ (D : Nat) (X : Nat → Int) (Y : Nat → Nat → Int),
        SA1Feasible N D X Y ∧ 7 * sumX N X = 4 * (N : Int) * (D : Int))) ∧
    ((∀ {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int},
        SA1Feasible 10 D X Y → 29 * sumX 10 X ≤ 166 * (D : Int)) ∧
     (∃ (D : Nat) (X : Nat → Int) (Y : Nat → Nat → Int),
        SA1Feasible 10 D X Y ∧ 29 * sumX 10 X = 166 * (D : Int))) := by
  refine ⟨fun N hN => ⟨fun h => sa1_upper_ge_11 N hN h, ?_⟩, ⟨fun h => sa1_upper_10 h, ?_⟩⟩
  · refine ⟨7, fun _ => 4, fun i j => if i = j then 4 else 2, uniform_feasible N, ?_⟩
    rw [uniform_sumX]; omega
  · refine ⟨29, vecX primalVec_10, vecY 10 primalVec_10, sa1_primal_10, ?_⟩
    rw [sa1_primal_10_obj]; decide

end SheraliAdams1
