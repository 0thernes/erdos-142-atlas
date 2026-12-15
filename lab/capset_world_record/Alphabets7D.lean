module

@[expose] public section

/-!
# Seven-Dimensional Ternary Alphabets `U` (`|U| = 200`) and `M` (`|M| = 182`)

Zero-Mathlib, strictly constructive (`[propext, Quot.sound]`) Lean 4.36.0 kernel verification of
Lu's 7D ternary alphabets `U, M ⊆ 𝔽_3^7` (`arXiv:2611.30110`, Appendix B Table 4) and every
nested 3-coloring required for the capacity inequalities `κ(U) ≥ 64 + 128 q` and
`κ(M) ≥ (48 + 2(12 + 44 s) v) p`.
-/

namespace CapSetWorldRecord.Alphabets7D

def third (a b : Nat) : Nat :=
  let d0 := (6 - a % 3 - b % 3) % 3
  let a1 := a / 3; let b1 := b / 3
  let d1 := (6 - a1 % 3 - b1 % 3) % 3
  let a2 := a1 / 3; let b2 := b1 / 3
  let d2 := (6 - a2 % 3 - b2 % 3) % 3
  let a3 := a2 / 3; let b3 := b2 / 3
  let d3 := (6 - a3 % 3 - b3 % 3) % 3
  let a4 := a3 / 3; let b4 := b3 / 3
  let d4 := (6 - a4 % 3 - b4 % 3) % 3
  let a5 := a4 / 3; let b5 := b4 / 3
  let d5 := (6 - a5 % 3 - b5 % 3) % 3
  let a6 := a5 / 3; let b6 := b5 / 3
  let d6 := (6 - a6 % 3 - b6 % 3) % 3
  d0 + 3 * (d1 + 3 * (d2 + 3 * (d3 + 3 * (d4 + 3 * (d5 + 3 * d6)))))

def hasPt (bm x : Nat) : Bool := (bm >>> x) &&& 1 == 1

def listToMask (xs : List Nat) : Nat :=
  xs.foldl (fun acc x => acc ||| (1 <<< x)) 0

def allDistinctLt (xs : List Nat) : Bool :=
  let rec go (l : List Nat) (seen : Nat) : Bool :=
    match l with
    | [] => true
    | x :: rest => if x >= 2187 || hasPt seen x then false else go rest (seen ||| (1 <<< x))
  go xs 0

def noLineInto (A : List Nat) (maskB : Nat) : Bool :=
  let rec go : List Nat → Bool
    | [] => true
    | x :: rest =>
      rest.all (fun y => !hasPt maskB (third x y)) && go rest
  go A

def isCap (xs : List Nat) : Bool := noLineInto xs (listToMask xs)

def isIsolatedIn (iso rest : List Nat) : Bool :=
  let all := iso ++ rest
  let mAll := listToMask all
  iso.all fun x =>
    all.all fun y => x == y || !hasPt mAll (third x y)

def isValid3Color (Z P N : List Nat) : Bool :=
  let mZ := listToMask Z
  let mP := listToMask P
  let mN := listToMask N
  noLineInto Z (mP ||| mN) &&
  noLineInto P (mZ ||| mN) &&
  noLineInto N (mZ ||| mP)

def U_iso  : List Nat := [340, 341, 349, 350, 421, 422, 430, 431, 580, 581, 589, 590, 661, 662, 670, 671, 824, 827, 833, 836, 905, 908, 914, 917, 1064, 1068, 1073, 1077, 1145, 1149, 1154, 1158, 1307, 1308, 1316, 1317, 1388, 1389, 1397, 1398, 1552, 1555, 1561, 1564, 1633, 1636, 1642, 1645, 1792, 1797, 1801, 1806, 1873, 1878, 1882, 1887, 2035, 2037, 2044, 2046, 2116, 2118, 2125, 2127]
def U_zero : List Nat := [1007, 1034, 1247, 1274, 1735, 1762, 1975, 2002]
def U_pos  : List Nat := [277, 278, 280, 281, 285, 289, 290, 294, 304, 305, 307, 308, 312, 316, 317, 321, 352, 353, 357, 379, 380, 384, 433, 434, 438, 460, 461, 465, 517, 518, 523, 524, 525, 532, 533, 534, 544, 545, 550, 551, 552, 559, 560, 561, 595, 596, 597, 622, 623, 624, 676, 677, 678, 703, 704, 705, 761, 764, 788, 791, 1489, 1492, 1516, 1519]
def U_neg  : List Nat := [767, 768, 771, 776, 777, 780, 794, 795, 798, 803, 804, 807, 839, 840, 843, 866, 867, 870, 920, 921, 924, 947, 948, 951, 1001, 1005, 1028, 1032, 1244, 1245, 1271, 1272, 1495, 1497, 1500, 1504, 1506, 1509, 1522, 1524, 1527, 1531, 1533, 1536, 1567, 1569, 1572, 1594, 1596, 1599, 1648, 1650, 1653, 1675, 1677, 1680, 1729, 1734, 1756, 1761, 1972, 1974, 1999, 2001]
def U_all  : List Nat := U_iso ++ U_zero ++ U_pos ++ U_neg

def M_E    : List Nat := [9, 18, 81, 162]
def M_C    : List Nat := [247, 494, 733, 973, 975, 980, 1222, 1466, 1706, 1946, 1948, 1950]

def Mp_iso : List Nat := [14, 23, 86, 167, 258, 267, 330, 411, 1224, 1233, 1296, 1339, 1348, 1377, 1420, 1429, 1468, 1477, 1540, 1621, 1823, 1832, 1904, 1913]
def Mp_ctr : Nat := 1952
def Mp1_iso : List Nat := [251, 1945, 2069, 2078, 2096, 2105]
def Mp1_ctr : Nat := 972
def Mp1_p   : List Nat := [491, 612, 639, 684, 711, 981, 1053, 1094, 1096, 1121, 1123]
def Mp1_n   : List Nat := [990, 1134, 1184, 1186, 1211, 1213, 1465, 1584, 1611, 1656, 1683]
def Mp2_iso : List Nat := [737, 1947, 2150, 2159, 2177, 2186]
def Mp2_ctr : Nat := 4
def Mp2_p   : List Nat := [13, 85, 128, 132, 155, 159, 1217, 1336, 1363, 1426, 1453]
def Mp2_n   : List Nat := [22, 166, 200, 204, 227, 231, 1707, 1822, 1849, 1912, 1939]

def Mn_iso : List Nat := [16, 25, 88, 169, 498, 507, 570, 651, 740, 749, 812, 893, 1366, 1375, 1447, 1456, 1710, 1719, 1782, 1850, 1859, 1863, 1931, 1940]
def Mn_ctr : Nat := 976
def Mn1_iso : List Nat := [490, 974, 1093, 1102, 1120, 1129]
def Mn1_ctr : Nat := 1944
def Mn1_p   : List Nat := [250, 369, 396, 441, 468, 1953, 2025, 2066, 2068, 2093, 2095]
def Mn1_n   : List Nat := [734, 855, 882, 927, 954, 1962, 2106, 2156, 2158, 2183, 2185]
def Mn2_iso : List Nat := [978, 1174, 1183, 1201, 1210, 1462]
def Mn2_ctr : Nat := 8
def Mn2_p   : List Nat := [17, 89, 127, 129, 154, 156, 1218, 1340, 1367, 1430, 1457]
def Mn2_n   : List Nat := [26, 170, 199, 201, 226, 228, 1702, 1826, 1853, 1916, 1943]

def Mp1_all : List Nat := Mp1_iso ++ [Mp1_ctr] ++ Mp1_p ++ Mp1_n
def Mp2_all : List Nat := Mp2_iso ++ [Mp2_ctr] ++ Mp2_p ++ Mp2_n
def M_pos   : List Nat := Mp_iso ++ [Mp_ctr] ++ Mp1_all ++ Mp2_all

def Mn1_all : List Nat := Mn1_iso ++ [Mn1_ctr] ++ Mn1_p ++ Mn1_n
def Mn2_all : List Nat := Mn2_iso ++ [Mn2_ctr] ++ Mn2_p ++ Mn2_n
def M_neg   : List Nat := Mn_iso ++ [Mn_ctr] ++ Mn1_all ++ Mn2_all

def M_all   : List Nat := M_E ++ M_C ++ M_pos ++ M_neg

def v1v6 (x : Nat) : Nat := ((x / 3) % 3 + (x / 729) % 3) % 3

def checkCMap : Bool :=
  let c0 := (M_C.filter fun x => v1v6 x == 0).length
  let c1 := (M_C.filter fun x => v1v6 x == 1).length
  let c2 := (M_C.filter fun x => v1v6 x == 2).length
  let mC := listToMask M_C
  let rainbow :=
    let rec go : List Nat → Bool
      | [] => true
      | x :: rest =>
        rest.all (fun y =>
          let z := third x y
          !hasPt mC z || (v1v6 x != v1v6 y && v1v6 y != v1v6 z && v1v6 x != v1v6 z)) && go rest
    go M_C
  c0 == 4 && c1 == 4 && c2 == 4 && rainbow

def checkGroup29 (iso : List Nat) (ctr : Nat) (p n : List Nat) : Bool :=
  iso.length == 6 && p.length == 11 && n.length == 11 &&
  isIsolatedIn iso ([ctr] ++ p ++ n) &&
  isValid3Color [ctr] p n &&
  isCap p && isCap n

def checkSide83 (iso : List Nat) (ctr : Nat) (g1 g2 : List Nat) : Bool :=
  iso.length == 24 && g1.length == 29 && g2.length == 29 &&
  isIsolatedIn iso ([ctr] ++ g1 ++ g2) &&
  isValid3Color [ctr] g1 g2

def rowU (r : Nat) : Nat :=
  match r with
  | 3 => 331218209840250589544448
  | 4 => 1261007905159839744
  | 5 => 1261007905159839744
  | 6 => 66243123153369179357184
  | 7 => 252201581024403456
  | 8 => 252201581024403456
  | 9 => 359606019798938343702528
  | 10 => 1369094296996823040
  | 11 => 1369094296996823040
  | 12 => 5836665160558706688
  | 13 => 17860608
  | 14 => 17860608
  | 15 => 792633540322787328
  | 16 => 3151872
  | 17 => 3151872
  | 18 => 350140245945214467833856
  | 19 => 1333065499671601152
  | 20 => 1333065499671601152
  | 21 => 3494793336877744128
  | 22 => 17335296
  | 23 => 17335296
  | 24 => 468374364736192512
  | 25 => 2626560
  | 26 => 2626560
  | _ => 0
def inU (x : Nat) : Bool := (rowU (x / 81) >>> (x % 81)) &&& 1 == 1
def checkRowUMatchesU : Bool := (List.range 2187).all fun x => inU x == hasPt (listToMask U_all) x

def checkDisjoint : Bool :=
  checkRowUMatchesU && M_all.all fun x => M_all.all fun y => !inU (third x y)

def checkU : Bool :=
  U_all.length == 200 && allDistinctLt U_all &&
  U_iso.length == 64 && U_zero.length == 8 && U_pos.length == 64 && U_neg.length == 64 &&
  isIsolatedIn U_iso (U_zero ++ U_pos ++ U_neg) &&
  isValid3Color U_zero U_pos U_neg &&
  isCap U_zero && isCap U_pos && isCap U_neg

def checkM : Bool :=
  M_all.length == 182 && allDistinctLt M_all &&
  M_E.length == 4 && M_C.length == 12 && M_pos.length == 83 && M_neg.length == 83 &&
  isValid3Color (M_E ++ M_C) M_pos M_neg &&
  isIsolatedIn M_E M_C && checkCMap &&
  checkSide83 Mp_iso Mp_ctr Mp1_all Mp2_all &&
  checkGroup29 Mp1_iso Mp1_ctr Mp1_p Mp1_n &&
  checkGroup29 Mp2_iso Mp2_ctr Mp2_p Mp2_n &&
  checkSide83 Mn_iso Mn_ctr Mn1_all Mn2_all &&
  checkGroup29 Mn1_iso Mn1_ctr Mn1_p Mn1_n &&
  checkGroup29 Mn2_iso Mn2_ctr Mn2_p Mn2_n

set_option maxRecDepth 20000
set_option maxHeartbeats 40000000

theorem disjoint_MM_U : checkDisjoint = true := by decide +kernel
theorem alphabet_U_ok : checkU = true := by decide +kernel
theorem alphabet_M_ok : checkM = true := by decide +kernel

end CapSetWorldRecord.Alphabets7D
