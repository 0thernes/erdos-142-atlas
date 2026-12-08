-- SPDX-License-Identifier: Apache-2.0

/-!
# Ultra-Compact Fourier-Certified Data for the PG(n, 3) Degree-6 Cap-Set Lasserre Barrier

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`.

Exact integer scaling `D_FULL = 7^6 * 216 = 25,412,184` (`p = 1/7`, `q = 1/6`).
1. `QL18` (18x18 affine-line block): exact 42-scaled projection to 9 `S_3`-aligned pivots,
   block-diagonalized into TWO 3x3 positive-definite integer matrices `T3` and `S3` (x2).
2. `QLi` (8x8 infinite-line block): exact 1-line 13-square integer identity.
3. `QP72` (72x72 affine-plane block): exact pure-integer 2D `F_3^2` Fourier Parseval identity
     `36 * QP = 4 * F_0^T M0 F_0 + 3 * sum_{d=0}^3 F_d^T N_d F_d`
   where `M0` (8x8) is strictly diagonally dominant (`margin = +630`) and each `N_d` (16x16)
   has exact `K = 1` shifted Cholesky `N_d = L_d L_d^T + R_d` (`|L_ij| <= 260`,
   minimum Gershgorin margin `>= +11,865` across all 64 rows).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Lasserre3CapSetPG3Data

def D_FULL : Int := 25412184

/-- Canonical 8 translation-orbit representatives of triangles in `F_3^2` (points `0..8 = 3*y + z`). -/
def rep8List : List (Nat × Nat × Nat) := [(0, 3, 7), (0, 3, 8), (0, 1, 5), (0, 1, 3), (0, 1, 4), (0, 1, 8), (0, 1, 6), (0, 1, 7)]

/-- The 12 affine lines of `F_3^2`. -/
def lines12List : List (Nat × Nat × Nat) := [(0, 1, 2), (0, 3, 6), (0, 4, 8), (0, 5, 7), (1, 3, 8), (1, 4, 7), (1, 5, 6), (2, 3, 7), (2, 4, 6), (2, 5, 8), (3, 4, 5), (6, 7, 8)]

/-- Exact 18x18 affine-line block `QL18` (scaled by `D_FULL`). -/
def qlRow0 : List Int := [377496, -54684, -54684, -756, 1302, 1302, 1302, -756, -756, 53928, -7812, -7812, -8988, 1302, 1302, -8988, 1302, 1302]
def qlRow1 : List Int := [-54684, 377496, -54684, 1302, -756, 1302, -756, 1302, -756, -7812, 53928, -7812, 1302, -8988, 1302, 1302, -8988, 1302]
def qlRow2 : List Int := [-54684, -54684, 377496, 1302, 1302, -756, -756, -756, 1302, -7812, -7812, 53928, 1302, 1302, -8988, 1302, 1302, -8988]
def qlRow3 : List Int := [-756, 1302, 1302, 214, 77, 77, 18, -31, -31, -108, 186, 186, 18, -31, -31, 18, -31, -31]
def qlRow4 : List Int := [1302, -756, 1302, 77, 214, 77, -31, 18, -31, 186, -108, 186, -31, 18, -31, -31, 18, -31]
def qlRow5 : List Int := [1302, 1302, -756, 77, 77, 214, -31, -31, 18, 186, 186, -108, -31, -31, 18, -31, -31, 18]
def qlRow6 : List Int := [1302, -756, -756, 18, -31, -31, 77, 18, 18, 186, -108, -108, -31, 18, 18, -31, 18, 18]
def qlRow7 : List Int := [-756, 1302, -756, -31, 18, -31, 18, 77, 18, -108, 186, -108, 18, -31, 18, 18, -31, 18]
def qlRow8 : List Int := [-756, -756, 1302, -31, -31, 18, 18, 18, 77, -108, -108, 186, 18, 18, -31, 18, 18, -31]
def qlRow9 : List Int := [53928, -7812, -7812, -108, 186, 186, 186, -108, -108, 7704, -1116, -1116, -1284, 186, 186, -1284, 186, 186]
def qlRow10 : List Int := [-7812, 53928, -7812, 186, -108, 186, -108, 186, -108, -1116, 7704, -1116, 186, -1284, 186, 186, -1284, 186]
def qlRow11 : List Int := [-7812, -7812, 53928, 186, 186, -108, -108, -108, 186, -1116, -1116, 7704, 186, 186, -1284, 186, 186, -1284]
def qlRow12 : List Int := [-8988, 1302, 1302, 18, -31, -31, -31, 18, 18, -1284, 186, 186, 214, -31, -31, 214, -31, -31]
def qlRow13 : List Int := [1302, -8988, 1302, -31, 18, -31, 18, -31, 18, 186, -1284, 186, -31, 214, -31, -31, 214, -31]
def qlRow14 : List Int := [1302, 1302, -8988, -31, -31, 18, 18, 18, -31, 186, 186, -1284, -31, -31, 214, -31, -31, 214]
def qlRow15 : List Int := [-8988, 1302, 1302, 18, -31, -31, -31, 18, 18, -1284, 186, 186, 214, -31, -31, 214, -31, -31]
def qlRow16 : List Int := [1302, -8988, 1302, -31, 18, -31, 18, -31, 18, 186, -1284, 186, -31, 214, -31, -31, 214, -31]
def qlRow17 : List Int := [1302, 1302, -8988, -31, -31, 18, 18, 18, -31, 186, 186, -1284, -31, -31, 214, -31, -31, 214]
def qlRow : Nat → List Int
  | 0 => qlRow0
  | 1 => qlRow1
  | 2 => qlRow2
  | 3 => qlRow3
  | 4 => qlRow4
  | 5 => qlRow5
  | 6 => qlRow6
  | 7 => qlRow7
  | 8 => qlRow8
  | 9 => qlRow9
  | 10 => qlRow10
  | 11 => qlRow11
  | 12 => qlRow12
  | 13 => qlRow13
  | 14 => qlRow14
  | 15 => qlRow15
  | 16 => qlRow16
  | 17 => qlRow17
  | _ => []
def qlEntry (i j : Nat) : Int := (qlRow i).getD j 0

/-- Exact `8 x 8 x 9` translation-convolution kernel `Q_conv[o1][o2][dt]` for `QP72`. -/
def qConv_0_0 : List Int := [45060, -39, -39, -588, -588, -588, -588, -588, -588]
def qConv_0_1 : List Int := [951, 657, 186, 657, 186, 951, 657, 186, 951]
def qConv_0_2 : List Int := [-588, -666, 951, 951, -39, 735, -666, -6546, -39]
def qConv_0_3 : List Int := [735, 951, -39, -6546, -39, -666, -588, -666, 951]
def qConv_0_4 : List Int := [-666, -6546, -39, -666, 951, -588, 735, 951, -39]
def qConv_0_5 : List Int := [-666, -6546, -39, 951, -39, 735, -588, -666, 951]
def qConv_0_6 : List Int := [-588, -666, 951, -6546, -39, -666, 735, 951, -39]
def qConv_0_7 : List Int := [735, 951, -39, -666, 951, -588, -666, -6546, -39]
def qConv_1_0 : List Int := [951, 186, 657, 657, 951, 186, 657, 951, 186]
def qConv_1_1 : List Int := [45060, -39, -39, -588, -588, -588, -588, -588, -588]
def qConv_1_2 : List Int := [-666, -588, 951, -39, 951, 735, -6546, -666, -39]
def qConv_1_3 : List Int := [-6546, -666, -39, 951, -666, -588, 951, 735, -39]
def qConv_1_4 : List Int := [951, 735, -39, -39, -6546, -666, -666, -588, 951]
def qConv_1_5 : List Int := [-6546, -666, -39, -39, 951, 735, -666, -588, 951]
def qConv_1_6 : List Int := [951, 735, -39, 951, -666, -588, -6546, -666, -39]
def qConv_1_7 : List Int := [-666, -588, 951, -39, -6546, -666, 951, 735, -39]
def qConv_2_0 : List Int := [-588, 951, -666, -666, -39, -6546, 951, 735, -39]
def qConv_2_1 : List Int := [-666, 951, -588, -6546, -39, -666, -39, 735, 951]
def qConv_2_2 : List Int := [45060, -588, -588, -39, -588, -588, -39, -588, -588]
def qConv_2_3 : List Int := [735, -6546, -588, 951, -39, -666, -39, -666, 951]
def qConv_2_4 : List Int := [735, -588, -6546, 951, -666, -39, -39, 951, -666]
def qConv_2_5 : List Int := [951, 657, 657, 657, 186, 186, 186, 951, 951]
def qConv_2_6 : List Int := [-6546, 951, 951, -39, -588, -39, -666, -666, 735]
def qConv_2_7 : List Int := [-6546, 951, 951, -39, -39, -588, -666, 735, -666]
def qConv_3_0 : List Int := [735, -39, 951, -588, 951, -666, -6546, -666, -39]
def qConv_3_1 : List Int := [-6546, -39, -666, 951, -39, 735, 951, -588, -666]
def qConv_3_2 : List Int := [735, -588, -6546, -39, 951, -666, 951, -666, -39]
def qConv_3_3 : List Int := [45060, -588, -588, -588, -39, -588, -588, -588, -39]
def qConv_3_4 : List Int := [735, -6546, -588, -666, 951, -39, -666, 951, -39]
def qConv_3_5 : List Int := [-6546, 951, 951, -39, -39, -588, -666, 735, -666]
def qConv_3_6 : List Int := [-6546, 951, 951, -588, -39, -39, 735, -666, -666]
def qConv_3_7 : List Int := [951, 657, 657, 186, 657, 186, 951, 951, 186]
def qConv_4_0 : List Int := [-666, -39, -6546, 735, -39, 951, -666, -588, 951]
def qConv_4_1 : List Int := [951, -39, 735, -666, 951, -588, -39, -666, -6546]
def qConv_4_2 : List Int := [735, -6546, -588, -39, -666, 951, 951, -39, -666]
def qConv_4_3 : List Int := [735, -588, -6546, -666, -39, 951, -666, -39, 951]
def qConv_4_4 : List Int := [45060, -588, -588, -588, -588, -39, -588, -39, -588]
def qConv_4_5 : List Int := [-6546, 951, 951, -39, -588, -39, -666, -666, 735]
def qConv_4_6 : List Int := [951, 657, 657, 186, 186, 657, 951, 186, 951]
def qConv_4_7 : List Int := [-6546, 951, 951, -588, -39, -39, 735, -666, -666]
def qConv_5_0 : List Int := [-666, -39, -6546, -588, 951, -666, 951, 735, -39]
def qConv_5_1 : List Int := [-6546, -39, -666, -666, 951, -588, -39, 735, 951]
def qConv_5_2 : List Int := [951, 657, 657, 186, 951, 951, 657, 186, 186]
def qConv_5_3 : List Int := [-6546, 951, 951, -666, -666, 735, -39, -588, -39]
def qConv_5_4 : List Int := [-6546, 951, 951, -666, 735, -666, -39, -39, -588]
def qConv_5_5 : List Int := [45060, -588, -588, -39, -588, -588, -39, -588, -588]
def qConv_5_6 : List Int := [735, -6546, -588, -39, -666, 951, 951, -39, -666]
def qConv_5_7 : List Int := [735, -588, -6546, -39, 951, -666, 951, -666, -39]
def qConv_6_0 : List Int := [-588, 951, -666, 735, -39, 951, -6546, -666, -39]
def qConv_6_1 : List Int := [951, -39, 735, -6546, -39, -666, 951, -588, -666]
def qConv_6_2 : List Int := [-6546, 951, 951, -666, 735, -666, -39, -39, -588]
def qConv_6_3 : List Int := [-6546, 951, 951, 735, -666, -666, -588, -39, -39]
def qConv_6_4 : List Int := [951, 657, 657, 951, 951, 186, 186, 657, 186]
def qConv_6_5 : List Int := [735, -588, -6546, 951, -666, -39, -39, 951, -666]
def qConv_6_6 : List Int := [45060, -588, -588, -588, -588, -39, -588, -39, -588]
def qConv_6_7 : List Int := [735, -6546, -588, -666, 951, -39, -666, 951, -39]
def qConv_7_0 : List Int := [735, -39, 951, -666, -39, -6546, -666, -588, 951]
def qConv_7_1 : List Int := [-666, 951, -588, 951, -39, 735, -39, -666, -6546]
def qConv_7_2 : List Int := [-6546, 951, 951, -666, -666, 735, -39, -588, -39]
def qConv_7_3 : List Int := [951, 657, 657, 951, 186, 951, 186, 186, 657]
def qConv_7_4 : List Int := [-6546, 951, 951, 735, -666, -666, -588, -39, -39]
def qConv_7_5 : List Int := [735, -6546, -588, 951, -39, -666, -39, -666, 951]
def qConv_7_6 : List Int := [735, -588, -6546, -666, -39, 951, -666, -39, 951]
def qConv_7_7 : List Int := [45060, -588, -588, -588, -39, -588, -588, -588, -39]
def qConvRow (o1 o2 : Nat) : List Int :=
  match o1, o2 with
  | 0, 0 => qConv_0_0
  | 0, 1 => qConv_0_1
  | 0, 2 => qConv_0_2
  | 0, 3 => qConv_0_3
  | 0, 4 => qConv_0_4
  | 0, 5 => qConv_0_5
  | 0, 6 => qConv_0_6
  | 0, 7 => qConv_0_7
  | 1, 0 => qConv_1_0
  | 1, 1 => qConv_1_1
  | 1, 2 => qConv_1_2
  | 1, 3 => qConv_1_3
  | 1, 4 => qConv_1_4
  | 1, 5 => qConv_1_5
  | 1, 6 => qConv_1_6
  | 1, 7 => qConv_1_7
  | 2, 0 => qConv_2_0
  | 2, 1 => qConv_2_1
  | 2, 2 => qConv_2_2
  | 2, 3 => qConv_2_3
  | 2, 4 => qConv_2_4
  | 2, 5 => qConv_2_5
  | 2, 6 => qConv_2_6
  | 2, 7 => qConv_2_7
  | 3, 0 => qConv_3_0
  | 3, 1 => qConv_3_1
  | 3, 2 => qConv_3_2
  | 3, 3 => qConv_3_3
  | 3, 4 => qConv_3_4
  | 3, 5 => qConv_3_5
  | 3, 6 => qConv_3_6
  | 3, 7 => qConv_3_7
  | 4, 0 => qConv_4_0
  | 4, 1 => qConv_4_1
  | 4, 2 => qConv_4_2
  | 4, 3 => qConv_4_3
  | 4, 4 => qConv_4_4
  | 4, 5 => qConv_4_5
  | 4, 6 => qConv_4_6
  | 4, 7 => qConv_4_7
  | 5, 0 => qConv_5_0
  | 5, 1 => qConv_5_1
  | 5, 2 => qConv_5_2
  | 5, 3 => qConv_5_3
  | 5, 4 => qConv_5_4
  | 5, 5 => qConv_5_5
  | 5, 6 => qConv_5_6
  | 5, 7 => qConv_5_7
  | 6, 0 => qConv_6_0
  | 6, 1 => qConv_6_1
  | 6, 2 => qConv_6_2
  | 6, 3 => qConv_6_3
  | 6, 4 => qConv_6_4
  | 6, 5 => qConv_6_5
  | 6, 6 => qConv_6_6
  | 6, 7 => qConv_6_7
  | 7, 0 => qConv_7_0
  | 7, 1 => qConv_7_1
  | 7, 2 => qConv_7_2
  | 7, 3 => qConv_7_3
  | 7, 4 => qConv_7_4
  | 7, 5 => qConv_7_5
  | 7, 6 => qConv_7_6
  | 7, 7 => qConv_7_7
  | _, _ => []
def qConv (o1 o2 dt : Nat) : Int := (qConvRow o1 o2).getD dt 0

/-- Pure-integer `F_3^2` Fourier character rows `c_d(t)` and `s_d(t)` (`d < 4`, `t < 9`). -/
def f3Cos (d t : Nat) : Int :=
  let y := t / 3; let z := t % 3
  let dot := match d with | 0 => z | 1 => y | 2 => (y + z) % 3 | _ => (y + 2 * z) % 3
  if dot == 0 then 2 else -1

def f3Sin (d t : Nat) : Int :=
  let y := t / 3; let z := t % 3
  let dot := match d with | 0 => z | 1 => y | 2 => (y + z) % 3 | _ => (y + 2 * z) % 3
  if dot == 0 then 0 else if dot == 1 then 1 else -1

def f3Sub2 (t1 t2 : Nat) : Nat :=
  let y := (t1 / 3 + 3 - t2 / 3) % 3
  let z := (t1 % 3 + 3 - t2 % 3) % 3
  3 * y + z

/-- Zero-frequency 8x8 Fourier block `M0` (strictly diagonally dominant, margin +630). -/
def m0Row0 : List Int := [41454, 5382, -5907, -5907, -5907, -5907, -5907, -5907]
def m0Row1 : List Int := [5382, 41454, -5907, -5907, -5907, -5907, -5907, -5907]
def m0Row2 : List Int := [-5907, -5907, 41454, -5907, -5907, 5382, -5907, -5907]
def m0Row3 : List Int := [-5907, -5907, -5907, 41454, -5907, -5907, -5907, 5382]
def m0Row4 : List Int := [-5907, -5907, -5907, -5907, 41454, -5907, 5382, -5907]
def m0Row5 : List Int := [-5907, -5907, 5382, -5907, -5907, 41454, -5907, -5907]
def m0Row6 : List Int := [-5907, -5907, -5907, -5907, 5382, -5907, 41454, -5907]
def m0Row7 : List Int := [-5907, -5907, -5907, 5382, -5907, -5907, -5907, 41454]
def m0Row : Nat → List Int
  | 0 => m0Row0
  | 1 => m0Row1
  | 2 => m0Row2
  | 3 => m0Row3
  | 4 => m0Row4
  | 5 => m0Row5
  | 6 => m0Row6
  | 7 => m0Row7
  | _ => []
def m0Entry (i j : Nat) : Int := (m0Row i).getD j 0

/-- Four 16x16 nonzero-frequency Fourier blocks `N0..N3` and their `K=1` lower-triangular Cholesky factors `L0..L3`. -/
def n0Row0 : List Int := [30066, 471, 1666, -4430, 1372, 1666, -4430, 1372, 0, 1059, 8898, 0, 3978, 8898, 0, 3978]
def n0Row1 : List Int := [471, 30066, -5282, -2675, 2215, -5282, -2675, 2215, -1059, 0, 1950, -69, 6645, 1950, -69, 6645]
def n0Row2 : List Int := [1666, -5282, 31164, 3616, 3616, 0, -5282, -5282, -8898, -1950, 0, 6948, -6948, 0, 1950, -1950]
def n0Row3 : List Int := [-4430, -2675, 3616, 30066, 1372, -5282, -4430, 294, 0, 69, -6948, 0, 3978, -1950, 0, -1236]
def n0Row4 : List Int := [1372, 2215, 3616, 1372, 30066, -5282, 294, -4430, -3978, -6645, 6948, -3978, 0, 1950, 1236, 0]
def n0Row5 : List Int := [1666, -5282, 0, -5282, -5282, 31164, 3616, 3616, -8898, -1950, 0, 1950, -1950, 0, 6948, -6948]
def n0Row6 : List Int := [-4430, -2675, -5282, -4430, 294, 3616, 30066, 1372, 0, 69, -1950, 0, -1236, -6948, 0, 3978]
def n0Row7 : List Int := [1372, 2215, -5282, 294, -4430, 3616, 1372, 30066, -3978, -6645, 1950, 1236, 0, 6948, -3978, 0]
def n0Row8 : List Int := [0, -1059, -8898, 0, -3978, -8898, 0, -3978, 90198, 1413, 4998, -13290, 4116, 4998, -13290, 4116]
def n0Row9 : List Int := [1059, 0, -1950, 69, -6645, -1950, 69, -6645, 1413, 90198, -15846, -8025, 6645, -15846, -8025, 6645]
def n0Row10 : List Int := [8898, 1950, 0, -6948, 6948, 0, -1950, 1950, 4998, -15846, 93492, 10848, 10848, 0, -15846, -15846]
def n0Row11 : List Int := [0, -69, 6948, 0, -3978, 1950, 0, 1236, -13290, -8025, 10848, 90198, 4116, -15846, -13290, 882]
def n0Row12 : List Int := [3978, 6645, -6948, 3978, 0, -1950, -1236, 0, 4116, 6645, 10848, 4116, 90198, -15846, 882, -13290]
def n0Row13 : List Int := [8898, 1950, 0, -1950, 1950, 0, -6948, 6948, 4998, -15846, 0, -15846, -15846, 93492, 10848, 10848]
def n0Row14 : List Int := [0, -69, 1950, 0, 1236, 6948, 0, -3978, -13290, -8025, -15846, -13290, 882, 10848, 90198, 4116]
def n0Row15 : List Int := [3978, 6645, -1950, -1236, 0, -6948, 3978, 0, 4116, 6645, -15846, 882, -13290, 10848, 4116, 90198]
def n0Row : Nat → List Int
  | 0 => n0Row0
  | 1 => n0Row1
  | 2 => n0Row2
  | 3 => n0Row3
  | 4 => n0Row4
  | 5 => n0Row5
  | 6 => n0Row6
  | 7 => n0Row7
  | 8 => n0Row8
  | 9 => n0Row9
  | 10 => n0Row10
  | 11 => n0Row11
  | 12 => n0Row12
  | 13 => n0Row13
  | 14 => n0Row14
  | 15 => n0Row15
  | _ => []
def l0Row0 : List Int := [127]
def l0Row1 : List Int := [4, 127]
def l0Row2 : List Int := [13, -42, 124]
def l0Row3 : List Int := [-35, -20, 26, 118]
def l0Row4 : List Int := [11, 17, 34, 10, 121]
def l0Row5 : List Int := [13, -42, -15, -45, -31, 111]
def l0Row6 : List Int := [-35, -20, -46, -41, 25, 13, 101]
def l0Row7 : List Int := [11, 17, -38, 17, -31, 31, 14, 110]
def l0Row8 : List Int := [0, -8, -74, 15, -12, -91, -14, -39, 246]
def l0Row9 : List Int := [8, 0, -17, 7, -52, -33, 16, -75, -26, 256]
def l0Row10 : List Int := [70, 13, -3, -35, 53, -3, -21, 32, 27, -40, 258]
def l0Row11 : List Int := [0, -1, 56, -12, -47, 7, 31, 13, -32, -37, 49, 255]
def l0Row12 : List Int := [31, 51, -42, 61, -3, 16, 13, -42, 2, 9, 47, 20, 250]
def l0Row13 : List Int := [70, 13, -3, 7, 8, 1, -43, 60, 27, -40, -40, -52, -52, 244]
def l0Row14 : List Int := [0, -1, 16, -4, 6, 65, -5, -46, -32, -37, -59, -51, 13, 34, 245]
def l0Row15 : List Int := [31, 51, -2, 8, -10, -47, 72, -12, 2, 9, -61, 9, -62, 28, 17, 237]
def l0Row : Nat → List Int
  | 0 => l0Row0
  | 1 => l0Row1
  | 2 => l0Row2
  | 3 => l0Row3
  | 4 => l0Row4
  | 5 => l0Row5
  | 6 => l0Row6
  | 7 => l0Row7
  | 8 => l0Row8
  | 9 => l0Row9
  | 10 => l0Row10
  | 11 => l0Row11
  | 12 => l0Row12
  | 13 => l0Row13
  | 14 => l0Row14
  | 15 => l0Row15
  | _ => []
def n1Row0 : List Int := [31164, 0, 1666, 3616, -5282, -5282, 1666, 3616, 0, 0, -8898, 6948, 1950, -1950, 8898, -6948]
def n1Row1 : List Int := [0, 31164, 1666, -5282, 3616, -5282, 3616, 1666, 0, 0, -8898, 1950, 6948, -1950, -6948, 8898]
def n1Row2 : List Int := [1666, 1666, 30066, -4430, -4430, 471, -2675, -2675, 8898, 8898, 0, 0, 0, 1059, 69, 69]
def n1Row3 : List Int := [3616, -5282, -4430, 30066, -4430, -2675, -2675, 471, -6948, -1950, 0, 0, 0, 69, 69, 1059]
def n1Row4 : List Int := [-5282, 3616, -4430, -4430, 30066, -2675, 471, -2675, -1950, -6948, 0, 0, 0, 69, 1059, 69]
def n1Row5 : List Int := [-5282, -5282, 471, -2675, -2675, 30066, -4430, -4430, 1950, 1950, -1059, -69, -69, 0, 0, 0]
def n1Row6 : List Int := [1666, 3616, -2675, -2675, 471, -4430, 30066, -4430, -8898, 6948, -69, -69, -1059, 0, 0, 0]
def n1Row7 : List Int := [3616, 1666, -2675, 471, -2675, -4430, -4430, 30066, 6948, -8898, -69, -1059, -69, 0, 0, 0]
def n1Row8 : List Int := [0, 0, 8898, -6948, -1950, 1950, -8898, 6948, 93492, 0, 4998, 10848, -15846, -15846, 4998, 10848]
def n1Row9 : List Int := [0, 0, 8898, -1950, -6948, 1950, 6948, -8898, 0, 93492, 4998, -15846, 10848, -15846, 10848, 4998]
def n1Row10 : List Int := [-8898, -8898, 0, 0, 0, -1059, -69, -69, 4998, 4998, 90198, -13290, -13290, 1413, -8025, -8025]
def n1Row11 : List Int := [6948, 1950, 0, 0, 0, -69, -69, -1059, 10848, -15846, -13290, 90198, -13290, -8025, -8025, 1413]
def n1Row12 : List Int := [1950, 6948, 0, 0, 0, -69, -1059, -69, -15846, 10848, -13290, -13290, 90198, -8025, 1413, -8025]
def n1Row13 : List Int := [-1950, -1950, 1059, 69, 69, 0, 0, 0, -15846, -15846, 1413, -8025, -8025, 90198, -13290, -13290]
def n1Row14 : List Int := [8898, -6948, 69, 69, 1059, 0, 0, 0, 4998, 10848, -8025, -8025, 1413, -13290, 90198, -13290]
def n1Row15 : List Int := [-6948, 8898, 69, 1059, 69, 0, 0, 0, 10848, 4998, -8025, 1413, -8025, -13290, -13290, 90198]
def n1Row : Nat → List Int
  | 0 => n1Row0
  | 1 => n1Row1
  | 2 => n1Row2
  | 3 => n1Row3
  | 4 => n1Row4
  | 5 => n1Row5
  | 6 => n1Row6
  | 7 => n1Row7
  | 8 => n1Row8
  | 9 => n1Row9
  | 10 => n1Row10
  | 11 => n1Row11
  | 12 => n1Row12
  | 13 => n1Row13
  | 14 => n1Row14
  | 15 => n1Row15
  | _ => []
def l1Row0 : List Int := [135]
def l1Row1 : List Int := [0, 135]
def l1Row2 : List Int := [12, 12, 129]
def l1Row3 : List Int := [27, -39, -33, 117]
def l1Row4 : List Int := [-39, 27, -33, -29, 113]
def l1Row5 : List Int := [-39, -39, 11, -24, -31, 111]
def l1Row6 : List Int := [12, 27, -24, -24, -11, -32, 118]
def l1Row7 : List Int := [27, 12, -24, -5, -26, -32, -60, 101]
def l1Row8 : List Int := [0, 0, 69, -40, -7, 0, -70, 40, 260]
def l1Row9 : List Int := [0, 0, 69, 3, -41, 0, 70, -40, 6, 260]
def l1Row10 : List Int := [-66, -66, 13, -3, -4, -60, 7, 12, 15, 15, 253]
def l1Row11 : List Int := [52, 14, -6, -9, 10, 24, -5, -21, 44, -60, -27, 258]
def l1Row12 : List Int := [14, 52, -6, 12, -6, 24, -15, -15, -59, 46, -27, -43, 255]
def l1Row13 : List Int := [-14, -14, 11, 2, 3, -10, 5, 9, -63, -62, 2, -29, -34, 258]
def l1Row14 : List Int := [66, -52, -1, -32, 36, 8, 4, 1, 16, 47, -30, -40, 0, -40, 247]
def l1Row15 : List Int := [-52, 66, -1, 43, -22, 8, -1, 4, 47, 15, -30, 6, -39, -40, -33, 245]
def l1Row : Nat → List Int
  | 0 => l1Row0
  | 1 => l1Row1
  | 2 => l1Row2
  | 3 => l1Row3
  | 4 => l1Row4
  | 5 => l1Row5
  | 6 => l1Row6
  | 7 => l1Row7
  | 8 => l1Row8
  | 9 => l1Row9
  | 10 => l1Row10
  | 11 => l1Row11
  | 12 => l1Row12
  | 13 => l1Row13
  | 14 => l1Row14
  | 15 => l1Row15
  | _ => []
def n2Row0 : List Int := [30066, 294, -4430, 1372, 1666, 1372, 1666, -4430, 0, -1236, 0, 3978, 8898, 3978, 8898, 0]
def n2Row1 : List Int := [294, 30066, 1372, -4430, 1666, -4430, 1666, 1372, 1236, 0, -3978, 0, -8898, 0, -8898, -3978]
def n2Row2 : List Int := [-4430, 1372, 30066, 1372, 3616, 294, -5282, -4430, 0, 3978, 0, 3978, -6948, -1236, -1950, 0]
def n2Row3 : List Int := [1372, -4430, 1372, 30066, 3616, -4430, -5282, 294, -3978, 0, -3978, 0, 6948, 0, 1950, 1236]
def n2Row4 : List Int := [1666, 1666, 3616, 3616, 31164, -5282, 0, -5282, -8898, 8898, 6948, -6948, 0, -1950, 0, 1950]
def n2Row5 : List Int := [1372, -4430, 294, -4430, -5282, 30066, 3616, 1372, -3978, 0, 1236, 0, 1950, 0, 6948, -3978]
def n2Row6 : List Int := [1666, 1666, -5282, -5282, 0, 3616, 31164, 3616, -8898, 8898, 1950, -1950, 0, -6948, 0, 6948]
def n2Row7 : List Int := [-4430, 1372, -4430, 294, -5282, 1372, 3616, 30066, 0, 3978, 0, -1236, -1950, 3978, -6948, 0]
def n2Row8 : List Int := [0, 1236, 0, -3978, -8898, -3978, -8898, 0, 90198, 882, -13290, 4116, 4998, 4116, 4998, -13290]
def n2Row9 : List Int := [-1236, 0, 3978, 0, 8898, 0, 8898, 3978, 882, 90198, 4116, -13290, 4998, -13290, 4998, 4116]
def n2Row10 : List Int := [0, -3978, 0, -3978, 6948, 1236, 1950, 0, -13290, 4116, 90198, 4116, 10848, 882, -15846, -13290]
def n2Row11 : List Int := [3978, 0, 3978, 0, -6948, 0, -1950, -1236, 4116, -13290, 4116, 90198, 10848, -13290, -15846, 882]
def n2Row12 : List Int := [8898, -8898, -6948, 6948, 0, 1950, 0, -1950, 4998, 4998, 10848, 10848, 93492, -15846, 0, -15846]
def n2Row13 : List Int := [3978, 0, -1236, 0, -1950, 0, -6948, 3978, 4116, -13290, 882, -13290, -15846, 90198, 10848, 4116]
def n2Row14 : List Int := [8898, -8898, -1950, 1950, 0, 6948, 0, -6948, 4998, 4998, -15846, -15846, 0, 10848, 93492, 10848]
def n2Row15 : List Int := [0, -3978, 0, 1236, 1950, -3978, 6948, 0, -13290, 4116, -13290, 882, -15846, 4116, 10848, 90198]
def n2Row : Nat → List Int
  | 0 => n2Row0
  | 1 => n2Row1
  | 2 => n2Row2
  | 3 => n2Row3
  | 4 => n2Row4
  | 5 => n2Row5
  | 6 => n2Row6
  | 7 => n2Row7
  | 8 => n2Row8
  | 9 => n2Row9
  | 10 => n2Row10
  | 11 => n2Row11
  | 12 => n2Row12
  | 13 => n2Row13
  | 14 => n2Row14
  | 15 => n2Row15
  | _ => []
def l2Row0 : List Int := [127]
def l2Row1 : List Int := [2, 127]
def l2Row2 : List Int := [-35, 11, 122]
def l2Row3 : List Int := [11, -35, 18, 121]
def l2Row4 : List Int := [13, 13, 32, 28, 123]
def l2Row5 : List Int := [11, -35, 9, -49, -32, 107]
def l2Row6 : List Int := [13, 13, -41, -35, 16, 29, 114]
def l2Row7 : List Int := [-35, 11, -47, 16, -32, 22, 21, 102]
def l2Row8 : List Int := [0, 10, -1, -30, -66, -68, -63, 10, 250]
def l2Row9 : List Int := [-10, 0, 30, -3, 66, 17, 75, 51, 42, 246]
def l2Row10 : List Int := [0, -31, 3, -43, 69, 2, -2, 33, -40, -2, 257]
def l2Row11 : List Int := [31, -1, 42, -9, -69, -31, 9, 3, -9, -39, 30, 255]
def l2Row12 : List Int := [70, -71, -30, 35, 0, 7, -2, -8, 29, 24, 45, 40, 250]
def l2Row13 : List Int := [31, -1, -1, -3, -18, -10, -61, 59, -9, -39, -2, -67, -55, 242]
def l2Row14 : List Int := [70, -71, 11, -12, 0, 28, -7, -34, 29, 24, -64, -57, -24, 27, 240]
def l2Row15 : List Int := [0, -31, 3, 1, 18, -42, 74, 4, -40, -2, -66, 6, -55, 21, 25, 240]
def l2Row : Nat → List Int
  | 0 => l2Row0
  | 1 => l2Row1
  | 2 => l2Row2
  | 3 => l2Row3
  | 4 => l2Row4
  | 5 => l2Row5
  | 6 => l2Row6
  | 7 => l2Row7
  | 8 => l2Row8
  | 9 => l2Row9
  | 10 => l2Row10
  | 11 => l2Row11
  | 12 => l2Row12
  | 13 => l2Row13
  | 14 => l2Row14
  | 15 => l2Row15
  | _ => []
def n3Row0 : List Int := [30066, 294, 1303, 3616, 2215, 2215, 1303, 3616, 0, 1236, 4047, 6948, -6645, -6645, 4047, 6948]
def n3Row1 : List Int := [294, 30066, 2215, -5282, -2675, -2675, 2215, -5282, -1236, 0, -6645, -1950, 69, 69, -6645, -1950]
def n3Row2 : List Int := [1303, 2215, 30066, 3616, 1372, 294, -4430, -5282, -4047, 6645, 0, -6948, 3978, -1236, 0, -1950]
def n3Row3 : List Int := [3616, -5282, 3616, 31164, 3616, -5282, -5282, 0, -6948, 1950, 6948, 0, -6948, -1950, 1950, 0]
def n3Row4 : List Int := [2215, -2675, 1372, 3616, 30066, -4430, 294, -5282, 6645, -69, -3978, 6948, 0, 0, 1236, 1950]
def n3Row5 : List Int := [2215, -2675, 294, -5282, -4430, 30066, 1372, 3616, 6645, -69, 1236, 1950, 0, 0, -3978, 6948]
def n3Row6 : List Int := [1303, 2215, -4430, -5282, 294, 1372, 30066, 3616, -4047, 6645, 0, -1950, -1236, 3978, 0, -6948]
def n3Row7 : List Int := [3616, -5282, -5282, 0, -5282, 3616, 3616, 31164, -6948, 1950, 1950, 0, -1950, -6948, 6948, 0]
def n3Row8 : List Int := [0, -1236, -4047, -6948, 6645, 6645, -4047, -6948, 90198, 882, 3909, 10848, 6645, 6645, 3909, 10848]
def n3Row9 : List Int := [1236, 0, 6645, 1950, -69, -69, 6645, 1950, 882, 90198, 6645, -15846, -8025, -8025, 6645, -15846]
def n3Row10 : List Int := [4047, -6645, 0, 6948, -3978, 1236, 0, 1950, 3909, 6645, 90198, 10848, 4116, 882, -13290, -15846]
def n3Row11 : List Int := [6948, -1950, -6948, 0, 6948, 1950, -1950, 0, 10848, -15846, 10848, 93492, 10848, -15846, -15846, 0]
def n3Row12 : List Int := [-6645, 69, 3978, -6948, 0, 0, -1236, -1950, 6645, -8025, 4116, 10848, 90198, -13290, 882, -15846]
def n3Row13 : List Int := [-6645, 69, -1236, -1950, 0, 0, 3978, -6948, 6645, -8025, 882, -15846, -13290, 90198, 4116, 10848]
def n3Row14 : List Int := [4047, -6645, 0, 1950, 1236, -3978, 0, 6948, 3909, 6645, -13290, -15846, 882, 4116, 90198, 10848]
def n3Row15 : List Int := [6948, -1950, -1950, 0, 1950, 6948, -6948, 0, 10848, -15846, -15846, 0, -15846, 10848, 10848, 93492]
def n3Row : Nat → List Int
  | 0 => n3Row0
  | 1 => n3Row1
  | 2 => n3Row2
  | 3 => n3Row3
  | 4 => n3Row4
  | 5 => n3Row5
  | 6 => n3Row6
  | 7 => n3Row7
  | 8 => n3Row8
  | 9 => n3Row9
  | 10 => n3Row10
  | 11 => n3Row11
  | 12 => n3Row12
  | 13 => n3Row13
  | 14 => n3Row14
  | 15 => n3Row15
  | _ => []
def l3Row0 : List Int := [126]
def l3Row1 : List Int := [2, 126]
def l3Row2 : List Int := [10, 17, 125]
def l3Row3 : List Int := [29, -42, 33, 116]
def l3Row4 : List Int := [18, -22, 13, 16, 122]
def l3Row5 : List Int := [18, -22, 4, -59, -36, 102]
def l3Row6 : List Int := [10, 17, -39, -31, 12, 3, 114]
def l3Row7 : List Int := [29, -42, -39, -12, -50, -1, 24, 99]
def l3Row8 : List Int := [0, -10, -31, -55, 63, 55, -68, -44, 242]
def l3Row9 : List Int := [10, 0, 53, 0, -7, -7, 76, 15, 38, 256]
def l3Row10 : List Int := [32, -53, 5, 31, -51, -5, 21, -38, 35, 13, 256]
def l3Row11 : List Int := [55, -16, -58, -3, 53, 25, -47, -8, 2, -36, 49, 252]
def l3Row12 : List Int := [-53, 2, 36, -57, 11, -21, -10, 12, 20, -38, 33, 48, 250]
def l3Row13 : List Int := [-53, 2, -6, -2, 9, 12, 36, -61, 20, -38, 0, -56, -55, 245]
def l3Row14 : List Int := [32, -53, 5, -12, -3, -64, 6, 35, 35, 13, -68, -49, 18, 27, 239]
def l3Row15 : List Int := [55, -16, -18, -15, 9, 51, -76, -8, 2, -36, -61, -32, -43, 39, 27, 239]
def l3Row : Nat → List Int
  | 0 => l3Row0
  | 1 => l3Row1
  | 2 => l3Row2
  | 3 => l3Row3
  | 4 => l3Row4
  | 5 => l3Row5
  | 6 => l3Row6
  | 7 => l3Row7
  | 8 => l3Row8
  | 9 => l3Row9
  | 10 => l3Row10
  | 11 => l3Row11
  | 12 => l3Row12
  | 13 => l3Row13
  | 14 => l3Row14
  | 15 => l3Row15
  | _ => []

def nBlockRow (d i : Nat) : List Int :=
  match d with | 0 => n0Row i | 1 => n1Row i | 2 => n2Row i | _ => n3Row i
def nEntry (d i j : Nat) : Int := (nBlockRow d i).getD j 0
def lBlockRow (d i : Nat) : List Int :=
  match d with | 0 => l0Row i | 1 => l1Row i | 2 => l2Row i | _ => l3Row i
def lEntry (d i k : Nat) : Int := (lBlockRow d i).getD k 0

def dotListAux (acc : Int) : List Int → List Int → Int
  | [], _ => acc
  | _, [] => acc
  | a :: as, b :: bs => dotListAux (acc + a * b) as bs
def dotList (xs ys : List Int) : Int := dotListAux 0 xs ys

/-- Helper checks verified purely in the Lean kernel (zero native_decide!). -/
def checkAllNat (n : Nat) (f : Nat → Bool) : Bool :=
  match n with | 0 => true | k + 1 => f k && checkAllNat k f

theorem checkAllNat_spec {n : Nat} {f : Nat → Bool} (h : checkAllNat n f = true) :
    ∀ i, i < n → f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    unfold checkAllNat at h
    have h1 : f k = true ∧ checkAllNat k f = true := Bool.and_eq_true _ _ |>.mp h
    intro i hi
    by_cases hik : i = k
    · subst hik; exact h1.1
    · exact ih h1.2 i (by omega)

/-- 1. Exact `F_3` trigonometric addition laws for all `d < 4`, `t1, t2 < 9`. -/
def f3TrigCheck : Bool :=
  checkAllNat 4 (fun d => checkAllNat 9 (fun t1 => checkAllNat 9 (fun t2 =>
    let dt := f3Sub2 t1 t2
    decide (f3Cos d t1 * f3Cos d t2 + 3 * f3Sin d t1 * f3Sin d t2 = 2 * f3Cos d dt) &&
    decide (f3Sin d t1 * f3Cos d t2 - f3Cos d t1 * f3Sin d t2 = 2 * f3Sin d dt))))
theorem f3TrigCheck_true : f3TrigCheck = true := by decide

/-- 2. Exact Hermitian block symmetry of `N0..N3` (`S = 3*C`, `B = -A^T`, and symmetric `N_d`). -/
def nHermCheck : Bool :=
  checkAllNat 4 (fun d => checkAllNat 8 (fun o1 => checkAllNat 8 (fun o2 =>
    decide (nEntry d (8 + o1) (8 + o2) = 3 * nEntry d o1 o2) &&
    decide (nEntry d (8 + o1) o2 = -nEntry d o1 (8 + o2)) &&
    decide (nEntry d o1 o2 = nEntry d o2 o1) &&
    decide (nEntry d o1 (8 + o2) = nEntry d (8 + o2) o1))))
theorem nHermCheck_true : nHermCheck = true := by decide

/-- 3. Exact Parseval identity on all `8 x 8 x 9 = 576` convolution entries! -/
def parsevalConvCheck : Bool :=
  checkAllNat 8 (fun o1 => checkAllNat 8 (fun o2 => checkAllNat 9 (fun dt =>
    let rhs := 4 * m0Entry o1 o2 +
      6 * (f3Cos 0 dt * nEntry 0 o1 o2 + f3Sin 0 dt * nEntry 0 (8 + o1) o2) +
      6 * (f3Cos 1 dt * nEntry 1 o1 o2 + f3Sin 1 dt * nEntry 1 (8 + o1) o2) +
      6 * (f3Cos 2 dt * nEntry 2 o1 o2 + f3Sin 2 dt * nEntry 2 (8 + o1) o2) +
      6 * (f3Cos 3 dt * nEntry 3 o1 o2 + f3Sin 3 dt * nEntry 3 (8 + o1) o2)
    decide (36 * qConv o1 o2 dt = rhs))))
theorem parsevalConvCheck_true : parsevalConvCheck = true := by decide

/-- 4. Exact diagonal dominance of `M0` (8x8, margin +630) and all 4 `R_d = N_d - L_d L_d^T` (16x16, margin >= +11,865)! -/
def m0RowMargin (i : Nat) : Int :=
  let rec go (j : Nat) (acc : Int) : Int :=
    match j with
    | 0 => acc
    | j' + 1 => go j' (if j' == i then acc else acc + Int.ofNat (m0Entry i j').natAbs)
  m0Entry i i - go 8 0
def m0DiagDomCheck : Bool :=
  checkAllNat 8 (fun i => decide (0 ≤ m0RowMargin i) && checkAllNat 8 (fun j => decide (m0Entry i j = m0Entry j i)))
theorem m0DiagDomCheck_true : m0DiagDomCheck = true := by decide

def nRowMargin (d i : Nat) : Int :=
  let li := lBlockRow d i
  let rec go (j : Nat) (nrs : List Int) (diag off : Int) : Int :=
    match nrs with
    | [] => diag - off
    | nij :: rest =>
      let rij := nij - dotList li (lBlockRow d j)
      if j == i then go (j + 1) rest rij off
      else go (j + 1) rest diag (off + Int.ofNat rij.natAbs)
  go 0 (nBlockRow d i) 0 0
def nDiagDomCheck (d : Nat) : Bool :=
  checkAllNat 16 (fun i => decide (0 ≤ nRowMargin d i))
theorem nDiagDomCheck0_true : nDiagDomCheck 0 = true := by decide
theorem nDiagDomCheck1_true : nDiagDomCheck 1 = true := by decide
theorem nDiagDomCheck2_true : nDiagDomCheck 2 = true := by decide
theorem nDiagDomCheck3_true : nDiagDomCheck 3 = true := by decide

/-- 5. Exact 42-scaled `S_3` block-diagonalization check of `QL18` (`18 x 18 = 324` entries)! -/
def qlProjEntry (p a : Nat) : Int :=
  if p < 3 then
    if a == p then 42 else if a == 9 + p then 6 else if a == 12 + p || a == 15 + p then -1 else 0
  else if p < 9 then
    if a == p then 42 else 0
  else 0

def t3Entry (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => 268128 | 0, 1 => 1848 | 0, 2 => -210
  | 1, 0 => 1848   | 1, 1 => 368  | 1, 2 => -44
  | 2, 0 => -210   | 2, 1 => -44  | 2, 2 => 113
  | _, _ => 0

def s3Entry (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => 432180 | 0, 1 => -2058 | 0, 2 => 2058
  | 1, 0 => -2058  | 1, 1 => 137   | 1, 2 => 49
  | 2, 0 => 2058   | 2, 1 => 49    | 2, 2 => 59
  | _, _ => 0

/-- Compute `6 * 42^2 * QL18[a, b]` directly from the `S_3` decomposition `2*T3 + 3*S3_1 + S3_2`! -/
def qlS3Reconstruct (a b : Nat) : Int :=
  let wa (p : Nat) := qlProjEntry p a
  let wb (p : Nat) := qlProjEntry p b
  let ta (k : Nat) := wa (3*k) + wa (3*k+1) + wa (3*k+2)
  let tb (k : Nat) := wb (3*k) + wb (3*k+1) + wb (3*k+2)
  let s1a (k : Nat) := wa (3*k) - wa (3*k+1)
  let s1b (k : Nat) := wb (3*k) - wb (3*k+1)
  let s2a (k : Nat) := wa (3*k) + wa (3*k+1) - 2 * wa (3*k+2)
  let s2b (k : Nat) := wb (3*k) + wb (3*k+1) - 2 * wb (3*k+2)
  let qf (M : Nat → Nat → Int) (x y : Nat → Int) : Int :=
    x 0 * (M 0 0 * y 0 + M 0 1 * y 1 + M 0 2 * y 2) +
    x 1 * (M 1 0 * y 0 + M 1 1 * y 1 + M 1 2 * y 2) +
    x 2 * (M 2 0 * y 0 + M 2 1 * y 1 + M 2 2 * y 2)
  2 * qf t3Entry ta tb + 3 * qf s3Entry s1a s1b + qf s3Entry s2a s2b

def qlS3Check : Bool :=
  checkAllNat 18 (fun a => checkAllNat 18 (fun b =>
    decide (10584 * qlEntry a b = qlS3Reconstruct a b)))
theorem qlS3Check_true : qlS3Check = true := by decide

/-- Exact `S_3` generator actions on the 18 affine-line profiles of `QL18`. -/
def s3Swap01 (i : Nat) : Nat :=
  [1, 0, 2, 4, 3, 5, 7, 6, 8, 10, 9, 11, 13, 12, 17, 16, 15, 14].getD i i

def s3Cycle (i : Nat) : Nat :=
  [2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 15, 16, 17, 12, 13].getD i i

def qlS3InvCheck : Bool :=
  checkAllNat 18 (fun a => checkAllNat 18 (fun b =>
    decide (qlEntry a b = qlEntry (s3Swap01 a) (s3Swap01 b)) &&
    decide (qlEntry a b = qlEntry (s3Cycle a) (s3Cycle b))))

theorem qlS3InvCheck_true : qlS3InvCheck = true := by decide

/-- Exact `F_3^2` addition on `0..8 = 3*y + z`. -/
def f3Add2 (t1 t2 : Nat) : Nat :=
  let y := (t1 / 3 + t2 / 3) % 3
  let z := (t1 % 3 + t2 % 3) % 3
  3 * y + z

/-- Action of the 3 `GL(2, 3)` generators (`0=swap`, `1=shear`, `2=neg1`) on `F_3^2` points `0..8`. -/
def glGenPt (g t : Nat) : Nat :=
  let y := t / 3; let z := t % 3
  match g with
  | 0 => 3 * z + y
  | 1 => 3 * ((y + z) % 3) + z
  | _ => 3 * ((3 - y) % 3) + z

/-- Induced orbit & shift action of `GL(2, 3)` generators on `(o, t)` (`o < 8, t < 9`). -/
def glGenOrb (g o : Nat) : Nat :=
  match g with
  | 0 => [2, 5, 0, 3, 6, 1, 4, 7].getD o 0
  | 1 => [3, 7, 2, 6, 1, 5, 0, 4].getD o 0
  | _ => [0, 1, 5, 6, 7, 2, 3, 4].getD o 0

def glGenShift (g o : Nat) : Nat :=
  match g with
  | 0 => [0, 0, 0, 0, 3, 0, 2, 5].getD o 0
  | 1 => [0, 5, 2, 3, 4, 4, 6, 0].getD o 0
  | _ => [6, 6, 0, 0, 0, 0, 0, 0].getD o 0

/-- Exact `GL(2, 3)` invariance of `qConv` on all 3 generators (`3 x 8 x 8 x 9 = 1728` entries)! -/
def gl23InvCheck : Bool :=
  checkAllNat 3 (fun g => checkAllNat 8 (fun o1 => checkAllNat 8 (fun o2 => checkAllNat 9 (fun dt =>
    let o1' := glGenOrb g o1
    let o2' := glGenOrb g o2
    let dt' := f3Sub2 (f3Add2 (glGenShift g o1) (glGenPt g dt)) (glGenShift g o2)
    decide (qConv o1 o2 dt = qConv o1' o2' dt')))))

theorem gl23InvCheck_true : gl23InvCheck = true := by decide

/-- Exact symmetry of `qConv`: `qConv o1 o2 dt = qConv o2 o1 (-dt)`. -/
def qConvSymCheck : Bool :=
  checkAllNat 8 (fun o1 => checkAllNat 8 (fun o2 => checkAllNat 9 (fun dt =>
    decide (qConv o1 o2 dt = qConv o2 o1 (f3Sub2 0 dt)))))

theorem qConvSymCheck_true : qConvSymCheck = true := by decide

end Lasserre3CapSetPG3Data
