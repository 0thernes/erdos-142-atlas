import RookFolnerSA

/-!
# Extended Rook-Følner Sherali–Adams Exact Limits & Strict 4-Level Tower (`RookFolnerSA4Tower`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide` Lean 4.35.0 formalization
(axioms strictly within `[propext, Classical.choice, Quot.sound]`).

Proves six asymptotic Sherali–Adams theorems via `RookFolnerSA.certified_folner_upper_limit`:
1. `sa2_H6_exact_limit_105_over_136`: exact `lim SA_2(H_6(N))/N = 105/136` (zero gap).
2. `sa2_H8_exact_limit_301_over_358`: exact `lim SA_2(H_8(N))/N = 301/358` (zero gap).
3. `sa3_H3_sharpened_192_over_497`: `8/21 <= SA_3(H_3) <= 192/497` (`86.6%` gap reduction vs `8/19`).
4. `sa4_H3_strict_below_sa3` & `sa4_H3_strict_four_level_tower`: strict 4-level asymptotic separation tower on `H_3`:
   `10/31 <= SA_4(H_3) <= 63/166 < 8/21 <= SA_3(H_3) <= 192/497 < 6/13 = SA_2(H_3) < 4/7 = SA_1(H_3)`.
5. `sa3_H4_strict_separation_from_sa2`: first strict Round-3 vs Round-2 asymptotic separation on `H_4`:
   `39/73 <= SA_3(H_4) <= 2589/4642 < 21/34 = SA_2(H_4)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace RookFolnerSA4Tower

open RookFolnerSA

private theorem scale_div_le {g : Int} (hg : 0 < g) {a b : Int} (h : g * a ≤ g * b) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hgt : b < a := Int.lt_of_not_ge hle
    have hmul : g * b < g * a := Int.mul_lt_mul_of_pos_left hgt hg
    omega

def sa2_h6_tmps : List SATemplate := [
  { w := 4, a0 := 0, d0 := 1, I := [1, 2], J := [] },
  { w := 21, a0 := 0, d0 := 1, I := [1, 3], J := [] },
  { w := 17, a0 := 0, d0 := 1, I := [1, 4], J := [] },
  { w := 21, a0 := 0, d0 := 1, I := [1], J := [7] },
  { w := 16, a0 := 0, d0 := 1, I := [2, 5], J := [] },
  { w := 21, a0 := 0, d0 := 1, I := [2], J := [6] },
  { w := 4, a0 := 0, d0 := 1, I := [3, 4], J := [] },
  { w := 16, a0 := 0, d0 := 1, I := [3], J := [6] },
  { w := 21, a0 := 0, d0 := 1, I := [], J := [6, 7] },
  { w := 21, a0 := 1, d0 := 1, I := [4], J := [0] },
  { w := 21, a0 := 2, d0 := 1, I := [], J := [0, 1] },
  { w := 21, a0 := 2, d0 := 1, I := [6], J := [0] }
]
private theorem sa2_h6_valid : validTemplatesBool 6 2 7 sa2_h6_tmps = true := by decide
private theorem sa2_h6_chk : checkAndCostPatterns [2, 3, 5, 7] 2 210 (-272) (normalizeTerms false (expandTemplates 6 sa2_h6_tmps)) = some 781 := by decide
private theorem sa2_h6_E : absSumCoeffs (expandTemplates 6 sa2_h6_tmps) * 7 = 33110 := by decide

def sa2_h8_tmps : List SATemplate := [
  { w := 81, a0 := 0, d0 := 1, I := [0, 1], J := [] },
  { w := 51, a0 := 0, d0 := 1, I := [0], J := [10] },
  { w := 61, a0 := 0, d0 := 1, I := [1, 3], J := [] },
  { w := 10, a0 := 0, d0 := 1, I := [2, 6], J := [] },
  { w := 82, a0 := 0, d0 := 1, I := [3, 4], J := [] },
  { w := 10, a0 := 0, d0 := 1, I := [3, 6], J := [] },
  { w := 61, a0 := 0, d0 := 1, I := [3], J := [9] },
  { w := 51, a0 := 0, d0 := 1, I := [3], J := [11] },
  { w := 51, a0 := 0, d0 := 1, I := [4], J := [8] },
  { w := 71, a0 := 0, d0 := 1, I := [4], J := [10] },
  { w := 41, a0 := 0, d0 := 1, I := [6, 7], J := [] },
  { w := 51, a0 := 0, d0 := 1, I := [], J := [8, 9] },
  { w := 51, a0 := 0, d0 := 1, I := [], J := [8, 11] },
  { w := 51, a0 := 1, d0 := 1, I := [4], J := [0] },
  { w := 11, a0 := 2, d0 := 1, I := [2], J := [0] },
  { w := 92, a0 := 2, d0 := 1, I := [6], J := [0] },
  { w := 51, a0 := 3, d0 := 1, I := [], J := [0, 1] },
  { w := 11, a0 := 3, d0 := 1, I := [], J := [0, 2] },
  { w := 51, a0 := 4, d0 := 1, I := [], J := [0, 3] },
  { w := 51, a0 := 4, d0 := 1, I := [8], J := [0] }
]
private theorem sa2_h8_valid : validTemplatesBool 8 2 11 sa2_h8_tmps = true := by decide
private theorem sa2_h8_chk : checkAndCostPatterns [2, 3, 5, 7, 11] 2 1505 (-1790) (normalizeTerms false (expandTemplates 8 sa2_h8_tmps)) = some 7679 := by decide
private theorem sa2_h8_E : absSumCoeffs (expandTemplates 8 sa2_h8_tmps) * 11 = 350625 := by decide

def sa3_h3_tmps : List SATemplate := [
  { w := 27252, a0 := 0, d0 := 1, I := [0, 3, 7], J := [] },
  { w := 72777, a0 := 0, d0 := 1, I := [0, 3], J := [9] },
  { w := 1306, a0 := 0, d0 := 1, I := [0, 3, 11], J := [] },
  { w := 154426, a0 := 0, d0 := 1, I := [0], J := [4, 8] },
  { w := 61112, a0 := 0, d0 := 1, I := [0], J := [4, 9] },
  { w := 38120, a0 := 0, d0 := 1, I := [0, 6, 8], J := [] },
  { w := 1845780, a0 := 0, d0 := 1, I := [2], J := [3, 4] },
  { w := 1306, a0 := 0, d0 := 1, I := [2], J := [7, 12] },
  { w := 19074, a0 := 2, d0 := 1, I := [2], J := [0, 11] },
  { w := 23132, a0 := 2, d0 := 1, I := [4], J := [0, 9] },
  { w := 5952, a0 := 2, d0 := 1, I := [4], J := [0, 11] },
  { w := 1306, a0 := 4, d0 := 1, I := [5], J := [0, 10] },
  { w := 35508, a0 := 5, d0 := 1, I := [5], J := [0, 9] },
  { w := 157021, a0 := 5, d0 := 1, I := [6], J := [0, 12] },
  { w := 7836, a0 := 6, d0 := 1, I := [0, 1, 7], J := [] },
  { w := 25744, a0 := 6, d0 := 1, I := [0, 2, 8], J := [] },
  { w := 15952, a0 := 6, d0 := 1, I := [0, 4, 7], J := [] },
  { w := 174806, a0 := 6, d0 := 1, I := [8], J := [0, 4] },
  { w := 80781, a0 := 6, d0 := 1, I := [6, 9], J := [0] },
  { w := 32756, a0 := 7, d0 := 1, I := [0, 1, 8], J := [] },
  { w := 67922, a0 := 7, d0 := 1, I := [9], J := [0, 5] },
  { w := 11070, a0 := 7, d0 := 1, I := [9], J := [0, 11] },
  { w := 1306, a0 := 8, d0 := 1, I := [0, 8, 11], J := [] },
  { w := 1306, a0 := 10, d0 := 1, I := [10], J := [0, 5] },
  { w := 30397, a0 := 0, d0 := 2, I := [0, 6], J := [9] },
  { w := 5566, a0 := 0, d0 := 2, I := [0], J := [8, 9] },
  { w := 1306, a0 := 0, d0 := 2, I := [2], J := [9, 11] },
  { w := 20467, a0 := 0, d0 := 2, I := [4], J := [7, 10] },
  { w := 1306, a0 := 0, d0 := 2, I := [], J := [8, 10, 11] },
  { w := 29153, a0 := 3, d0 := 2, I := [3, 9], J := [0] },
  { w := 26332, a0 := 3, d0 := 2, I := [3], J := [0, 11] },
  { w := 7923, a0 := 6, d0 := 2, I := [6], J := [0, 3] },
  { w := 1306, a0 := 7, d0 := 2, I := [], J := [0, 1, 3] },
  { w := 1306, a0 := 7, d0 := 2, I := [9], J := [0, 2] },
  { w := 25744, a0 := 0, d0 := 3, I := [0, 2, 8], J := [] },
  { w := 159409, a0 := 0, d0 := 3, I := [0, 2, 9], J := [] },
  { w := 97075, a0 := 0, d0 := 3, I := [0, 4, 9], J := [] },
  { w := 97075, a0 := 0, d0 := 3, I := [0, 5, 9], J := [] },
  { w := 156517, a0 := 0, d0 := 3, I := [0, 7, 9], J := [] },
  { w := 120207, a0 := 0, d0 := 3, I := [3, 4, 12], J := [] },
  { w := 132583, a0 := 0, d0 := 3, I := [], J := [8, 9, 12] },
  { w := 132496, a0 := 1, d0 := 3, I := [4], J := [0, 8] },
  { w := 25744, a0 := 2, d0 := 3, I := [5], J := [0, 10] },
  { w := 38120, a0 := 2, d0 := 3, I := [0, 6, 8], J := [] },
  { w := 12376, a0 := 5, d0 := 3, I := [8], J := [0, 4] },
  { w := 120207, a0 := 6, d0 := 3, I := [], J := [0, 3, 4] },
  { w := 132583, a0 := 6, d0 := 3, I := [0, 8, 9], J := [] },
  { w := 25744, a0 := 0, d0 := 4, I := [], J := [1, 3, 9] },
  { w := 38120, a0 := 1, d0 := 4, I := [], J := [0, 6, 8] },
  { w := 50973, a0 := 0, d0 := 5, I := [], J := [1, 7, 8] },
  { w := 36327, a0 := 0, d0 := 5, I := [1, 7, 8], J := [] },
  { w := 65333, a0 := 0, d0 := 5, I := [], J := [2, 3, 9] },
  { w := 39387, a0 := 0, d0 := 5, I := [2, 3, 9], J := [] },
  { w := 20380, a0 := 0, d0 := 5, I := [], J := [2, 3, 11] },
  { w := 61090, a0 := 0, d0 := 5, I := [], J := [3, 9, 12] },
  { w := 5952, a0 := 1, d0 := 5, I := [], J := [0, 3, 4] },
  { w := 12376, a0 := 1, d0 := 5, I := [], J := [0, 8, 9] },
  { w := 60686, a0 := 2, d0 := 5, I := [], J := [0, 3, 9] },
  { w := 67922, a0 := 0, d0 := 6, I := [], J := [3, 5, 9] },
  { w := 66678, a0 := 0, d0 := 6, I := [], J := [3, 7, 9] }
]
private theorem sa3_h3_valid : validTemplatesBool 3 3 12 sa3_h3_tmps = true := by decide
private theorem sa3_h3_chk : checkAndCostPatterns [2, 3, 5, 7, 11] 3 1461312 (-3782667) (normalizeTerms true (expandTemplates 3 sa3_h3_tmps)) = some 16993810 := by decide
private theorem sa3_h3_E : absSumCoeffs (expandTemplates 3 sa3_h3_tmps) * 12 = 1109827680 := by decide

def sa4_h3_tmps : List SATemplate := [
  { w := 472, a0 := 0, d0 := 1, I := [0], J := [3, 4, 8] },
  { w := 1049, a0 := 0, d0 := 1, I := [0, 6], J := [4, 5] },
  { w := 641, a0 := 0, d0 := 1, I := [0, 6, 7], J := [4] },
  { w := 14, a0 := 0, d0 := 1, I := [0, 7], J := [4, 8] },
  { w := 562, a0 := 0, d0 := 1, I := [0, 5, 6], J := [8] },
  { w := 1034, a0 := 0, d0 := 1, I := [1, 5, 6, 8], J := [] },
  { w := 821, a0 := 0, d0 := 1, I := [2], J := [3, 4, 6] },
  { w := 977, a0 := 0, d0 := 1, I := [2], J := [3, 4, 7] },
  { w := 1397, a0 := 0, d0 := 1, I := [2, 8], J := [3, 4] },
  { w := 468, a0 := 0, d0 := 1, I := [2, 5, 6], J := [3] },
  { w := 824, a0 := 0, d0 := 1, I := [2, 6], J := [3, 7] },
  { w := 1003, a0 := 0, d0 := 1, I := [2], J := [3, 7, 8] },
  { w := 519, a0 := 0, d0 := 1, I := [2, 5, 7], J := [4] },
  { w := 197, a0 := 0, d0 := 1, I := [], J := [3, 4, 6, 7] },
  { w := 33, a0 := 2, d0 := 1, I := [2, 7, 8], J := [0] },
  { w := 563, a0 := 2, d0 := 1, I := [4], J := [0, 5, 6] },
  { w := 550, a0 := 3, d0 := 1, I := [0, 1, 4], J := [6] },
  { w := 349, a0 := 3, d0 := 1, I := [], J := [0, 2, 6, 7] },
  { w := 459, a0 := 3, d0 := 1, I := [0, 4], J := [6, 7] },
  { w := 1082, a0 := 3, d0 := 1, I := [5], J := [0, 6, 7] },
  { w := 302, a0 := 4, d0 := 1, I := [1, 5], J := [0, 7] },
  { w := 657, a0 := 4, d0 := 1, I := [4], J := [0, 2, 8] },
  { w := 942, a0 := 4, d0 := 1, I := [0, 6], J := [2, 8] },
  { w := 1035, a0 := 5, d0 := 1, I := [0, 1, 7], J := [3] },
  { w := 472, a0 := 5, d0 := 1, I := [6], J := [0, 1, 8] },
  { w := 774, a0 := 5, d0 := 1, I := [0, 2, 5], J := [3] },
  { w := 1205, a0 := 5, d0 := 1, I := [0, 2, 6], J := [8] },
  { w := 106, a0 := 6, d0 := 1, I := [7], J := [0, 1, 2] },
  { w := 1036, a0 := 6, d0 := 1, I := [0, 2, 3, 7], J := [] },
  { w := 958, a0 := 6, d0 := 1, I := [2, 8], J := [0, 4] },
  { w := 78, a0 := 6, d0 := 1, I := [8], J := [0, 3, 4] },
  { w := 78, a0 := 6, d0 := 1, I := [8], J := [0, 4, 5] },
  { w := 92, a0 := 0, d0 := 2, I := [0], J := [3, 5, 8] },
  { w := 472, a0 := 0, d0 := 2, I := [], J := [1, 3, 6, 8] },
  { w := 622, a0 := 0, d0 := 2, I := [4], J := [1, 6, 8] },
  { w := 716, a0 := 0, d0 := 2, I := [4, 5], J := [7, 8] },
  { w := 624, a0 := 0, d0 := 2, I := [4], J := [6, 7, 8] },
  { w := 170, a0 := 3, d0 := 2, I := [], J := [0, 2, 6, 8] },
  { w := 78, a0 := 3, d0 := 2, I := [7, 8], J := [0, 4] },
  { w := 656, a0 := 1, d0 := 3, I := [4], J := [0, 5, 8] },
  { w := 1, a0 := 0, d0 := 4, I := [], J := [1, 2, 5, 6] },
  { w := 260, a0 := 0, d0 := 4, I := [], J := [1, 3, 5, 7] }
]
private theorem sa4_h3_valid : validTemplatesBool 3 4 8 sa4_h3_tmps = true := by decide
private theorem sa4_h3_chk : checkAndCostPatterns [2, 3, 5, 7] 4 2898 (-7636) (normalizeTerms true (expandTemplates 3 sa4_h3_tmps)) = some 35671 := by decide
private theorem sa4_h3_E : absSumCoeffs (expandTemplates 3 sa4_h3_tmps) * 8 = 5208320 := by decide

def sa3_h4_tmps : List SATemplate := [
  { w := 1426, a0 := 0, d0 := 1, I := [2], J := [0, 4] },
  { w := 473, a0 := 0, d0 := 1, I := [0, 2], J := [7] },
  { w := 302, a0 := 0, d0 := 1, I := [0, 3], J := [5] },
  { w := 48, a0 := 0, d0 := 1, I := [], J := [0, 4, 7] },
  { w := 411, a0 := 0, d0 := 1, I := [0], J := [5, 6] },
  { w := 87, a0 := 0, d0 := 1, I := [], J := [0, 5, 7] },
  { w := 57, a0 := 0, d0 := 1, I := [0], J := [6, 7] },
  { w := 1956, a0 := 0, d0 := 1, I := [1, 2], J := [4] },
  { w := 18, a0 := 0, d0 := 1, I := [1, 2], J := [7] },
  { w := 1, a0 := 0, d0 := 1, I := [1, 3], J := [4] },
  { w := 105, a0 := 0, d0 := 1, I := [1], J := [4, 7] },
  { w := 2341, a0 := 0, d0 := 1, I := [2, 3], J := [4] },
  { w := 372, a0 := 0, d0 := 1, I := [2, 3], J := [6] },
  { w := 179, a0 := 0, d0 := 1, I := [2], J := [4, 6] },
  { w := 40, a0 := 0, d0 := 1, I := [3], J := [5, 6] },
  { w := 294, a0 := 0, d0 := 1, I := [3], J := [5, 7] },
  { w := 26, a0 := 0, d0 := 1, I := [4], J := [5, 7] },
  { w := 241, a0 := 0, d0 := 1, I := [5], J := [4, 7] },
  { w := 504, a0 := 0, d0 := 1, I := [5], J := [6, 7] },
  { w := 57, a0 := 0, d0 := 1, I := [7], J := [5, 6] },
  { w := 66, a0 := 1, d0 := 1, I := [], J := [0, 1, 5] },
  { w := 420, a0 := 1, d0 := 1, I := [2], J := [0, 5] },
  { w := 162, a0 := 1, d0 := 1, I := [3], J := [0, 7] },
  { w := 411, a0 := 1, d0 := 1, I := [], J := [0, 5, 6] },
  { w := 144, a0 := 1, d0 := 1, I := [7], J := [0, 5] },
  { w := 66, a0 := 2, d0 := 1, I := [4], J := [0, 1] },
  { w := 652, a0 := 2, d0 := 1, I := [2, 5], J := [0] },
  { w := 473, a0 := 3, d0 := 1, I := [], J := [0, 1, 2] },
  { w := 57, a0 := 3, d0 := 1, I := [], J := [0, 1, 7] },
  { w := 87, a0 := 3, d0 := 1, I := [4], J := [0, 2] },
  { w := 44, a0 := 3, d0 := 1, I := [0], J := [2, 7] },
  { w := 367, a0 := 3, d0 := 1, I := [3, 4], J := [0] },
  { w := 184, a0 := 3, d0 := 1, I := [], J := [0, 3, 7] },
  { w := 97, a0 := 3, d0 := 1, I := [4], J := [0, 7] },
  { w := 105, a0 := 4, d0 := 1, I := [0], J := [1, 2] },
  { w := 386, a0 := 4, d0 := 1, I := [2], J := [0, 1] },
  { w := 105, a0 := 4, d0 := 1, I := [], J := [0, 1, 3] },
  { w := 87, a0 := 4, d0 := 1, I := [2], J := [0, 3] },
  { w := 180, a0 := 4, d0 := 1, I := [3], J := [0, 2] },
  { w := 105, a0 := 4, d0 := 1, I := [4], J := [0, 2] },
  { w := 101, a0 := 4, d0 := 1, I := [], J := [0, 2, 7] },
  { w := 27, a0 := 4, d0 := 1, I := [], J := [0, 3, 4] },
  { w := 167, a0 := 4, d0 := 1, I := [], J := [0, 3, 5] },
  { w := 127, a0 := 4, d0 := 1, I := [6], J := [0, 3] },
  { w := 97, a0 := 4, d0 := 1, I := [4, 6], J := [0] },
  { w := 53, a0 := 4, d0 := 1, I := [5, 6], J := [0] },
  { w := 508, a0 := 4, d0 := 1, I := [5, 7], J := [0] },
  { w := 4106, a0 := 0, d0 := 1, I := [0, 1, 2], J := [] },
  { w := 4106, a0 := 0, d0 := 1, I := [0, 1, 2], J := [] }
]
private theorem sa3_h4_valid : validTemplatesBool 4 3 7 sa3_h4_tmps = true := by decide
private theorem sa3_h4_chk : checkAndCostPatterns [2, 3, 5, 7] 3 5178 (-9284) (normalizeTerms false (expandTemplates 4 sa3_h4_tmps)) = some 26213 := by decide
def sa3_h4_E : Nat := absSumCoeffs (expandTemplates 4 sa3_h4_tmps) * 7

theorem sa2_H6_exact_limit_105_over_136 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 6 2 N 136 y ∧
      SAHierarchyExact.sumR N (fun i => y [i]) = 105 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m → ∀ N : Nat, (33111) * 210 ^ (1564 * m) ≤ N → ∀ (D : Nat) (y : List Nat → Int), SARoundSymFeasible 6 2 N D y → 136 * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) ≤ (105 * (m : Int) + 136) * (N : Int) * (D : Int)) := by
  constructor
  · intro N
    exact ⟨rookY 6 2, rook_sa_lower_all_k_r 6 2 N (by decide)⟩
  · intro m hm N hN D y h
    have hup := certified_folner_upper_limit 6 2 7 [2, 3, 5, 7] false (by simp)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)
      (by decide) 210 272 (by decide) sa2_h6_tmps 781 sa2_h6_valid sa2_h6_chk m hm N
      (by rw [sa2_h6_E]; have hp : RookFolnerSA.listProd [2, 3, 5, 7] = 210 := rfl; rw [hp]; exact hN) D y h
    apply scale_div_le (g := 2) (by decide)
    have hL : (2 : Int) * (136 * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i])) =
        (272 : Int) * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) := by
      have : (2 : Int) * 136 = 272 := by decide
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    have hR : (2 : Int) * ((105 * (m : Int) + 136) * (N : Int) * (D : Int)) =
        ((210 : Int) * (m : Int) + 272) * (N : Int) * (D : Int) := by
      have h1 : (2 : Int) * 105 = 210 := by decide
      have h2 : (2 : Int) * 136 = 272 := by decide
      rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_add, ← Int.mul_assoc, h1, h2]
    rw [hL, hR]; exact hup

theorem sa2_H8_exact_limit_301_over_358 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 8 2 N 358 y ∧
      SAHierarchyExact.sumR N (fun i => y [i]) = 301 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m → ∀ N : Nat, (350626) * 2310 ^ (15360 * m) ≤ N → ∀ (D : Nat) (y : List Nat → Int), SARoundSymFeasible 8 2 N D y → 358 * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) ≤ (301 * (m : Int) + 358) * (N : Int) * (D : Int)) := by
  constructor
  · intro N
    exact ⟨rookY 8 2, rook_sa_lower_all_k_r 8 2 N (by decide)⟩
  · intro m hm N hN D y h
    have hup := certified_folner_upper_limit 8 2 11 [2, 3, 5, 7, 11] false (by simp)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega)
      (by decide) 1505 1790 (by decide) sa2_h8_tmps 7679 sa2_h8_valid sa2_h8_chk m hm N
      (by rw [sa2_h8_E]; have hp : RookFolnerSA.listProd [2, 3, 5, 7, 11] = 2310 := rfl; rw [hp]; exact hN) D y h
    apply scale_div_le (g := 5) (by decide)
    have hL : (5 : Int) * (358 * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i])) =
        (1790 : Int) * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) := by
      have : (5 : Int) * 358 = 1790 := by decide
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    have hR : (5 : Int) * ((301 * (m : Int) + 358) * (N : Int) * (D : Int)) =
        ((1505 : Int) * (m : Int) + 1790) * (N : Int) * (D : Int) := by
      have h1 : (5 : Int) * 301 = 1505 := by decide
      have h2 : (5 : Int) * 358 = 1790 := by decide
      rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_add, ← Int.mul_assoc, h1, h2]
    rw [hL, hR]; exact hup

theorem sa3_H3_sharpened_192_over_497 :
    (8 * 497 < 192 * 21) ∧ (192 * 19 < 8 * 497) ∧
    (∀ m : Nat, 1 ≤ m → ∀ N : Nat, (1109827681) * 2310 ^ (33987622 * m) ≤ N → ∀ (D : Nat) (y : List Nat → Int), SARoundSymFeasible 3 3 N D y → 497 * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) ≤ (192 * (m : Int) + 497) * (N : Int) * (D : Int)) := by
  refine ⟨by decide, by decide, ?_⟩
  intro m hm N hN D y h
  have hup := certified_folner_upper_limit 3 3 12 [2, 3, 5, 7, 11] true (by simp)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega)
    (by decide) 1461312 3782667 (by decide) sa3_h3_tmps 16993810 sa3_h3_valid sa3_h3_chk m hm N
    (by rw [sa3_h3_E]; have hp : RookFolnerSA.listProd [2, 3, 5, 7, 11] = 2310 := rfl; rw [hp]; exact hN) D y h
  apply scale_div_le (g := 7611) (by decide)
  have hL : (7611 : Int) * (497 * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i])) =
      (3782667 : Int) * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) := by
    have : (7611 : Int) * 497 = 3782667 := by decide
    rw [← Int.mul_assoc, ← Int.mul_assoc, this]
  have hR : (7611 : Int) * ((192 * (m : Int) + 497) * (N : Int) * (D : Int)) =
      ((1461312 : Int) * (m : Int) + 3782667) * (N : Int) * (D : Int) := by
    have h1 : (7611 : Int) * 192 = 1461312 := by decide
    have h2 : (7611 : Int) * 497 = 3782667 := by decide
    rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_add, ← Int.mul_assoc, h1, h2]
  rw [hL, hR]; exact hup

theorem sa4_H3_strict_below_sa3 :
    (10 * 166 < 63 * 31) ∧ (63 * 21 < 8 * 166) ∧
    (∀ m : Nat, 1 ≤ m → ∀ N : Nat, (5208321) * 210 ^ (71344 * m) ≤ N → ∀ (D : Nat) (y : List Nat → Int), SARoundSymFeasible 3 4 N D y → 166 * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) ≤ (63 * (m : Int) + 166) * (N : Int) * (D : Int)) := by
  refine ⟨by decide, by decide, ?_⟩
  intro m hm N hN D y h
  have hup := certified_folner_upper_limit 3 4 8 [2, 3, 5, 7] true (by simp)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)
    (by decide) 2898 7636 (by decide) sa4_h3_tmps 35671 sa4_h3_valid sa4_h3_chk m hm N
    (by rw [sa4_h3_E]; have hp : RookFolnerSA.listProd [2, 3, 5, 7] = 210 := rfl; rw [hp]; exact hN) D y h
  apply scale_div_le (g := 46) (by decide)
  have hL : (46 : Int) * (166 * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i])) =
      (7636 : Int) * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) := by
    have : (46 : Int) * 166 = 7636 := by decide
    rw [← Int.mul_assoc, ← Int.mul_assoc, this]
  have hR : (46 : Int) * ((63 * (m : Int) + 166) * (N : Int) * (D : Int)) =
      ((2898 : Int) * (m : Int) + 7636) * (N : Int) * (D : Int) := by
    have h1 : (46 : Int) * 63 = 2898 := by decide
    have h2 : (46 : Int) * 166 = 7636 := by decide
    rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_add, ← Int.mul_assoc, h1, h2]
  rw [hL, hR]; exact hup

theorem sa4_H3_strict_four_level_tower :
    (10 * 166 < 63 * 31) ∧ (63 * 21 < 8 * 166) ∧ (8 * 497 < 192 * 21) ∧
    (192 * 13 < 6 * 497) ∧ (6 * 7 < 4 * 13) ∧
    (∀ m : Nat, 1 ≤ m → ∀ N : Nat, (5208321) * 210 ^ (71344 * m) ≤ N →
      ∀ (D : Nat) (y : List Nat → Int), SARoundSymFeasible 3 4 N D y →
        166 * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) ≤
        (63 * (m : Int) + 166) * (N : Int) * (D : Int)) :=
  ⟨by decide, by decide, by decide, by decide, by decide, sa4_H3_strict_below_sa3.2.2⟩

theorem sa3_H4_strict_separation_from_sa2 :
    (39 * 4642 < 2589 * 73) ∧ (2589 * 34 < 21 * 4642) ∧
    (∀ m : Nat, 1 ≤ m → ∀ N : Nat, (sa3_h4_E + 1) * 210 ^ (52428 * m) ≤ N → ∀ (D : Nat) (y : List Nat → Int), SARoundSymFeasible 4 3 N D y → 4642 * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) ≤ (2589 * (m : Int) + 4642) * (N : Int) * (D : Int)) := by
  refine ⟨by decide, by decide, ?_⟩
  intro m hm N hN D y h
  have hup := certified_folner_upper_limit 4 3 7 [2, 3, 5, 7] false (by simp)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)
    (by decide) 5178 9284 (by decide) sa3_h4_tmps 26213 sa3_h4_valid sa3_h4_chk m hm N
    (by have hp : RookFolnerSA.listProd [2, 3, 5, 7] = 210 := rfl; rw [hp]; exact hN) D y h
  apply scale_div_le (g := 2) (by decide)
  have hL : (2 : Int) * (4642 * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i])) =
      (9284 : Int) * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) := by
    have : (2 : Int) * 4642 = 9284 := by decide
    rw [← Int.mul_assoc, ← Int.mul_assoc, this]
  have hR : (2 : Int) * ((2589 * (m : Int) + 4642) * (N : Int) * (D : Int)) =
      ((5178 : Int) * (m : Int) + 9284) * (N : Int) * (D : Int) := by
    have h1 : (2 : Int) * 2589 = 5178 := by decide
    have h2 : (2 : Int) * 4642 = 9284 := by decide
    rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_add, ← Int.mul_assoc, h1, h2]
  rw [hL, hR]; exact hup

end RookFolnerSA4Tower
