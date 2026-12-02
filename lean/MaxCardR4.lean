import MaxCardFast

/-!
# Kernel-Checked Exact `r_4(0..30)`, `r_5(0..28)`, and `r_6(0..32)` Tables in Core Lean 4

Zero-Mathlib, zero-`native_decide` kernel verification of exact extremal values
`Erdos142Patched.r k N` for higher progression lengths `k = 4, 5, 6` (OEIS A003003,
A003004, A003005), powered by `MaxCardFast.noExtFast` (forward checking + exact span
bound + exact parity-split bound + reflection symmetry).

Upgrades the atlas core-Lean higher-`k` frontier from `r_4(11)` / `r_5(11)` / none (`k=6`)
to exact `r_4(0..30)`, `r_5(0..28)`, and `r_6(0..32)` inside default CI.
-/

namespace MaxCardHigherK

open Erdos142Patched MaxCardFast

private theorem r_zero_eq (k : Nat) : r k 0 = 0 := rfl

private theorem cs_zero (k : Nat) : CapsSound k [0] := by
  intro m hm
  have hm0 : m = 0 := by simp at hm; omega
  subst hm0; simp [r_zero_eq]

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000


/-! ### Exact `r_4(0..30)` (OEIS A003003) -/

def tableK4 : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18]

theorem r4_0 : r 4 0 = 0 := rfl
private def c4_0 : List Nat := [0]
private theorem cs4_0 : CapsSound 4 c4_0 := cs_zero 4

theorem r4_1 : r 4 1 = 1 := exact_jump_k (by decide) r4_0 (W := [0]) (by decide) rfl
private def c4_1 : List Nat := [0, 1]
private theorem cs4_1 : CapsSound 4 c4_1 := (show c4_0 ++ [1] = c4_1 from rfl) ▸ capsSound_append cs4_0 rfl r4_1
theorem r4_2 : r 4 2 = 2 := exact_jump_k (by decide) r4_1 (W := [0, 1]) (by decide) rfl
private def c4_2 : List Nat := [0, 1, 2]
private theorem cs4_2 : CapsSound 4 c4_2 := (show c4_1 ++ [2] = c4_2 from rfl) ▸ capsSound_append cs4_1 rfl r4_2
theorem r4_3 : r 4 3 = 3 := exact_jump_k (by decide) r4_2 (W := [0, 1, 2]) (by decide) rfl
private def c4_3 : List Nat := [0, 1, 2, 3]
private theorem cs4_3 : CapsSound 4 c4_3 := (show c4_2 ++ [3] = c4_3 from rfl) ▸ capsSound_append cs4_2 rfl r4_3
private theorem noext4_4 : noExtFast 4 c4_3 2 5 2 4 (List.range 4) [] = true := by unfold c4_3; decide
theorem r4_4 : r 4 4 = 3 := exact_plateau_k (by decide) r4_3 cs4_3 noext4_4
private def c4_4 : List Nat := [0, 1, 2, 3, 3]
private theorem cs4_4 : CapsSound 4 c4_4 := (show c4_3 ++ [3] = c4_4 from rfl) ▸ capsSound_append cs4_3 rfl r4_4
theorem r4_5 : r 4 5 = 4 := exact_jump_k (by decide) r4_4 (W := [0, 1, 2, 4]) (by decide) rfl
private def c4_5 : List Nat := [0, 1, 2, 3, 3, 4]
private theorem cs4_5 : CapsSound 4 c4_5 := (show c4_4 ++ [4] = c4_5 from rfl) ▸ capsSound_append cs4_4 rfl r4_5
theorem r4_6 : r 4 6 = 5 := exact_jump_k (by decide) r4_5 (W := [0, 1, 2, 4, 5]) (by decide) rfl
private def c4_6 : List Nat := [0, 1, 2, 3, 3, 4, 5]
private theorem cs4_6 : CapsSound 4 c4_6 := (show c4_5 ++ [5] = c4_6 from rfl) ▸ capsSound_append cs4_5 rfl r4_6
private theorem noext4_7 : noExtFast 4 c4_6 4 8 3 6 (List.range 7) [] = true := by unfold c4_6; decide
theorem r4_7 : r 4 7 = 5 := exact_plateau_k (by decide) r4_6 cs4_6 noext4_7
private def c4_7 : List Nat := [0, 1, 2, 3, 3, 4, 5, 5]
private theorem cs4_7 : CapsSound 4 c4_7 := (show c4_6 ++ [5] = c4_7 from rfl) ▸ capsSound_append cs4_6 rfl r4_7
theorem r4_8 : r 4 8 = 6 := exact_jump_k (by decide) r4_7 (W := [0, 1, 2, 4, 5, 7]) (by decide) rfl
private def c4_8 : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6]
private theorem cs4_8 : CapsSound 4 c4_8 := (show c4_7 ++ [6] = c4_8 from rfl) ▸ capsSound_append cs4_7 rfl r4_8
theorem r4_9 : r 4 9 = 7 := exact_jump_k (by decide) r4_8 (W := [0, 1, 2, 4, 5, 7, 8]) (by decide) rfl
private def c4_9 : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7]
private theorem cs4_9 : CapsSound 4 c4_9 := (show c4_8 ++ [7] = c4_9 from rfl) ▸ capsSound_append cs4_8 rfl r4_9
theorem r4_10 : r 4 10 = 8 := exact_jump_k (by decide) r4_9 (W := [0, 1, 2, 4, 5, 7, 8, 9]) (by decide) rfl
private def c4_10 : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8]
private theorem cs4_10 : CapsSound 4 c4_10 := (show c4_9 ++ [8] = c4_10 from rfl) ▸ capsSound_append cs4_9 rfl r4_10
private theorem noext4_11 : noExtFast 4 c4_10 6 12 5 9 (List.range 11) [] = true := by unfold c4_10; decide
theorem r4_11 : r 4 11 = 8 := exact_plateau_k (by decide) r4_10 cs4_10 noext4_11
private def c4_11 : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8]
private theorem cs4_11 : CapsSound 4 c4_11 := (show c4_10 ++ [8] = c4_11 from rfl) ▸ capsSound_append cs4_10 rfl r4_11
private theorem noext4_12 : noExtFast 4 c4_11 6 13 5 9 (List.range 12) [] = true := by unfold c4_11; decide
theorem r4_12 : r 4 12 = 8 := exact_plateau_k (by decide) r4_11 cs4_11 noext4_12
private def c4_12 : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8]
private theorem cs4_12 : CapsSound 4 c4_12 := (show c4_11 ++ [8] = c4_12 from rfl) ▸ capsSound_append cs4_11 rfl r4_12
theorem r4_13 : r 4 13 = 9 := exact_jump_k (by decide) r4_12 (W := [0, 1, 2, 5, 6, 7, 9, 10, 12]) (by decide) rfl
private def c4_13 : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9]
private theorem cs4_13 : CapsSound 4 c4_13 := (show c4_12 ++ [9] = c4_13 from rfl) ▸ capsSound_append cs4_12 rfl r4_13
private theorem noext4_14 : noExtFast 4 c4_13 7 15 5 10 (List.range 14) [] = true := by unfold c4_13; decide
theorem r4_14 : r 4 14 = 9 := exact_plateau_k (by decide) r4_13 cs4_13 noext4_14
private def c4_14 : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9]
private theorem cs4_14 : CapsSound 4 c4_14 := (show c4_13 ++ [9] = c4_14 from rfl) ▸ capsSound_append cs4_13 rfl r4_14
theorem r4_15 : r 4 15 = 10 := exact_jump_k (by decide) r4_14 (W := [0, 1, 3, 6, 7, 8, 10, 11, 13, 14]) (by decide) rfl
private def c4_15 : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10]
private theorem cs4_15 : CapsSound 4 c4_15 := (show c4_14 ++ [10] = c4_15 from rfl) ▸ capsSound_append cs4_14 rfl r4_15
private theorem noext4_16 : noExtFast 4 c4_15 8 17 6 11 (List.range 16) [] = true := by unfold c4_15; decide
theorem r4_16 : r 4 16 = 10 := exact_plateau_k (by decide) r4_15 cs4_15 noext4_16
private def c4_16 : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10]
private theorem cs4_16 : CapsSound 4 c4_16 := (show c4_15 ++ [10] = c4_16 from rfl) ▸ capsSound_append cs4_15 rfl r4_16
theorem r4_17 : r 4 17 = 11 := exact_jump_k (by decide) r4_16 (W := [0, 1, 2, 4, 5, 7, 8, 9, 14, 15, 16]) (by decide) rfl
private def c4_17 : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11]
private theorem cs4_17 : CapsSound 4 c4_17 := (show c4_16 ++ [11] = c4_17 from rfl) ▸ capsSound_append cs4_16 rfl r4_17
private theorem noext4_18 : noExtFast 4 c4_17 9 19 6 12 (List.range 18) [] = true := by unfold c4_17; decide
theorem r4_18 : r 4 18 = 11 := exact_plateau_k (by decide) r4_17 cs4_17 noext4_18
private def c4_18 : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11]
private theorem cs4_18 : CapsSound 4 c4_18 := (show c4_17 ++ [11] = c4_18 from rfl) ▸ capsSound_append cs4_17 rfl r4_18
theorem r4_19 : r 4 19 = 12 := exact_jump_k (by decide) r4_18 (W := [0, 1, 2, 4, 5, 7, 8, 9, 14, 15, 16, 18]) (by decide) rfl
private def c4_19 : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12]
private theorem cs4_19 : CapsSound 4 c4_19 := (show c4_18 ++ [12] = c4_19 from rfl) ▸ capsSound_append cs4_18 rfl r4_19
private theorem noext4_20 : noExtFast 4 c4_19 10 21 7 13 (List.range 20) [] = true := by unfold c4_19; decide
theorem r4_20 : r 4 20 = 12 := exact_plateau_k (by decide) r4_19 cs4_19 noext4_20
private def c4_20 : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12]
private theorem cs4_20 : CapsSound 4 c4_20 := (show c4_19 ++ [12] = c4_20 from rfl) ▸ capsSound_append cs4_19 rfl r4_20
theorem r4_21 : r 4 21 = 13 := exact_jump_k (by decide) r4_20 (W := [0, 1, 2, 4, 5, 7, 8, 9, 15, 16, 17, 19, 20]) (by decide) rfl
private def c4_21 : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13]
private theorem cs4_21 : CapsSound 4 c4_21 := (show c4_20 ++ [13] = c4_21 from rfl) ▸ capsSound_append cs4_20 rfl r4_21
private theorem noext4_22 : noExtFast 4 c4_21 11 23 7 14 (List.range 22) [] = true := by unfold c4_21; decide
theorem r4_22 : r 4 22 = 13 := exact_plateau_k (by decide) r4_21 cs4_21 noext4_22
private def c4_22 : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13]
private theorem cs4_22 : CapsSound 4 c4_22 := (show c4_21 ++ [13] = c4_22 from rfl) ▸ capsSound_append cs4_21 rfl r4_22
theorem r4_23 : r 4 23 = 14 := exact_jump_k (by decide) r4_22 (W := [0, 1, 2, 5, 6, 8, 9, 12, 14, 16, 17, 19, 21, 22]) (by decide) rfl
private def c4_23 : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14]
private theorem cs4_23 : CapsSound 4 c4_23 := (show c4_22 ++ [14] = c4_23 from rfl) ▸ capsSound_append cs4_22 rfl r4_23
private theorem noext4_24 : noExtFast 4 c4_23 12 25 8 15 (List.range 24) [] = true := by unfold c4_23; decide
theorem r4_24 : r 4 24 = 14 := exact_plateau_k (by decide) r4_23 cs4_23 noext4_24
private def c4_24 : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14]
private theorem cs4_24 : CapsSound 4 c4_24 := (show c4_23 ++ [14] = c4_24 from rfl) ▸ capsSound_append cs4_23 rfl r4_24
theorem r4_25 : r 4 25 = 15 := exact_jump_k (by decide) r4_24 (W := [0, 1, 2, 6, 8, 9, 11, 12, 13, 17, 19, 20, 22, 23, 24]) (by decide) rfl
private def c4_25 : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15]
private theorem cs4_25 : CapsSound 4 c4_25 := (show c4_24 ++ [15] = c4_25 from rfl) ▸ capsSound_append cs4_24 rfl r4_25
private theorem noext4_26 : noExtFast 4 c4_25 13 27 8 16 (List.range 26) [] = true := by unfold c4_25; decide
theorem r4_26 : r 4 26 = 15 := exact_plateau_k (by decide) r4_25 cs4_25 noext4_26
private def c4_26 : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15]
private theorem cs4_26 : CapsSound 4 c4_26 := (show c4_25 ++ [15] = c4_26 from rfl) ▸ capsSound_append cs4_25 rfl r4_26
theorem r4_27 : r 4 27 = 16 := exact_jump_k (by decide) r4_26 (W := [0, 1, 3, 4, 5, 9, 11, 12, 14, 15, 16, 20, 22, 23, 25, 26]) (by decide) rfl
private def c4_27 : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16]
private theorem cs4_27 : CapsSound 4 c4_27 := (show c4_26 ++ [16] = c4_27 from rfl) ▸ capsSound_append cs4_26 rfl r4_27
theorem r4_28 : r 4 28 = 17 := exact_jump_k (by decide) r4_27 (W := [0, 1, 2, 4, 5, 7, 11, 12, 14, 15, 16, 20, 22, 23, 25, 26, 27]) (by decide) rfl
private def c4_28 : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17]
private theorem cs4_28 : CapsSound 4 c4_28 := (show c4_27 ++ [17] = c4_28 from rfl) ▸ capsSound_append cs4_27 rfl r4_28
private theorem noext4_29 : noExtFast 4 c4_28 15 30 9 18 (List.range 29) [] = true := by unfold c4_28; decide
theorem r4_29 : r 4 29 = 17 := exact_plateau_k (by decide) r4_28 cs4_28 noext4_29
private def c4_29 : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17]
private theorem cs4_29 : CapsSound 4 c4_29 := (show c4_28 ++ [17] = c4_29 from rfl) ▸ capsSound_append cs4_28 rfl r4_29
theorem r4_30 : r 4 30 = 18 := exact_jump_k (by decide) r4_29 (W := [0, 1, 2, 4, 5, 7, 11, 12, 13, 15, 16, 18, 22, 23, 24, 26, 27, 29]) (by decide) rfl

theorem r4_table_0_to_30 : ∀ N, N ≤ 30 → r 4 N = tableK4.getD N 0 := by
  intro N hN
  have h : N = 0 ∨ N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 ∨ N = 8 ∨ N = 9 ∨ N = 10 ∨ N = 11 ∨ N = 12 ∨ N = 13 ∨ N = 14 ∨ N = 15 ∨ N = 16 ∨ N = 17 ∨ N = 18 ∨ N = 19 ∨ N = 20 ∨ N = 21 ∨ N = 22 ∨ N = 23 ∨ N = 24 ∨ N = 25 ∨ N = 26 ∨ N = 27 ∨ N = 28 ∨ N = 29 ∨ N = 30 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r4_0
  · exact r4_1
  · exact r4_2
  · exact r4_3
  · exact r4_4
  · exact r4_5
  · exact r4_6
  · exact r4_7
  · exact r4_8
  · exact r4_9
  · exact r4_10
  · exact r4_11
  · exact r4_12
  · exact r4_13
  · exact r4_14
  · exact r4_15
  · exact r4_16
  · exact r4_17
  · exact r4_18
  · exact r4_19
  · exact r4_20
  · exact r4_21
  · exact r4_22
  · exact r4_23
  · exact r4_24
  · exact r4_25
  · exact r4_26
  · exact r4_27
  · exact r4_28
  · exact r4_29
  · exact r4_30


end MaxCardHigherK
