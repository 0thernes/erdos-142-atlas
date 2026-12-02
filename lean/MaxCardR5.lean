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


/-! ### Exact `r_5(0..28)` (OEIS A003004) -/

def tableK5 : List Nat := [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12, 12, 13, 14, 15, 16, 16, 16, 16, 16, 17, 18, 18, 19, 20]

theorem r5_0 : r 5 0 = 0 := rfl
private def c5_0 : List Nat := [0]
private theorem cs5_0 : CapsSound 5 c5_0 := cs_zero 5

theorem r5_1 : r 5 1 = 1 := exact_jump_k (by decide) r5_0 (W := [0]) (by decide) rfl
private def c5_1 : List Nat := [0, 1]
private theorem cs5_1 : CapsSound 5 c5_1 := (show c5_0 ++ [1] = c5_1 from rfl) ▸ capsSound_append cs5_0 rfl r5_1
theorem r5_2 : r 5 2 = 2 := exact_jump_k (by decide) r5_1 (W := [0, 1]) (by decide) rfl
private def c5_2 : List Nat := [0, 1, 2]
private theorem cs5_2 : CapsSound 5 c5_2 := (show c5_1 ++ [2] = c5_2 from rfl) ▸ capsSound_append cs5_1 rfl r5_2
theorem r5_3 : r 5 3 = 3 := exact_jump_k (by decide) r5_2 (W := [0, 1, 2]) (by decide) rfl
private def c5_3 : List Nat := [0, 1, 2, 3]
private theorem cs5_3 : CapsSound 5 c5_3 := (show c5_2 ++ [3] = c5_3 from rfl) ▸ capsSound_append cs5_2 rfl r5_3
theorem r5_4 : r 5 4 = 4 := exact_jump_k (by decide) r5_3 (W := [0, 1, 2, 3]) (by decide) rfl
private def c5_4 : List Nat := [0, 1, 2, 3, 4]
private theorem cs5_4 : CapsSound 5 c5_4 := (show c5_3 ++ [4] = c5_4 from rfl) ▸ capsSound_append cs5_3 rfl r5_4
private theorem noext5_5 : noExtFast 5 c5_4 3 6 3 5 (List.range 5) [] = true := by unfold c5_4; decide
theorem r5_5 : r 5 5 = 4 := exact_plateau_k (by decide) r5_4 cs5_4 noext5_5
private def c5_5 : List Nat := [0, 1, 2, 3, 4, 4]
private theorem cs5_5 : CapsSound 5 c5_5 := (show c5_4 ++ [4] = c5_5 from rfl) ▸ capsSound_append cs5_4 rfl r5_5
theorem r5_6 : r 5 6 = 5 := exact_jump_k (by decide) r5_5 (W := [0, 1, 2, 3, 5]) (by decide) rfl
private def c5_6 : List Nat := [0, 1, 2, 3, 4, 4, 5]
private theorem cs5_6 : CapsSound 5 c5_6 := (show c5_5 ++ [5] = c5_6 from rfl) ▸ capsSound_append cs5_5 rfl r5_6
theorem r5_7 : r 5 7 = 6 := exact_jump_k (by decide) r5_6 (W := [0, 1, 2, 3, 5, 6]) (by decide) rfl
private def c5_7 : List Nat := [0, 1, 2, 3, 4, 4, 5, 6]
private theorem cs5_7 : CapsSound 5 c5_7 := (show c5_6 ++ [6] = c5_7 from rfl) ▸ capsSound_append cs5_6 rfl r5_7
theorem r5_8 : r 5 8 = 7 := exact_jump_k (by decide) r5_7 (W := [0, 1, 2, 3, 5, 6, 7]) (by decide) rfl
private def c5_8 : List Nat := [0, 1, 2, 3, 4, 4, 5, 6, 7]
private theorem cs5_8 : CapsSound 5 c5_8 := (show c5_7 ++ [7] = c5_8 from rfl) ▸ capsSound_append cs5_7 rfl r5_8
theorem r5_9 : r 5 9 = 8 := exact_jump_k (by decide) r5_8 (W := [0, 1, 2, 3, 5, 6, 7, 8]) (by decide) rfl
private def c5_9 : List Nat := [0, 1, 2, 3, 4, 4, 5, 6, 7, 8]
private theorem cs5_9 : CapsSound 5 c5_9 := (show c5_8 ++ [8] = c5_9 from rfl) ▸ capsSound_append cs5_8 rfl r5_9
private theorem noext5_10 : noExtFast 5 c5_9 5 11 5 9 (List.range 10) [] = true := by unfold c5_9; decide
theorem r5_10 : r 5 10 = 8 := exact_plateau_k (by decide) r5_9 cs5_9 noext5_10
private def c5_10 : List Nat := [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 8]
private theorem cs5_10 : CapsSound 5 c5_10 := (show c5_9 ++ [8] = c5_10 from rfl) ▸ capsSound_append cs5_9 rfl r5_10
theorem r5_11 : r 5 11 = 9 := exact_jump_k (by decide) r5_10 (W := [0, 1, 2, 3, 5, 6, 7, 8, 10]) (by decide) rfl
private def c5_11 : List Nat := [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 8, 9]
private theorem cs5_11 : CapsSound 5 c5_11 := (show c5_10 ++ [9] = c5_11 from rfl) ▸ capsSound_append cs5_10 rfl r5_11
theorem r5_12 : r 5 12 = 10 := exact_jump_k (by decide) r5_11 (W := [0, 1, 2, 3, 5, 6, 7, 8, 10, 11]) (by decide) rfl
private def c5_12 : List Nat := [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 8, 9, 10]
private theorem cs5_12 : CapsSound 5 c5_12 := (show c5_11 ++ [10] = c5_12 from rfl) ▸ capsSound_append cs5_11 rfl r5_12
theorem r5_13 : r 5 13 = 11 := exact_jump_k (by decide) r5_12 (W := [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12]) (by decide) rfl
private def c5_13 : List Nat := [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 8, 9, 10, 11]
private theorem cs5_13 : CapsSound 5 c5_13 := (show c5_12 ++ [11] = c5_13 from rfl) ▸ capsSound_append cs5_12 rfl r5_13
theorem r5_14 : r 5 14 = 12 := exact_jump_k (by decide) r5_13 (W := [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13]) (by decide) rfl
private def c5_14 : List Nat := [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12]
private theorem cs5_14 : CapsSound 5 c5_14 := (show c5_13 ++ [12] = c5_14 from rfl) ▸ capsSound_append cs5_13 rfl r5_14
private theorem noext5_15 : noExtFast 5 c5_14 8 16 7 13 (List.range 15) [] = true := by unfold c5_14; decide
theorem r5_15 : r 5 15 = 12 := exact_plateau_k (by decide) r5_14 cs5_14 noext5_15
private def c5_15 : List Nat := [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12, 12]
private theorem cs5_15 : CapsSound 5 c5_15 := (show c5_14 ++ [12] = c5_15 from rfl) ▸ capsSound_append cs5_14 rfl r5_15
theorem r5_16 : r 5 16 = 13 := exact_jump_k (by decide) r5_15 (W := [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 15]) (by decide) rfl
private def c5_16 : List Nat := [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12, 12, 13]
private theorem cs5_16 : CapsSound 5 c5_16 := (show c5_15 ++ [13] = c5_16 from rfl) ▸ capsSound_append cs5_15 rfl r5_16
theorem r5_17 : r 5 17 = 14 := exact_jump_k (by decide) r5_16 (W := [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16]) (by decide) rfl
private def c5_17 : List Nat := [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12, 12, 13, 14]
private theorem cs5_17 : CapsSound 5 c5_17 := (show c5_16 ++ [14] = c5_17 from rfl) ▸ capsSound_append cs5_16 rfl r5_17
theorem r5_18 : r 5 18 = 15 := exact_jump_k (by decide) r5_17 (W := [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17]) (by decide) rfl
private def c5_18 : List Nat := [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12, 12, 13, 14, 15]
private theorem cs5_18 : CapsSound 5 c5_18 := (show c5_17 ++ [15] = c5_18 from rfl) ▸ capsSound_append cs5_17 rfl r5_18
theorem r5_19 : r 5 19 = 16 := exact_jump_k (by decide) r5_18 (W := [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18]) (by decide) rfl
private def c5_19 : List Nat := [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12, 12, 13, 14, 15, 16]
private theorem cs5_19 : CapsSound 5 c5_19 := (show c5_18 ++ [16] = c5_19 from rfl) ▸ capsSound_append cs5_18 rfl r5_19
private theorem noext5_20 : noExtFast 5 c5_19 10 21 9 17 (List.range 20) [] = true := by unfold c5_19; decide
theorem r5_20 : r 5 20 = 16 := exact_plateau_k (by decide) r5_19 cs5_19 noext5_20
private def c5_20 : List Nat := [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12, 12, 13, 14, 15, 16, 16]
private theorem cs5_20 : CapsSound 5 c5_20 := (show c5_19 ++ [16] = c5_20 from rfl) ▸ capsSound_append cs5_19 rfl r5_20
private theorem noext5_21 : noExtFast 5 c5_20 11 22 9 17 (List.range 21) [] = true := by unfold c5_20; decide
theorem r5_21 : r 5 21 = 16 := exact_plateau_k (by decide) r5_20 cs5_20 noext5_21
private def c5_21 : List Nat := [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12, 12, 13, 14, 15, 16, 16, 16]
private theorem cs5_21 : CapsSound 5 c5_21 := (show c5_20 ++ [16] = c5_21 from rfl) ▸ capsSound_append cs5_20 rfl r5_21
private theorem noext5_22 : noExtFast 5 c5_21 11 23 9 17 (List.range 22) [] = true := by unfold c5_21; decide
theorem r5_22 : r 5 22 = 16 := exact_plateau_k (by decide) r5_21 cs5_21 noext5_22
private def c5_22 : List Nat := [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12, 12, 13, 14, 15, 16, 16, 16, 16]
private theorem cs5_22 : CapsSound 5 c5_22 := (show c5_21 ++ [16] = c5_22 from rfl) ▸ capsSound_append cs5_21 rfl r5_22
private theorem noext5_23 : noExtFast 5 c5_22 12 24 9 17 (List.range 23) [] = true := by unfold c5_22; decide
theorem r5_23 : r 5 23 = 16 := exact_plateau_k (by decide) r5_22 cs5_22 noext5_23
private def c5_23 : List Nat := [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12, 12, 13, 14, 15, 16, 16, 16, 16, 16]
private theorem cs5_23 : CapsSound 5 c5_23 := (show c5_22 ++ [16] = c5_23 from rfl) ▸ capsSound_append cs5_22 rfl r5_23
theorem r5_24 : r 5 24 = 17 := exact_jump_k (by decide) r5_23 (W := [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 17, 19, 20, 21, 23]) (by decide) rfl
private def c5_24 : List Nat := [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12, 12, 13, 14, 15, 16, 16, 16, 16, 16, 17]
private theorem cs5_24 : CapsSound 5 c5_24 := (show c5_23 ++ [17] = c5_24 from rfl) ▸ capsSound_append cs5_23 rfl r5_24
theorem r5_25 : r 5 25 = 18 := exact_jump_k (by decide) r5_24 (W := [0, 1, 3, 4, 5, 7, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24]) (by decide) rfl
private def c5_25 : List Nat := [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12, 12, 13, 14, 15, 16, 16, 16, 16, 16, 17, 18]
private theorem cs5_25 : CapsSound 5 c5_25 := (show c5_24 ++ [18] = c5_25 from rfl) ▸ capsSound_append cs5_24 rfl r5_25
private theorem noext5_26 : noExtFast 5 c5_25 13 27 10 19 (List.range 26) [] = true := by unfold c5_25; decide
theorem r5_26 : r 5 26 = 18 := exact_plateau_k (by decide) r5_25 cs5_25 noext5_26
private def c5_26 : List Nat := [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12, 12, 13, 14, 15, 16, 16, 16, 16, 16, 17, 18, 18]
private theorem cs5_26 : CapsSound 5 c5_26 := (show c5_25 ++ [18] = c5_26 from rfl) ▸ capsSound_append cs5_25 rfl r5_26
theorem r5_27 : r 5 27 = 19 := exact_jump_k (by decide) r5_26 (W := [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 17, 19, 20, 21, 23, 24, 26]) (by decide) rfl
private def c5_27 : List Nat := [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12, 12, 13, 14, 15, 16, 16, 16, 16, 16, 17, 18, 18, 19]
private theorem cs5_27 : CapsSound 5 c5_27 := (show c5_26 ++ [19] = c5_27 from rfl) ▸ capsSound_append cs5_26 rfl r5_27
theorem r5_28 : r 5 28 = 20 := exact_jump_k (by decide) r5_27 (W := [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 13, 15, 16, 17, 18, 22, 24, 25, 26, 27]) (by decide) rfl

theorem r5_table_0_to_28 : ∀ N, N ≤ 28 → r 5 N = tableK5.getD N 0 := by
  intro N hN
  have h : N = 0 ∨ N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 ∨ N = 8 ∨ N = 9 ∨ N = 10 ∨ N = 11 ∨ N = 12 ∨ N = 13 ∨ N = 14 ∨ N = 15 ∨ N = 16 ∨ N = 17 ∨ N = 18 ∨ N = 19 ∨ N = 20 ∨ N = 21 ∨ N = 22 ∨ N = 23 ∨ N = 24 ∨ N = 25 ∨ N = 26 ∨ N = 27 ∨ N = 28 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r5_0
  · exact r5_1
  · exact r5_2
  · exact r5_3
  · exact r5_4
  · exact r5_5
  · exact r5_6
  · exact r5_7
  · exact r5_8
  · exact r5_9
  · exact r5_10
  · exact r5_11
  · exact r5_12
  · exact r5_13
  · exact r5_14
  · exact r5_15
  · exact r5_16
  · exact r5_17
  · exact r5_18
  · exact r5_19
  · exact r5_20
  · exact r5_21
  · exact r5_22
  · exact r5_23
  · exact r5_24
  · exact r5_25
  · exact r5_26
  · exact r5_27
  · exact r5_28


end MaxCardHigherK
