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


/-! ### Exact `r_6(0..32)` (OEIS A003005) -/

def tableK6 : List Nat := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 9, 10, 11, 12, 13, 13, 14, 15, 16, 17, 17, 18, 19, 20, 21, 22, 22, 22, 23, 23, 23, 24]

theorem r6_0 : r 6 0 = 0 := rfl
private def c6_0 : List Nat := [0]
private theorem cs6_0 : CapsSound 6 c6_0 := cs_zero 6

theorem r6_1 : r 6 1 = 1 := exact_jump_k (by decide) r6_0 (W := [0]) (by decide) rfl
private def c6_1 : List Nat := [0, 1]
private theorem cs6_1 : CapsSound 6 c6_1 := (show c6_0 ++ [1] = c6_1 from rfl) ▸ capsSound_append cs6_0 rfl r6_1
theorem r6_2 : r 6 2 = 2 := exact_jump_k (by decide) r6_1 (W := [0, 1]) (by decide) rfl
private def c6_2 : List Nat := [0, 1, 2]
private theorem cs6_2 : CapsSound 6 c6_2 := (show c6_1 ++ [2] = c6_2 from rfl) ▸ capsSound_append cs6_1 rfl r6_2
theorem r6_3 : r 6 3 = 3 := exact_jump_k (by decide) r6_2 (W := [0, 1, 2]) (by decide) rfl
private def c6_3 : List Nat := [0, 1, 2, 3]
private theorem cs6_3 : CapsSound 6 c6_3 := (show c6_2 ++ [3] = c6_3 from rfl) ▸ capsSound_append cs6_2 rfl r6_3
theorem r6_4 : r 6 4 = 4 := exact_jump_k (by decide) r6_3 (W := [0, 1, 2, 3]) (by decide) rfl
private def c6_4 : List Nat := [0, 1, 2, 3, 4]
private theorem cs6_4 : CapsSound 6 c6_4 := (show c6_3 ++ [4] = c6_4 from rfl) ▸ capsSound_append cs6_3 rfl r6_4
theorem r6_5 : r 6 5 = 5 := exact_jump_k (by decide) r6_4 (W := [0, 1, 2, 3, 4]) (by decide) rfl
private def c6_5 : List Nat := [0, 1, 2, 3, 4, 5]
private theorem cs6_5 : CapsSound 6 c6_5 := (show c6_4 ++ [5] = c6_5 from rfl) ▸ capsSound_append cs6_4 rfl r6_5
private theorem noext6_6 : noExtFast 6 c6_5 3 7 3 6 (List.range 6) [] = true := by unfold c6_5; decide
theorem r6_6 : r 6 6 = 5 := exact_plateau_k (by decide) r6_5 cs6_5 noext6_6
private def c6_6 : List Nat := [0, 1, 2, 3, 4, 5, 5]
private theorem cs6_6 : CapsSound 6 c6_6 := (show c6_5 ++ [5] = c6_6 from rfl) ▸ capsSound_append cs6_5 rfl r6_6
theorem r6_7 : r 6 7 = 6 := exact_jump_k (by decide) r6_6 (W := [0, 1, 2, 3, 4, 6]) (by decide) rfl
private def c6_7 : List Nat := [0, 1, 2, 3, 4, 5, 5, 6]
private theorem cs6_7 : CapsSound 6 c6_7 := (show c6_6 ++ [6] = c6_7 from rfl) ▸ capsSound_append cs6_6 rfl r6_7
theorem r6_8 : r 6 8 = 7 := exact_jump_k (by decide) r6_7 (W := [0, 1, 2, 3, 4, 6, 7]) (by decide) rfl
private def c6_8 : List Nat := [0, 1, 2, 3, 4, 5, 5, 6, 7]
private theorem cs6_8 : CapsSound 6 c6_8 := (show c6_7 ++ [7] = c6_8 from rfl) ▸ capsSound_append cs6_7 rfl r6_8
theorem r6_9 : r 6 9 = 8 := exact_jump_k (by decide) r6_8 (W := [0, 1, 2, 3, 4, 6, 7, 8]) (by decide) rfl
private def c6_9 : List Nat := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8]
private theorem cs6_9 : CapsSound 6 c6_9 := (show c6_8 ++ [8] = c6_9 from rfl) ▸ capsSound_append cs6_8 rfl r6_9
theorem r6_10 : r 6 10 = 9 := exact_jump_k (by decide) r6_9 (W := [0, 1, 2, 3, 4, 6, 7, 8, 9]) (by decide) rfl
private def c6_10 : List Nat := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9]
private theorem cs6_10 : CapsSound 6 c6_10 := (show c6_9 ++ [9] = c6_10 from rfl) ▸ capsSound_append cs6_9 rfl r6_10
private theorem noext6_11 : noExtFast 6 c6_10 6 12 5 10 (List.range 11) [] = true := by unfold c6_10; decide
theorem r6_11 : r 6 11 = 9 := exact_plateau_k (by decide) r6_10 cs6_10 noext6_11
private def c6_11 : List Nat := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 9]
private theorem cs6_11 : CapsSound 6 c6_11 := (show c6_10 ++ [9] = c6_11 from rfl) ▸ capsSound_append cs6_10 rfl r6_11
theorem r6_12 : r 6 12 = 10 := exact_jump_k (by decide) r6_11 (W := [0, 1, 2, 3, 4, 6, 7, 8, 9, 11]) (by decide) rfl
private def c6_12 : List Nat := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 9, 10]
private theorem cs6_12 : CapsSound 6 c6_12 := (show c6_11 ++ [10] = c6_12 from rfl) ▸ capsSound_append cs6_11 rfl r6_12
theorem r6_13 : r 6 13 = 11 := exact_jump_k (by decide) r6_12 (W := [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12]) (by decide) rfl
private def c6_13 : List Nat := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 9, 10, 11]
private theorem cs6_13 : CapsSound 6 c6_13 := (show c6_12 ++ [11] = c6_13 from rfl) ▸ capsSound_append cs6_12 rfl r6_13
theorem r6_14 : r 6 14 = 12 := exact_jump_k (by decide) r6_13 (W := [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13]) (by decide) rfl
private def c6_14 : List Nat := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 9, 10, 11, 12]
private theorem cs6_14 : CapsSound 6 c6_14 := (show c6_13 ++ [12] = c6_14 from rfl) ▸ capsSound_append cs6_13 rfl r6_14
theorem r6_15 : r 6 15 = 13 := exact_jump_k (by decide) r6_14 (W := [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14]) (by decide) rfl
private def c6_15 : List Nat := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 9, 10, 11, 12, 13]
private theorem cs6_15 : CapsSound 6 c6_15 := (show c6_14 ++ [13] = c6_15 from rfl) ▸ capsSound_append cs6_14 rfl r6_15
private theorem noext6_16 : noExtFast 6 c6_15 8 17 7 14 (List.range 16) [] = true := by unfold c6_15; decide
theorem r6_16 : r 6 16 = 13 := exact_plateau_k (by decide) r6_15 cs6_15 noext6_16
private def c6_16 : List Nat := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 9, 10, 11, 12, 13, 13]
private theorem cs6_16 : CapsSound 6 c6_16 := (show c6_15 ++ [13] = c6_16 from rfl) ▸ capsSound_append cs6_15 rfl r6_16
theorem r6_17 : r 6 17 = 14 := exact_jump_k (by decide) r6_16 (W := [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16]) (by decide) rfl
private def c6_17 : List Nat := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 9, 10, 11, 12, 13, 13, 14]
private theorem cs6_17 : CapsSound 6 c6_17 := (show c6_16 ++ [14] = c6_17 from rfl) ▸ capsSound_append cs6_16 rfl r6_17
theorem r6_18 : r 6 18 = 15 := exact_jump_k (by decide) r6_17 (W := [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17]) (by decide) rfl
private def c6_18 : List Nat := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 9, 10, 11, 12, 13, 13, 14, 15]
private theorem cs6_18 : CapsSound 6 c6_18 := (show c6_17 ++ [15] = c6_18 from rfl) ▸ capsSound_append cs6_17 rfl r6_18
theorem r6_19 : r 6 19 = 16 := exact_jump_k (by decide) r6_18 (W := [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18]) (by decide) rfl
private def c6_19 : List Nat := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 9, 10, 11, 12, 13, 13, 14, 15, 16]
private theorem cs6_19 : CapsSound 6 c6_19 := (show c6_18 ++ [16] = c6_19 from rfl) ▸ capsSound_append cs6_18 rfl r6_19
theorem r6_20 : r 6 20 = 17 := exact_jump_k (by decide) r6_19 (W := [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19]) (by decide) rfl
private def c6_20 : List Nat := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 9, 10, 11, 12, 13, 13, 14, 15, 16, 17]
private theorem cs6_20 : CapsSound 6 c6_20 := (show c6_19 ++ [17] = c6_20 from rfl) ▸ capsSound_append cs6_19 rfl r6_20
private theorem noext6_21 : noExtFast 6 c6_20 11 22 9 18 (List.range 21) [] = true := by unfold c6_20; decide
theorem r6_21 : r 6 21 = 17 := exact_plateau_k (by decide) r6_20 cs6_20 noext6_21
private def c6_21 : List Nat := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 9, 10, 11, 12, 13, 13, 14, 15, 16, 17, 17]
private theorem cs6_21 : CapsSound 6 c6_21 := (show c6_20 ++ [17] = c6_21 from rfl) ▸ capsSound_append cs6_20 rfl r6_21
theorem r6_22 : r 6 22 = 18 := exact_jump_k (by decide) r6_21 (W := [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21]) (by decide) rfl
private def c6_22 : List Nat := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 9, 10, 11, 12, 13, 13, 14, 15, 16, 17, 17, 18]
private theorem cs6_22 : CapsSound 6 c6_22 := (show c6_21 ++ [18] = c6_22 from rfl) ▸ capsSound_append cs6_21 rfl r6_22
theorem r6_23 : r 6 23 = 19 := exact_jump_k (by decide) r6_22 (W := [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22]) (by decide) rfl
private def c6_23 : List Nat := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 9, 10, 11, 12, 13, 13, 14, 15, 16, 17, 17, 18, 19]
private theorem cs6_23 : CapsSound 6 c6_23 := (show c6_22 ++ [19] = c6_23 from rfl) ▸ capsSound_append cs6_22 rfl r6_23
theorem r6_24 : r 6 24 = 20 := exact_jump_k (by decide) r6_23 (W := [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23]) (by decide) rfl
private def c6_24 : List Nat := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 9, 10, 11, 12, 13, 13, 14, 15, 16, 17, 17, 18, 19, 20]
private theorem cs6_24 : CapsSound 6 c6_24 := (show c6_23 ++ [20] = c6_24 from rfl) ▸ capsSound_append cs6_23 rfl r6_24
theorem r6_25 : r 6 25 = 21 := exact_jump_k (by decide) r6_24 (W := [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24]) (by decide) rfl
private def c6_25 : List Nat := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 9, 10, 11, 12, 13, 13, 14, 15, 16, 17, 17, 18, 19, 20, 21]
private theorem cs6_25 : CapsSound 6 c6_25 := (show c6_24 ++ [21] = c6_25 from rfl) ▸ capsSound_append cs6_24 rfl r6_25
theorem r6_26 : r 6 26 = 22 := exact_jump_k (by decide) r6_25 (W := [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25]) (by decide) rfl
private def c6_26 : List Nat := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 9, 10, 11, 12, 13, 13, 14, 15, 16, 17, 17, 18, 19, 20, 21, 22]
private theorem cs6_26 : CapsSound 6 c6_26 := (show c6_25 ++ [22] = c6_26 from rfl) ▸ capsSound_append cs6_25 rfl r6_26
private theorem noext6_27 : noExtFast 6 c6_26 14 28 12 23 (List.range 27) [] = true := by unfold c6_26; decide
theorem r6_27 : r 6 27 = 22 := exact_plateau_k (by decide) r6_26 cs6_26 noext6_27
private def c6_27 : List Nat := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 9, 10, 11, 12, 13, 13, 14, 15, 16, 17, 17, 18, 19, 20, 21, 22, 22]
private theorem cs6_27 : CapsSound 6 c6_27 := (show c6_26 ++ [22] = c6_27 from rfl) ▸ capsSound_append cs6_26 rfl r6_27
private theorem noext6_28 : noExtFast 6 c6_27 14 29 12 23 (List.range 28) [] = true := by unfold c6_27; decide
theorem r6_28 : r 6 28 = 22 := exact_plateau_k (by decide) r6_27 cs6_27 noext6_28
private def c6_28 : List Nat := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 9, 10, 11, 12, 13, 13, 14, 15, 16, 17, 17, 18, 19, 20, 21, 22, 22, 22]
private theorem cs6_28 : CapsSound 6 c6_28 := (show c6_27 ++ [22] = c6_28 from rfl) ▸ capsSound_append cs6_27 rfl r6_28
theorem r6_29 : r 6 29 = 23 := exact_jump_k (by decide) r6_28 (W := [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28]) (by decide) rfl
def c6_29 : List Nat := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 9, 10, 11, 12, 13, 13, 14, 15, 16, 17, 17, 18, 19, 20, 21, 22, 22, 22, 23]
theorem cs6_29 : CapsSound 6 c6_29 := (show c6_28 ++ [23] = c6_29 from rfl) ▸ capsSound_append cs6_28 rfl r6_29

def tableK6_29 : List Nat := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 9, 10, 11, 12, 13, 13, 14, 15, 16, 17, 17, 18, 19, 20, 21, 22, 22, 22, 23]

theorem r6_table_0_to_29 : ∀ N, N ≤ 29 → r 6 N = tableK6_29.getD N 0 := by
  intro N hN
  have h : N = 0 ∨ N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 ∨ N = 8 ∨ N = 9 ∨ N = 10 ∨ N = 11 ∨ N = 12 ∨ N = 13 ∨ N = 14 ∨ N = 15 ∨ N = 16 ∨ N = 17 ∨ N = 18 ∨ N = 19 ∨ N = 20 ∨ N = 21 ∨ N = 22 ∨ N = 23 ∨ N = 24 ∨ N = 25 ∨ N = 26 ∨ N = 27 ∨ N = 28 ∨ N = 29 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r6_0
  · exact r6_1
  · exact r6_2
  · exact r6_3
  · exact r6_4
  · exact r6_5
  · exact r6_6
  · exact r6_7
  · exact r6_8
  · exact r6_9
  · exact r6_10
  · exact r6_11
  · exact r6_12
  · exact r6_13
  · exact r6_14
  · exact r6_15
  · exact r6_16
  · exact r6_17
  · exact r6_18
  · exact r6_19
  · exact r6_20
  · exact r6_21
  · exact r6_22
  · exact r6_23
  · exact r6_24
  · exact r6_25
  · exact r6_26
  · exact r6_27
  · exact r6_28
  · exact r6_29

end MaxCardHigherK
