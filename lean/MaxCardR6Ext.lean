import MaxCardR6

/-!
# Optional Local-Verified Extension: `r_6(30..32)` (`MaxCardR6Ext`)

Kernel-verified locally (9.15 GiB peak RSS / 102.9 s); excluded from default CI to stay
comfortably inside the 5 GiB GitHub Actions memory budget.
-/

namespace MaxCardHigherK
open Erdos142Patched MaxCardFast
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

private theorem noext6_30 : noExtFast 6 c6_29 15 31 12 24 (List.range 30) [] = true := by unfold c6_29; decide
theorem r6_30 : r 6 30 = 23 := exact_plateau_k (by decide) r6_29 cs6_29 noext6_30
private def c6_30 : List Nat := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 9, 10, 11, 12, 13, 13, 14, 15, 16, 17, 17, 18, 19, 20, 21, 22, 22, 22, 23, 23]
private theorem cs6_30 : CapsSound 6 c6_30 := (show c6_29 ++ [23] = c6_30 from rfl) ▸ capsSound_append cs6_29 rfl r6_30
private theorem noext6_31 : noExtFast 6 c6_30 16 32 12 24 (List.range 31) [] = true := by unfold c6_30; decide
theorem r6_31 : r 6 31 = 23 := exact_plateau_k (by decide) r6_30 cs6_30 noext6_31
private def c6_31 : List Nat := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 9, 10, 11, 12, 13, 13, 14, 15, 16, 17, 17, 18, 19, 20, 21, 22, 22, 22, 23, 23, 23]
private theorem cs6_31 : CapsSound 6 c6_31 := (show c6_30 ++ [23] = c6_31 from rfl) ▸ capsSound_append cs6_30 rfl r6_31
theorem r6_32 : r 6 32 = 24 := exact_jump_k (by decide) r6_31 (W := [0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 23, 28, 29, 30, 31]) (by decide) rfl

theorem r6_table_0_to_32 : ∀ N, N ≤ 32 → r 6 N = tableK6.getD N 0 := by
  intro N hN
  have h : N = 0 ∨ N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 ∨ N = 8 ∨ N = 9 ∨ N = 10 ∨ N = 11 ∨ N = 12 ∨ N = 13 ∨ N = 14 ∨ N = 15 ∨ N = 16 ∨ N = 17 ∨ N = 18 ∨ N = 19 ∨ N = 20 ∨ N = 21 ∨ N = 22 ∨ N = 23 ∨ N = 24 ∨ N = 25 ∨ N = 26 ∨ N = 27 ∨ N = 28 ∨ N = 29 ∨ N = 30 ∨ N = 31 ∨ N = 32 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact r6_30
  · exact r6_31
  · exact r6_32


end MaxCardHigherK
