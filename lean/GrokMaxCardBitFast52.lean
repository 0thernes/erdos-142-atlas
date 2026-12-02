import GrokMaxCardBitFast51
import MaxCardBitFast

/-!
# Native-bitmask kernel proof of `r 3 52 = 17` (plateau) and master table `0 ≤ N ≤ 52`

Grok-owned slice past the other-lane `r3_table_0_to_48`.  The N=52 plateau uses
`noExtBit3`; hook into default CI only if the measured peak stays under 5 GiB.
This slice was **not** kernel-checked in the t32u pass and is **not** a default CI target; land it only after a measured peak under 5 GiB.
-/

namespace GrokMaxCardBitFast52

open Erdos142Patched MaxCardBitFast GrokMaxCardBitFast49 GrokMaxCardBitFast50 GrokMaxCardBitFast51

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

def caps52 : Nat := 436121771731778313312669869535403729034684807650604407110528837778314227748561136523497875972160

theorem caps52_sound : CapsPackedSound 52 caps52 := by
  intro sp hsp
  by_cases h48 : sp ≤ 48
  · have hr := MaxCardBitFast48.r3_table_0_to_48 sp h48
    rw [hr]
    have hchk : ∀ i : Fin 49, MaxCardBitFast48.a003002_48 i.val ≤ capAt caps52 i.val := by
      decide
    exact hchk ⟨sp, by omega⟩
  · by_cases h49 : sp = 49
    · subst h49
      rw [r3_49]
      have hcap : capAt caps52 49 = 16 := by decide
      omega
    · by_cases h50 : sp = 50
      · subst h50
        rw [r3_50]
        have hcap : capAt caps52 50 = 16 := by decide
        omega
      · by_cases h51 : sp = 51
        · subst h51
          rw [r3_51]
          have hcap : capAt caps52 51 = 17 := by decide
          omega
        · have heq : sp = 52 := by omega
          subst heq
          have hcap : capAt caps52 52 = 52 := by decide
          rw [hcap]
          exact r_le_self 3 52

theorem r3_52_check :
    noExtBit3 52 caps52 26 ((1 <<< 26) - 1) 0 52 9 18 ((1 <<< 52) - 1) 0 = true := by
  decide

theorem r3_52 : r 3 52 = 17 := by
  have hlo : 17 ≤ r 3 52 := r3_51 ▸ MaxCardFast.r_le_succ 3 51
  have hhi : r 3 52 ≤ 17 := upper_of_noExtBit3 (by decide) caps52_sound r3_52_check
  omega

def a003002_52 (N : Nat) : Nat :=
  if N ≤ 48 then MaxCardBitFast48.a003002_48 N
  else if N ≤ 50 then 16
  else 17

/-- **Master theorem**: `Erdos142Patched.r 3 N = A003002(N)` for every `0 ≤ N ≤ 52`. -/
theorem r3_table_0_to_52 : ∀ N, N ≤ 52 → r 3 N = a003002_52 N := by
  intro N hN
  unfold a003002_52
  by_cases h48 : N ≤ 48
  · simp only [h48, ↓reduceIte]
    exact MaxCardBitFast48.r3_table_0_to_48 N h48
  · simp only [h48, ↓reduceIte]
    by_cases h50 : N ≤ 50
    · simp only [h50, ↓reduceIte]
      have hcases : N = 49 ∨ N = 50 := by omega
      rcases hcases with rfl | rfl
      · exact r3_49
      · exact r3_50
    · simp only [h50, ↓reduceIte]
      have hcases : N = 51 ∨ N = 52 := by omega
      rcases hcases with rfl | rfl
      · exact r3_51
      · exact r3_52

end GrokMaxCardBitFast52
