import GrokMaxCardBitFast49

/-!
# Native-bitmask kernel proof of `r 3 50 = 16` (plateau)

Grok-owned slice.  Does not edit other-lane `MaxCardBitFast*` files.
This slice was **not** kernel-checked in the t32u pass and is **not** a default CI target; land it only after a measured peak under 5 GiB.
-/

namespace GrokMaxCardBitFast50

open Erdos142Patched MaxCardBitFast GrokMaxCardBitFast49

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

def caps50 : Nat := 102369141286904491254143714129971174262203859985416406865519155806328059417967911766401228864

theorem caps50_sound : CapsPackedSound 50 caps50 := by
  intro sp hsp
  by_cases h48 : sp ≤ 48
  · have hr := MaxCardBitFast48.r3_table_0_to_48 sp h48
    rw [hr]
    have hchk : ∀ i : Fin 49, MaxCardBitFast48.a003002_48 i.val ≤ capAt caps50 i.val := by
      decide
    exact hchk ⟨sp, by omega⟩
  · by_cases h49 : sp = 49
    · subst h49
      rw [r3_49]
      have hcap : capAt caps50 49 = 16 := by decide
      omega
    · have heq : sp = 50 := by omega
      subst heq
      have hcap : capAt caps50 50 = 50 := by decide
      rw [hcap]
      exact r_le_self 3 50

theorem r3_50_check :
    noExtBit3 50 caps50 25 ((1 <<< 25) - 1) 0 50 9 17 ((1 <<< 50) - 1) 0 = true := by
  decide

theorem r3_50 : r 3 50 = 16 := by
  have hlo : 16 ≤ r 3 50 := r3_49 ▸ MaxCardFast.r_le_succ 3 49
  have hhi : r 3 50 ≤ 16 := upper_of_noExtBit3 (by decide) caps50_sound r3_50_check
  omega

end GrokMaxCardBitFast50
