import MaxCardBitFast
import GrokMaxCardBitmaskExtTable

/-!
# Native-Bitmask Kernel Proof of `r_3(47) = 16`

Proves `Erdos142Patched.r 3 47 = 16` via `MaxCardBitFast.noExtBit3`, reducing the
`N = 47` kernel check from 8.86 GiB / 137.7 s (`GrokMaxCardBitmaskExt47`) to ~36 s
and well under the 5 GiB default CI RAM budget.
-/

namespace MaxCardBitFast47

open Erdos142Patched MaxCardBitFast

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

def caps47 : Nat := 367195256644823284626184706018652270389563738395172874686027378916177039407192530755648

theorem caps47_sound : CapsPackedSound 47 caps47 := by
  intro sp hsp
  by_cases hlt : sp ≤ 46
  · have hr := GrokMaxCardBitmaskExtTable.r3_table_0_to_46 sp hlt
    rw [hr]
    have hchk : ∀ i : Fin 47, GrokMaxCardBitmaskExtTable.a003002_0_to_46.getD i.val 0 ≤ capAt caps47 i.val := by
      decide
    exact hchk ⟨sp, by omega⟩
  · have heq : sp = 47 := by omega
    subst heq
    have hcap : capAt caps47 47 = 47 := by decide
    rw [hcap]
    exact r_le_self 3 47

theorem r3_47_check :
    noExtBit3 47 caps47 24 ((1 <<< 24) - 1) 0 47 9 17 ((1 <<< 47) - 1) 0 = true := by
  decide

theorem r3_47 : r 3 47 = 16 := by
  have h46 : r 3 46 = 16 := GrokMaxCardBitmaskExtTable.r3_table_0_to_46 46 (by decide)
  have hlo : 16 ≤ r 3 47 := h46 ▸ MaxCardFast.r_le_succ 3 46
  have hhi : r 3 47 ≤ 16 := upper_of_noExtBit3 (by decide) caps47_sound r3_47_check
  omega

end MaxCardBitFast47
