import MaxCardBitFast
import MaxCardBitFast47

/-!
# Native-Bitmask Kernel Proof of `r_3(48) = 16` and Master Table `r_3(0..48)`

Extends the default-CI kernel-checked exact OEIS A003002 table to `0 ≤ N ≤ 48`
(+2 lengths past `0 ≤ N ≤ 46`, well inside the 5 GiB CI memory budget).
-/

namespace MaxCardBitFast48

open Erdos142Patched MaxCardBitFast

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

def caps48 : Nat := 23997819661678591703290519340619936250787800528625398011193073530980208764643348702568512

theorem caps48_sound : CapsPackedSound 48 caps48 := by
  intro sp hsp
  by_cases h46 : sp ≤ 46
  · have hr := GrokMaxCardBitmaskExtTable.r3_table_0_to_46 sp h46
    rw [hr]
    have hchk : ∀ i : Fin 47, GrokMaxCardBitmaskExtTable.a003002_0_to_46.getD i.val 0 ≤ capAt caps48 i.val := by
      decide
    exact hchk ⟨sp, by omega⟩
  · by_cases h47 : sp = 47
    · subst h47
      rw [MaxCardBitFast47.r3_47]
      have hcap : capAt caps48 47 = 16 := by decide
      omega
    · have heq : sp = 48 := by omega
      subst heq
      have hcap : capAt caps48 48 = 48 := by decide
      rw [hcap]
      exact r_le_self 3 48

theorem r3_48_check :
    noExtBit3 48 caps48 24 ((1 <<< 24) - 1) 0 48 9 17 ((1 <<< 48) - 1) 0 = true := by
  decide

theorem r3_48 : r 3 48 = 16 := by
  have hlo : 16 ≤ r 3 48 := MaxCardBitFast47.r3_47 ▸ MaxCardFast.r_le_succ 3 47
  have hhi : r 3 48 ≤ 16 := upper_of_noExtBit3 (by decide) caps48_sound r3_48_check
  omega

def a003002_48 (N : Nat) : Nat :=
  if N ≤ 46 then GrokMaxCardBitmaskExtTable.a003002_0_to_46.getD N 0
  else 16

/-- **Master Default-CI Kernel-Checked Exact Table for `r_3(0..48)` (OEIS A003002).** -/
theorem r3_table_0_to_48 : ∀ N, N ≤ 48 → r 3 N = a003002_48 N := by
  intro N hN
  unfold a003002_48
  by_cases h46 : N ≤ 46
  · simp only [h46, ↓reduceIte]
    exact GrokMaxCardBitmaskExtTable.r3_table_0_to_46 N h46
  · simp only [h46, ↓reduceIte]
    by_cases h47 : N = 47
    · subst h47; exact MaxCardBitFast47.r3_47
    · have h48 : N = 48 := by omega
      subst h48; exact r3_48

end MaxCardBitFast48
