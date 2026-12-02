import MaxCardBitFast
import MaxCardBitFast48
import GrokMaxCardBitFast49Eq
import GrokMaxCardBitFast49Take
import GrokMaxCardBitFast49Skip

/-!
# Native-bitmask kernel proof of `r 3 49 = 16` (plateau), CI-split

Grok-owned slice past the other-lane default-CI table `MaxCardBitFast48.r3_table_0_to_48`.
Does not edit `MaxCardBitFast.lean` / `MaxCardBitFast47.lean` / `MaxCardBitFast48.lean`.

A monolithic `decide` of the root `noExtBit3` call peaked at 5.22 GiB / 118 s, just
over the 5 GiB default-CI budget.  The check is therefore split on the first site
(take 0 vs skip 0) via `noExtBit3.eq_3`; each branch is kernel-checked in its own
file / compiler process, and this file only assembles them.
-/

namespace GrokMaxCardBitFast49

open Erdos142Patched MaxCardBitFast GrokMaxCardBitFast49Eq

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

theorem caps49_sound : CapsPackedSound 49 caps49 := by
  intro sp hsp
  by_cases h48 : sp ≤ 48
  · have hr := MaxCardBitFast48.r3_table_0_to_48 sp h48
    rw [hr]
    have hchk : ∀ i : Fin 49, MaxCardBitFast48.a003002_48 i.val ≤ capAt caps49 i.val := by
      decide
    exact hchk ⟨sp, by omega⟩
  · have heq : sp = 49 := by omega
    subst heq
    have hcap : capAt caps49 49 = 49 := by decide
    rw [hcap]
    exact r_le_self 3 49

private theorem need_ne_zero : 17 = 0 → False := by omega

theorem root_eq_branches :
    noExtBit3 49 caps49 half49 mask49 0 49 9 17 avail0 0
    = (noExtBit3 49 caps49 half49 mask49 1 48 8 16 availRest0 revInc0 &&
       noExtBit3 49 caps49 half49 mask49 1 48 9 17 availRest0 0) := by
  rw [noExtBit3.eq_3 49 caps49 half49 mask49 0 9 17 avail0 0 48 need_ne_zero]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rfl

theorem r3_49_check :
    noExtBit3 49 caps49 half49 mask49 0 49 9 17 avail0 0 = true := by
  rw [root_eq_branches, Bool.and_eq_true]
  exact ⟨GrokMaxCardBitFast49Take.take0, GrokMaxCardBitFast49Skip.skip0⟩

theorem r3_49 : r 3 49 = 16 := by
  have hlo : 16 ≤ r 3 49 := MaxCardBitFast48.r3_48 ▸ MaxCardFast.r_le_succ 3 48
  have hhi : r 3 49 ≤ 16 :=
    upper_of_noExtBit3 (by decide) caps49_sound r3_49_check
  omega

end GrokMaxCardBitFast49
