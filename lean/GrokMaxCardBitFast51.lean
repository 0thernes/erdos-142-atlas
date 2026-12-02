import GrokMaxCardBitFast50
import MaxCardFast

/-!
# Native-bitmask / witness kernel proof of `r 3 51 = 17` (jump)

Grok-owned slice.  The upper bound is `r_succ_le_add_one` from the N=50 plateau;
the matching lower bound is a 17-element 3-AP-free witness in `[0, 51)`, checked
by `MaxCardFast.checkWitnessK` (no heavy `noExtBit3` decide).
This slice was **not** kernel-checked in the t32u pass and is **not** a default CI target; land it only after a measured peak under 5 GiB.
-/

namespace GrokMaxCardBitFast51

open Erdos142Patched MaxCardFast GrokMaxCardBitFast50

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

def witness51 : List Nat := [0, 1, 3, 4, 9, 12, 13, 16, 30, 34, 36, 37, 39, 45, 46, 49, 50]

theorem witness51_ok : checkWitnessK 3 51 witness51 = true := by decide

theorem witness51_len : witness51.length = 17 := rfl

theorem r3_51 : r 3 51 = 17 := by
  have hlo : 17 ≤ r 3 51 := witness51_len ▸ witness_lower_k (by decide) witness51_ok
  have hhi : r 3 51 ≤ 17 := r3_50 ▸ r_succ_le_add_one 3 50
  omega

end GrokMaxCardBitFast51
