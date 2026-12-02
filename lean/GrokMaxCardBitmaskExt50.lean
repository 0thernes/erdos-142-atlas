import GrokMaxCardBitmaskExt49

/-!
# Exact `r 3 50 = 16` (plateau), core Lean 4, no Mathlib, no `native_decide`.

Split out of `GrokMaxCardBitmaskExt` so this `decide` has its own compiler
process.  Not a default CI target: the preceding slice at N=47 already
peaked at 8.86 GiB, and this file was not kernel-checked in the t30u pass.
-/

namespace GrokMaxCardBitmaskExt50

open Erdos142Patched MaxCardBitmask GrokMaxCardBitmaskExt GrokMaxCardBitmaskExt49

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

theorem noext50 : noExt3 caps49 0 50 17 [] = true := by
  unfold caps49
  decide

theorem r3_50 : r 3 50 = 16 := exact_plateau r3_49 cs49 noext50

def caps50 : List Nat := [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]

theorem caps50_eq : caps49 ++ [16] = caps50 := rfl

theorem caps50_length : caps50.length = 51 := rfl

theorem cs50 : CapsSound caps50 :=
  caps50_eq ▸ capsSound_append cs49 caps49_length r3_50

end GrokMaxCardBitmaskExt50
