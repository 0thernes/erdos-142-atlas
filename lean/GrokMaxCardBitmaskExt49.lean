import GrokMaxCardBitmaskExt48

/-!
# Exact `r 3 49 = 16` (plateau), core Lean 4, no Mathlib, no `native_decide`.

Split out of `GrokMaxCardBitmaskExt` so this `decide` has its own compiler
process.  Not a default CI target: the preceding slice at N=47 already
peaked at 8.86 GiB, and this file was not kernel-checked in the t30u pass.
-/

namespace GrokMaxCardBitmaskExt49

open Erdos142Patched MaxCardBitmask GrokMaxCardBitmaskExt GrokMaxCardBitmaskExt48

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

theorem noext49 : noExt3 caps48 0 49 17 [] = true := by
  unfold caps48
  decide

theorem r3_49 : r 3 49 = 16 := exact_plateau r3_48 cs48 noext49

def caps49 : List Nat := [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16]

theorem caps49_eq : caps48 ++ [16] = caps49 := rfl

theorem caps49_length : caps49.length = 50 := rfl

theorem cs49 : CapsSound caps49 :=
  caps49_eq ▸ capsSound_append cs48 caps48_length r3_49

end GrokMaxCardBitmaskExt49
