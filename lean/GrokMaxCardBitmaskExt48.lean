import GrokMaxCardBitmaskExt47

/-!
# Exact `r 3 48 = 16` (plateau), core Lean 4, no Mathlib, no `native_decide`.

Split out of `GrokMaxCardBitmaskExt` so this `decide` has its own compiler
process.  Not a default CI target: the preceding slice at N=47 already
peaked at 8.86 GiB, and this file was not kernel-checked in the t30u pass.
-/

namespace GrokMaxCardBitmaskExt48

open Erdos142Patched MaxCardBitmask GrokMaxCardBitmaskExt GrokMaxCardBitmaskExt47

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

theorem noext48 : noExt3 caps47 0 48 17 [] = true := by
  unfold caps47
  decide

theorem r3_48 : r 3 48 = 16 := exact_plateau r3_47 cs47 noext48

def caps48 : List Nat := [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14, 15, 16, 16, 16, 16, 16, 16, 16, 16]

theorem caps48_eq : caps47 ++ [16] = caps48 := rfl

theorem caps48_length : caps48.length = 49 := rfl

theorem cs48 : CapsSound caps48 :=
  caps48_eq ▸ capsSound_append cs47 caps47_length r3_48

end GrokMaxCardBitmaskExt48
