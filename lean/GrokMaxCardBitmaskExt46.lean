import GrokMaxCardBitmaskExt

/-!
# Exact `r 3 46 = 16` (plateau), core Lean 4, no Mathlib, no `native_decide`.

Split out of `GrokMaxCardBitmaskExt` so this `decide` has its own compiler
process and measured RSS can stay under the 5 GiB CI budget.
-/

namespace GrokMaxCardBitmaskExt46

open Erdos142Patched MaxCardBitmask GrokMaxCardBitmaskExt

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

theorem noext46 : noExt3 caps45 0 46 17 [] = true := by
  unfold caps45
  decide

theorem r3_46 : r 3 46 = 16 := exact_plateau r3_45 cs45 noext46

def caps46 : List Nat := [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14, 15, 16, 16, 16, 16, 16, 16]

theorem caps46_eq : caps45 ++ [16] = caps46 := rfl

theorem caps46_length : caps46.length = 47 := rfl

theorem cs46 : CapsSound caps46 :=
  caps46_eq ▸ capsSound_append cs45 caps45_length r3_46

end GrokMaxCardBitmaskExt46
