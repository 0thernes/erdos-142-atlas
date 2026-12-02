import GrokMaxCardBitmaskExt46

/-!
# Exact `r 3 47 = 16` (plateau), core Lean 4, no Mathlib, no `native_decide`.

Split out of `GrokMaxCardBitmaskExt` so this `decide` has its own compiler
process.  A fresh `lake build GrokMaxCardBitmaskExt47` peaked at 8.86 GiB
/ 137.7 s (US Pacific measurements in
`grok-dossier/lean-coverage/GROK_MAXCARD_EXT_MEASUREMENTS.tsv`), above the
5 GiB default-CI budget, so this target is a lake lib but is not in
`defaultTargets` and is not leanchecked in `.github/workflows/ci.yml`.
-/

namespace GrokMaxCardBitmaskExt47

open Erdos142Patched MaxCardBitmask GrokMaxCardBitmaskExt GrokMaxCardBitmaskExt46

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

theorem noext47 : noExt3 caps46 0 47 17 [] = true := by
  unfold caps46
  decide

theorem r3_47 : r 3 47 = 16 := exact_plateau r3_46 cs46 noext47

def caps47 : List Nat := [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14, 15, 16, 16, 16, 16, 16, 16, 16]

theorem caps47_eq : caps46 ++ [16] = caps47 := rfl

theorem caps47_length : caps47.length = 48 := rfl

theorem cs47 : CapsSound caps47 :=
  caps47_eq ▸ capsSound_append cs46 caps46_length r3_47

end GrokMaxCardBitmaskExt47
