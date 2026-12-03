/-
SPDX-License-Identifier: Apache-2.0
Zero-Mathlib Lean 4.35.0 balanced 2-way wrapper `Order64Twist2Shard4` on `v = 17`
(9,026 trimmed LRAT steps across `Order64Twist2Shard4T` and `Order64Twist2Shard4F`).
-/

import Order64Twist2Shard4T
import Order64Twist2Shard4F

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Order64Twist2Shard4

open Order64Abelian LeanLRAT Staircase64SplitEngine Order64Twist2Def

theorem refute_127 (S : Fin 64 → Bool) (hfree : Twist2.AP4Free S)
    (hmatch : ∀ i < 8, S (n8Elems.getD i ⟨0, by decide⟩) = (127 : Nat).testBit i) : subsetCard S < 35 := by
  cases hv : S ⟨17, by decide⟩
  · exact Order64Twist2Shard4F.refute_leaf S hfree hmatch hv
  · exact Order64Twist2Shard4T.refute_leaf S hfree hmatch hv

end Order64Twist2Shard4
