/-
SPDX-License-Identifier: Apache-2.0
Zero-Mathlib Lean 4.35.0 balanced 2-way wrapper `Order64H4Shard0` on `v = 24`
(8,791 trimmed LRAT steps across `Order64H4Shard0T` and `Order64H4Shard0F`).
-/

import Order64H4Shard0T
import Order64H4Shard0F

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Order64H4Shard0

open Order64Abelian LeanLRAT Staircase64SplitEngine Order64H4Def

theorem refute_31 (S : Fin 64 → Bool) (hfree : H4.AP4Free S)
    (hmatch : ∀ i < 8, S (n8Elems.getD i ⟨0, by decide⟩) = (31 : Nat).testBit i) : subsetCard S < 33 := by
  cases hv : S ⟨24, by decide⟩
  · exact Order64H4Shard0F.refute_leaf S hfree hmatch hv
  · exact Order64H4Shard0T.refute_leaf S hfree hmatch hv

end Order64H4Shard0
