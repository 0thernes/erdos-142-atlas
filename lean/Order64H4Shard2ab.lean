/-
SPDX-License-Identifier: Apache-2.0
Zero-Mathlib Lean 4.35.0 balanced 2-way wrapper `Order64H4Shard2ab` on `v = 17`
(7,846 trimmed LRAT steps across `Order64H4Shard2abT` and `Order64H4Shard2abF`).
-/

import Order64H4Shard2abT
import Order64H4Shard2abF

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Order64H4Shard2ab

open Order64Abelian LeanLRAT Staircase64SplitEngine Order64H4Def

theorem refute_63_16t_24f (S : Fin 64 → Bool) (hfree : H4.AP4Free S)
    (hmatch : ∀ i < 8, S (n8Elems.getD i ⟨0, by decide⟩) = (63 : Nat).testBit i)
    (h0 : S ⟨16, by decide⟩ = true)
    (h1 : S ⟨24, by decide⟩ = false) : subsetCard S < 33 := by
  cases hv : S ⟨17, by decide⟩
  · exact Order64H4Shard2abF.refute_leaf S hfree hmatch h0 h1 hv
  · exact Order64H4Shard2abT.refute_leaf S hfree hmatch h0 h1 hv

end Order64H4Shard2ab
