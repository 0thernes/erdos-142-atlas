/-
SPDX-License-Identifier: Apache-2.0
Zero-Mathlib Lean 4.35.0 balanced 2-way wrapper `Order64Twist2Shard5b` on `v = 25`
(11,223 trimmed LRAT steps across `Order64Twist2Shard5bT` and `Order64Twist2Shard5bF`).
-/

import Order64Twist2Shard5bT
import Order64Twist2Shard5bF

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Order64Twist2Shard5b

open Order64Abelian LeanLRAT Staircase64SplitEngine Order64Twist2Def

theorem refute_255_16t_17f (S : Fin 64 → Bool) (hfree : Twist2.AP4Free S)
    (hmatch : ∀ i < 8, S (n8Elems.getD i ⟨0, by decide⟩) = (255 : Nat).testBit i)
    (h0 : S ⟨16, by decide⟩ = true)
    (h1 : S ⟨17, by decide⟩ = false) : subsetCard S < 35 := by
  cases hv : S ⟨25, by decide⟩
  · exact Order64Twist2Shard5bF.refute_leaf S hfree hmatch h0 h1 hv
  · exact Order64Twist2Shard5bT.refute_leaf S hfree hmatch h0 h1 hv

end Order64Twist2Shard5b
