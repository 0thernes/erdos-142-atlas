/-
SPDX-License-Identifier: Apache-2.0
Zero-Mathlib Lean 4.35.0 wrapper shard `Order64H4Shard2` combining the 4 balanced
bit-split sub-shards for `H_4` orbit `m = 63` (21,357 trimmed LRAT steps total, max 6,657/shard).
-/

import Order64H4Shard2aa
import Order64H4Shard2ab
import Order64H4Shard2ba
import Order64H4Shard2bb

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Order64H4Shard2

open Order64Abelian LeanLRAT Staircase64SplitEngine Order64H4Def

theorem refute_63 (S : Fin 64 → Bool) (hfree : H4.AP4Free S)
    (hmatch : ∀ i < 8, S (n8Elems.getD i ⟨0, by decide⟩) = (63 : Nat).testBit i) : subsetCard S < 33 := by
  cases h16 : S ⟨16, by decide⟩
  · cases h17 : S ⟨17, by decide⟩
    · exact Order64H4Shard2bb.refute_63_16f_17f S hfree hmatch h16 h17
    · exact Order64H4Shard2ba.refute_63_16f_17t S hfree hmatch h16 h17
  · cases h24 : S ⟨24, by decide⟩
    · exact Order64H4Shard2ab.refute_63_16t_24f S hfree hmatch h16 h24
    · exact Order64H4Shard2aa.refute_63_16t_24t S hfree hmatch h16 h24

end Order64H4Shard2
