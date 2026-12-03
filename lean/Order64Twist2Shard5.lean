/-
SPDX-License-Identifier: Apache-2.0
Zero-Mathlib Lean 4.35.0 wrapper shard `Order64Twist2Shard5` combining free `m = 255`
stabilizer symmetry (`16 ∈ S`) with a balanced 2-way split on `v = 17` (13,806 trimmed LRAT steps total).
-/

import Staircase64M255Split
import Order64Twist2Shard5a
import Order64Twist2Shard5b

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

namespace Order64Twist2Shard5

open Order64Abelian LeanLRAT Staircase64SplitEngine Staircase64M255Split Order64Twist2Def

private def stab_255_auts : List (Fin 64 → Fin 64) := [
  (fun x => ⟨(Nat.land (Nat.shiftRight 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 (6 * x.val)) 63) % 64, Nat.mod_lt _ (by decide)⟩),
  (fun x => ⟨(Nat.land (Nat.shiftRight 0xe78efad74df6c70cf2f7cffe9649e68608e2b6cbeea68aea4d24507de75c6da6585d65543ce34c2ca2481c61440c2040 (6 * x.val)) 63) % 64, Nat.mod_lt _ (by decide)⟩),
  (fun x => ⟨(Nat.land (Nat.shiftRight 0xdb5d37cb1c33fbdf3feb9e3b9649e68608e2b6cbeea68aea71f79d61b6995175954134913ce34c2ca2481c61440c2040 (6 * x.val)) 63) % 64, Nat.mod_lt _ (by decide)⟩),
  (fun x => ⟨(Nat.land (Nat.shiftRight 0xc33cb1f3ffbde3beb9d37db5beeb6caeaa689e69648e286041349171f79d61b6995175953ce34c2ca2481c61440c2040 (6 * x.val)) 63) % 64, Nat.mod_lt _ (by decide)⟩)
]

theorem refute_255 (S : Fin 64 → Bool) (hfree : Twist2.AP4Free S)
    (hmatch : ∀ i < 8, S (n8Elems.getD i ⟨0, by decide⟩) = (255 : Nat).testBit i) : subsetCard S < 35 := by
  refine n8_m255_reduce_v0 Twist2 35 (by decide) ⟨16, by decide⟩ stab_255_auts (by decide) ?_ S hfree hmatch
  intro S'' hfree'' hmatch'' h16
  cases h17 : S'' ⟨17, by decide⟩
  · exact Order64Twist2Shard5b.refute_255_16t_17f S'' hfree'' hmatch'' h16 h17
  · exact Order64Twist2Shard5a.refute_255_16t_17t S'' hfree'' hmatch'' h16 h17

end Order64Twist2Shard5
