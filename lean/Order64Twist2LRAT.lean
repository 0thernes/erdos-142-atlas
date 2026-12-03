/-
SPDX-License-Identifier: Apache-2.0
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean
axioms (`[propext, Classical.choice, Quot.sound]`) kernel-checked Binary-Totalizer LRAT
proof of `Twist2.ExactMax 34` (10 `N_8`-orbits + `m=255` stabilizer symmetry, 43,870 trimmed LRAT steps across 7 compact shards).
-/

import Order64Twist2Shard0
import Order64Twist2Shard1
import Order64Twist2Shard2
import Order64Twist2Shard3
import Order64Twist2Shard4
import Order64Twist2Shard5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

namespace Order64Twist2LRAT

open Order64Abelian LeanLRAT Staircase64SplitEngine Order64Twist2Def Order64Twist2Shard0 Order64Twist2Shard1 Order64Twist2Shard2 Order64Twist2Shard3 Order64Twist2Shard4 Order64Twist2Shard5

theorem spectrum : orderSpectrum64 Twist2 = (1, 7, 56, 0) := by decide
theorem ap4_cnt  : countUnorderedAP4 Twist2 = 448 := by decide

private def g_auts : List (Fin 64 → Fin 64) := [
  (fun x => ⟨(Nat.land (Nat.shiftRight 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 (6 * x.val)) 63) % 64, Nat.mod_lt _ (by decide)⟩),
  (fun x => ⟨(Nat.land (Nat.shiftRight 0xe78efad74df6c70cf2f7cffe9649e68608e2b6cbeea68aea4d24507de75c6da6585d65543ce34c2ca2481c61440c2040 (6 * x.val)) 63) % 64, Nat.mod_lt _ (by decide)⟩),
  (fun x => ⟨(Nat.land (Nat.shiftRight 0xffbdf3fbadb2f79d71f38d30beb9e3baa9a2b69961b289207db5d379a5927595517185103cb1c338a182349141308100 (6 * x.val)) 63) % 64, Nat.mod_lt _ (by decide)⟩),
  (fun x => ⟨(Nat.land (Nat.shiftRight 0xe75c7de34c3cef7cffeb6cbe961b69920b289e3beb9a2baa4df6d749e69645d65541c6143cb1c338a182349141308100 (6 * x.val)) 63) % 64, Nat.mod_lt _ (by decide)⟩)
]
private def g_omapPacked : Nat := 0xff007fe07fc03fc07fa03fa26fa01fe07f806f803f821fc03f801fa01f8000007f6077607b6037e07b6237e26bc00000770167e037e3000037e10000000000007f407b40774037c0772137c367c000007b426be037c2000037c10000000000003f403760374000003721000000000000370100000000000000000000000000007f207b22774137a1772037a267a000007b206b8037a3000037a00000000000003f223762374300003722000000000000370300000000000000000000000000006f206b406740000067200000000000006b2000000000000000000000000000001f600000000000000000000000000000000000000000000000000000000000007f0077617b0237817b0037836ba00000770067803782000037800000000000006f0067606b6000006b00000000000000670000000000000000000000000000003f023763374200003723000000000000370200000000000000000000000000001f400000000000000000000000000000000000000000000000000000000000003f003761374100003720000000000000370000000000000000000000000000001f200000000000000000000000000000000000000000000000000000000000001f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def g_omap (m : Nat) : Nat × Nat × Nat :=
  let e := Nat.land (Nat.shiftRight g_omapPacked (16 * m)) 65535
  (Nat.land e 31, Nat.land (Nat.shiftRight e 5) 7, Nat.shiftRight e 8)
private def g_orbs : List Nat := [31, 55, 63, 103, 107, 111, 119, 123, 127, 255]

theorem upper_34 : Twist2.UpperBound 34 := by
  apply upperBound_of_n8_orbits_gen Twist2 35 (by decide) g_auts g_orbs g_omap
    (by decide) (by decide) (by decide)
  intro orb horb S hfree hmatch
  simp only [g_orbs, List.mem_cons, List.not_mem_nil, or_false] at horb
  rcases horb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Order64Twist2Shard0.refute_31 S hfree hmatch
  · exact Order64Twist2Shard0.refute_55 S hfree hmatch
  · exact Order64Twist2Shard1.refute_63 S hfree hmatch
  · exact Order64Twist2Shard1.refute_103 S hfree hmatch
  · exact Order64Twist2Shard2.refute_107 S hfree hmatch
  · exact Order64Twist2Shard2.refute_111 S hfree hmatch
  · exact Order64Twist2Shard3.refute_119 S hfree hmatch
  · exact Order64Twist2Shard3.refute_123 S hfree hmatch
  · exact Order64Twist2Shard4.refute_127 S hfree hmatch
  · exact Order64Twist2Shard5.refute_255 S hfree hmatch

theorem exact_34 : Twist2.ExactMax 34 :=
  ⟨lower_Twist2_34, upper_34⟩

end Order64Twist2LRAT
