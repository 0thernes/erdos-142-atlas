/-
SPDX-License-Identifier: Apache-2.0
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean
axioms (`[propext, Classical.choice, Quot.sound]`) kernel-checked Binary-Totalizer LRAT
proof of `H4.ExactMax 32` (8 `N_8`-orbits, 49,338 trimmed LRAT steps across 9 compact shards).
-/

import Order64H4Shard0
import Order64H4Shard1
import Order64H4Shard2
import Order64H4Shard3
import Order64H4Shard4
import Order64H4Shard5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

namespace Order64H4LRAT

open Order64Abelian LeanLRAT Staircase64SplitEngine Order64H4Def Order64H4Shard0 Order64H4Shard1 Order64H4Shard2 Order64H4Shard3 Order64H4Shard4 Order64H4Shard5

theorem spectrum : orderSpectrum64 H4 = (1, 7, 40, 16) := by decide
theorem ap4_cnt  : countUnorderedAP4 H4 = 832 := by decide

private def g_auts : List (Fin 64 → Fin 64) := [
  (fun x => ⟨(Nat.land (Nat.shiftRight 0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 (6 * x.val)) 63) % 64, Nat.mod_lt _ (by decide)⟩),
  (fun x => ⟨(Nat.land (Nat.shiftRight 0xfbff3dbecb6e71d79f34e3ccef8e7aa6aae86d865a24a2c8d35db79e49665975151461c4c72cf08628e04524d00420c0 (6 * x.val)) 63) % 64, Nat.mod_lt _ (by decide)⟩),
  (fun x => ⟨(Nat.land (Nat.shiftRight 0xf7effcb6ebec75e7dc34e3ccebbe39ae8a6a61969b24a2c8df4d769669e45d45561461c4c31cb38e08624934110420c0 (6 * x.val)) 63) % 64, Nat.mod_lt _ (by decide)⟩),
  (fun x => ⟨(Nat.land (Nat.shiftRight 0xf7effcbafb2d7dc75e30d38fe7aef8ae8a6a65a6d82c824ad76df49259a75d4556187105c72cf08628e04524d00420c0 (6 * x.val)) 63) % 64, Nat.mod_lt _ (by decide)⟩),
  (fun x => ⟨(Nat.land (Nat.shiftRight 0xf3dfbfb2dbaf71d79f30d38fe39ebba6aae869b6192c824ad35db79a7925515597187105c31cb38e08624934110420c0 (6 * x.val)) 63) % 64, Nat.mod_lt _ (by decide)⟩),
  (fun x => ⟨(Nat.land (Nat.shiftRight 0xfbdf3fe78efad37db5cf2c70badb2fa68aea9279a58e286079d71f6586da5175954d245038d30f2482ca1071850c2040 (6 * x.val)) 63) % 64, Nat.mod_lt _ (by decide)⟩)
]
private def g_omapPacked : Nat := 0xff007fe07fc03fc07fa05fa05f851fe07f805fa55f801fc03f801fa01f8000007f605f615f421fe17d6057e057c400007d4257c357e200003da00000000000007f405f625f411fc17d6257c257e300007d4057e457c000003d800000000000003f401f611f4100003d600000000000003d4000000000000000000000000000007f207d207d023de05f2157a0578300005f02578457a200001fa10000000000005f205760574200005720000000000000570200000000000000000000000000005f055744576300005703000000000000572400000000000000000000000000001f600000000000000000000000000000000000000000000000000000000000007f007d227d003dc05f22578257a400005f0157a3578000001f810000000000005f255743576400005704000000000000572300000000000000000000000000005f005762574000005722000000000000570000000000000000000000000000001f400000000000000000000000000000000000000000000000000000000000003f003d203d0000001f210000000000001f0100000000000000000000000000001f200000000000000000000000000000000000000000000000000000000000001f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def g_omap (m : Nat) : Nat × Nat × Nat :=
  let e := Nat.land (Nat.shiftRight g_omapPacked (16 * m)) 65535
  (Nat.land e 31, Nat.land (Nat.shiftRight e 5) 7, Nat.shiftRight e 8)
private def g_orbs : List Nat := [31, 61, 63, 87, 95, 125, 127, 255]

theorem upper_32 : H4.UpperBound 32 := by
  apply upperBound_of_n8_orbits_gen H4 33 (by decide) g_auts g_orbs g_omap
    (by decide) (by decide) (by decide)
  intro orb horb S hfree hmatch
  simp only [g_orbs, List.mem_cons, List.not_mem_nil, or_false] at horb
  rcases horb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Order64H4Shard0.refute_31 S hfree hmatch
  · exact Order64H4Shard1.refute_61 S hfree hmatch
  · exact Order64H4Shard2.refute_63 S hfree hmatch
  · exact Order64H4Shard3.refute_87 S hfree hmatch
  · exact Order64H4Shard4.refute_95 S hfree hmatch
  · exact Order64H4Shard4.refute_125 S hfree hmatch
  · exact Order64H4Shard5.refute_127 S hfree hmatch
  · exact Order64H4Shard5.refute_255 S hfree hmatch

theorem exact_32 : H4.ExactMax 32 :=
  ⟨lower_H4_32, upper_32⟩

end Order64H4LRAT
