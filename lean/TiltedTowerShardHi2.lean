-- SPDX-License-Identifier: Apache-2.0
import TiltedTowerTheory

/-!
# TiltedTowerShardHi2 — Sharded High-Zone Bernstein Certificate Slice (`[188, 282]` of `tiltPtsHi`)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TiltedReducibleTower

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem specTilt_hi_shard_2 :
    checkPairs (checkHiSubcell specTilt (buildPref specTilt) 559323 1000000 559431 1000000)
      ((specTilt.ptsHi.drop 188).take 95) = true := by
  decide

end TiltedReducibleTower
