import PSDSeparation
import MaxCardBitmask

/-!
Live Negative Tamper Test for the root `lean/` kernel suite (0thernes-research-publishing §3.1).

This file is intentionally excluded from `lakefile.toml` `defaultTargets` and MUST FAIL
to typecheck with a non-zero exit code when checked via `lake env lean NegativeTamperTest.lean`:
1. `tampered_psd_center_15`: lowering the certified `N = 15` PSD center-cut numerator `46764`
   by 1 (`46763`, corresponding to `433/51 - 1/5508`) violates exact dual RHS balance.
2. `tampered_r3_44_false`: claiming `[0, 44)` has a 17-element 3-AP-free subset (contradicting
   `MaxCardBitmask.r3_44 : r 3 44 = 16`).
-/

set_option maxRecDepth 200000

theorem tampered_psd_center_15 :
    SheraliAdams1.checkDual 15 false 5508 46763 PSDSeparation.psdCenterDual15 = true := by
  decide

theorem tampered_r3_44_false : Erdos142Patched.r 3 44 = 17 := by
  have h := MaxCardBitmask.r3_44
  omega
