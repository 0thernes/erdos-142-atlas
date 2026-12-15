import Challenge

namespace MORQ71Solution

open MORQ71 MORQ71Challenge

theorem proof_hereditary_lower : TargetHereditaryLower :=
  fun k N hk => hereditary_counting_lower k N hk

theorem proof_dyadic_telescope : TargetDyadicTelescope :=
  fun k a s hk => rothNum_dyadic_defect_telescope k a s hk

theorem proof_bad_scale_barrier : TargetBadScaleBarrier :=
  fun f u v a s hsub => bad_scales_product_bound f u v hsub a s

theorem proof_scale_stability_kills_defect : TargetScaleStabilityKillsDefect :=
  fun f u v a s huv hstab => scale_stability_kills_defect f u v a s huv hstab

theorem proof_container_coupling : TargetContainerCoupling :=
  fun k q m E C hk hR hcov => coarse_scale_container_coupling k q m E C hk hR hcov

end MORQ71Solution
