/-
  Solution.lean — Discharges every specification in Challenge.lean directly from
  NeonSpectralSos with zero sorry and zero non-standard axioms.
-/

import NeonSpectralSos
import Challenge

namespace NeonSpectralSos.Solution

theorem solve_cap3_p19 : Challenge.Cap3ExactP19Spec :=
  NeonSpectralSos.cap3_cyclic_exact_p19

theorem solve_cap3_p37 : Challenge.Cap3ExactP37Spec :=
  NeonSpectralSos.cap3_cyclic_exact_p37

theorem solve_lasserre2_cubic_barrier : Challenge.Lasserre2CubicBarrierSpec :=
  fun hN => NeonSpectralSos.lasserre2_interval_cubic_barrier hN

theorem solve_mb4_maker_first : Challenge.MB4MakerFirstThresholdSpec :=
  NeonSpectralSos.mb4_maker_first_threshold

theorem solve_ae3_paradox_af : Challenge.AE3ParadoxAvoiderFirstSpec :=
  NeonSpectralSos.ae3_nonmonotonic_paradox_avoider_first

theorem solve_ae3_paradox_ef : Challenge.AE3ParadoxEnforcerFirstSpec :=
  NeonSpectralSos.ae3_nonmonotonic_paradox_enforcer_first

theorem solve_h4_witness : Challenge.H4NonAbelianExp8WitnessSpec :=
  ⟨Order64AndN104.h4_nonabelian, Order64AndN104.h4_exponent_gt_4, Order64AndN104.witnessH4_32_length⟩

theorem solve_a104_crystal : Challenge.A104CrystalAndFailSpec :=
  ⟨Order64AndN104.A104_length, Order64AndN104.A104_palindromic, Order64AndN104.n104_tail_logconcavity_failure⟩

end NeonSpectralSos.Solution
