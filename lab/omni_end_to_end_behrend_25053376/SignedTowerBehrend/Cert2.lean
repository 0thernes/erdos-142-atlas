import SignedTowerBehrend.WitnessData

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SignedTowerBehrend

theorem cert_inact_f_8 : checkAllPow2 9 4096 (checkInactGridPred false) = true := by decide
theorem cert_inact_f_9 : checkAllPow2 9 4608 (checkInactGridPred false) = true := by decide
theorem cert_inact_f_10 : checkAllPow2 9 5120 (checkInactGridPred false) = true := by decide
theorem cert_inact_t_0 : checkAllPow2 9 0 (checkInactGridPred true) = true := by decide

end SignedTowerBehrend
