import SignedTowerBehrend.WitnessData

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SignedTowerBehrend

theorem cert_inact_f_0 : checkAllPow2 9 0 (checkInactGridPred false) = true := by decide
theorem cert_inact_f_1 : checkAllPow2 9 512 (checkInactGridPred false) = true := by decide
theorem cert_inact_f_2 : checkAllPow2 9 1024 (checkInactGridPred false) = true := by decide
theorem cert_inact_f_3 : checkAllPow2 9 1536 (checkInactGridPred false) = true := by decide

end SignedTowerBehrend
