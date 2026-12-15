import SignedTowerBehrend.WitnessData

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SignedTowerBehrend

theorem cert_inact_f_4 : checkAllPow2 9 2048 (checkInactGridPred false) = true := by decide
theorem cert_inact_f_5 : checkAllPow2 9 2560 (checkInactGridPred false) = true := by decide
theorem cert_inact_f_6 : checkAllPow2 9 3072 (checkInactGridPred false) = true := by decide
theorem cert_inact_f_7 : checkAllPow2 9 3584 (checkInactGridPred false) = true := by decide

end SignedTowerBehrend
