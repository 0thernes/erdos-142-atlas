import SignedTowerBehrend.WitnessData

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SignedTowerBehrend

theorem cert_inact_t_5 : checkAllPow2 9 2560 (checkInactGridPred true) = true := by decide
theorem cert_inact_t_6 : checkAllPow2 9 3072 (checkInactGridPred true) = true := by decide
theorem cert_inact_t_7 : checkAllPow2 9 3584 (checkInactGridPred true) = true := by decide
theorem cert_inact_t_8 : checkAllPow2 9 4096 (checkInactGridPred true) = true := by decide

end SignedTowerBehrend
