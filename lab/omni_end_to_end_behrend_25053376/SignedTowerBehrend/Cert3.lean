import SignedTowerBehrend.WitnessData

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SignedTowerBehrend

theorem cert_inact_t_1 : checkAllPow2 9 512 (checkInactGridPred true) = true := by decide
theorem cert_inact_t_2 : checkAllPow2 9 1024 (checkInactGridPred true) = true := by decide
theorem cert_inact_t_3 : checkAllPow2 9 1536 (checkInactGridPred true) = true := by decide
theorem cert_inact_t_4 : checkAllPow2 9 2048 (checkInactGridPred true) = true := by decide

end SignedTowerBehrend
