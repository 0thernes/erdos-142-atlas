import Lasserre3PrimalData

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace Lasserre3CyclicSOS

theorem check_psd_2 : checkDiagDomPSDSlice 1000 rows13 rows13_2 mu13 = true := rfl
theorem check_psd_3 : checkDiagDomPSDSlice 1000 rows13 rows13_3 mu13 = true := rfl

end Lasserre3CyclicSOS
