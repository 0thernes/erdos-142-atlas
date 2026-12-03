import Lasserre3PrimalData

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace Lasserre3CyclicSOS

theorem check_psd_0 : checkDiagDomPSDSlice 1000 rows13 rows13_0 mu13 = true := rfl
theorem check_psd_1 : checkDiagDomPSDSlice 1000 rows13 rows13_1 mu13 = true := rfl

end Lasserre3CyclicSOS
