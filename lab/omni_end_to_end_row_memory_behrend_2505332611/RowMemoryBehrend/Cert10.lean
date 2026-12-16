import RowMemoryBehrend.CertCore
import RowMemoryBehrend.WitnessW
import RowMemoryBehrend.WitnessS

/-! # Pure-Kernel Ordinary-Node Certificate Shard 10: `[14150, 15565)` -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

namespace RowMemoryBehrend.Cert

theorem cert_ord_10 :
    checkRange 14150 15565 (checkOrdNode wTree sTree) = true := by decide

end RowMemoryBehrend.Cert
