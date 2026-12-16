import RowMemoryBehrend.CertCore
import RowMemoryBehrend.WitnessW
import RowMemoryBehrend.WitnessS

/-! # Pure-Kernel Ordinary-Node Certificate Shard 04: `[5660, 7075)` -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

namespace RowMemoryBehrend.Cert

theorem cert_ord_04 :
    checkRange 5660 7075 (checkOrdNode wTree sTree) = true := by decide

end RowMemoryBehrend.Cert
