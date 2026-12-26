import Upper23
import Lower23

open Lasserre3CyclicSOS Angle16.Anchor Angle16.Packed
set_option maxRecDepth 200000
set_option maxHeartbeats 80000000
set_option Elab.async false
namespace Kernel23


theorem gap : Angle16.Gap 23 94875586135 13750022385 10000000 69208495 :=
  ⟨upper_bound, lower_bound, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Kernel23

#print axioms Kernel23.lower_bound
#print axioms Kernel23.upper_bound
#print axioms Kernel23.gap
