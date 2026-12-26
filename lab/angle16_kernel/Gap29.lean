import Upper29
import Lower29

open Lasserre3CyclicSOS Angle16.Anchor Angle16.Packed
set_option maxRecDepth 200000
set_option maxHeartbeats 80000000
set_option Elab.async false
namespace Kernel29


theorem gap : Angle16.Gap 29 146822797541 17499266953 10000000 84286180 :=
  ⟨upper_bound, lower_bound, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Kernel29

#print axioms Kernel29.lower_bound
#print axioms Kernel29.upper_bound
#print axioms Kernel29.gap
