import Preflight29
import Digits29
import Dominance29

open Lasserre3CyclicSOS Angle16 Angle16.Packed
set_option maxRecDepth 200000
set_option maxHeartbeats 80000000
set_option Elab.async false
namespace Kernel29


theorem lower_bound : ∃ μ, CyclicLasserrePos 29 2 10000000 μ ∧
    sumList (List.range 29) (fun x => μ (1 <<< x)) = 84286180 :=
  Angle16.Packed.lower 29 436 10000000 84286180 tree rs checked treeok digits dominance

end Kernel29
