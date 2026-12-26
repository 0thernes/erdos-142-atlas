import Preflight23
import Digits23
import Dominance23

open Lasserre3CyclicSOS Angle16 Angle16.Packed
set_option maxRecDepth 200000
set_option maxHeartbeats 80000000
set_option Elab.async false
namespace Kernel23


theorem lower_bound : ∃ μ, CyclicLasserrePos 23 2 10000000 μ ∧
    sumList (List.range 23) (fun x => μ (1 <<< x)) = 69208495 :=
  Angle16.Packed.lower 23 277 10000000 69208495 tree rs checked treeok digits dominance

end Kernel23
