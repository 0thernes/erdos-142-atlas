import Kernel23
import Squares23

/-! Negative controls in the kernel, using the same operations as the certificate. -/
open Lasserre3CyclicSOS Angle16.Anchor Angle16.Packed
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 80000000
set_option Elab.async false
namespace Kernel23.Controls

theorem wrongForward : validRow 277 { r0 with forward := r0.forward + 1 } = false := by
  decide +kernel
theorem wrongReverse : validRow 277 { r0 with reverse := r0.reverse + 1 } = false := by
  decide +kernel
theorem wrongTotal : validRow 277 { r0 with total := r0.total + 1 } = false := by
  decide +kernel
theorem missingProduct : checkRow 23 inv reps W cs { g0 with trace := [] } = false := by
  decide +kernel
theorem wrongOrbitSum : checkRow 23 inv reps W cs { g0 with totals := [] } = false := by
  decide +kernel
theorem brokenCycle : cycles 23 inv 2 { g1 with more := [] } = false := by
  decide +kernel
theorem tooSmall : targets 23 reps 94875586134 13750022385 bs = false := by
  decide +kernel
theorem wrongObjective : headInfo 23 277 10000000 69208496 tree rs = false := by
  decide +kernel

end Kernel23.Controls
