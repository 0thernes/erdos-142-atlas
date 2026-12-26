import Kernel29
import Squares29

/-! Negative controls in the kernel, using the same operations as the certificate. -/
open Lasserre3CyclicSOS Angle16.Anchor Angle16.Packed
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 80000000
set_option Elab.async false
namespace Kernel29.Controls

theorem wrongForward : validRow 436 { r0 with forward := r0.forward + 1 } = false := by
  decide +kernel
theorem wrongReverse : validRow 436 { r0 with reverse := r0.reverse + 1 } = false := by
  decide +kernel
theorem wrongTotal : validRow 436 { r0 with total := r0.total + 1 } = false := by
  decide +kernel
theorem missingProduct : checkRow 29 inv reps W cs { g0 with trace := [] } = false := by
  decide +kernel
theorem wrongOrbitSum : checkRow 29 inv reps W cs { g0 with totals := [] } = false := by
  decide +kernel
theorem brokenCycle : cycles 29 inv 7 { g1 with more := [] } = false := by
  decide +kernel
theorem tooSmall : targets 29 reps 146822797540 17499266953 bs = false := by
  decide +kernel
theorem wrongObjective : headInfo 29 436 10000000 84286181 tree rs = false := by
  decide +kernel

end Kernel29.Controls
