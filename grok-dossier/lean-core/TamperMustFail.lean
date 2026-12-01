/- SPDX-License-Identifier: Apache-2.0
Negative test for GrokFinite: a false value must be rejected by the kernel (r₃(9) = 5, not 6). -/
import GrokFinite
theorem tamper : GrokFinite.rk 3 9 = 6 := by decide +kernel
