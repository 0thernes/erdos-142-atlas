-- SPDX-License-Identifier: Apache-2.0
import Fast
namespace MRST.Middle
theorem tested19 : allTests 19 = true := by
  rw [← fastAll_correct]
  native_decide
#print axioms tested19
end MRST.Middle
