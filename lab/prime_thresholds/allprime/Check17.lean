-- SPDX-License-Identifier: Apache-2.0
import Fast
namespace MRST.Middle
theorem tested17 : allTests 17 = true := by
  rw [← fastAll_correct]
  native_decide
#print axioms tested17
end MRST.Middle
