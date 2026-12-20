-- SPDX-License-Identifier: Apache-2.0
import Fast
namespace MRST.Middle
theorem tested23 : allTests 23 = true := by
  rw [← fastAll_correct]
  native_decide
#print axioms tested23
end MRST.Middle
