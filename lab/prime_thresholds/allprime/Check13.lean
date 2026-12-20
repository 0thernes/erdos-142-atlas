-- SPDX-License-Identifier: Apache-2.0
import Fast
namespace MRST.Middle
theorem tested13 : allTests 13 = true := by
  rw [← fastAll_correct]
  native_decide
#print axioms tested13
end MRST.Middle
