-- SPDX-License-Identifier: Apache-2.0
import AvoiderEnforcerK4N16Table0
import AvoiderEnforcerK4N16Table1

set_option autoImplicit false
set_option maxRecDepth 200000

namespace AvoiderEnforcer

/-- Balanced binary search tree of all 50357 canonical `N = 16, k = 4` DAG states. -/
def ae16Tree : AETree16 :=
  .node 25178 2191072358 AvoiderEnforcerK4N16Table0Tree AvoiderEnforcerK4N16Table1Tree

end AvoiderEnforcer
