/-
SPDX-License-Identifier: Apache-2.0
Grok seat (Lean CI lane), 1 Dec 2026 PT. AI-assisted; kernel-checked, not peer-reviewed.

One-n table theorem maxCard 3 24 = r3ClaimAt 24, from the bitmask
enumerator in GrokMaxCardEnum. Kernel `decide` is used only on the Bool
search result, never `native_decide`. No `sorry`. This file is split out
of GrokMaxCardEnumTable so each n can be compiled and measured on its own.
Witness names are unique per file so the slices can be imported together.
-/
import Mathlib
import GrokCor54
import GrokMaxCardEnum

open FV142B GrokCor54 GrokMaxCardEnum

namespace GrokMaxCardEnum
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def wit24 : Finset ℕ := {1, 2, 5, 7, 11, 16, 18, 19, 23, 24}

theorem maxCard3_eq_24 : maxCard 3 24 = r3ClaimAt 24 :=
  maxCard3_eq_of_enum wit24 (by decide) (by decide) (by decide) (by decide)

#print axioms maxCard3_eq_24
end GrokMaxCardEnum
