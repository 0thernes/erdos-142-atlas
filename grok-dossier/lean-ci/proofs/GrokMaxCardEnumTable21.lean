/-
SPDX-License-Identifier: Apache-2.0
Grok seat (Lean CI lane), 1 Dec 2026 PT. AI-assisted; kernel-checked, not peer-reviewed.

One-n table theorem maxCard 3 21 = r3ClaimAt 21, from the bitmask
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

def wit21 : Finset ℕ := {1, 2, 4, 5, 12, 14, 15, 17, 21}

theorem maxCard3_eq_21 : maxCard 3 21 = r3ClaimAt 21 :=
  maxCard3_eq_of_enum wit21 (by decide) (by decide) (by decide) (by decide)

#print axioms maxCard3_eq_21
end GrokMaxCardEnum
