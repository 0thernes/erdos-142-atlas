/-
SPDX-License-Identifier: Apache-2.0
Grok seat (Lean CI lane), 1 Dec 2026 PT. AI-assisted; kernel-checked, not peer-reviewed.

Combined table theorem maxCard 3 n = r3ClaimAt n for every n ≤ 24, importing
the per-n slices GrokMaxCardEnumTable16..24. Kernel `decide` lives in those
slices, never here, and never `native_decide`. No `sorry`.

Per-n slices were compiled separately on 1 December 2026 (US Pacific):
n=16 8.4 s / 7.22 GiB through n=24 99.7 s / 11.14 GiB (see
TABLE_SLICE_MEASUREMENTS.tsv). A single-process compile of n=16..24
together peaked at 12.0 GiB / 184.4 s. Loading this aggregator against
the nine oleans peaked at 7.06 GiB / 7.5 s. None of the slices is under
the ~5 GiB CI target, because a Mathlib load in this environment is
already about 7 GiB, so they stay out of the default grok-lean-mathlib
wave. Reproduce after the slices, against formal-conjectures + Mathlib,
with GrokCor54 and GrokMaxCardEnum on LEAN_PATH:

  lake env sh -c 'LEAN_PATH="$LEAN_PATH:work" lean -o work/GrokMaxCardEnumTable.olean work/GrokMaxCardEnumTable.lean'
-/
import Mathlib
import GrokCor54
import GrokMaxCardEnum
import GrokMaxCardEnumTable16
import GrokMaxCardEnumTable17
import GrokMaxCardEnumTable18
import GrokMaxCardEnumTable19
import GrokMaxCardEnumTable20
import GrokMaxCardEnumTable21
import GrokMaxCardEnumTable22
import GrokMaxCardEnumTable23
import GrokMaxCardEnumTable24

open FV142B GrokCor54 GrokMaxCardEnum

namespace GrokMaxCardEnum

theorem r3Claim_eq_maxCard_le_24 {n : ℕ} (hn : n ≤ 24) :
    maxCard 3 n = r3ClaimAt n := by
  have h15 : n ≤ 15 ∨ (16 ≤ n ∧ n ≤ 24) := by omega
  rcases h15 with h | ⟨h16, h24⟩
  · exact r3Claim_eq_maxCard_le_15 h
  · interval_cases n <;> first
    | exact maxCard3_eq_16
    | exact maxCard3_eq_17
    | exact maxCard3_eq_18
    | exact maxCard3_eq_19
    | exact maxCard3_eq_20
    | exact maxCard3_eq_21
    | exact maxCard3_eq_22
    | exact maxCard3_eq_23
    | exact maxCard3_eq_24

#print axioms r3Claim_eq_maxCard_le_24

end GrokMaxCardEnum
