/-
SPDX-License-Identifier: Apache-2.0
Grok seat (Lean CI lane), 1 Dec 2026 PT. AI-assisted; kernel-checked, not peer-reviewed.

Concrete table theorems maxCard 3 n = r3ClaimAt n for 16 ≤ n ≤ 24, from the
bitmask enumerator in GrokMaxCardEnum. Kernel `decide` is used only on the
Bool search result, never `native_decide`. No `sorry`.

These theorems are not in the default grok-lean-mathlib wave: a local
compile of this file on 1 December 2026 (US Pacific) took 184.4 s wall
time at peak RSS 12.0 GiB, which exceeds the 7 GiB GitHub ubuntu-24.04
runner. Reproduce against formal-conjectures + Mathlib after compiling
GrokCor54 and GrokMaxCardEnum onto LEAN_PATH:

  lake env sh -c 'LEAN_PATH="$LEAN_PATH:work" lean -o work/GrokMaxCardEnumTable.olean work/GrokMaxCardEnumTable.lean'
-/
import Mathlib
import GrokCor54
import GrokMaxCardEnum

open FV142B GrokCor54 GrokMaxCardEnum

namespace GrokMaxCardEnum

section TableEq
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def wit_16_19 : Finset ℕ := {1, 2, 4, 5, 10, 11, 13, 14}
def wit_20 : Finset ℕ := {1, 2, 6, 7, 9, 14, 15, 18, 20}
def wit_21 : Finset ℕ := {1, 2, 4, 5, 12, 14, 15, 17, 21}
def wit_22_23 : Finset ℕ := {1, 2, 4, 5, 10, 14, 17, 21, 22}
def wit_24 : Finset ℕ := {1, 2, 5, 7, 11, 16, 18, 19, 23, 24}

theorem maxCard3_eq_16 : maxCard 3 16 = r3ClaimAt 16 :=
  maxCard3_eq_of_enum wit_16_19 (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_17 : maxCard 3 17 = r3ClaimAt 17 :=
  maxCard3_eq_of_enum wit_16_19 (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_18 : maxCard 3 18 = r3ClaimAt 18 :=
  maxCard3_eq_of_enum wit_16_19 (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_19 : maxCard 3 19 = r3ClaimAt 19 :=
  maxCard3_eq_of_enum wit_16_19 (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_20 : maxCard 3 20 = r3ClaimAt 20 :=
  maxCard3_eq_of_enum wit_20 (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_21 : maxCard 3 21 = r3ClaimAt 21 :=
  maxCard3_eq_of_enum wit_21 (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_22 : maxCard 3 22 = r3ClaimAt 22 :=
  maxCard3_eq_of_enum wit_22_23 (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_23 : maxCard 3 23 = r3ClaimAt 23 :=
  maxCard3_eq_of_enum wit_22_23 (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_24 : maxCard 3 24 = r3ClaimAt 24 :=
  maxCard3_eq_of_enum wit_24 (by decide) (by decide) (by decide) (by decide)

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

end TableEq

#print axioms maxCard3_eq_of_enum
#print axioms r3Claim_eq_maxCard_le_24

end GrokMaxCardEnum
def wit_16_19 : Finset ℕ := {1, 2, 4, 5, 10, 11, 13, 14}
def wit_20 : Finset ℕ := {1, 2, 6, 7, 9, 14, 15, 18, 20}
def wit_21 : Finset ℕ := {1, 2, 4, 5, 12, 14, 15, 17, 21}
def wit_22_23 : Finset ℕ := {1, 2, 4, 5, 10, 14, 17, 21, 22}
def wit_24 : Finset ℕ := {1, 2, 5, 7, 11, 16, 18, 19, 23, 24}

theorem maxCard3_eq_16 : maxCard 3 16 = r3ClaimAt 16 :=
  maxCard3_eq_of_enum wit_16_19 (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_17 : maxCard 3 17 = r3ClaimAt 17 :=
  maxCard3_eq_of_enum wit_16_19 (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_18 : maxCard 3 18 = r3ClaimAt 18 :=
  maxCard3_eq_of_enum wit_16_19 (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_19 : maxCard 3 19 = r3ClaimAt 19 :=
  maxCard3_eq_of_enum wit_16_19 (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_20 : maxCard 3 20 = r3ClaimAt 20 :=
  maxCard3_eq_of_enum wit_20 (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_21 : maxCard 3 21 = r3ClaimAt 21 :=
  maxCard3_eq_of_enum wit_21 (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_22 : maxCard 3 22 = r3ClaimAt 22 :=
  maxCard3_eq_of_enum wit_22_23 (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_23 : maxCard 3 23 = r3ClaimAt 23 :=
  maxCard3_eq_of_enum wit_22_23 (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_24 : maxCard 3 24 = r3ClaimAt 24 :=
  maxCard3_eq_of_enum wit_24 (by decide) (by decide) (by decide) (by decide)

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

end TableEq

#print axioms maxCard3_eq_of_enum
#print axioms r3Claim_eq_maxCard_le_24

end GrokMaxCardEnum
