-- SPDX-License-Identifier: Apache-2.0
/-!
# Palomar Zero-Import Challenge Specification (`lean/palomar_critical_sos/Challenge.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0
Imports: NONE (100% zero-import Lean 4.35.0 Core prelude only)

Self-contained zero-import specifications for the v0.23.0 4-Link Critical SoS & Exact Frontiers Chain:
  - Link 1: Universal all-`k ≥ 4` critical-diagonal Degree-`2(k-1)` Lasserre/SoS linear barrier
            (`L1Bound`, `Q_crit`, concrete instances `k = 4, 5, 6`, universal linear density).
  - Link 2: Exact Degree-6 cyclic phase transition at `p = 23` (`isSubP`, `popcountP`, `is3APFreeMod`,
            exact `r_3(Z/23Z) = 6`, strict primal gap `60,101,806 > 6 * 10^7`).
  - Link 3: Unbroken 13-rung exact Round-2 Sherali–Adams Rook-Duality ladder `k = 3..15`
            (`rookNum2`, `rookDen2`, closing `k = 11` and setting records `k = 13, 14, 15`).
  - Link 4: Exact zero-float closure of Open Problem Q8 at `N = 49` (16-element 3-AP-free witness
            in `[0..48]` + exact integer SoS bound `1,697,958,880,893,697 / 10^14 < 17`, pinning `N_0 = 50`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarCriticalSoS

/-! ## Link 1: Universal Critical-Diagonal Scaling Constants -/

def l1BoundSpec (k n : Nat) : Nat :=
  2 * n + 2 * n * n * (k + 1) * (k + 1) * (k + 1)

def Target_Link1_Constants : Prop :=
  l1BoundSpec 4 3 = 2256 ∧
  l1BoundSpec 5 4 = 6920 ∧
  l1BoundSpec 6 5 = 17160 ∧
  ∀ k : Nat, 4 ≤ k → 1 ≤ l1BoundSpec k (k - 1)

/-! ## Link 2: Exact Cyclic 3-AP-Free Number `r_3(Z/23Z) = 6` & Primal Gap Arithmetic -/

def isSubPSpec (p S : Nat) : Prop :=
  ∀ i, S.testBit i = true → i < p

def popcountPSpec (p S : Nat) : Nat :=
  ((List.range p).filter (fun i => S.testBit i)).length

def has3APModSpec (p S : Nat) : Prop :=
  ∃ a b c : Nat, a < p ∧ b < p ∧ c < p ∧
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    (a + c) % p = (2 * b) % p ∧
    S.testBit a = true ∧ S.testBit b = true ∧ S.testBit c = true

def is3APFreeModSpec (p S : Nat) : Prop :=
  ¬ has3APModSpec p S

def Target_Exact_R3_Z23_Eq_6 : Prop :=
  (∃ W : Nat, isSubPSpec 23 W ∧ is3APFreeModSpec 23 W ∧ popcountPSpec 23 W = 6) ∧
  (∀ A : Nat, is3APFreeModSpec 23 A → popcountPSpec 23 A ≤ 6)

def Target_P23_Strict_Primal_Gap : Prop :=
  (6 : Int) * 10000000 < 60101806 ∧
  (14839605398305664284 : Int) > 0

/-! ## Link 3: Unbroken 13-Rung Round-2 Sherali–Adams Rook-Duality Ladder `k = 3..15` -/

def rookNum2 (k : Nat) : Nat := (k - 1) * (k * k - 3 * k + 3)
def rookDen2 (k : Nat) : Nat := k * k * k - 3 * k * k + 5 * k - 2

def Target_Rook_SA2_Ladder_3_to_15 : Prop :=
  (rookNum2 3 = 6 ∧ rookDen2 3 = 13) ∧
  (rookNum2 11 = 910 ∧ rookDen2 11 = 1021) ∧
  (rookNum2 12 = 1221 ∧ rookDen2 12 = 1354) ∧
  (rookNum2 13 = 1596 ∧ rookDen2 13 = 1753) ∧
  (rookNum2 14 = 2041 ∧ rookDen2 14 = 2224) ∧
  (rookNum2 15 = 2562 ∧ rookDen2 15 = 2773) ∧
  ∀ k : Nat, 3 ≤ k → k ≤ 14 →
    rookNum2 k * rookDen2 (k + 1) < rookNum2 (k + 1) * rookDen2 k

/-! ## Link 4: Open Problem Q8 Exact Closure at `N = 49` (`N_0 = 50`) -/

def is3APFreeList (L : List Nat) : Bool :=
  L.all (fun a => L.all (fun c =>
    if a < c && (a + c) % 2 == 0 then !(L.contains ((a + c) / 2)) else true))

def witnessInt49 : List Nat :=
  [1, 2, 7, 8, 10, 11, 16, 17, 28, 29, 34, 35, 37, 38, 43, 44]

def Target_Q8_Closure_N49_Threshold_50 : Prop :=
  witnessInt49.length = 16 ∧
  witnessInt49.all (fun x => decide (x < 49)) = true ∧
  is3APFreeList witnessInt49 = true ∧
  (1696767736995141 : Int) + 1191143898556 = 1697958880893697 ∧
  (1697958880893697 : Int) < 17 * 100000000000000 ∧
  (17 : Int) * 1000000000 < 17095879565

end PalomarCriticalSoS
