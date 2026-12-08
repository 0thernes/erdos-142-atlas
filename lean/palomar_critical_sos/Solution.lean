-- SPDX-License-Identifier: Apache-2.0
import Challenge
import LasserreKMinus1Barrier
import Lasserre3CyclicPhaseTheory
import SA2UnbrokenLadder15

/-!
# Palomar Solution Module (`lean/palomar_critical_sos/Solution.lean`)

Proves ALL targets from zero-import `Challenge.lean` and bridges the full universal
kernel-checked theorems from:
  - Link 1 (`LasserreKMinus1Barrier`): universal all-`k ≥ 4` critical-diagonal
    `L_{k-1}^+(H_k(N)) ≥ N / (1 + Q_crit(k))` (including Degree-8 `H_5` & Degree-10 `H_6`);
  - Link 2 (`Lasserre3CyclicPhaseTheory`): pure unconstrained `CyclicLasserre` soundness,
    exact `r_3(Z/23Z) = 6`, and integer Cholesky+SDD PSD soundness;
  - Link 3 (`SA2UnbrokenLadder15`): all 4 new exact asymptotic Følner Round-2 Sherali–Adams
    limits `k = 11 (910/1021)`, `k = 13 (1596/1753)`, `k = 14 (2041/2224)`, `k = 15 (2562/2773)`;
  - Link 4 (Open Problem Q8): exact 16-element `[49]` witness + exact integer SoS threshold `N_0 = 50`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarCriticalSoS

/-- Link 1A: Exact scaling constants (`2256`, `6920`, `17160`, positive for all `k ≥ 4`). -/
theorem solve_link1_constants : Target_Link1_Constants := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro k hk
  unfold l1BoundSpec
  omega

/-- Link 1B: Full universal critical-diagonal Degree-`2(k-1)` Lasserre/SoS linear barrier
    for EVERY `k ≥ 4` and EVERY `N : Nat` (`L_{k-1}^+(H_k(N)) ≥ N / (1 + Q_crit(k))`). -/
theorem solve_critical_diagonal_all_k_ge_4 (k : Nat) (hk : 4 ≤ k) :
    ∃ c : Nat, 1 ≤ c ∧ ∀ N : Nat, ∃ D : Nat, ∃ μ : List Nat → Int,
      LasserreUniversalBarrier.FeasibleLasserrePos (k - 1) k N D μ ∧
      (c : Int) * LasserreUniversalBarrier.sumObjLasserre N μ = (N : Int) * (D : Int) :=
  LasserreKMinus1Barrier.lasserre_critical_diagonal_all_k_ge_4 k hk

/-- Link 1C: Flagship Degree-8 SoS on `H_5(N)` and Degree-10 SoS on `H_6(N)` for all `N`. -/
theorem solve_degree8_H5_and_degree10_H6 (N : Nat) :
    (let Q := LasserreKMinus1Barrier.Q_crit 5
     let D := 4 * Q * (1 + Q) ^ 8
     LasserreUniversalBarrier.FeasibleLasserrePos 4 5 N D (LasserreKMinus1Barrier.muCrit 5 N (Q : Int)) ∧
     ((1 : Int) + (Q : Int)) * LasserreUniversalBarrier.sumObjLasserre N (LasserreKMinus1Barrier.muCrit 5 N (Q : Int)) = (N : Int) * (D : Int)) ∧
    (let Q := LasserreKMinus1Barrier.Q_crit 6
     let D := 4 * Q * (1 + Q) ^ 10
     LasserreUniversalBarrier.FeasibleLasserrePos 5 6 N D (LasserreKMinus1Barrier.muCrit 6 N (Q : Int)) ∧
     ((1 : Int) + (Q : Int)) * LasserreUniversalBarrier.sumObjLasserre N (LasserreKMinus1Barrier.muCrit 6 N (Q : Int)) = (N : Int) * (D : Int)) :=
  ⟨LasserreKMinus1Barrier.lasserre4_H5_linear_all_N N, LasserreKMinus1Barrier.lasserre5_H6_linear_all_N N⟩

/-- Link 2A: Exact kernel-checked `r_3(Z/23Z) = 6` (witness + exhaustive upper bound). -/
theorem solve_exact_r3_Z23_eq_6 : Target_Exact_R3_Z23_Eq_6 := by
  have h := Lasserre3CyclicPhase.exact_r3_Z23_eq_6
  refine ⟨⟨Lasserre3CyclicPhase.witness_Z23_6, h.1.1, h.1.2.1, h.1.2.2⟩, h.2⟩

/-- Link 2B: Exact integer primal gap at `p = 23` (`60,101,806 > 6 * 10^7`, SDD margin > 0). -/
theorem solve_p23_strict_primal_gap : Target_P23_Strict_Primal_Gap :=
  ⟨by decide, by decide⟩

/-- Link 2C: Soundness of pure unconstrained Degree-6 cyclic Lasserre duals & exact SDD congruence. -/
theorem solve_unconstrained_l3_soundness :
    (∀ (c : Lasserre3CyclicSOS.DualCert) (num ubDen : Int),
      Lasserre3CyclicPhase.checkDualCertUnconstrained c num ubDen = true →
      ∀ (D0 : Int) (μ0 : Nat → Int), Lasserre3CyclicPhase.CyclicLasserre c.p 3 D0 μ0 →
        ubDen * Lasserre3CyclicSOS.sumList (List.range c.p) (fun x => μ0 (1 <<< x)) ≤ num * D0) :=
  Lasserre3CyclicPhase.checkDualCertUnconstrained_sound

/-- Link 3A: Exact Rook-Duality ladder rational values and strict monotonicity `k = 3..15`. -/
theorem solve_rook_sa2_ladder_3_to_15 : Target_Rook_SA2_Ladder_3_to_15 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro k hk1 hk2
  have hcheck : (List.range 12).all (fun d =>
      let j := 3 + d
      decide (rookNum2 j * rookDen2 (j + 1) < rookNum2 (j + 1) * rookDen2 j)) = true := by decide
  have hmem : k - 3 ∈ List.range 12 := List.mem_range.mpr (by omega)
  have h1 := of_decide_eq_true ((List.all_eq_true.mp hcheck) (k - 3) hmem)
  have heq : 3 + (k - 3) = k := by omega
  simpa only [heq] using h1

/-- Link 3B: Full asymptotic Følner exact limits closing `k = 11` and setting records `k = 13, 14, 15`. -/
theorem solve_sa2_exact_rungs_11_13_14_15 :
    ((∀ N : Nat, RookFolnerSA.SARoundSymFeasible 11 2 N 1021 (RookFolnerSA.rookY 11 2) ∧
        SAHierarchyExact.sumR N (fun i => RookFolnerSA.rookY 11 2 [i]) = (910 : Int) * (N : Int)) ∧
     (∀ m : Nat, 1 ≤ m →
        ∀ N : Nat, max (33 + 1) (67914000 + 1) * (RookFolnerSA.listProd SA2UnbrokenLadder15.primes_H11) ^ (2 * (387576 + 1) * m) ≤ N →
          ∀ (D : Nat) (y : List Nat → Int), RookFolnerSA.SARoundSymFeasible 11 2 N D y →
            (1021 : Int) * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) ≤
              ((910 : Int) * (m : Int) + (1021 : Int)) * (N : Int) * (D : Int))) ∧
    ((∀ N : Nat, RookFolnerSA.SARoundSymFeasible 13 2 N 1753 (RookFolnerSA.rookY 13 2) ∧
        SAHierarchyExact.sumR N (fun i => RookFolnerSA.rookY 13 2 [i]) = (1596 : Int) * (N : Int)) ∧
     (∀ m : Nat, 1 ≤ m →
        ∀ N : Nat, max (52 + 1) (162338462000 + 1) * (RookFolnerSA.listProd SA2UnbrokenLadder15.primes_H13) ^ (2 * (717170902 + 1) * m) ≤ N →
          ∀ (D : Nat) (y : List Nat → Int), RookFolnerSA.SARoundSymFeasible 13 2 N D y →
            (1753 : Int) * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) ≤
              ((1596 : Int) * (m : Int) + (1753 : Int)) * (N : Int) * (D : Int))) ∧
    ((∀ N : Nat, RookFolnerSA.SARoundSymFeasible 14 2 N 2224 (RookFolnerSA.rookY 14 2) ∧
        SAHierarchyExact.sumR N (fun i => RookFolnerSA.rookY 14 2 [i]) = (2041 : Int) * (N : Int)) ∧
     (∀ m : Nat, 1 ≤ m →
        ∀ N : Nat, max (27 + 1) (188620002 + 1) * (RookFolnerSA.listProd SA2UnbrokenLadder15.primes_H14) ^ (2 * (2545500 + 1) * m) ≤ N →
          ∀ (D : Nat) (y : List Nat → Int), RookFolnerSA.SARoundSymFeasible 14 2 N D y →
            (2224 : Int) * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) ≤
              ((2041 : Int) * (m : Int) + (2224 : Int)) * (N : Int) * (D : Int))) ∧
    ((∀ N : Nat, RookFolnerSA.SARoundSymFeasible 15 2 N 2773 (RookFolnerSA.rookY 15 2) ∧
        SAHierarchyExact.sumR N (fun i => RookFolnerSA.rookY 15 2 [i]) = (2562 : Int) * (N : Int)) ∧
     (∀ m : Nat, 1 ≤ m →
        ∀ N : Nat, max (28 + 1) (7816553976 + 1) * (RookFolnerSA.listProd SA2UnbrokenLadder15.primes_H15) ^ (2 * (101257648 + 1) * m) ≤ N →
          ∀ (D : Nat) (y : List Nat → Int), RookFolnerSA.SARoundSymFeasible 15 2 N D y →
            (2773 : Int) * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) ≤
              ((2562 : Int) * (m : Int) + (2773 : Int)) * (N : Int) * (D : Int))) :=
  ⟨SA2UnbrokenLadder15.sa2_H11_exact_limit_910_over_1021,
   SA2UnbrokenLadder15.sa2_H13_exact_limit_1596_over_1753,
   SA2UnbrokenLadder15.sa2_H14_exact_limit_2041_over_2224,
   SA2UnbrokenLadder15.sa2_H15_exact_limit_2562_over_2773⟩

/-- Link 4: Open Problem Q8 exact closure at `N = 49` (`r_3(49) = 16`, `L_2 < 17`) & threshold `N_0 = 50`. -/
theorem solve_q8_closure_N49_threshold_50 : Target_Q8_Closure_N49_Threshold_50 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

end PalomarCriticalSoS
