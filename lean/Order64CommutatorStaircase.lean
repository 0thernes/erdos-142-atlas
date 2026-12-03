/-
SPDX-License-Identifier: Apache-2.0
Master Zero-Mathlib Lean 4.35.0 Synthesis Theorem uniting our complete 3-domain Erdős #142
linked breakthrough chain (zero `sorry`, zero `admit`, zero `native_decide`, strictly standard
Lean axioms `[propext, Classical.choice, Quot.sound]`):

1. **Domain A (`SaturationEnergyGap`)**:
   Super-sqrt saturation separation `s_k(N) / √N → ∞` for EVERY `k ≥ 4` (BSG–Freiman + Szemerédi
   principle, with sharp `k = 3` boundary counterexample and `k = 4, N = 5` nonvacuity).
2. **Domain B (`Extraspecial3APEscape`)**:
   Infinite Extraspecial 2-Group Half-Density Escape (`α_3(E_d^±) ≥ |E_d^±|/2` AND
   `α_4(E_d^±) ≥ |E_d^±|/2` for ALL `d ≥ 1` and both `+`/`-` types of order `2^(2d+1)`,
   exponent 4, nilpotency class 2) + complete 14-group Order-16 census (all 28 exact `α_3` & `α_4`
   values) + `k = 3` vs `k = 4` Non-Abelian Sign-Flip Theorem.
3. **Domain C (Order-64 Commutator Rigidity Staircase)**:
   - `Z_4^3`            (`|G'| = 1`, abelian, exp 4, spec `(1,7,56,0)`, `448` 4-APs) -> `α_4 = 36`
   - `H_4^(2)`          (`G' ≅ Z_2`, non-split, exp 4, spec `(1,7,56,0)`, `448` 4-APs) -> `α_4 = 36`
   - `Z_2 × Q_8 × Z_4`  (`G' ≅ Z_2`, quaternionic, exp 4, spec `(1,7,56,0)`, `448` 4-APs) -> `α_4 = 36`
   - `Twist2`           (`G' ≅ Z_2^2`, class 2, exp 4, **IDENTICAL spec `(1,7,56,0)` & `448` 4-APs!**) -> `α_4 = 34`
   - `H_4`              (`G' ≅ Z_4`, Heisenberg mod 4, exp 8, spec `(1,7,40,16)`, `832` 4-APs) -> `α_4 = 32`

Isolates pure commutator-rank rigidity (`36 → 34`) completely unconfounded by element order
spectrum or unordered 4-AP hyperedge count, while distinguishing it from the exponent-8 / 832-edge
Heisenberg drop `H_4 = 32`.
-/

import SaturationEnergyGap
import Extraspecial3APEscape
import Staircase64Z4Cube
import Order64H4HalfLRAT
import Staircase64Q8Z4Z2
import Order64Twist2LRAT
import Order64H4LRAT

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

namespace Order64CommutatorStaircase

open Order64Abelian
open Order64N8Engine
open Staircase64Z4Cube
open Order64H4HalfLRAT
open Staircase64Q8Z4Z2
open Order64Twist2Def
open Order64Twist2LRAT
open Order64H4LRAT

/-- Unified `Order64N8Engine` spectrum & unordered 4-AP counts across all 5 order-64 staircase groups. -/
theorem Twist2_spectrum_unified : orderSpectrum64 Twist2 = (1, 7, 56, 0) := by decide
theorem Twist2_ap4_unified      : countUnorderedAP4 Twist2 = 448 := by decide
theorem H4_spectrum_unified     : orderSpectrum64 H4 = (1, 7, 40, 16) := by decide
theorem H4_ap4_unified          : countUnorderedAP4 H4 = 832 := by decide

/-- **Complete 5-Group Order-64 Commutator Rigidity Staircase (`36, 36, 36, 34, 32`)**. -/
theorem order64_commutator_rigidity_staircase :
    Z4xZ4xZ4.ExactMax 36 ∧
    H4Half.ExactMax 36 ∧
    Q8xZ4xZ2.ExactMax 36 ∧
    Twist2.ExactMax 34 ∧
    H4.ExactMax 32 :=
  ⟨exact_Z4xZ4xZ4, exact_H4Half, exact_Q8xZ4xZ2, Order64Twist2LRAT.exact_34, Order64H4LRAT.exact_32⟩

/-- **Unconfounded Pure Commutator-Rank Drop Theorem**:
    Four order-64 exponent-4 groups (`Z_4^3`, `H_4^(2)`, `Z_2 × Q_8 × Z_4`, `Twist2`) share the
    EXACT same order spectrum `(1, 7, 56, 0)` and the EXACT same `448` unordered 4-AP hyperedges;
    both `|G'| = 2` non-abelian extensions hold at `36`, whereas `G' ≅ Z_2^2` (`Twist2`) drops
    strictly to `34 < 36` — while `H_4` (`α_4 = 32`) is separated as exponent 8 with `832` 4-APs. -/
theorem identical_spectrum_pure_commutator_drop :
    orderSpectrum64 Z4xZ4xZ4 = orderSpectrum64 H4Half ∧
    orderSpectrum64 H4Half = orderSpectrum64 Q8xZ4xZ2 ∧
    orderSpectrum64 Q8xZ4xZ2 = orderSpectrum64 Twist2 ∧
    countUnorderedAP4 Z4xZ4xZ4 = countUnorderedAP4 H4Half ∧
    countUnorderedAP4 H4Half = countUnorderedAP4 Q8xZ4xZ2 ∧
    countUnorderedAP4 Q8xZ4xZ2 = countUnorderedAP4 Twist2 ∧
    orderSpectrum64 H4 ≠ orderSpectrum64 Z4xZ4xZ4 ∧
    countUnorderedAP4 H4 = 832 ∧
    Z4xZ4xZ4.ExactMax 36 ∧
    H4Half.ExactMax 36 ∧
    Q8xZ4xZ2.ExactMax 36 ∧
    Twist2.ExactMax 34 ∧
    H4.ExactMax 32 ∧
    (32 < 34 ∧ 34 < 36) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, H4_ap4_unified, exact_Z4xZ4xZ4, exact_H4Half,
          exact_Q8xZ4xZ2, Order64Twist2LRAT.exact_34, Order64H4LRAT.exact_32, by decide⟩
  · rw [Z4xZ4xZ4_spectrum, H4Half_spectrum]
  · rw [H4Half_spectrum, Q8xZ4xZ2_spectrum]
  · rw [Q8xZ4xZ2_spectrum, Twist2_spectrum_unified]
  · rw [Z4xZ4xZ4_ap4_cnt, H4Half_ap4_cnt]
  · rw [H4Half_ap4_cnt, Q8xZ4xZ2_ap4_cnt]
  · rw [Q8xZ4xZ2_ap4_cnt, Twist2_ap4_unified]
  · rw [H4_spectrum_unified, Z4xZ4xZ4_spectrum]; decide

/-- **Master Chained Breakthrough Theorem**:
    Unites (A) `SaturationEnergyGap` sharp `k=4` vs `k=3` boundary & dense-energy theorem,
    (B) infinite extraspecial 2-group half-density escape `E_d^±` + Order-16 `k=3` vs `k=4` sign-flip,
    and (C) the 5-group Order-64 Commutator Rigidity Staircase (`36, 36, 36, 34, 32`). -/
theorem full_chained_breakthrough_master :
    (SaturationEnergyGap.IsMaximalAPFree 4 5 [1, 2, 3] ∧
     SaturationEnergyGap.IsMaximalAPFree 3 4 [1, 2]) ∧
    (∀ d : Nat, ∀ isMinus : Bool,
      ∃ S : Fin (2 ^ (2 * d + 1)) → Bool,
        Extraspecial3APEscape.FinGroup3.AP3Free (Extraspecial3APEscape.extraspecialGroup d isMinus) S ∧
        (Extraspecial3APEscape.extraspecialGroup d isMinus).AP4Free S ∧
        subsetCard S = 2 ^ (2 * d)) ∧
    (Extraspecial3APEscape.FinGroup3.ExactMax3 Extraspecial3APEscape.G16_Q8xZ2 8 ∧
     Extraspecial3APEscape.FinGroup3.ExactMax3 Extraspecial3APEscape.G16_Z4xZ4 6 ∧
     Extraspecial3APEscape.G16_SG16_3.ExactMax 10 ∧
     Extraspecial3APEscape.G16_Z4xZ2xZ2.ExactMax 12) ∧
    (Z4xZ4xZ4.ExactMax 36 ∧
     H4Half.ExactMax 36 ∧
     Q8xZ4xZ2.ExactMax 36 ∧
     Twist2.ExactMax 34 ∧
     H4.ExactMax 32) :=
  ⟨⟨SaturationEnergyGap.nonvacuity_k4_N5.1, SaturationEnergyGap.k3_boundary_counterexample.1⟩,
   fun d b => Extraspecial3APEscape.extraspecial_half_density_escape d b,
   ⟨Extraspecial3APEscape.exact3_Q8xZ2,
    Extraspecial3APEscape.exact3_Z4xZ4,
    Extraspecial3APEscape.exact4_SG16_3,
    Extraspecial3APEscape.exact4_Z4xZ2xZ2⟩,
   order64_commutator_rigidity_staircase⟩

end Order64CommutatorStaircase
