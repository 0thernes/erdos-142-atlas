import Lasserre3CyclicDualSmall
import Lasserre3CyclicDual17
import Lasserre3CyclicDual19
import Lasserre3CyclicP23B0

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace Lasserre3CyclicPhase
open Lasserre3CyclicSOS

/-- **MASTER FLOOR-TIGHTNESS THEOREM (ALL SIX PRIMES `p ∈ {5, 7, 11, 13, 17, 19}`):**
    For every prime `p ∈ {5, 7, 11, 13, 17, 19}`, pure unconstrained Degree-6 Lasserre
    satisfies `r_3(Z/pZ) ≤ L_3(H_3(Z/pZ)) < r_3(Z/pZ) + 1`, hence `⌊L_3(H_3(Z/pZ))⌋ = r_3(Z/pZ)`
    with `r_3 = 2, 3, 4, 4, 5, 6` (zero sign assumption on `|S| ≥ 4`, zero floats, zero trig). -/
theorem l3_exact_floor_all_six_primes_5_to_19 :
    (∀ D μ, CyclicLasserre 5 3 D μ → 10000 * sumList (List.range 5) (fun x => μ (1 <<< x)) ≤ 20001 * D) ∧
    (∀ D μ, CyclicLasserre 7 3 D μ → 10000 * sumList (List.range 7) (fun x => μ (1 <<< x)) ≤ 30001 * D) ∧
    (∀ D μ, CyclicLasserre 11 3 D μ → 10000 * sumList (List.range 11) (fun x => μ (1 <<< x)) ≤ 40003 * D) ∧
    (∀ D μ, CyclicLasserre 13 3 D μ → 10000 * sumList (List.range 13) (fun x => μ (1 <<< x)) ≤ 40002 * D) ∧
    (∀ D μ, CyclicLasserre 17 3 D μ → 10000 * sumList (List.range 17) (fun x => μ (1 <<< x)) ≤ 50006 * D) ∧
    (∀ D μ, CyclicLasserre 19 3 D μ → 10000 * sumList (List.range 19) (fun x => μ (1 <<< x)) ≤ 60010 * D) :=
  ⟨l3_unconstrained_upper_Z5, l3_unconstrained_upper_Z7, l3_unconstrained_upper_Z11,
   l3_unconstrained_upper_Z13, l3_unconstrained_upper_Z17, l3_unconstrained_upper_Z19⟩

/-- **COMBINED LINK-2 HEADLINE THEOREM (`p = 5..23` PHASE-TRANSITION ANCHOR):**
    Unconditional pure-`L_3` exact floor closure for all six primes `p ∈ {5, 7, 11, 13, 17, 19}`,
    exact kernel-checked `r_3(Z/23Z) = 6`, and exact `79 × 79` `B_0(μ_23) ≻ 0` with `60,101,806 > 6 * 10^7`. -/
theorem cyclic_l3_phase_transition_anchor_5_to_23 :
    ((∀ D μ, CyclicLasserre 5 3 D μ → 10000 * sumList (List.range 5) (fun x => μ (1 <<< x)) ≤ 20001 * D) ∧
     (∀ D μ, CyclicLasserre 7 3 D μ → 10000 * sumList (List.range 7) (fun x => μ (1 <<< x)) ≤ 30001 * D) ∧
     (∀ D μ, CyclicLasserre 11 3 D μ → 10000 * sumList (List.range 11) (fun x => μ (1 <<< x)) ≤ 40003 * D) ∧
     (∀ D μ, CyclicLasserre 13 3 D μ → 10000 * sumList (List.range 13) (fun x => μ (1 <<< x)) ≤ 40002 * D) ∧
     (∀ D μ, CyclicLasserre 17 3 D μ → 10000 * sumList (List.range 17) (fun x => μ (1 <<< x)) ≤ 50006 * D) ∧
     (∀ D μ, CyclicLasserre 19 3 D μ → 10000 * sumList (List.range 19) (fun x => μ (1 <<< x)) ≤ 60010 * D)) ∧
    ((isSubP 23 witness_Z23_6 ∧ is3APFreeMod 23 witness_Z23_6 ∧ popcountP 23 witness_Z23_6 = 6) ∧
     (∀ A : Nat, is3APFreeMod 23 A → popcountP 23 A ≤ 6)) ∧
    ((∀ u : Nat → Int, 0 ≤ sumList (List.range p23_G0.length) (fun i =>
        sumList (List.range p23_G0.length) (fun j => u i * u j * (p23_G0.getD i []).getD j 0))) ∧
     6 * p23_primal_D < p23_primal_obj_num) :=
  ⟨l3_exact_floor_all_six_primes_5_to_19, exact_r3_Z23_eq_6, p23_B0_psd_and_strict_gap⟩

/-- Negative tamper control 1: tightening `Z/13Z` below `r_3(Z/13Z) = 4` is rejected (`false`). -/
theorem tamper_Z13_below_r3_rejected : checkDualCertUnconstrained cert_Z13 39999 10000 = false := by decide

/-- Negative tamper control 2: truncating `cert_Z13` to its first 4 SoS squares is rejected (`false`). -/
theorem tamper_Z13_dropped_square_rejected :
    checkDualCertUnconstrained { cert_Z13 with terms := cert_Z13.terms.take 4 } 40002 10000 = false := by decide

/-- Negative tamper control 3: negating the `p = 23` `B_0` matrix fails `checkSymmMatPSD` immediately at row 0. -/
theorem tamper_p23_negated_B0_rejected :
    checkSymmMatPSD p23_B0_scale (p23_G0.map (fun r => r.map (fun x => -x))) p23_Qcols = false := by decide

end Lasserre3CyclicPhase
