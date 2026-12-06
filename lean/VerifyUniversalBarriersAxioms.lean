-- SPDX-License-Identifier: Apache-2.0
import Z4HadamardRankCollapse
import Z4Pow4Exact128
import Lasserre2SharpN10
import RookFolnerFourLevel
import AvoiderEnforcerK4Lockin

/-!
# Strict Axiom Audit for the Four-Link Universal Barriers Chain (`VerifyUniversalBarriersAxioms.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Audits EVERY headline theorem across all 4 interlocking open-problem closures in zero-Mathlib
Lean 4.35.0:
  - Link 1 (`Z4HadamardRankCollapse`, `Z4Pow4Exact128`): `α_4((ℤ/4ℤ)^4) = 128`, uniform 8-fiber
    rigidity, `(ℤ/4ℤ)^5` all-half-cube UNSAT, and universal `n ≥ 8` Hadamard sub-half collapse.
  - Link 2 (`Lasserre2SharpN10`): sharp `L_2(H_3(N)) ≥ L_2^+(H_3(N)) ≥ N / 10` for all `N : Nat`.
  - Link 3 (`RookFolnerFourLevel`): exact `SA_2(H_6) = 105/136`, `SA_2(H_8) = 301/358`, tightened
    `SA_3(H_3) ≤ 188/487`, and unconditional 4-level strict separation `SA_4 < SA_3 < SA_2 < SA_1`.
  - Link 4 (`AvoiderEnforcerK4Lockin`): unconditional all-`N` `k = 4` Avoider–Enforcer closure
    via pure-GMP Kummer-carry 8-shard static-table kernel proof of `N = 16`.

Every printed axiom list must stay strictly inside `[propext, Classical.choice, Quot.sound]`
(zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms).
-/

-- Link 1: (ℤ/4ℤ)^n Exact 128 + Uniform Rigidity + Z_4^5 UNSAT + Universal n >= 8 Collapse
#print axioms Z4HadamardRankCollapse.half_slice_avoids_in_hyperplane
#print axioms Z4HadamardRankCollapse.biorthogonal_f2_bound
#print axioms Z4HadamardRankCollapse.hadamard_rank_cover_bound
#print axioms Z4HadamardRankCollapse.z4Pow_sub_half_collapse_all_ge_8
#print axioms Z4Pow4Exact128.lower_Z4Pow4_128
#print axioms Z4Pow4Exact128.z4Pow4_heavy_fiber_le_124
#print axioms Z4Pow4Exact128.upper_Z4Pow4_128
#print axioms Z4Pow4Exact128.exact_Z4Pow4_128
#print axioms Z4Pow4Exact128.z4Pow4_uniform_half_fiber_rigidity
#print axioms Z4Pow4Exact128.z4Pow5_no_all_half_cube
#print axioms Z4Pow4Exact128.z4Pow_three_phase_transition
#print axioms Z4Pow4Exact128.witnessZ4Pow4_tampered_not_ap4Free

-- Link 2: Sharp Order-2 Lasserre/SoS Linear Barrier L_2^+(H_3(N)) >= N / 10
#print axioms Lasserre2SharpN10.mu10_feasible
#print axioms Lasserre2SharpN10.lasserre2_sharp_tenth_all_N
#print axioms Lasserre2SharpN10.lasserre2_sharp_tenth_nonvacuity
#print axioms Lasserre2SharpN10.tamper_mu10_ap3_rejected

-- Link 3: Exact SA_2(H_6), SA_2(H_8), Tight SA_3(H_3), and 4-Level Strict Chain SA_4 < SA_3 < SA_2 < SA_1
#print axioms RookFolnerFourLevel.sa2_H6_exact_limit_105_over_136
#print axioms RookFolnerFourLevel.sa2_H8_exact_limit_301_over_358
#print axioms RookFolnerFourLevel.sa3_H3_tight_window_188_over_487
#print axioms RookFolnerFourLevel.sa4_H3_strict_separation_from_sa3
#print axioms RookFolnerFourLevel.sa_four_level_strict_chain_H3
#print axioms RookFolnerFourLevel.tamper_SA2_H6_rejected

-- Link 4: Unconditional All-N k=4 Avoider-Enforcer Classification (Pure-GMP 8-Shard Static-Table Kernel)
#print axioms AvoiderEnforcerK4Lockin.k4_N16_AF_enforcer_uncond
#print axioms AvoiderEnforcerK4Lockin.k4_N17_EF_enforcer_uncond
#print axioms AvoiderEnforcerK4Lockin.ae_k4_complete_uncond
#print axioms AvoiderEnforcerK4Lockin.ae_k4_avoiderFirst_complete_uncond
#print axioms AvoiderEnforcerK4Lockin.ae_k4_enforcerFirst_complete_uncond
#print axioms AvoiderEnforcerK4Lockin.tamper_k4_N16_empty_pigeon_rejected
#print axioms AvoiderEnforcerK4Lockin.tamper_k4_N16_cycle_rejected
