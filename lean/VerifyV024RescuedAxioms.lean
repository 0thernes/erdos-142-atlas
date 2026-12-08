-- SPDX-License-Identifier: Apache-2.0
import Lasserre3CapSetPG3
import CapSetSATowerExact
import Lasserre2AbelianMonoidal

/-!
# VerifyV024RescuedAxioms.lean — Standard-Axiom Audit for v0.24.0 Integrated Frontier Modules

Audits `#print axioms` on 22 headline theorems across the three zero-Mathlib modules integrated
into `defaultTargets` in `v0.24.0`:
  1. `Lasserre3CapSetPG3` (7 theorems — `PG(n,3)` Degree-6 cap-set Lasserre barrier & controls)
  2. `CapSetSATowerExact` (11 theorems — exact 5-tier cap-set Sherali–Adams tower & phase jumps)
  3. `Lasserre2AbelianMonoidal` (4 theorems — odd abelian monoidal full-localizing `L_2^{loc+}`)

Every audited theorem MUST depend exclusively on a subset of `[propext, Classical.choice, Quot.sound]`
(zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms).

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
-/

-- Track 1: PG(n, 3) Degree-6 Cap-Set Lasserre Barrier (7 theorems)
#print axioms Lasserre3CapSetPG3.kTotal_eq_muPG3_all_n
#print axioms Lasserre3CapSetPG3.quadL3_muPG3_nonneg
#print axioms Lasserre3CapSetPG3.lasserre3_capset_pg3_all_n
#print axioms Lasserre3CapSetPG3.lasserre3_capset_exponential_gap
#print axioms Lasserre3CapSetPG3.nonvacuity_cap4_f32
#print axioms Lasserre3CapSetPG3.tamper_const_one_not_feasible
#print axioms Lasserre3CapSetPG3.tamper_naive_half_fails_L3_n2

-- Track 2: Exact Non-Symmetric Cap-Set Sherali–Adams 5-Tier Tower (11 theorems)
#print axioms CapSetSATowerExact.sa1_capset_exact
#print axioms CapSetSATowerExact.sa2_capset_exact
#print axioms CapSetSATowerExact.sa2_capset_strictly_exceeds_integer
#print axioms CapSetSATowerExact.sa3_capset_n2_exact
#print axioms CapSetSATowerExact.sa3_capset_ge3_exact
#print axioms CapSetSATowerExact.sa3_capset_phase_jump
#print axioms CapSetSATowerExact.sa4_capset_n3_exact
#print axioms CapSetSATowerExact.sa4_capset_ge4_exact
#print axioms CapSetSATowerExact.sa4_capset_phase_jump
#print axioms CapSetSATowerExact.capset_sa_5tier_strict_tower
#print axioms CapSetSATowerExact.tamper_collinear_not_feasible_sa

-- Track 3: Monoidal Full-Localizing Order-2 Lasserre on Odd Finite Abelian Groups (4 theorems)
#print axioms Lasserre2AbelianMonoidal.prodOdd_isAP3_dichotomy
#print axioms Lasserre2AbelianMonoidal.hasAP3Supp4_of_mem_triple
#print axioms Lasserre2AbelianMonoidal.tensor_feasibleL2LocSoS
#print axioms Lasserre2AbelianMonoidal.f3_feasibleL2LocSoS
