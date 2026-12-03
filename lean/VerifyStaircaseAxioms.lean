/-
SPDX-License-Identifier: Apache-2.0
Standalone axiom audit covering all 39 headline theorems across all 11 modules of the
three-domain linked Erdős #142 breakthrough chain (SaturationEnergyGap, Extraspecial3APEscape,
Order64N8Engine, Staircase64SplitEngine, Staircase64M255Split, Staircase64Z4Cube,
Order64H4HalfLRAT, Staircase64Q8Z4Z2, Order64Twist2LRAT, Order64H4LRAT,
Order64CommutatorStaircase).
-/

import SaturationEnergyGap
import Extraspecial3APEscape
import Order64N8Engine
import Staircase64SplitEngine
import Staircase64M255Split
import Staircase64Z4Cube
import Order64H4HalfLRAT
import Staircase64Q8Z4Z2
import Order64Twist2LRAT
import Order64H4LRAT
import Order64CommutatorStaircase

#print axioms SaturationEnergyGap.saturation_triple_coverage
#print axioms SaturationEnergyGap.saturation_forces_dense_energy
#print axioms SaturationEnergyGap.super_sqrt_saturation_all_k_ge_4
#print axioms SaturationEnergyGap.nonvacuity_k4_N5
#print axioms SaturationEnergyGap.k3_boundary_counterexample

#print axioms Extraspecial3APEscape.central_unique_square_escape
#print axioms Extraspecial3APEscape.extraspecial_half_density_escape
#print axioms Extraspecial3APEscape.extraspecial_nonabelian
#print axioms Extraspecial3APEscape.exact_Q8_ap3
#print axioms Extraspecial3APEscape.exact_Q8_ap4
#print axioms Extraspecial3APEscape.nonabelian_sign_flip_k3_vs_k4

#print axioms Order64N8Engine.totEncode_extend
#print axioms Order64N8Engine.evalCNF_ap4ClausesOfWits
#print axioms Order64N8Engine.upperBound_of_n8_orbits

#print axioms Staircase64SplitEngine.n8_orbit_lrat_sound_ext
#print axioms Staircase64SplitEngine.n8_m255_extra_unit_sound
#print axioms Staircase64SplitEngine.upperBound_of_n8_orbits_gen
#print axioms Staircase64M255Split.n8_m255_reduce_v0

#print axioms Staircase64Z4Cube.Z4xZ4xZ4_spectrum
#print axioms Staircase64Z4Cube.Z4xZ4xZ4_ap4_cnt
#print axioms Staircase64Z4Cube.exact_Z4xZ4xZ4

#print axioms Order64H4HalfLRAT.H4Half_nonabelian
#print axioms Order64H4HalfLRAT.H4Half_spectrum
#print axioms Order64H4HalfLRAT.H4Half_ap4_cnt
#print axioms Order64H4HalfLRAT.exact_H4Half

#print axioms Staircase64Q8Z4Z2.Q8xZ4xZ2_nonabelian
#print axioms Staircase64Q8Z4Z2.Q8xZ4xZ2_spectrum
#print axioms Staircase64Q8Z4Z2.Q8xZ4xZ2_ap4_cnt
#print axioms Staircase64Q8Z4Z2.exact_Q8xZ4
#print axioms Staircase64Q8Z4Z2.exact_Q8xZ4xZ2

#print axioms Order64Twist2LRAT.spectrum
#print axioms Order64Twist2LRAT.ap4_cnt
#print axioms Order64Twist2LRAT.exact_34

#print axioms Order64H4LRAT.spectrum
#print axioms Order64H4LRAT.ap4_cnt
#print axioms Order64H4LRAT.exact_32

#print axioms Order64CommutatorStaircase.order64_commutator_rigidity_staircase
#print axioms Order64CommutatorStaircase.identical_spectrum_pure_commutator_drop
#print axioms Order64CommutatorStaircase.full_chained_breakthrough_master
