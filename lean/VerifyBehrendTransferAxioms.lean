-- SPDX-License-Identifier: Apache-2.0
import ProductPotentialTransfer
import RationalPotentialDiscretization
import ThinnedTowerPotential

/-!
# VerifyBehrendTransferAxioms.lean — axiom audit for the tower → `r_3(N)` transfer chain

Every headline theorem below must report exactly `[propext, Classical.choice, Quot.sound]`
(or a subset). No `sorryAx`, no new axioms, no `native_decide` (`Lean.ofReduceBool`).
See `BEHREND_TRANSFER_STATEMENT_FIDELITY.md` for exact statements and the open hypotheses.
-/

-- Behrend digit transfer (exact, unconditional)
#print axioms BehrendDigitTransfer.enc_mid_of_eq
#print axioms BehrendDigitTransfer.digit_transfer
#print axioms BehrendDigitTransfer.digit_transfer_card
#print axioms BehrendDigitTransfer.potential_digit_transfer
#print axioms BehrendDigitTransfer.behrend_explicit
#print axioms BehrendDigitTransfer.behrend_explicit_N
#print axioms BehrendDigitTransfer.behrend_explicit_instance
-- Finite Green–Wolf transfer (unconditional)
#print axioms GreenWolfFiniteTransfer.green_wolf_finite_transfer
#print axioms GreenWolfFiniteTransfer.box_count_le
#print axioms GreenWolfFiniteTransfer.green_wolf_finite_transfer_explicit
#print axioms GreenWolfFiniteTransfer.green_wolf_nonvacuous
-- Potential windows (unconditional)
#print axioms PotentialWindowTransfer.dsq_small_diff
#print axioms PotentialWindowTransfer.potential_window_robust
#print axioms PotentialWindowTransfer.potential_green_wolf_transfer
-- Conditional chain and its unconditional Behrend instance
#print axioms BehrendTransferHypotheses.tower_transfer_conditional
#print axioms BehrendTransferHypotheses.behrend_grid_family
#print axioms BehrendTransferHypotheses.behrend_green_wolf_route
-- k-fold products and the block-dimension conditional
#print axioms ProductPotentialTransfer.product_potential
#print axioms ProductPotentialTransfer.block_transfer_conditional
#print axioms ProductPotentialTransfer.behrend_block_family
-- Rounding rational potentials to grid potentials (H-disc) and the base species F_1
#print axioms RationalPotentialDiscretization.dsq_cast
#print axioms RationalPotentialDiscretization.cong_gridPt
#print axioms RationalPotentialDiscretization.rational_potential_discretizes
#print axioms RationalPotentialDiscretization.rational_potential_block_family
#print axioms RationalPotentialDiscretization.rational_potential_transfer
#print axioms RationalPotentialDiscretization.f1_potential
#print axioms RationalPotentialDiscretization.f1_block_family
#print axioms RationalPotentialDiscretization.f1_floor_transfer
#print axioms RationalPotentialDiscretization.f1_floor_transfer_nonvacuous
#print axioms RationalPotentialDiscretization.discretize_nonvacuous
#print axioms RationalPotentialDiscretization.prime_100003
#print axioms RationalPotentialDiscretization.r3_100000_ge_7
#print axioms ThinnedTowerPotential.ethin_pot_ineq
#print axioms ThinnedTowerPotential.ethin_potential
#print axioms ThinnedTowerPotential.ethin_isBlock
#print axioms ThinnedTowerPotential.thinGrid_in
#print axioms ThinnedTowerPotential.ethin_block_family
#print axioms ThinnedTowerPotential.discBound_five
#print axioms ThinnedTowerPotential.ethin_floor_transfer
#print axioms ThinnedTowerPotential.prime_10000000019
#print axioms ThinnedTowerPotential.thinL_value
#print axioms ThinnedTowerPotential.r3_ten_pow_ten_ge_20
#print axioms ThinnedTowerPotential.ethin_nonvacuous
