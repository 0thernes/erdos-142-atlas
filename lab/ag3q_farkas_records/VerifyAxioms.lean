import Order19
import Affine3DGeom
import AsymptoticBound
import ParityFarkasCerts
import JamisonBrouwerSchrijver
import FiniteFieldBridge

-- Core incidence & parity lemmas
#print axioms AG3Q.odd_even_plane_parity_even
#print axioms AG3Q.odd_even_plane_parity_odd
#print axioms AG3Q.planes_m1
#print axioms AG3Q.plane_t_sq
#print axioms AG3Q.PExpr.bernstein_nonneg
#print axioms AG3Q.PExpr.bernstein_pos
#print axioms AG3Q.cubic_flag_contradiction
#print axioms AG3Q.checkAsympCert_sound
#print axioms AG3Q.no_blocker_7_12
#print axioms AG3Q.no_blocker_059
#print axioms AG3Q.no_blocker_0595
#print axioms AG3Q.innerDual_le_plane_sum
#print axioms AG3Q.checkPACert_sound
#print axioms AG3Q.dpTable_le_sum
#print axioms AG3Q.checkDPCert_sound
#print axioms AG3Q.ag3_5_le_72
#print axioms AG3Q.ag3_7_le_241
#print axioms AG3Q.ag3_9_le_562
#print axioms AG3Q.ag3_11_le_1083
#print axioms AG3Q.ag3_13_le_1852
#print axioms AG3Q.ag3_17_le_4325
#print axioms AG3Q.ag3_19_le_6126
#print axioms AG3Q.ag3_23_le_11096
#print axioms AG3Q.ag3_25_le_14361

-- First-principles Jamison-Brouwer-Schrijver & concrete AG(3, F) bridge
#print axioms AG3Q.fermat_pow_pred
#print axioms AG3Q.fermat_pow_q
#print axioms AG3Q.univar_zero_of_vanish_all
#print axioms AG3Q.bivar_coeff_zero_of_vanish_all
#print axioms AG3Q.jbs_2d_blocking
#print axioms AG3Q.toAffine3DBlocker
#print axioms AG3Q.toOddAffine3DBlocker
#print axioms AG3Q.blocker_enlarge_exact

-- 12 Unconditional Crown Theorems directly on concrete line-free A : F x F x F -> Bool
#print axioms AG3Q.r_ag3_le_7_12
#print axioms AG3Q.r_ag3_le_059
#print axioms AG3Q.r_ag3_le_0595
#print axioms AG3Q.r_ag3_5_le_72
#print axioms AG3Q.r_ag3_7_le_241
#print axioms AG3Q.r_ag3_9_le_562
#print axioms AG3Q.r_ag3_11_le_1083
#print axioms AG3Q.r_ag3_13_le_1852
#print axioms AG3Q.r_ag3_17_le_4325
#print axioms AG3Q.r_ag3_19_le_6126
#print axioms AG3Q.r_ag3_23_le_11096
#print axioms AG3Q.r_ag3_25_le_14361
#print axioms AG3Q.concrete_fin7_le_241
#print axioms AG3Q.concrete_fin19_le_6126
#print axioms AG3Q.concrete_fin23_le_11096

#print axioms AG3Q.Residue.step
#print axioms AG3Q.Residue.table
#print axioms AG3Q.Residue.valid_sound
#print axioms AG3Q.Residue.check_sound
#print axioms AG3Q.check_order19
#print axioms AG3Q.ag3_19_le_6125
#print axioms AG3Q.r_ag3_19_le_6125
#print axioms AG3Q.concrete_fin19_le_6125
