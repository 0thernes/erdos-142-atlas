import SignedTowerBehrend.WitnessData

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SignedTowerBehrend

theorem cert_inact_t_9 : checkAllPow2 9 4608 (checkInactGridPred true) = true := by decide
theorem cert_inact_t_10 : checkAllPow2 9 5120 (checkInactGridPred true) = true := by decide

-- Breakpoints bp2 and bp3 for both rows:
theorem cert_bp2_f : checkInactRat row0 (witnessRow false) false (bp2Num false) (bp2Den false) witnessDmax = true := by decide
theorem cert_bp2_t : checkInactRat row0 (witnessRow true) true (bp2Num true) (bp2Den true) witnessDmax = true := by decide
theorem cert_bp3_f : checkInactRat row0 (witnessRow false) false (bp3Num false) (bp3Den false) witnessDmax = true := by decide
theorem cert_bp3_t : checkInactRat row0 (witnessRow true) true (bp3Num true) (bp3Den true) witnessDmax = true := by decide

-- Active grid nodes [cutIdx i, 8192] for both rows:
def checkActGridPred (i : Bool) (j : ℕ) : Bool :=
  if cutIdx i ≤ j then checkActNode row1 (witnessRow i) j else true
theorem cert_act_f_10 : checkAllPow2 9 5120 (checkActGridPred false) = true := by decide
theorem cert_act_f_11 : checkAllPow2 9 5632 (checkActGridPred false) = true := by decide
theorem cert_act_f_12 : checkAllPow2 9 6144 (checkActGridPred false) = true := by decide
theorem cert_act_f_13 : checkAllPow2 9 6656 (checkActGridPred false) = true := by decide
theorem cert_act_f_14 : checkAllPow2 9 7168 (checkActGridPred false) = true := by decide
theorem cert_act_f_15 : checkAllPow2 9 7680 (checkActGridPred false) = true := by decide
theorem cert_act_f_last : checkActNode row1 (witnessRow false) 8192 = true := by decide
theorem cert_act_t_10 : checkAllPow2 9 5120 (checkActGridPred true) = true := by decide
theorem cert_act_t_11 : checkAllPow2 9 5632 (checkActGridPred true) = true := by decide
theorem cert_act_t_12 : checkAllPow2 9 6144 (checkActGridPred true) = true := by decide
theorem cert_act_t_13 : checkAllPow2 9 6656 (checkActGridPred true) = true := by decide
theorem cert_act_t_14 : checkAllPow2 9 7168 (checkActGridPred true) = true := by decide
theorem cert_act_t_15 : checkAllPow2 9 7680 (checkActGridPred true) = true := by decide
theorem cert_act_t_last : checkActNode row1 (witnessRow true) 8192 = true := by decide

end SignedTowerBehrend
