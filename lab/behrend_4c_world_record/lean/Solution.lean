-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
import Challenge

/-!
# Palomar v0.4 Verified Solution (`Solution.lean`) — Zero `sorry`, Zero `native_decide`
-/

namespace Solution

open Behrend4cRecord.CarryExclusion
open Behrend4cRecord.CertParams

theorem t1_lemma1_surplus : Challenge.T1_Lemma1SurplusStmt :=
  lemma1_surplus_identity

theorem t2_lemma1_no_high_branch : Challenge.T2_Lemma1NoHighBranchStmt :=
  lemma1_no_high_branch

theorem t3_lemma1_children : Challenge.T3_Lemma1ChildrenStmt :=
  lemma1_low_children_invariants

theorem t4_lemma2_midpoint_carry : Challenge.T4_Lemma2MidpointCarryStmt :=
  lemma2_midpoint_carry

theorem t5_lemma3_height_gap : Challenge.T5_Lemma3HeightGapStmt :=
  lemma3_height_gap_pos

theorem t6_world_record_conversion : Challenge.T6_WorldRecordConversionStmt :=
  ⟨beats_gu_lambda_and_target.1, beats_gu_lambda_and_target.2,
   behrend_4c_world_record_conversion.1, behrend_4c_world_record_conversion.2⟩

theorem t7_geometry_and_concavity : Challenge.T7_GeometryAndConcavityStmt :=
  geometry_and_concavity_verified

end Solution
