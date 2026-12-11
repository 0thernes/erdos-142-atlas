-- SPDX-License-Identifier: Apache-2.0
import UniversalBattleCore
import UniversalBattleCertificate
import UniversalBattleExtrema
import UniversalBattleRamsey
import UniversalBattleNumberTheory

/-!
# VerifyBattleAxioms.lean — Standard-Axiom Audit for the Universal Battle Template

Audits `#print axioms` on the headline theorems of the five Universal Battle
Template modules:

  1. `UniversalBattleCore` — the twelve-slot template schema (taxonomy
     exhaustiveness, slot count, admissibility);
  2. `UniversalBattleCertificate` — the Finitary Battle Principle
     (certificate soundness/completeness, cross-validation of the two
     independent routes, escalation, first-counterexample-beyond-range);
  3. `UniversalBattleExtrema` — the unit-increment theorem for hereditary
     families and its Erdős #142 instance, plus the machine-checked
     3-AP-free witness and maximality certificate;
  4. `UniversalBattleRamsey` — W(2,3) = 9 by two independent routes
     (exhaustive enumeration and the generic certificate battery);
  5. `UniversalBattleNumberTheory` — the taxicab number 1729.

Every audited theorem MUST depend exclusively on a subset of
`[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms).

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- Track 1: the twelve-slot template schema
#print axioms UniversalBattle.allAreas_complete
#print axioms UniversalBattle.allAreas_length
#print axioms UniversalBattle.allSlots_complete
#print axioms UniversalBattle.allSlots_length
#print axioms UniversalBattle.BattleTarget.admissible_of_complete
#print axioms UniversalBattle.BattleOutcome.accepted
#print axioms UniversalBattle.Battery.usable

-- Track 2: the Finitary Battle Principle
#print axioms UniversalBattle.certifyBool_true_iff
#print axioms UniversalBattle.certifyBool_true_no_counterexample
#print axioms UniversalBattle.certifyBool_true_of_no_counterexample
#print axioms UniversalBattle.certifyBool_false_of_counterexample
#print axioms UniversalBattle.certifyBool_mono
#print axioms UniversalBattle.firstCounterexample_none
#print axioms UniversalBattle.firstCounterexample_some_sound
#print axioms UniversalBattle.firstCounterexample_none_iff
#print axioms UniversalBattle.certifyBool_eq_scan
#print axioms UniversalBattle.certifyBool_true_ne_some
#print axioms UniversalBattle.counterexample_beyond

-- Track 3: the unit-increment theorem and its Erdős #142 instance
#print axioms UniversalBattle.mem_truncate
#print axioms UniversalBattle.length_truncate_add_countAbove
#print axioms UniversalBattle.countAbove_eq_zero
#print axioms UniversalBattle.countAbove_le_one
#print axioms UniversalBattle.unit_increment
#print axioms UniversalBattle.apfree_hereditary
#print axioms UniversalBattle.apfree_unit_increment
#print axioms UniversalBattle.witness3_apfree
#print axioms UniversalBattle.witness3_maximal
#print axioms UniversalBattle.witness3_APFree

-- Track 4: Ramsey theory — W(2,3) = 9
#print axioms UniversalBattle.mem_colorings_length
#print axioms UniversalBattle.mem_colorings
#print axioms UniversalBattle.mono3AP_all9
#print axioms UniversalBattle.W23_upper
#print axioms UniversalBattle.W23_lower
#print axioms UniversalBattle.W23
#print axioms UniversalBattle.colouringCode_surjective
#print axioms UniversalBattle.ramsey_certificate
#print axioms UniversalBattle.ramsey_no_witness
#print axioms UniversalBattle.ramsey_certificate_W23
#print axioms UniversalBattle.W23_certificate

-- Track 5: number theory — the taxicab number 1729
#print axioms UniversalBattle.cubePairs_length
#print axioms UniversalBattle.taxicab_1729
#print axioms UniversalBattle.taxicab_unique
#print axioms UniversalBattle.taxicab_witness
#print axioms UniversalBattle.taxicab_solutions
