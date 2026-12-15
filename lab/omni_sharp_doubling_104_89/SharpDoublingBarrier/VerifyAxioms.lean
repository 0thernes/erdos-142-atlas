import SharpDoublingBarrier

/-!
# Axiom & Constructivity Audit for `SharpDoublingBarrier`

Every theorem below is audited with `#print axioms`. Notice:
- ZERO `sorryAx`
- ZERO custom `axiom`s
- ZERO `Lean.ofReduceBool` / `Lean.trustCompiler` (`native_decide` is forbidden)
- ZERO `Classical.choice` — 100% strictly constructive!
-/

#print axioms SharpDoublingBarrier.F104_89_mono
#print axioms SharpDoublingBarrier.F104_89_sub
#print axioms SharpDoublingBarrier.F104_89_glue
#print axioms SharpDoublingBarrier.F104_89_ratio
#print axioms SharpDoublingBarrier.F104_89_lift_universal
#print axioms SharpDoublingBarrier.F104_89_all_stanley_lifts
#print axioms SharpDoublingBarrier.F48_41_mono
#print axioms SharpDoublingBarrier.F48_41_sub
#print axioms SharpDoublingBarrier.F48_41_glue
#print axioms SharpDoublingBarrier.F48_41_ratio
#print axioms SharpDoublingBarrier.F48_41_lift_universal
#print axioms SharpDoublingBarrier.F32_27_mono
#print axioms SharpDoublingBarrier.F32_27_sub
#print axioms SharpDoublingBarrier.F32_27_glue
#print axioms SharpDoublingBarrier.F32_27_ratio
#print axioms SharpDoublingBarrier.F32_27_lift_universal
#print axioms SharpDoublingBarrier.free3_count_18_le_8
#print axioms SharpDoublingBarrier.meshBarrier_lift_false_for_r3
#print axioms SharpDoublingBarrier.free3_stanley_density_all_ge_8
