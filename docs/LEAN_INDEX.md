# Lean Source Index - Erdős #142 Atlas

## What this index is

A complete, deterministic inventory of every Lean source file in this repository: which Lake project owns it, which toolchain pins it, whether it reaches Mathlib or FormalConjectures, how many `theorem`/`lemma` declarations it contains, and where the real `sorry` holes are.

Every count is computed on **comment-stripped** source. Lean comments (`--` to end of line, `/- ... -/` blocks including nested ones, `/-! ... -/` doc blocks) and string, character and raw-string literals are masked out before anything is counted, using the shared lexer `scripts/lean_source.py` that the CI fence audit (`scripts/lean_sorry_fence_audit.py`) also uses. A `sorry` mentioned in a docstring is therefore not a `sorry`; a `sorry` inside a string literal is not a `sorry`.

## How to regenerate

```
python -B scripts/lean_index.py
```

The script is stdlib-only, needs neither Lean nor `lake`, and is deterministic: two runs produce byte-identical `docs/LEAN_INDEX.md` and `docs/LEAN_FENCE.tsv`. Rows are sorted by project, then by path; files that belong to no Lake project are listed last.

## The claim this index supports

> This index reports what the repository contains; it does not re-run the kernel.

Read this as an inventory of the source tree, not as a proof of anything. A file listed with zero `sorry` here has not been elaborated, type-checked or kernel-checked by this script.

## Summary

| Metric | Value |
| --- | --- |
| `.lean` files indexed | 1560 |
| Lake projects | 43 |
| Files in no Lake project | 760 |
| `theorem` + `lemma` declarations | 26375 |
| Files with at least one real `sorry` | 12 |
| Real `sorry` occurrences | 91 |
| Files importing Mathlib | 213 |
| Files importing FormalConjectures | 1 |
| Files using `native_decide` | 4 |
| Files declaring a custom `axiom` | 0 |
| Files using `admit` | 0 |
| Files that could not be read | 0 |

## Per-project summary

| Project | Toolchain | Mathlib | Files | Declarations | `sorry` |
| --- | --- | --- | --- | --- | --- |
| `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | yes | 33 | 508 | 0 |
| `lab/behrend_4c_signed_asymmetric/lean` | `leanprover/lean4:v4.35.0` | no | 12 | 68 | 12 |
| `lab/behrend_4c_world_record/lean` | `leanprover/lean4:v4.35.0` | no | 7 | 31 | 0 |
| `lab/behrend_4c_world_record_v2/lean` | `leanprover/lean4:v4.35.0` | no | 7 | 30 | 0 |
| `lab/frontier_v21_chain/palomar` | `leanprover/lean4:v4.35.0` | no | 3 | 32 | 0 |
| `lab/joint_frontier_v3` | `leanprover/lean4:v4.35.0` | no | 4 | 185 | 0 |
| `lab/mor_q71_counting_bridge` | `leanprover/lean4:v4.35.0` | no | 5 | 53 | 0 |
| `lab/neon_spectral_sos/lean` | `leanprover/lean4:v4.35.0` | no | 23 | 412 | 0 |
| `lab/odd_cycle_infinite_family/lean` | `leanprover/lean4:v4.35.0` | no | 9 | 238 | 0 |
| `lab/omni_ag35_concrete_drat_71` | `leanprover/lean4:v4.35.0` | no | 4 | 114 | 0 |
| `lab/omni_class3_nilpotent_hardy142` | `leanprover/lean4:v4.35.0` | no | 4 | 72 | 0 |
| `lab/omni_end_to_end_behrend_25053376` | `leanprover/lean4:v4.34.1` | yes | 14 | 207 | 0 |
| `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | yes | 37 | 291 | 0 |
| `lab/omni_sharp_doubling_104_89` | `leanprover/lean4:v4.35.0` | no | 6 | 101 | 0 |
| `lab/omni_subquarter_erdos160_ratio16` | `leanprover/lean4:v4.34.1` | yes | 5 | 40 | 0 |
| `lab/omni_unconditional_lasserre` | `leanprover/lean4:v4.34.1` | yes | 8 | 155 | 0 |
| `lab/planar_notch_obstruction` | `leanprover/lean4:v4.37.0-rc1` | yes | 13 | 66 | 4 |
| `lab/post_szekeres_echo` | `leanprover/lean4:v4.35.0` | no | 2 | 47 | 0 |
| `lab/remark67` | `leanprover/lean4:v4.37.0-rc1` | yes | 3 | 28 | 0 |
| `lab/sa3_refutes_8_over_21` | `leanprover/lean4:v4.35.0` | no | 5 | 20 | 0 |
| `lab/slice_rank_torus_decay` | `leanprover/lean4:v4.35.0` | no | 2 | 84 | 0 |
| `lab/torus_cap_bridge/lean` | `leanprover/lean4:v4.35.0` | no | 6 | 117 | 0 |
| `lab/uniform_doubling_k` | `leanprover/lean4:v4.35.0` | no | 11 | 83 | 6 |
| `lab/uniform_prefix_k3_wall` | `leanprover/lean4:v4.35.0` | no | 4 | 25 | 7 |
| `lean` | `leanprover/lean4:v4.35.0` | no | 470 | 11223 | 1 |
| `lean/palomar_ag26_universal` | `leanprover/lean4:v4.35.0` | no | 4 | 20 | 0 |
| `lean/palomar_ag27_spectral_sos` | `leanprover/lean4:v4.35.0` | no | 4 | 36 | 0 |
| `lean/palomar_capset_deg6_sandwich` | `leanprover/lean4:v4.35.0` | no | 5 | 40 | 0 |
| `lean/palomar_capset_degree6` | `leanprover/lean4:v4.35.0` | no | 5 | 36 | 0 |
| `lean/palomar_capset_l3` | `leanprover/lean4:v4.35.0` | no | 4 | 17 | 0 |
| `lean/palomar_critical_diagonal_v23` | `leanprover/lean4:v4.35.0` | no | 4 | 14 | 0 |
| `lean/palomar_critical_lasserre` | `leanprover/lean4:v4.35.0` | no | 5 | 160 | 0 |
| `lean/palomar_critical_sos` | `leanprover/lean4:v4.35.0` | no | 4 | 11 | 0 |
| `lean/palomar_frontier_chain` | `leanprover/lean4:v4.35.0` | no | 6 | 14 | 0 |
| `lean/palomar_higher_lasserre` | `leanprover/lean4:v4.35.0` | no | 4 | 103 | 0 |
| `lean/palomar_multispecies_chain` | `leanprover/lean4:v4.35.0` | no | 4 | 21 | 0 |
| `lean/palomar_obstruction_chain` | `leanprover/lean4:v4.35.0` | no | 4 | 217 | 0 |
| `lean/palomar_tilted_unified` | `leanprover/lean4:v4.35.0` | no | 4 | 15 | 0 |
| `lean/palomar_v021` | `leanprover/lean4:v4.35.0` | no | 7 | 180 | 0 |
| `lean/palomar_v023_critical_duality` | `leanprover/lean4:v4.35.0` | no | 4 | 52 | 0 |
| `lean/palomar_z4_hadamard` | `leanprover/lean4:v4.35.0` | no | 4 | 88 | 0 |
| `neon4-dossier/lean` | `leanprover/lean4:v4.35.0` | no | 27 | 701 | 0 |
| `palomar-package` | `leanprover/lean4:v4.35.0` | no | 4 | 90 | 0 |
| _(no Lake project)_ | _(none)_ | yes | 760 | 10330 | 61 |

- `grok-dossier/lean-ci` requires: formal_conjectures
- `lab/behrend_4c_signed_asymmetric/lean` requires: none
- `lab/behrend_4c_world_record/lean` requires: none
- `lab/behrend_4c_world_record_v2/lean` requires: none
- `lab/frontier_v21_chain/palomar` requires: erdos142-patched
- `lab/joint_frontier_v3` requires: none
- `lab/mor_q71_counting_bridge` requires: none
- `lab/neon_spectral_sos/lean` requires: none
- `lab/odd_cycle_infinite_family/lean` requires: none
- `lab/omni_ag35_concrete_drat_71` requires: none
- `lab/omni_class3_nilpotent_hardy142` requires: none
- `lab/omni_end_to_end_behrend_25053376` requires: mathlib
- `lab/omni_end_to_end_row_memory_behrend_2505332611` requires: mathlib
- `lab/omni_sharp_doubling_104_89` requires: none
- `lab/omni_subquarter_erdos160_ratio16` requires: mathlib, R3
- `lab/omni_unconditional_lasserre` requires: mathlib
- `lab/planar_notch_obstruction` requires: mathlib
- `lab/post_szekeres_echo` requires: none
- `lab/remark67` requires: mathlib
- `lab/sa3_refutes_8_over_21` requires: none
- `lab/slice_rank_torus_decay` requires: none
- `lab/torus_cap_bridge/lean` requires: none
- `lab/uniform_doubling_k` requires: none
- `lab/uniform_prefix_k3_wall` requires: none
- `lean` requires: none
- `lean/palomar_ag26_universal` requires: none
- `lean/palomar_ag27_spectral_sos` requires: none
- `lean/palomar_capset_deg6_sandwich` requires: none
- `lean/palomar_capset_degree6` requires: none
- `lean/palomar_capset_l3` requires: none
- `lean/palomar_critical_diagonal_v23` requires: none
- `lean/palomar_critical_lasserre` requires: none
- `lean/palomar_critical_sos` requires: none
- `lean/palomar_frontier_chain` requires: erdos142-patched
- `lean/palomar_higher_lasserre` requires: none
- `lean/palomar_multispecies_chain` requires: none
- `lean/palomar_obstruction_chain` requires: none
- `lean/palomar_tilted_unified` requires: none
- `lean/palomar_v021` requires: none
- `lean/palomar_v023_critical_duality` requires: none
- `lean/palomar_z4_hadamard` requires: none
- `neon4-dossier/lean` requires: none
- `palomar-package` requires: none

## Per-file index

| Path | Project | Toolchain | Declarations | `sorry` | Mathlib | Note |
| --- | --- | --- | --- | --- | --- | --- |
| `grok-dossier/lean-ci/proofs/BehrendRounding.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 11 | 0 | yes | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokBeta3.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 9 | 0 | no | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokBeta3Upper.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 3 | 0 | no | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokChallenges.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 0 | 0 | yes | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokConstants.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 9 | 0 | yes | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokCor54.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 53 | 0 | yes | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokCor59.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 4 | 0 | no | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokFV142A3.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 5 | 0 | yes | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokFV142Variants.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 6 | 0 | yes | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokFixedIndex.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 7 | 0 | no | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokLogConcave.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 8 | 0 | no | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokMaxCardEnum.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 25 | 0 | yes | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokMaxCardEnumTable.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 1 | 0 | yes | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokMaxCardEnumTable16.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 1 | 0 | yes | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokMaxCardEnumTable17.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 1 | 0 | yes | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokMaxCardEnumTable18.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 1 | 0 | yes | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokMaxCardEnumTable19.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 1 | 0 | yes | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokMaxCardEnumTable20.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 1 | 0 | yes | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokMaxCardEnumTable21.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 1 | 0 | yes | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokMaxCardEnumTable22.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 1 | 0 | yes | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokMaxCardEnumTable23.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 1 | 0 | yes | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokMaxCardEnumTable24.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 1 | 0 | yes | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokProp515.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 16 | 0 | yes | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokProp516.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 11 | 0 | no | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokProp57.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 29 | 0 | no | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokProp58.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 14 | 0 | no | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokSandwichLower.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 8 | 0 | no | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokSaturation.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 40 | 0 | yes | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokStatements.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 8 | 0 | yes | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokThm513.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 109 | 0 | no | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokThm517.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 42 | 0 | yes | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokThm55.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 3 | 0 | no | in project dir; not a declared lake target |
| `grok-dossier/lean-ci/proofs/GrokU.lean` | `grok-dossier/lean-ci` | `leanprover/lean4:v4.33.1` | 78 | 0 | yes | in project dir; not a declared lake target |
| `lab/behrend_4c_signed_asymmetric/lean/AdversarialTests.lean` | `lab/behrend_4c_signed_asymmetric/lean` | `leanprover/lean4:v4.35.0` | 4 | 0 | no | lake target (lean_lib AdversarialTests) |
| `lab/behrend_4c_signed_asymmetric/lean/Behrend4cSigned.lean` | `lab/behrend_4c_signed_asymmetric/lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Behrend4cSigned) |
| `lab/behrend_4c_signed_asymmetric/lean/Behrend4cSigned/CarryExclusion.lean` | `lab/behrend_4c_signed_asymmetric/lean` | `leanprover/lean4:v4.35.0` | 8 | 0 | no | lake target (lean_lib Behrend4cSigned) |
| `lab/behrend_4c_signed_asymmetric/lean/Behrend4cSigned/CertParams.lean` | `lab/behrend_4c_signed_asymmetric/lean` | `leanprover/lean4:v4.35.0` | 8 | 0 | no | lake target (lean_lib Behrend4cSigned) |
| `lab/behrend_4c_signed_asymmetric/lean/Behrend4cSigned/RatMath.lean` | `lab/behrend_4c_signed_asymmetric/lean` | `leanprover/lean4:v4.35.0` | 11 | 0 | no | lake target (lean_lib Behrend4cSigned) |
| `lab/behrend_4c_signed_asymmetric/lean/Behrend4cSigned/SignedReduction.lean` | `lab/behrend_4c_signed_asymmetric/lean` | `leanprover/lean4:v4.35.0` | 7 | 0 | no | lake target (lean_lib Behrend4cSigned) |
| `lab/behrend_4c_signed_asymmetric/lean/Challenge.lean` | `lab/behrend_4c_signed_asymmetric/lean` | `leanprover/lean4:v4.35.0` | 6 | 6 | no | lake target (lean_lib Challenge) |
| `lab/behrend_4c_signed_asymmetric/lean/NonVacuity.lean` | `lab/behrend_4c_signed_asymmetric/lean` | `leanprover/lean4:v4.35.0` | 6 | 0 | no | lake target (lean_lib NonVacuity) |
| `lab/behrend_4c_signed_asymmetric/lean/PalomarChallenge.lean` | `lab/behrend_4c_signed_asymmetric/lean` | `leanprover/lean4:v4.35.0` | 6 | 6 | no | lake target (lean_lib PalomarChallenge) |
| `lab/behrend_4c_signed_asymmetric/lean/PalomarSolution.lean` | `lab/behrend_4c_signed_asymmetric/lean` | `leanprover/lean4:v4.35.0` | 6 | 0 | no | lake target (lean_lib PalomarSolution) |
| `lab/behrend_4c_signed_asymmetric/lean/Solution.lean` | `lab/behrend_4c_signed_asymmetric/lean` | `leanprover/lean4:v4.35.0` | 6 | 0 | no | lake target (lean_lib Solution) |
| `lab/behrend_4c_signed_asymmetric/lean/VerifyAxioms.lean` | `lab/behrend_4c_signed_asymmetric/lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyAxioms) |
| `lab/behrend_4c_world_record/lean/Behrend4cRecord.lean` | `lab/behrend_4c_world_record/lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Behrend4cRecord) |
| `lab/behrend_4c_world_record/lean/Behrend4cRecord/CarryExclusion.lean` | `lab/behrend_4c_world_record/lean` | `leanprover/lean4:v4.35.0` | 7 | 0 | no | lake target (lean_lib Behrend4cRecord) |
| `lab/behrend_4c_world_record/lean/Behrend4cRecord/CertParams.lean` | `lab/behrend_4c_world_record/lean` | `leanprover/lean4:v4.35.0` | 5 | 0 | no | lake target (lean_lib Behrend4cRecord) |
| `lab/behrend_4c_world_record/lean/Behrend4cRecord/RatMath.lean` | `lab/behrend_4c_world_record/lean` | `leanprover/lean4:v4.35.0` | 12 | 0 | no | lake target (lean_lib Behrend4cRecord) |
| `lab/behrend_4c_world_record/lean/Challenge.lean` | `lab/behrend_4c_world_record/lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Challenge) |
| `lab/behrend_4c_world_record/lean/Solution.lean` | `lab/behrend_4c_world_record/lean` | `leanprover/lean4:v4.35.0` | 7 | 0 | no | lake target (lean_lib Solution) |
| `lab/behrend_4c_world_record/lean/VerifyAxioms.lean` | `lab/behrend_4c_world_record/lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | in project dir; not a declared lake target |
| `lab/behrend_4c_world_record_v2/lean/Behrend4cV2.lean` | `lab/behrend_4c_world_record_v2/lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Behrend4cV2) |
| `lab/behrend_4c_world_record_v2/lean/Behrend4cV2/CarryExclusion.lean` | `lab/behrend_4c_world_record_v2/lean` | `leanprover/lean4:v4.35.0` | 7 | 0 | no | lake target (lean_lib Behrend4cV2) |
| `lab/behrend_4c_world_record_v2/lean/Behrend4cV2/CertParams.lean` | `lab/behrend_4c_world_record_v2/lean` | `leanprover/lean4:v4.35.0` | 5 | 0 | no | lake target (lean_lib Behrend4cV2) |
| `lab/behrend_4c_world_record_v2/lean/Behrend4cV2/RatMath.lean` | `lab/behrend_4c_world_record_v2/lean` | `leanprover/lean4:v4.35.0` | 12 | 0 | no | lake target (lean_lib Behrend4cV2) |
| `lab/behrend_4c_world_record_v2/lean/Challenge.lean` | `lab/behrend_4c_world_record_v2/lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Challenge) |
| `lab/behrend_4c_world_record_v2/lean/Solution.lean` | `lab/behrend_4c_world_record_v2/lean` | `leanprover/lean4:v4.35.0` | 6 | 0 | no | lake target (lean_lib Solution) |
| `lab/behrend_4c_world_record_v2/lean/VerifyAxioms.lean` | `lab/behrend_4c_world_record_v2/lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | in project dir; not a declared lake target |
| `lab/frontier_v21_chain/palomar/Challenge.lean` | `lab/frontier_v21_chain/palomar` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Challenge) |
| `lab/frontier_v21_chain/palomar/NonVacuity.lean` | `lab/frontier_v21_chain/palomar` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib NonVacuity) |
| `lab/frontier_v21_chain/palomar/Solution.lean` | `lab/frontier_v21_chain/palomar` | `leanprover/lean4:v4.35.0` | 31 | 0 | no | lake target (lean_lib Solution) |
| `lab/joint_frontier_v3/Higher.lean` | `lab/joint_frontier_v3` | `leanprover/lean4:v4.35.0` | 75 | 0 | no | lake target (lean_lib Higher) |
| `lab/joint_frontier_v3/LogTransfer.lean` | `lab/joint_frontier_v3` | `leanprover/lean4:v4.35.0` | 42 | 0 | no | lake target (lean_lib LogTransfer) |
| `lab/joint_frontier_v3/Radix.lean` | `lab/joint_frontier_v3` | `leanprover/lean4:v4.35.0` | 52 | 0 | no | lake target (lean_lib Radix) |
| `lab/joint_frontier_v3/Twelve.lean` | `lab/joint_frontier_v3` | `leanprover/lean4:v4.35.0` | 16 | 0 | no | lake target (lean_lib Twelve) |
| `lab/mor_q71_counting_bridge/Challenge.lean` | `lab/mor_q71_counting_bridge` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Challenge) |
| `lab/mor_q71_counting_bridge/MORQ71CountingBridge.lean` | `lab/mor_q71_counting_bridge` | `leanprover/lean4:v4.35.0` | 45 | 0 | no | lake target (lean_lib MORQ71CountingBridge) |
| `lab/mor_q71_counting_bridge/NonVacuity.lean` | `lab/mor_q71_counting_bridge` | `leanprover/lean4:v4.35.0` | 3 | 0 | no | lake target (lean_lib NonVacuity) |
| `lab/mor_q71_counting_bridge/Solution.lean` | `lab/mor_q71_counting_bridge` | `leanprover/lean4:v4.35.0` | 5 | 0 | no | lake target (lean_lib Solution) |
| `lab/mor_q71_counting_bridge/VerifyAxioms.lean` | `lab/mor_q71_counting_bridge` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyAxioms) |
| `lab/neon_spectral_sos/lean/Challenge.lean` | `lab/neon_spectral_sos/lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Challenge) |
| `lab/neon_spectral_sos/lean/NegativeTamperTest.lean` | `lab/neon_spectral_sos/lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | in project dir; not a declared lake target |
| `lab/neon_spectral_sos/lean/NeonSpectralSos.lean` | `lab/neon_spectral_sos/lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib NeonSpectralSos) |
| `lab/neon_spectral_sos/lean/NeonSpectralSos/Lasserre2BernoulliBarrier.lean` | `lab/neon_spectral_sos/lean` | `leanprover/lean4:v4.35.0` | 106 | 0 | no | lake target (lean_lib NeonSpectralSos) |
| `lab/neon_spectral_sos/lean/NeonSpectralSos/Lasserre2Certs23.lean` | `lab/neon_spectral_sos/lean` | `leanprover/lean4:v4.35.0` | 5 | 0 | no | lake target (lean_lib NeonSpectralSos) |
| `lab/neon_spectral_sos/lean/NeonSpectralSos/Lasserre2Certs29.lean` | `lab/neon_spectral_sos/lean` | `leanprover/lean4:v4.35.0` | 5 | 0 | no | lake target (lean_lib NeonSpectralSos) |
| `lab/neon_spectral_sos/lean/NeonSpectralSos/Lasserre2Certs31.lean` | `lab/neon_spectral_sos/lean` | `leanprover/lean4:v4.35.0` | 5 | 0 | no | lake target (lean_lib NeonSpectralSos) |
| `lab/neon_spectral_sos/lean/NeonSpectralSos/Lasserre2Certs37.lean` | `lab/neon_spectral_sos/lean` | `leanprover/lean4:v4.35.0` | 5 | 0 | no | lake target (lean_lib NeonSpectralSos) |
| `lab/neon_spectral_sos/lean/NeonSpectralSos/Lasserre2Certs41.lean` | `lab/neon_spectral_sos/lean` | `leanprover/lean4:v4.35.0` | 4 | 0 | no | lake target (lean_lib NeonSpectralSos) |
| `lab/neon_spectral_sos/lean/NeonSpectralSos/Lasserre2CertsA.lean` | `lab/neon_spectral_sos/lean` | `leanprover/lean4:v4.35.0` | 20 | 0 | no | lake target (lean_lib NeonSpectralSos) |
| `lab/neon_spectral_sos/lean/NeonSpectralSos/Lasserre2CertsB.lean` | `lab/neon_spectral_sos/lean` | `leanprover/lean4:v4.35.0` | 10 | 0 | no | lake target (lean_lib NeonSpectralSos) |
| `lab/neon_spectral_sos/lean/NeonSpectralSos/Lasserre2CyclicCore.lean` | `lab/neon_spectral_sos/lean` | `leanprover/lean4:v4.35.0` | 79 | 0 | no | lake target (lean_lib NeonSpectralSos) |
| `lab/neon_spectral_sos/lean/NeonSpectralSos/Lasserre2CyclicFast.lean` | `lab/neon_spectral_sos/lean` | `leanprover/lean4:v4.35.0` | 21 | 0 | no | lake target (lean_lib NeonSpectralSos) |
| `lab/neon_spectral_sos/lean/NeonSpectralSos/Lasserre2CyclicRowMerge.lean` | `lab/neon_spectral_sos/lean` | `leanprover/lean4:v4.35.0` | 19 | 0 | no | lake target (lean_lib NeonSpectralSos) |
| `lab/neon_spectral_sos/lean/NeonSpectralSos/Lasserre2CyclicStream.lean` | `lab/neon_spectral_sos/lean` | `leanprover/lean4:v4.35.0` | 18 | 0 | no | lake target (lean_lib NeonSpectralSos) |
| `lab/neon_spectral_sos/lean/NeonSpectralSos/Lasserre2CyclicTree.lean` | `lab/neon_spectral_sos/lean` | `leanprover/lean4:v4.35.0` | 11 | 0 | no | lake target (lean_lib NeonSpectralSos) |
| `lab/neon_spectral_sos/lean/NeonSpectralSos/Lasserre2CyclicWitness.lean` | `lab/neon_spectral_sos/lean` | `leanprover/lean4:v4.35.0` | 13 | 0 | no | lake target (lean_lib NeonSpectralSos) |
| `lab/neon_spectral_sos/lean/NeonSpectralSos/Order64AndN104.lean` | `lab/neon_spectral_sos/lean` | `leanprover/lean4:v4.35.0` | 30 | 0 | no | lake target (lean_lib NeonSpectralSos) |
| `lab/neon_spectral_sos/lean/NeonSpectralSos/PositionalGames.lean` | `lab/neon_spectral_sos/lean` | `leanprover/lean4:v4.35.0` | 28 | 0 | no | lake target (lean_lib NeonSpectralSos) |
| `lab/neon_spectral_sos/lean/NeonSpectralSos/PositionalGamesDag.lean` | `lab/neon_spectral_sos/lean` | `leanprover/lean4:v4.35.0` | 6 | 0 | no | lake target (lean_lib NeonSpectralSos) |
| `lab/neon_spectral_sos/lean/NeonSpectralSos/PositionalGamesProofs.lean` | `lab/neon_spectral_sos/lean` | `leanprover/lean4:v4.35.0` | 18 | 0 | no | lake target (lean_lib NeonSpectralSos) |
| `lab/neon_spectral_sos/lean/Solution.lean` | `lab/neon_spectral_sos/lean` | `leanprover/lean4:v4.35.0` | 8 | 0 | no | lake target (lean_lib Solution) |
| `lab/neon_spectral_sos/lean/VerifyAxioms.lean` | `lab/neon_spectral_sos/lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | in project dir; not a declared lake target |
| `lab/odd_cycle_infinite_family/lean/Challenge.lean` | `lab/odd_cycle_infinite_family/lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Challenge) |
| `lab/odd_cycle_infinite_family/lean/InfiniteFamily.lean` | `lab/odd_cycle_infinite_family/lean` | `leanprover/lean4:v4.35.0` | 15 | 0 | no | lake target (lean_lib InfiniteFamily) |
| `lab/odd_cycle_infinite_family/lean/Solution.lean` | `lab/odd_cycle_infinite_family/lean` | `leanprover/lean4:v4.35.0` | 5 | 0 | no | lake target (lean_lib Solution) |
| `lab/odd_cycle_infinite_family/lean/VerifyAxioms.lean` | `lab/odd_cycle_infinite_family/lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | in project dir; not a declared lake target |
| `lab/odd_cycle_infinite_family/lean/ZeroErrorFrontier.lean` | `lab/odd_cycle_infinite_family/lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib ZeroErrorFrontier) |
| `lab/odd_cycle_infinite_family/lean/ZeroErrorFrontier/CosetQuotient.lean` | `lab/odd_cycle_infinite_family/lean` | `leanprover/lean4:v4.35.0` | 38 | 0 | no | lake target (lean_lib ZeroErrorFrontier) |
| `lab/odd_cycle_infinite_family/lean/ZeroErrorFrontier/GraphCore.lean` | `lab/odd_cycle_infinite_family/lean` | `leanprover/lean4:v4.35.0` | 46 | 0 | no | lake target (lean_lib ZeroErrorFrontier) |
| `lab/odd_cycle_infinite_family/lean/ZeroErrorFrontier/SeparationCalculus.lean` | `lab/odd_cycle_infinite_family/lean` | `leanprover/lean4:v4.35.0` | 44 | 0 | no | lake target (lean_lib ZeroErrorFrontier) |
| `lab/odd_cycle_infinite_family/lean/ZeroErrorFrontier/WorldRecords.lean` | `lab/odd_cycle_infinite_family/lean` | `leanprover/lean4:v4.35.0` | 90 | 0 | no | lake target (lean_lib ZeroErrorFrontier) |
| `lab/omni_ag35_concrete_drat_71/ConcreteAG35.lean` | `lab/omni_ag35_concrete_drat_71` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib ConcreteAG35) |
| `lab/omni_ag35_concrete_drat_71/ConcreteAG35/Affine2D.lean` | `lab/omni_ag35_concrete_drat_71` | `leanprover/lean4:v4.35.0` | 37 | 0 | no | lake target (lean_lib ConcreteAG35) |
| `lab/omni_ag35_concrete_drat_71/ConcreteAG35/Affine3D.lean` | `lab/omni_ag35_concrete_drat_71` | `leanprover/lean4:v4.35.0` | 77 | 0 | no | lake target (lean_lib ConcreteAG35) |
| `lab/omni_ag35_concrete_drat_71/ConcreteAG35/VerifyAxioms.lean` | `lab/omni_ag35_concrete_drat_71` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib ConcreteAG35) |
| `lab/omni_class3_nilpotent_hardy142/NilpotentAndHardySpec.lean` | `lab/omni_class3_nilpotent_hardy142` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib NilpotentAndHardySpec) |
| `lab/omni_class3_nilpotent_hardy142/NilpotentAndHardySpec/Class3Nilpotent.lean` | `lab/omni_class3_nilpotent_hardy142` | `leanprover/lean4:v4.35.0` | 63 | 0 | no | lake target (lean_lib NilpotentAndHardySpec) |
| `lab/omni_class3_nilpotent_hardy142/NilpotentAndHardySpec/GameProofErdos142Spec.lean` | `lab/omni_class3_nilpotent_hardy142` | `leanprover/lean4:v4.35.0` | 9 | 0 | no | lake target (lean_lib NilpotentAndHardySpec) |
| `lab/omni_class3_nilpotent_hardy142/NilpotentAndHardySpec/VerifyAxioms.lean` | `lab/omni_class3_nilpotent_hardy142` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib NilpotentAndHardySpec) |
| `lab/omni_end_to_end_behrend_25053376/SignedTowerBehrend.lean` | `lab/omni_end_to_end_behrend_25053376` | `leanprover/lean4:v4.34.1` | 0 | 0 | no | lake target (lean_lib SignedTowerBehrend) |
| `lab/omni_end_to_end_behrend_25053376/SignedTowerBehrend/Cert0.lean` | `lab/omni_end_to_end_behrend_25053376` | `leanprover/lean4:v4.34.1` | 4 | 0 | no | lake target (lean_lib SignedTowerBehrend) |
| `lab/omni_end_to_end_behrend_25053376/SignedTowerBehrend/Cert1.lean` | `lab/omni_end_to_end_behrend_25053376` | `leanprover/lean4:v4.34.1` | 4 | 0 | no | lake target (lean_lib SignedTowerBehrend) |
| `lab/omni_end_to_end_behrend_25053376/SignedTowerBehrend/Cert2.lean` | `lab/omni_end_to_end_behrend_25053376` | `leanprover/lean4:v4.34.1` | 4 | 0 | no | lake target (lean_lib SignedTowerBehrend) |
| `lab/omni_end_to_end_behrend_25053376/SignedTowerBehrend/Cert3.lean` | `lab/omni_end_to_end_behrend_25053376` | `leanprover/lean4:v4.34.1` | 4 | 0 | no | lake target (lean_lib SignedTowerBehrend) |
| `lab/omni_end_to_end_behrend_25053376/SignedTowerBehrend/Cert4.lean` | `lab/omni_end_to_end_behrend_25053376` | `leanprover/lean4:v4.34.1` | 4 | 0 | no | lake target (lean_lib SignedTowerBehrend) |
| `lab/omni_end_to_end_behrend_25053376/SignedTowerBehrend/Cert5.lean` | `lab/omni_end_to_end_behrend_25053376` | `leanprover/lean4:v4.34.1` | 20 | 0 | no | lake target (lean_lib SignedTowerBehrend) |
| `lab/omni_end_to_end_behrend_25053376/SignedTowerBehrend/Defs.lean` | `lab/omni_end_to_end_behrend_25053376` | `leanprover/lean4:v4.34.1` | 11 | 0 | yes | lake target (lean_lib SignedTowerBehrend) |
| `lab/omni_end_to_end_behrend_25053376/SignedTowerBehrend/LatticeBridge.lean` | `lab/omni_end_to_end_behrend_25053376` | `leanprover/lean4:v4.34.1` | 22 | 0 | yes | lake target (lean_lib SignedTowerBehrend) |
| `lab/omni_end_to_end_behrend_25053376/SignedTowerBehrend/Main.lean` | `lab/omni_end_to_end_behrend_25053376` | `leanprover/lean4:v4.34.1` | 17 | 0 | yes | lake target (lean_lib SignedTowerBehrend) |
| `lab/omni_end_to_end_behrend_25053376/SignedTowerBehrend/PiecewiseLinear.lean` | `lab/omni_end_to_end_behrend_25053376` | `leanprover/lean4:v4.34.1` | 30 | 0 | yes | lake target (lean_lib SignedTowerBehrend) |
| `lab/omni_end_to_end_behrend_25053376/SignedTowerBehrend/TowerGeom.lean` | `lab/omni_end_to_end_behrend_25053376` | `leanprover/lean4:v4.34.1` | 48 | 0 | yes | lake target (lean_lib SignedTowerBehrend) |
| `lab/omni_end_to_end_behrend_25053376/SignedTowerBehrend/VerifyAxioms.lean` | `lab/omni_end_to_end_behrend_25053376` | `leanprover/lean4:v4.34.1` | 0 | 0 | no | lake target (lean_lib SignedTowerBehrend) |
| `lab/omni_end_to_end_behrend_25053376/SignedTowerBehrend/WitnessData.lean` | `lab/omni_end_to_end_behrend_25053376` | `leanprover/lean4:v4.34.1` | 39 | 0 | no | lake target (lean_lib SignedTowerBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/BridgeCore.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 42 | 0 | yes | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/Cert00.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/Cert01.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/Cert02.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/Cert03.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/Cert04.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/Cert05.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/Cert06.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/Cert07.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/Cert08.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/Cert09.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/Cert10.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/Cert11.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/Cert12.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/Cert13.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/Cert14.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/Cert15.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/CertAll.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 8 | 0 | no | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/CertCore.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/ChordLemma.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 8 | 0 | yes | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/Defs.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 11 | 0 | yes | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/LatticeBridge.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 22 | 0 | yes | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/Main.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 18 | 0 | yes | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/MarkChecks.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 6 | 0 | no | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/MarkConcavity.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 15 | 0 | yes | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/Params.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 28 | 0 | yes | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/PiecewiseBridge.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/ReductionCore.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 43 | 0 | yes | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/RowTowerGeom.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 44 | 0 | yes | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/RowTowerVol.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 25 | 0 | yes | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/VerifyAxioms.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/WitnessChecks.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 3 | 0 | no | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/WitnessS.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/WitnessS2.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/WitnessS3.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_end_to_end_row_memory_behrend_2505332611/RowMemoryBehrend/WitnessW.lean` | `lab/omni_end_to_end_row_memory_behrend_2505332611` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib RowMemoryBehrend) |
| `lab/omni_sharp_doubling_104_89/KnotErratum.lean` | `lab/omni_sharp_doubling_104_89` | `leanprover/lean4:v4.35.0` | 8 | 0 | no | in project dir; not a declared lake target |
| `lab/omni_sharp_doubling_104_89/SharpDoublingBarrier.lean` | `lab/omni_sharp_doubling_104_89` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib SharpDoublingBarrier) |
| `lab/omni_sharp_doubling_104_89/SharpDoublingBarrier/Barriers.lean` | `lab/omni_sharp_doubling_104_89` | `leanprover/lean4:v4.35.0` | 39 | 0 | no | lake target (lean_lib SharpDoublingBarrier) |
| `lab/omni_sharp_doubling_104_89/SharpDoublingBarrier/PeriodicPWL.lean` | `lab/omni_sharp_doubling_104_89` | `leanprover/lean4:v4.35.0` | 31 | 0 | no | lake target (lean_lib SharpDoublingBarrier) |
| `lab/omni_sharp_doubling_104_89/SharpDoublingBarrier/RothFiniteCert.lean` | `lab/omni_sharp_doubling_104_89` | `leanprover/lean4:v4.35.0` | 23 | 0 | no | lake target (lean_lib SharpDoublingBarrier) |
| `lab/omni_sharp_doubling_104_89/SharpDoublingBarrier/VerifyAxioms.lean` | `lab/omni_sharp_doubling_104_89` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib SharpDoublingBarrier) |
| `lab/omni_subquarter_erdos160_ratio16/SubquarterConsequences.lean` | `lab/omni_subquarter_erdos160_ratio16` | `leanprover/lean4:v4.34.1` | 0 | 0 | no | lake target (lean_lib SubquarterConsequences) |
| `lab/omni_subquarter_erdos160_ratio16/SubquarterConsequences/Erdos160Subquarter.lean` | `lab/omni_subquarter_erdos160_ratio16` | `leanprover/lean4:v4.34.1` | 4 | 0 | no | lake target (lean_lib SubquarterConsequences) |
| `lab/omni_subquarter_erdos160_ratio16/SubquarterConsequences/Rankin17AndRatioWindow16.lean` | `lab/omni_subquarter_erdos160_ratio16` | `leanprover/lean4:v4.34.1` | 32 | 0 | yes | lake target (lean_lib SubquarterConsequences) |
| `lab/omni_subquarter_erdos160_ratio16/SubquarterConsequences/SabatiniSubquarterGroups.lean` | `lab/omni_subquarter_erdos160_ratio16` | `leanprover/lean4:v4.34.1` | 4 | 0 | no | lake target (lean_lib SubquarterConsequences) |
| `lab/omni_subquarter_erdos160_ratio16/SubquarterConsequences/VerifyAxioms.lean` | `lab/omni_subquarter_erdos160_ratio16` | `leanprover/lean4:v4.34.1` | 0 | 0 | no | lake target (lean_lib SubquarterConsequences) |
| `lab/omni_unconditional_lasserre/UnconditionalLasserre.lean` | `lab/omni_unconditional_lasserre` | `leanprover/lean4:v4.34.1` | 0 | 0 | no | lake target (lean_lib UnconditionalLasserre) |
| `lab/omni_unconditional_lasserre/UnconditionalLasserre/CharacterAndOverlap.lean` | `lab/omni_unconditional_lasserre` | `leanprover/lean4:v4.34.1` | 47 | 0 | yes | lake target (lean_lib UnconditionalLasserre) |
| `lab/omni_unconditional_lasserre/UnconditionalLasserre/Constants.lean` | `lab/omni_unconditional_lasserre` | `leanprover/lean4:v4.34.1` | 18 | 0 | yes | lake target (lean_lib UnconditionalLasserre) |
| `lab/omni_unconditional_lasserre/UnconditionalLasserre/DominatingLaw.lean` | `lab/omni_unconditional_lasserre` | `leanprover/lean4:v4.34.1` | 22 | 0 | yes | lake target (lean_lib UnconditionalLasserre) |
| `lab/omni_unconditional_lasserre/UnconditionalLasserre/FourierExtraction.lean` | `lab/omni_unconditional_lasserre` | `leanprover/lean4:v4.34.1` | 34 | 0 | yes | lake target (lean_lib UnconditionalLasserre) |
| `lab/omni_unconditional_lasserre/UnconditionalLasserre/LinearIndepToggle.lean` | `lab/omni_unconditional_lasserre` | `leanprover/lean4:v4.34.1` | 11 | 0 | yes | lake target (lean_lib UnconditionalLasserre) |
| `lab/omni_unconditional_lasserre/UnconditionalLasserre/MainBarrier.lean` | `lab/omni_unconditional_lasserre` | `leanprover/lean4:v4.34.1` | 23 | 0 | yes | lake target (lean_lib UnconditionalLasserre) |
| `lab/omni_unconditional_lasserre/UnconditionalLasserre/VerifyAxioms.lean` | `lab/omni_unconditional_lasserre` | `leanprover/lean4:v4.34.1` | 0 | 0 | no | lake target (lean_lib UnconditionalLasserre) |
| `lab/planar_notch_obstruction/Falsify/BadBetaAboveEighth.lean` | `lab/planar_notch_obstruction` | `leanprover/lean4:v4.37.0-rc1` | 1 | 0 | no | in project dir; not a declared lake target |
| `lab/planar_notch_obstruction/Falsify/BadBetaAtTwelfth.lean` | `lab/planar_notch_obstruction` | `leanprover/lean4:v4.37.0-rc1` | 1 | 0 | no | in project dir; not a declared lake target |
| `lab/planar_notch_obstruction/Falsify/BadBound.lean` | `lab/planar_notch_obstruction` | `leanprover/lean4:v4.37.0-rc1` | 1 | 0 | no | in project dir; not a declared lake target |
| `lab/planar_notch_obstruction/NonVacuity.lean` | `lab/planar_notch_obstruction` | `leanprover/lean4:v4.37.0-rc1` | 5 | 0 | no | lake target (lean_lib NonVacuity) |
| `lab/planar_notch_obstruction/PalomarChallenge.lean` | `lab/planar_notch_obstruction` | `leanprover/lean4:v4.37.0-rc1` | 4 | 4 | yes | lake target (lean_lib PalomarChallenge) |
| `lab/planar_notch_obstruction/PalomarSolution.lean` | `lab/planar_notch_obstruction` | `leanprover/lean4:v4.37.0-rc1` | 4 | 0 | no | lake target (lean_lib PalomarSolution) |
| `lab/planar_notch_obstruction/PlanarNotch.lean` | `lab/planar_notch_obstruction` | `leanprover/lean4:v4.37.0-rc1` | 0 | 0 | no | lake target (lean_lib PlanarNotch) |
| `lab/planar_notch_obstruction/PlanarNotch/Core.lean` | `lab/planar_notch_obstruction` | `leanprover/lean4:v4.37.0-rc1` | 15 | 0 | yes | lake target (lean_lib PlanarNotch) |
| `lab/planar_notch_obstruction/PlanarNotch/Defs.lean` | `lab/planar_notch_obstruction` | `leanprover/lean4:v4.37.0-rc1` | 0 | 0 | yes | lake target (lean_lib PlanarNotch) |
| `lab/planar_notch_obstruction/PlanarNotch/FiniteGrid.lean` | `lab/planar_notch_obstruction` | `leanprover/lean4:v4.37.0-rc1` | 18 | 0 | no | lake target (lean_lib PlanarNotch) |
| `lab/planar_notch_obstruction/PlanarNotch/MeasureBridge.lean` | `lab/planar_notch_obstruction` | `leanprover/lean4:v4.37.0-rc1` | 3 | 0 | yes | lake target (lean_lib PlanarNotch) |
| `lab/planar_notch_obstruction/PlanarNotch/UniformGap.lean` | `lab/planar_notch_obstruction` | `leanprover/lean4:v4.37.0-rc1` | 14 | 0 | no | lake target (lean_lib PlanarNotch) |
| `lab/planar_notch_obstruction/VerifyAxioms.lean` | `lab/planar_notch_obstruction` | `leanprover/lean4:v4.37.0-rc1` | 0 | 0 | no | lake target (lean_lib VerifyAxioms) |
| `lab/post_szekeres_echo/PostSzekeresEcho.lean` | `lab/post_szekeres_echo` | `leanprover/lean4:v4.35.0` | 47 | 0 | no | lake target (lean_lib PostSzekeresEcho) |
| `lab/post_szekeres_echo/VerifyAxioms.lean` | `lab/post_szekeres_echo` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyAxioms) |
| `lab/remark67/FourSite.lean` | `lab/remark67` | `leanprover/lean4:v4.37.0-rc1` | 9 | 0 | yes | lake target (lean_lib FourSite) |
| `lab/remark67/Hinge.lean` | `lab/remark67` | `leanprover/lean4:v4.37.0-rc1` | 8 | 0 | yes | lake target (lean_lib Hinge) |
| `lab/remark67/Seam.lean` | `lab/remark67` | `leanprover/lean4:v4.37.0-rc1` | 11 | 0 | yes | lake target (lean_lib Seam) |
| `lab/sa3_refutes_8_over_21/Challenge.lean` | `lab/sa3_refutes_8_over_21` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Challenge) |
| `lab/sa3_refutes_8_over_21/NonVacuity.lean` | `lab/sa3_refutes_8_over_21` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib NonVacuity) |
| `lab/sa3_refutes_8_over_21/SA3Refutes8Over21.lean` | `lab/sa3_refutes_8_over_21` | `leanprover/lean4:v4.35.0` | 14 | 0 | no | lake target (lean_lib SA3Refutes8Over21) |
| `lab/sa3_refutes_8_over_21/Solution.lean` | `lab/sa3_refutes_8_over_21` | `leanprover/lean4:v4.35.0` | 4 | 0 | no | lake target (lean_lib Solution) |
| `lab/sa3_refutes_8_over_21/VerifyAxioms.lean` | `lab/sa3_refutes_8_over_21` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyAxioms) |
| `lab/slice_rank_torus_decay/SliceRankTorusDecay.lean` | `lab/slice_rank_torus_decay` | `leanprover/lean4:v4.35.0` | 84 | 0 | no | lake target (lean_lib SliceRankTorusDecay) |
| `lab/slice_rank_torus_decay/VerifyAxioms.lean` | `lab/slice_rank_torus_decay` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyAxioms) |
| `lab/torus_cap_bridge/lean/TorusCapBridge.lean` | `lab/torus_cap_bridge/lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib TorusCapBridge) |
| `lab/torus_cap_bridge/lean/TorusCapBridge/Cap3Unique.lean` | `lab/torus_cap_bridge/lean` | `leanprover/lean4:v4.35.0` | 17 | 0 | no | lake target (lean_lib TorusCapBridge) |
| `lab/torus_cap_bridge/lean/TorusCapBridge/Core.lean` | `lab/torus_cap_bridge/lean` | `leanprover/lean4:v4.35.0` | 37 | 0 | no | lake target (lean_lib TorusCapBridge) |
| `lab/torus_cap_bridge/lean/TorusCapBridge/Pellegrino20.lean` | `lab/torus_cap_bridge/lean` | `leanprover/lean4:v4.35.0` | 51 | 0 | no | lake target (lean_lib TorusCapBridge) |
| `lab/torus_cap_bridge/lean/TorusCapBridge/TorusVolume.lean` | `lab/torus_cap_bridge/lean` | `leanprover/lean4:v4.35.0` | 12 | 0 | no | lake target (lean_lib TorusCapBridge) |
| `lab/torus_cap_bridge/lean/VerifyAxioms.lean` | `lab/torus_cap_bridge/lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyAxioms) |
| `lab/uniform_doubling_k/Falsify/BadCeiling.lean` | `lab/uniform_doubling_k` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | in project dir; not a declared lake target |
| `lab/uniform_doubling_k/Falsify/BadGap.lean` | `lab/uniform_doubling_k` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | in project dir; not a declared lake target |
| `lab/uniform_doubling_k/Falsify/BadMonotonicity.lean` | `lab/uniform_doubling_k` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | in project dir; not a declared lake target |
| `lab/uniform_doubling_k/NonVacuity.lean` | `lab/uniform_doubling_k` | `leanprover/lean4:v4.35.0` | 9 | 0 | no | lake target (lean_lib NonVacuity) |
| `lab/uniform_doubling_k/PalomarChallenge.lean` | `lab/uniform_doubling_k` | `leanprover/lean4:v4.35.0` | 6 | 6 | no | lake target (lean_lib PalomarChallenge) |
| `lab/uniform_doubling_k/PalomarSolution.lean` | `lab/uniform_doubling_k` | `leanprover/lean4:v4.35.0` | 6 | 0 | no | lake target (lean_lib PalomarSolution) |
| `lab/uniform_doubling_k/UniformDoublingK.lean` | `lab/uniform_doubling_k` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib UniformDoublingK) |
| `lab/uniform_doubling_k/UniformDoublingK/Core.lean` | `lab/uniform_doubling_k` | `leanprover/lean4:v4.35.0` | 33 | 0 | no | lake target (lean_lib UniformDoublingK) |
| `lab/uniform_doubling_k/UniformDoublingK/Defs.lean` | `lab/uniform_doubling_k` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib UniformDoublingK) |
| `lab/uniform_doubling_k/UniformDoublingK/DualCerts.lean` | `lab/uniform_doubling_k` | `leanprover/lean4:v4.35.0` | 26 | 0 | no | lake target (lean_lib UniformDoublingK) |
| `lab/uniform_doubling_k/VerifyAxioms.lean` | `lab/uniform_doubling_k` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyAxioms) |
| `lab/uniform_prefix_k3_wall/Challenge.lean` | `lab/uniform_prefix_k3_wall` | `leanprover/lean4:v4.35.0` | 7 | 7 | no | lake target (lean_lib Challenge) |
| `lab/uniform_prefix_k3_wall/Solution.lean` | `lab/uniform_prefix_k3_wall` | `leanprover/lean4:v4.35.0` | 8 | 0 | no | lake target (lean_lib Solution) |
| `lab/uniform_prefix_k3_wall/UniformPrefixK3Wall.lean` | `lab/uniform_prefix_k3_wall` | `leanprover/lean4:v4.35.0` | 10 | 0 | no | lake target (lean_lib UniformPrefixK3Wall) |
| `lab/uniform_prefix_k3_wall/VerifyAxioms.lean` | `lab/uniform_prefix_k3_wall` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | in project dir; not a declared lake target |
| `lab/atlas_review_20261130/CutoffDensity.lean` | `lean` | `leanprover/lean4:v4.35.0` | 5 | 0 | no | lake target (lean_lib CutoffDensity) |
| `lab/cutoff22-23-55/Cutoff22Replay.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_exe cutoff22_replay) |
| `lab/cutoff22-future/BlockInduction.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib BlockInduction) |
| `lab/cutoff22-future/Compression.lean` | `lean` | `leanprover/lean4:v4.35.0` | 14 | 0 | no | lake target (lean_lib Compression) |
| `lab/cutoff22-future/ReplayBlocks.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_exe replay_blocks) |
| `lab/cutoff22-lower/Period78.lean` | `lean` | `leanprover/lean4:v4.35.0` | 15 | 0 | no | lake target (lean_lib Period78) |
| `lab/cutoff27-34/ReplayBlocks27.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_exe replay_blocks_27) |
| `lab/witness211/Witness211.lean` | `lean` | `leanprover/lean4:v4.35.0` | 4 | 0 | no | lake target (lean_lib Witness211) |
| `lean/AllKReducibleTowers.lean` | `lean` | `leanprover/lean4:v4.35.0` | 105 | 0 | no | lake target (lean_lib AllKReducibleTowers) |
| `lean/AvoiderEnforcerK3AllN.lean` | `lean` | `leanprover/lean4:v4.35.0` | 22 | 0 | no | lake target (lean_lib AvoiderEnforcerK3AllN) |
| `lean/AvoiderEnforcerK4Base.lean` | `lean` | `leanprover/lean4:v4.35.0` | 34 | 0 | no | lake target (lean_lib AvoiderEnforcerK4Base) |
| `lean/AvoiderEnforcerK4Lockin.lean` | `lean` | `leanprover/lean4:v4.35.0` | 7 | 0 | no | lake target (lean_lib AvoiderEnforcerK4Lockin) |
| `lean/AvoiderEnforcerK4LockinCore.lean` | `lean` | `leanprover/lean4:v4.35.0` | 35 | 0 | no | lake target (lean_lib AvoiderEnforcerK4LockinCore) |
| `lean/AvoiderEnforcerK4LockinS0.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib AvoiderEnforcerK4LockinS0) |
| `lean/AvoiderEnforcerK4LockinS1.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib AvoiderEnforcerK4LockinS1) |
| `lean/AvoiderEnforcerK4LockinS2.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib AvoiderEnforcerK4LockinS2) |
| `lean/AvoiderEnforcerK4LockinS3.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib AvoiderEnforcerK4LockinS3) |
| `lean/AvoiderEnforcerK4LockinS4.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib AvoiderEnforcerK4LockinS4) |
| `lean/AvoiderEnforcerK4LockinS5.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib AvoiderEnforcerK4LockinS5) |
| `lean/AvoiderEnforcerK4LockinS6.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib AvoiderEnforcerK4LockinS6) |
| `lean/AvoiderEnforcerK4LockinS7.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib AvoiderEnforcerK4LockinS7) |
| `lean/AvoiderEnforcerK4LockinTable.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib AvoiderEnforcerK4LockinTable) |
| `lean/AvoiderEnforcerK4N16Shard0.lean` | `lean` | `leanprover/lean4:v4.35.0` | 9 | 0 | no | lake target (lean_lib AvoiderEnforcerK4N16Shard0) |
| `lean/AvoiderEnforcerK4N16Shard1.lean` | `lean` | `leanprover/lean4:v4.35.0` | 9 | 0 | no | lake target (lean_lib AvoiderEnforcerK4N16Shard1) |
| `lean/AvoiderEnforcerK4N16Shard2.lean` | `lean` | `leanprover/lean4:v4.35.0` | 9 | 0 | no | lake target (lean_lib AvoiderEnforcerK4N16Shard2) |
| `lean/AvoiderEnforcerK4N16Shard3.lean` | `lean` | `leanprover/lean4:v4.35.0` | 9 | 0 | no | lake target (lean_lib AvoiderEnforcerK4N16Shard3) |
| `lean/AvoiderEnforcerK4N16Shard4.lean` | `lean` | `leanprover/lean4:v4.35.0` | 9 | 0 | no | lake target (lean_lib AvoiderEnforcerK4N16Shard4) |
| `lean/AvoiderEnforcerK4N16Shard5.lean` | `lean` | `leanprover/lean4:v4.35.0` | 9 | 0 | no | lake target (lean_lib AvoiderEnforcerK4N16Shard5) |
| `lean/AvoiderEnforcerK4N16Shard6.lean` | `lean` | `leanprover/lean4:v4.35.0` | 9 | 0 | no | lake target (lean_lib AvoiderEnforcerK4N16Shard6) |
| `lean/AvoiderEnforcerK4N16Shard7.lean` | `lean` | `leanprover/lean4:v4.35.0` | 9 | 0 | no | lake target (lean_lib AvoiderEnforcerK4N16Shard7) |
| `lean/AvoiderEnforcerK4N16Table.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib AvoiderEnforcerK4N16Table) |
| `lean/AvoiderEnforcerK4N16Table0.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib AvoiderEnforcerK4N16Table0) |
| `lean/AvoiderEnforcerK4N16Table1.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib AvoiderEnforcerK4N16Table1) |
| `lean/AvoiderEnforcerK4N16Theory.lean` | `lean` | `leanprover/lean4:v4.35.0` | 14 | 0 | no | lake target (lean_lib AvoiderEnforcerK4N16Theory) |
| `lean/AvoiderEnforcerK4N16Uncond.lean` | `lean` | `leanprover/lean4:v4.35.0` | 8 | 0 | no | lake target (lean_lib AvoiderEnforcerK4N16Uncond) |
| `lean/AvoiderEnforcerK4N16X0.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib AvoiderEnforcerK4N16X0) |
| `lean/AvoiderEnforcerK4N16X1.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib AvoiderEnforcerK4N16X1) |
| `lean/AvoiderEnforcerK4N16X2.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib AvoiderEnforcerK4N16X2) |
| `lean/AvoiderEnforcerK4N16X3.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib AvoiderEnforcerK4N16X3) |
| `lean/AvoiderEnforcerK4N16X4.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib AvoiderEnforcerK4N16X4) |
| `lean/AvoiderEnforcerK4N16X5.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib AvoiderEnforcerK4N16X5) |
| `lean/AvoiderEnforcerK4N16X6.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib AvoiderEnforcerK4N16X6) |
| `lean/AvoiderEnforcerK4N16X7.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib AvoiderEnforcerK4N16X7) |
| `lean/AvoiderEnforcerK4Unconditional.lean` | `lean` | `leanprover/lean4:v4.35.0` | 5 | 0 | no | lake target (lean_lib AvoiderEnforcerK4Unconditional) |
| `lean/AvoiderEnforcerOscillation.lean` | `lean` | `leanprover/lean4:v4.35.0` | 7 | 0 | no | lake target (lean_lib AvoiderEnforcerOscillation) |
| `lean/AvoiderEnforcerTheory.lean` | `lean` | `leanprover/lean4:v4.35.0` | 74 | 0 | no | lake target (lean_lib AvoiderEnforcerTheory) |
| `lean/BaerNilpotentAndArfProduct.lean` | `lean` | `leanprover/lean4:v4.35.0` | 78 | 0 | no | lake target (lean_lib BaerNilpotentAndArfProduct) |
| `lean/BehrendDigitTransfer.lean` | `lean` | `leanprover/lean4:v4.35.0` | 26 | 0 | no | lake target (lean_lib BehrendDigitTransfer) |
| `lean/BehrendTransferHypotheses.lean` | `lean` | `leanprover/lean4:v4.35.0` | 5 | 0 | no | lake target (lean_lib BehrendTransferHypotheses) |
| `lean/BlockTransfer.lean` | `lean` | `leanprover/lean4:v4.35.0` | 4 | 0 | no | lake target (lean_lib BlockTransfer) |
| `lean/BlockTransferFirstProgression.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib BlockTransferFirstProgression) |
| `lean/CapSetSATowerExact.lean` | `lean` | `leanprover/lean4:v4.35.0` | 135 | 0 | no | lake target (lean_lib CapSetSATowerExact) |
| `lean/CertificateGap.lean` | `lean` | `leanprover/lean4:v4.35.0` | 23 | 0 | no | lake target (lean_lib CertificateGap) |
| `lean/CompositeCutoffLaws.lean` | `lean` | `leanprover/lean4:v4.35.0` | 45 | 0 | no | lake target (lean_lib CompositeCutoffLaws) |
| `lean/CriticalLasserreLinearBarrier.lean` | `lean` | `leanprover/lean4:v4.35.0` | 66 | 0 | no | lake target (lean_lib CriticalLasserreLinearBarrier) |
| `lean/CsajbokNagyAllMSat.lean` | `lean` | `leanprover/lean4:v4.35.0` | 26 | 0 | no | lake target (lean_lib CsajbokNagyAllMSat) |
| `lean/CsajbokNagyCyclicSat.lean` | `lean` | `leanprover/lean4:v4.35.0` | 28 | 0 | no | lake target (lean_lib CsajbokNagyCyclicSat) |
| `lean/CsajbokNagySaturation.lean` | `lean` | `leanprover/lean4:v4.35.0` | 31 | 0 | no | lake target (lean_lib CsajbokNagySaturation) |
| `lean/Cutoff19Layer.lean` | `lean` | `leanprover/lean4:v4.35.0` | 5 | 0 | no | lake target (lean_lib Cutoff19Layer) |
| `lean/Cutoff19LayerBase.lean` | `lean` | `leanprover/lean4:v4.35.0` | 14 | 0 | no | lake target (lean_lib Cutoff19LayerBase) |
| `lean/Cutoff19LayerClass.lean` | `lean` | `leanprover/lean4:v4.35.0` | 13 | 0 | no | lake target (lean_lib Cutoff19LayerClass) |
| `lean/Cutoff19LayerCount.lean` | `lean` | `leanprover/lean4:v4.35.0` | 9 | 0 | no | lake target (lean_lib Cutoff19LayerCount) |
| `lean/Cutoff19LayerExceptional.lean` | `lean` | `leanprover/lean4:v4.35.0` | 4 | 0 | no | lake target (lean_lib Cutoff19LayerExceptional) |
| `lean/Cutoff19LayerFull.lean` | `lean` | `leanprover/lean4:v4.35.0` | 3 | 0 | no | lake target (lean_lib Cutoff19LayerFull) |
| `lean/Cutoff19LayerGeneral.lean` | `lean` | `leanprover/lean4:v4.35.0` | 7 | 0 | no | lake target (lean_lib Cutoff19LayerGeneral) |
| `lean/Cutoff19LayerKeys.lean` | `lean` | `leanprover/lean4:v4.35.0` | 4 | 0 | no | lake target (lean_lib Cutoff19LayerKeys) |
| `lean/Cutoff19LayerLegal.lean` | `lean` | `leanprover/lean4:v4.35.0` | 13 | 0 | no | lake target (lean_lib Cutoff19LayerLegal) |
| `lean/Cutoff19LayerLower.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib Cutoff19LayerLower) |
| `lean/Cutoff19LayerPersistent.lean` | `lean` | `leanprover/lean4:v4.35.0` | 4 | 0 | no | lake target (lean_lib Cutoff19LayerPersistent) |
| `lean/Cutoff19LayerReduction.lean` | `lean` | `leanprover/lean4:v4.35.0` | 8 | 0 | no | lake target (lean_lib Cutoff19LayerReduction) |
| `lean/Cutoff19LayerSites.lean` | `lean` | `leanprover/lean4:v4.35.0` | 6 | 0 | no | lake target (lean_lib Cutoff19LayerSites) |
| `lean/Cutoff19LayerSparse.lean` | `lean` | `leanprover/lean4:v4.35.0` | 10 | 0 | no | lake target (lean_lib Cutoff19LayerSparse) |
| `lean/Cutoff19LayerSpecBase.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Cutoff19LayerSpecBase) |
| `lean/Cutoff19LayerSpectrum.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib Cutoff19LayerSpectrum) |
| `lean/Cutoff19LayerUpper.lean` | `lean` | `leanprover/lean4:v4.35.0` | 4 | 0 | no | lake target (lean_lib Cutoff19LayerUpper) |
| `lean/Cutoff19Plateau.lean` | `lean` | `leanprover/lean4:v4.35.0` | 5 | 0 | no | lake target (lean_lib Cutoff19Plateau) |
| `lean/Cutoff19Rigidity.lean` | `lean` | `leanprover/lean4:v4.35.0` | 14 | 0 | no | lake target (lean_lib Cutoff19Rigidity) |
| `lean/Cutoff19Steps.lean` | `lean` | `leanprover/lean4:v4.35.0` | 6 | 0 | no | lake target (lean_lib Cutoff19Steps) |
| `lean/Cutoff19Tree.lean` | `lean` | `leanprover/lean4:v4.35.0` | 5 | 0 | no | lake target (lean_lib Cutoff19Tree) |
| `lean/Cutoff22Induction.lean` | `lean` | `leanprover/lean4:v4.35.0` | 8 | 0 | no | lake target (lean_lib Cutoff22Induction) |
| `lean/Cutoff23Plateau.lean` | `lean` | `leanprover/lean4:v4.35.0` | 12 | 0 | no | lake target (lean_lib Cutoff23Plateau) |
| `lean/Cutoff27Period35.lean` | `lean` | `leanprover/lean4:v4.35.0` | 12 | 0 | no | lake target (lean_lib Cutoff27Period35) |
| `lean/Cutoff27Period54.lean` | `lean` | `leanprover/lean4:v4.35.0` | 24 | 0 | no | lake target (lean_lib Cutoff27Period54) |
| `lean/Cutoff27Plateau.lean` | `lean` | `leanprover/lean4:v4.35.0` | 8 | 0 | no | lake target (lean_lib Cutoff27Plateau) |
| `lean/Cutoff52Plateau.lean` | `lean` | `leanprover/lean4:v4.35.0` | 32 | 0 | no | lake target (lean_lib Cutoff52Plateau) |
| `lean/Cutoff5_25.lean` | `lean` | `leanprover/lean4:v4.35.0` | 14 | 0 | no | lake target (lean_lib Cutoff5_25) |
| `lean/Cutoff65Plateau.lean` | `lean` | `leanprover/lean4:v4.35.0` | 12 | 0 | no | lake target (lean_lib Cutoff65Plateau) |
| `lean/Cutoff69Plateau.lean` | `lean` | `leanprover/lean4:v4.35.0` | 12 | 0 | no | lake target (lean_lib Cutoff69Plateau) |
| `lean/CutoffFrontierExt.lean` | `lean` | `leanprover/lean4:v4.35.0` | 26 | 0 | no | lake target (lean_lib CutoffFrontierExt) |
| `lean/CutoffFrontierV021.lean` | `lean` | `leanprover/lean4:v4.35.0` | 14 | 0 | no | in project dir; not a declared lake target |
| `lean/CutoffK7ExactLadder.lean` | `lean` | `leanprover/lean4:v4.35.0` | 22 | 0 | no | lake target (lean_lib CutoffK7ExactLadder) |
| `lean/CutoffUniversalCompositeLaws.lean` | `lean` | `leanprover/lean4:v4.35.0` | 45 | 0 | no | lake target (lean_lib CutoffUniversalCompositeLaws) |
| `lean/CutoffWindow.lean` | `lean` | `leanprover/lean4:v4.35.0` | 17 | 0 | no | lake target (lean_lib CutoffWindow) |
| `lean/CyclicSA3H4Transition.lean` | `lean` | `leanprover/lean4:v4.35.0` | 57 | 0 | no | lake target (lean_lib CyclicSA3H4Transition) |
| `lean/CyclicSaturationSqrt.lean` | `lean` | `leanprover/lean4:v4.35.0` | 20 | 0 | no | lake target (lean_lib CyclicSaturationSqrt) |
| `lean/Debug.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | in project dir; not a declared lake target |
| `lean/Erdos142Core.lean` | `lean` | `leanprover/lean4:v4.35.0` | 9 | 0 | no | lake target (lean_lib Erdos142Core) |
| `lean/Erdos142Patched.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 1 | no | lake target (lean_lib Erdos142Patched) |
| `lean/ErdosSelfridgeKAP.lean` | `lean` | `leanprover/lean4:v4.35.0` | 91 | 0 | no | lake target (lean_lib ErdosSelfridgeKAP) |
| `lean/Exponent4GroupBound.lean` | `lean` | `leanprover/lean4:v4.35.0` | 22 | 0 | no | lake target (lean_lib Exponent4GroupBound) |
| `lean/ExportG2Counter.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | in project dir; not a declared lake target |
| `lean/ExportProgressionClauses.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | in project dir; not a declared lake target |
| `lean/Extraspecial3APEscape.lean` | `lean` | `leanprover/lean4:v4.35.0` | 68 | 0 | no | lake target (lean_lib Extraspecial3APEscape) |
| `lean/ExtraspecialExactArfWitt.lean` | `lean` | `leanprover/lean4:v4.35.0` | 85 | 0 | no | lake target (lean_lib ExtraspecialExactArfWitt) |
| `lean/FiniteFrontier.lean` | `lean` | `leanprover/lean4:v4.35.0` | 12 | 0 | no | lake target (lean_lib FiniteFrontier) |
| `lean/FrontierV022Cert.lean` | `lean` | `leanprover/lean4:v4.35.0` | 29 | 0 | no | lake target (lean_lib FrontierV022Cert) |
| `lean/FrontierV023Cert.lean` | `lean` | `leanprover/lean4:v4.35.0` | 30 | 0 | no | lake target (lean_lib FrontierV023Cert) |
| `lean/G2SequentialCounter.lean` | `lean` | `leanprover/lean4:v4.35.0` | 15 | 0 | no | lake target (lean_lib G2SequentialCounter) |
| `lean/GapHistory.lean` | `lean` | `leanprover/lean4:v4.35.0` | 10 | 0 | no | lake target (lean_lib GapHistory) |
| `lean/GeneralCompression.lean` | `lean` | `leanprover/lean4:v4.35.0` | 10 | 0 | no | lake target (lean_lib GeneralCompression) |
| `lean/GreenWolfFiniteTransfer.lean` | `lean` | `leanprover/lean4:v4.35.0` | 31 | 0 | no | lake target (lean_lib GreenWolfFiniteTransfer) |
| `lean/GrokMaxCardBitFast49.lean` | `lean` | `leanprover/lean4:v4.35.0` | 5 | 0 | no | lake target (lean_lib GrokMaxCardBitFast49) |
| `lean/GrokMaxCardBitFast49Eq.lean` | `lean` | `leanprover/lean4:v4.35.0` | 3 | 0 | no | lake target (lean_lib GrokMaxCardBitFast49Eq) |
| `lean/GrokMaxCardBitFast49Skip.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib GrokMaxCardBitFast49Skip) |
| `lean/GrokMaxCardBitFast49Take.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib GrokMaxCardBitFast49Take) |
| `lean/GrokMaxCardBitFast49Take01.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib GrokMaxCardBitFast49Take01) |
| `lean/GrokMaxCardBitFast49Take0Skip1.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib GrokMaxCardBitFast49Take0Skip1) |
| `lean/GrokMaxCardBitFast50.lean` | `lean` | `leanprover/lean4:v4.35.0` | 3 | 0 | no | in project dir; not a declared lake target |
| `lean/GrokMaxCardBitFast51.lean` | `lean` | `leanprover/lean4:v4.35.0` | 3 | 0 | no | in project dir; not a declared lake target |
| `lean/GrokMaxCardBitFast52.lean` | `lean` | `leanprover/lean4:v4.35.0` | 4 | 0 | no | in project dir; not a declared lake target |
| `lean/GrokMaxCardBitmaskExt.lean` | `lean` | `leanprover/lean4:v4.35.0` | 11 | 0 | no | lake target (lean_lib GrokMaxCardBitmaskExt) |
| `lean/GrokMaxCardBitmaskExt46.lean` | `lean` | `leanprover/lean4:v4.35.0` | 5 | 0 | no | lake target (lean_lib GrokMaxCardBitmaskExt46) |
| `lean/GrokMaxCardBitmaskExt47.lean` | `lean` | `leanprover/lean4:v4.35.0` | 5 | 0 | no | lake target (lean_lib GrokMaxCardBitmaskExt47) |
| `lean/GrokMaxCardBitmaskExt48.lean` | `lean` | `leanprover/lean4:v4.35.0` | 5 | 0 | no | lake target (lean_lib GrokMaxCardBitmaskExt48) |
| `lean/GrokMaxCardBitmaskExt49.lean` | `lean` | `leanprover/lean4:v4.35.0` | 5 | 0 | no | lake target (lean_lib GrokMaxCardBitmaskExt49) |
| `lean/GrokMaxCardBitmaskExt50.lean` | `lean` | `leanprover/lean4:v4.35.0` | 5 | 0 | no | lake target (lean_lib GrokMaxCardBitmaskExt50) |
| `lean/GrokMaxCardBitmaskExtTable.lean` | `lean` | `leanprover/lean4:v4.35.0` | 3 | 0 | no | lake target (lean_lib GrokMaxCardBitmaskExtTable) |
| `lean/H5AffineCap.lean` | `lean` | `leanprover/lean4:v4.35.0` | 52 | 0 | no | lake target (lean_lib H5AffineCap) |
| `lean/HeisenbergH5.lean` | `lean` | `leanprover/lean4:v4.35.0` | 54 | 0 | no | lake target (lean_lib HeisenbergH5) |
| `lean/HigherCutoffsFrontier.lean` | `lean` | `leanprover/lean4:v4.35.0` | 41 | 0 | no | lake target (lean_lib HigherCutoffsFrontier) |
| `lean/HigherKSaturation.lean` | `lean` | `leanprover/lean4:v4.35.0` | 19 | 0 | no | in project dir; not a declared lake target |
| `lean/HigherOrderLasserreBarrier.lean` | `lean` | `leanprover/lean4:v4.35.0` | 90 | 0 | no | lake target (lean_lib HigherOrderLasserreBarrier) |
| `lean/IntervalLaws.lean` | `lean` | `leanprover/lean4:v4.35.0` | 5 | 0 | no | lake target (lean_lib IntervalLaws) |
| `lean/IntervalMaximum.lean` | `lean` | `leanprover/lean4:v4.35.0` | 6 | 0 | no | lake target (lean_lib IntervalMaximum) |
| `lean/K6RothEscape.lean` | `lean` | `leanprover/lean4:v4.35.0` | 39 | 0 | no | lake target (lean_lib K6RothEscape) |
| `lean/KaringulaLovettSliceRank.lean` | `lean` | `leanprover/lean4:v4.35.0` | 55 | 0 | no | lake target (lean_lib KaringulaLovettSliceRank) |
| `lean/KrawtchoukLocalizingHypergraphs.lean` | `lean` | `leanprover/lean4:v4.35.0` | 23 | 0 | no | lake target (lean_lib KrawtchoukLocalizingHypergraphs) |
| `lean/Lasserre2AbelianMonoidal.lean` | `lean` | `leanprover/lean4:v4.35.0` | 71 | 0 | no | lake target (lean_lib Lasserre2AbelianMonoidal) |
| `lean/Lasserre2AllOddAbelian.lean` | `lean` | `leanprover/lean4:v4.35.0` | 127 | 0 | no | lake target (lean_lib Lasserre2AllOddAbelian) |
| `lean/Lasserre2AllPrimesCapSet.lean` | `lean` | `leanprover/lean4:v4.35.0` | 184 | 0 | no | lake target (lean_lib Lasserre2AllPrimesCapSet) |
| `lean/Lasserre2CapSetBarrier.lean` | `lean` | `leanprover/lean4:v4.35.0` | 70 | 0 | no | lake target (lean_lib Lasserre2CapSetBarrier) |
| `lean/Lasserre2Cert.lean` | `lean` | `leanprover/lean4:v4.35.0` | 116 | 0 | no | lake target (lean_lib Lasserre2Cert) |
| `lean/Lasserre2DPhaseDiagramMaster.lean` | `lean` | `leanprover/lean4:v4.35.0` | 25 | 0 | no | lake target (lean_lib Lasserre2DPhaseDiagramMaster) |
| `lean/Lasserre2LinearBarrier.lean` | `lean` | `leanprover/lean4:v4.35.0` | 58 | 0 | no | lake target (lean_lib Lasserre2LinearBarrier) |
| `lean/Lasserre2LinearBarrier10.lean` | `lean` | `leanprover/lean4:v4.35.0` | 44 | 0 | no | lake target (lean_lib Lasserre2LinearBarrier10) |
| `lean/Lasserre2LocSubBoundary.lean` | `lean` | `leanprover/lean4:v4.35.0` | 49 | 0 | no | lake target (lean_lib Lasserre2LocSubBoundary) |
| `lean/Lasserre2LocalizingCapSet.lean` | `lean` | `leanprover/lean4:v4.35.0` | 26 | 0 | no | lake target (lean_lib Lasserre2LocalizingCapSet) |
| `lean/Lasserre2LocalizingH3.lean` | `lean` | `leanprover/lean4:v4.35.0` | 13 | 0 | no | lake target (lean_lib Lasserre2LocalizingH3) |
| `lean/Lasserre2Sharp10.lean` | `lean` | `leanprover/lean4:v4.35.0` | 36 | 0 | no | lake target (lean_lib Lasserre2Sharp10) |
| `lean/Lasserre2SharpN10.lean` | `lean` | `leanprover/lean4:v4.35.0` | 41 | 0 | no | lake target (lean_lib Lasserre2SharpN10) |
| `lean/Lasserre2SharpTenth.lean` | `lean` | `leanprover/lean4:v4.35.0` | 34 | 0 | no | lake target (lean_lib Lasserre2SharpTenth) |
| `lean/Lasserre3BarrierH3.lean` | `lean` | `leanprover/lean4:v4.35.0` | 34 | 0 | no | lake target (lean_lib Lasserre3BarrierH3) |
| `lean/Lasserre3CapSetAff.lean` | `lean` | `leanprover/lean4:v4.35.0` | 150 | 0 | no | lake target (lean_lib Lasserre3CapSetAff) |
| `lean/Lasserre3CapSetBarrier.lean` | `lean` | `leanprover/lean4:v4.35.0` | 88 | 0 | no | lake target (lean_lib Lasserre3CapSetBarrier) |
| `lean/Lasserre3CapSetCert.lean` | `lean` | `leanprover/lean4:v4.35.0` | 64 | 0 | no | lake target (lean_lib Lasserre3CapSetCert) |
| `lean/Lasserre3CapSetClosure.lean` | `lean` | `leanprover/lean4:v4.35.0` | 64 | 0 | no | lake target (lean_lib Lasserre3CapSetClosure) |
| `lean/Lasserre3CapSetClosureData.lean` | `lean` | `leanprover/lean4:v4.35.0` | 9 | 0 | no | lake target (lean_lib Lasserre3CapSetClosureData) |
| `lean/Lasserre3CapSetData.lean` | `lean` | `leanprover/lean4:v4.35.0` | 37 | 0 | no | lake target (lean_lib Lasserre3CapSetData) |
| `lean/Lasserre3CapSetF33Exact.lean` | `lean` | `leanprover/lean4:v4.35.0` | 110 | 0 | no | lake target (lean_lib Lasserre3CapSetF33Exact) |
| `lean/Lasserre3CapSetLinearBarrier.lean` | `lean` | `leanprover/lean4:v4.35.0` | 227 | 0 | no | lake target (lean_lib Lasserre3CapSetLinearBarrier) |
| `lean/Lasserre3CapSetPG3.lean` | `lean` | `leanprover/lean4:v4.35.0` | 54 | 0 | no | lake target (lean_lib Lasserre3CapSetPG3) |
| `lean/Lasserre3CapSetPG3Blocks.lean` | `lean` | `leanprover/lean4:v4.35.0` | 22 | 0 | no | lake target (lean_lib Lasserre3CapSetPG3Blocks) |
| `lean/Lasserre3CapSetPG3Data.lean` | `lean` | `leanprover/lean4:v4.35.0` | 13 | 0 | no | lake target (lean_lib Lasserre3CapSetPG3Data) |
| `lean/Lasserre3CapSetPG3Greedy.lean` | `lean` | `leanprover/lean4:v4.35.0` | 15 | 0 | no | lake target (lean_lib Lasserre3CapSetPG3Greedy) |
| `lean/Lasserre3CapSetPG3Pullback.lean` | `lean` | `leanprover/lean4:v4.35.0` | 67 | 0 | no | lake target (lean_lib Lasserre3CapSetPG3Pullback) |
| `lean/Lasserre3CapSetPairs.lean` | `lean` | `leanprover/lean4:v4.35.0` | 20 | 0 | no | lake target (lean_lib Lasserre3CapSetPairs) |
| `lean/Lasserre3CapSetPhase.lean` | `lean` | `leanprover/lean4:v4.35.0` | 199 | 0 | no | lake target (lean_lib Lasserre3CapSetPhase) |
| `lean/Lasserre3CapSetPoly.lean` | `lean` | `leanprover/lean4:v4.35.0` | 82 | 0 | no | lake target (lean_lib Lasserre3CapSetPoly) |
| `lean/Lasserre3CapSetUpper.lean` | `lean` | `leanprover/lean4:v4.35.0` | 43 | 0 | no | lake target (lean_lib Lasserre3CapSetUpper) |
| `lean/Lasserre3CyclicDual17.lean` | `lean` | `leanprover/lean4:v4.35.0` | 33 | 0 | no | lake target (lean_lib Lasserre3CyclicDual17) |
| `lean/Lasserre3CyclicDual19.lean` | `lean` | `leanprover/lean4:v4.35.0` | 38 | 0 | no | lake target (lean_lib Lasserre3CyclicDual19) |
| `lean/Lasserre3CyclicDualSmall.lean` | `lean` | `leanprover/lean4:v4.35.0` | 17 | 0 | no | lake target (lean_lib Lasserre3CyclicDualSmall) |
| `lean/Lasserre3CyclicFastCheck.lean` | `lean` | `leanprover/lean4:v4.35.0` | 11 | 0 | no | lake target (lean_lib Lasserre3CyclicFastCheck) |
| `lean/Lasserre3CyclicP23B0.lean` | `lean` | `leanprover/lean4:v4.35.0` | 4 | 0 | no | lake target (lean_lib Lasserre3CyclicP23B0) |
| `lean/Lasserre3CyclicPhaseTheory.lean` | `lean` | `leanprover/lean4:v4.35.0` | 37 | 0 | no | lake target (lean_lib Lasserre3CyclicPhaseTheory) |
| `lean/Lasserre3CyclicPhaseTransition.lean` | `lean` | `leanprover/lean4:v4.35.0` | 5 | 0 | no | lake target (lean_lib Lasserre3CyclicPhaseTransition) |
| `lean/Lasserre3CyclicSOS.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib Lasserre3CyclicSOS) |
| `lean/Lasserre3DualCerts.lean` | `lean` | `leanprover/lean4:v4.35.0` | 8 | 0 | no | lake target (lean_lib Lasserre3DualCerts) |
| `lean/Lasserre3H4BarrierMain.lean` | `lean` | `leanprover/lean4:v4.35.0` | 25 | 0 | no | lake target (lean_lib Lasserre3H4BarrierMain) |
| `lean/Lasserre3H4Basis.lean` | `lean` | `leanprover/lean4:v4.35.0` | 103 | 0 | no | lake target (lean_lib Lasserre3H4Basis) |
| `lean/Lasserre3H4Final.lean` | `lean` | `leanprover/lean4:v4.35.0` | 4 | 0 | no | lake target (lean_lib Lasserre3H4Final) |
| `lean/Lasserre3H4LinearBarrier.lean` | `lean` | `leanprover/lean4:v4.35.0` | 148 | 0 | no | lake target (lean_lib Lasserre3H4LinearBarrier) |
| `lean/Lasserre3H4RowSums.lean` | `lean` | `leanprover/lean4:v4.35.0` | 56 | 0 | no | lake target (lean_lib Lasserre3H4RowSums) |
| `lean/Lasserre3LinearBarrierH4.lean` | `lean` | `leanprover/lean4:v4.35.0` | 32 | 0 | no | lake target (lean_lib Lasserre3LinearBarrierH4) |
| `lean/Lasserre3LocH4.lean` | `lean` | `leanprover/lean4:v4.35.0` | 56 | 0 | no | lake target (lean_lib Lasserre3LocH4) |
| `lean/Lasserre3LocalizingH4.lean` | `lean` | `leanprover/lean4:v4.35.0` | 65 | 0 | no | lake target (lean_lib Lasserre3LocalizingH4) |
| `lean/Lasserre3PrimalData.lean` | `lean` | `leanprover/lean4:v4.35.0` | 4 | 0 | no | lake target (lean_lib Lasserre3PrimalData) |
| `lean/Lasserre3PrimalSliceA.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib Lasserre3PrimalSliceA) |
| `lean/Lasserre3PrimalSliceB.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib Lasserre3PrimalSliceB) |
| `lean/Lasserre3PrimalZ13.lean` | `lean` | `leanprover/lean4:v4.35.0` | 6 | 0 | no | lake target (lean_lib Lasserre3PrimalZ13) |
| `lean/Lasserre3Theory.lean` | `lean` | `leanprover/lean4:v4.35.0` | 67 | 0 | no | lake target (lean_lib Lasserre3Theory) |
| `lean/LasserreAllLevelBarrier.lean` | `lean` | `leanprover/lean4:v4.35.0` | 97 | 0 | no | lake target (lean_lib LasserreAllLevelBarrier) |
| `lean/LasserreAllOrderBarrier.lean` | `lean` | `leanprover/lean4:v4.35.0` | 86 | 0 | no | lake target (lean_lib LasserreAllOrderBarrier) |
| `lean/LasserreCriticalDiagonalAllR.lean` | `lean` | `leanprover/lean4:v4.35.0` | 166 | 0 | no | lake target (lean_lib LasserreCriticalDiagonalAllR) |
| `lean/LasserreHigherKBarrier.lean` | `lean` | `leanprover/lean4:v4.35.0` | 63 | 0 | no | lake target (lean_lib LasserreHigherKBarrier) |
| `lean/LasserreKMinus1Barrier.lean` | `lean` | `leanprover/lean4:v4.35.0` | 46 | 0 | no | lake target (lean_lib LasserreKMinus1Barrier) |
| `lean/LasserreKMinus2Barrier.lean` | `lean` | `leanprover/lean4:v4.35.0` | 56 | 0 | no | lake target (lean_lib LasserreKMinus2Barrier) |
| `lean/LasserreLocalizingCriticalAllR.lean` | `lean` | `leanprover/lean4:v4.35.0` | 27 | 0 | no | lake target (lean_lib LasserreLocalizingCriticalAllR) |
| `lean/LasserreLocalizingExact.lean` | `lean` | `leanprover/lean4:v4.35.0` | 144 | 0 | no | lake target (lean_lib LasserreLocalizingExact) |
| `lean/LasserreSuperCriticalAllK.lean` | `lean` | `leanprover/lean4:v4.35.0` | 44 | 0 | no | lake target (lean_lib LasserreSuperCriticalAllK) |
| `lean/LasserreSzemerediBarrier.lean` | `lean` | `leanprover/lean4:v4.35.0` | 75 | 0 | no | lake target (lean_lib LasserreSzemerediBarrier) |
| `lean/LasserreUniversalBarrier.lean` | `lean` | `leanprover/lean4:v4.35.0` | 69 | 0 | no | lake target (lean_lib LasserreUniversalBarrier) |
| `lean/LeanLRAT.lean` | `lean` | `leanprover/lean4:v4.35.0` | 84 | 0 | no | lake target (lean_lib LeanLRAT) |
| `lean/LratSoundness.lean` | `lean` | `leanprover/lean4:v4.35.0` | 28 | 0 | no | lake target (lean_lib LratSoundness) |
| `lean/MakerBreaker3AP.lean` | `lean` | `leanprover/lean4:v4.35.0` | 54 | 0 | no | lake target (lean_lib MakerBreaker3AP) |
| `lean/MakerBreaker4AP.lean` | `lean` | `leanprover/lean4:v4.35.0` | 74 | 0 | no | lake target (lean_lib MakerBreaker4AP) |
| `lean/MakerBreaker4AP_BF16.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib MakerBreaker4AP_BF16) |
| `lean/MakerBreaker4AP_BF16_A.lean` | `lean` | `leanprover/lean4:v4.35.0` | 32 | 0 | no | lake target (lean_lib MakerBreaker4AP_BF16_A) |
| `lean/MakerBreaker4AP_BF16_B.lean` | `lean` | `leanprover/lean4:v4.35.0` | 33 | 0 | no | lake target (lean_lib MakerBreaker4AP_BF16_B) |
| `lean/MakerBreaker4AP_BF16_Data.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib MakerBreaker4AP_BF16_Data) |
| `lean/MakerBreaker4AP_BF17.lean` | `lean` | `leanprover/lean4:v4.35.0` | 33 | 0 | no | lake target (lean_lib MakerBreaker4AP_BF17) |
| `lean/MakerBreaker4AP_MF.lean` | `lean` | `leanprover/lean4:v4.35.0` | 9 | 0 | no | lake target (lean_lib MakerBreaker4AP_MF) |
| `lean/MakerBreaker5AP.lean` | `lean` | `leanprover/lean4:v4.35.0` | 32 | 0 | no | lake target (lean_lib MakerBreaker5AP) |
| `lean/MakerBreaker5APFinal.lean` | `lean` | `leanprover/lean4:v4.35.0` | 10 | 0 | no | lake target (lean_lib MakerBreaker5APFinal) |
| `lean/MakerBreaker5APShard0.lean` | `lean` | `leanprover/lean4:v4.35.0` | 9 | 0 | no | lake target (lean_lib MakerBreaker5APShard0) |
| `lean/MakerBreaker5APShard1.lean` | `lean` | `leanprover/lean4:v4.35.0` | 9 | 0 | no | lake target (lean_lib MakerBreaker5APShard1) |
| `lean/MakerBreaker5APShard2.lean` | `lean` | `leanprover/lean4:v4.35.0` | 9 | 0 | no | lake target (lean_lib MakerBreaker5APShard2) |
| `lean/MakerBreaker5APShard3.lean` | `lean` | `leanprover/lean4:v4.35.0` | 9 | 0 | no | lake target (lean_lib MakerBreaker5APShard3) |
| `lean/MakerBreaker5APShard4.lean` | `lean` | `leanprover/lean4:v4.35.0` | 9 | 0 | no | lake target (lean_lib MakerBreaker5APShard4) |
| `lean/MakerBreaker5APShard5.lean` | `lean` | `leanprover/lean4:v4.35.0` | 9 | 0 | no | lake target (lean_lib MakerBreaker5APShard5) |
| `lean/MakerBreaker5APShard6.lean` | `lean` | `leanprover/lean4:v4.35.0` | 9 | 0 | no | lake target (lean_lib MakerBreaker5APShard6) |
| `lean/MakerBreaker5APShard7.lean` | `lean` | `leanprover/lean4:v4.35.0` | 9 | 0 | no | lake target (lean_lib MakerBreaker5APShard7) |
| `lean/MakerBreaker5APTable.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib MakerBreaker5APTable) |
| `lean/MakerBreakerKAPMaster.lean` | `lean` | `leanprover/lean4:v4.35.0` | 10 | 0 | no | lake target (lean_lib MakerBreakerKAPMaster) |
| `lean/MaxCardBitFast.lean` | `lean` | `leanprover/lean4:v4.35.0` | 31 | 0 | no | lake target (lean_lib MaxCardBitFast) |
| `lean/MaxCardBitFast47.lean` | `lean` | `leanprover/lean4:v4.35.0` | 3 | 0 | no | lake target (lean_lib MaxCardBitFast47) |
| `lean/MaxCardBitFast48.lean` | `lean` | `leanprover/lean4:v4.35.0` | 4 | 0 | no | lake target (lean_lib MaxCardBitFast48) |
| `lean/MaxCardBitmask.lean` | `lean` | `leanprover/lean4:v4.35.0` | 103 | 0 | no | lake target (lean_lib MaxCardBitmask) |
| `lean/MaxCardFast.lean` | `lean` | `leanprover/lean4:v4.35.0` | 30 | 0 | no | lake target (lean_lib MaxCardFast) |
| `lean/MaxCardHigherK.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib MaxCardHigherK) |
| `lean/MaxCardR4.lean` | `lean` | `leanprover/lean4:v4.35.0` | 76 | 0 | no | lake target (lean_lib MaxCardR4) |
| `lean/MaxCardR5.lean` | `lean` | `leanprover/lean4:v4.35.0` | 68 | 0 | no | lake target (lean_lib MaxCardR5) |
| `lean/MaxCardR6.lean` | `lean` | `leanprover/lean4:v4.35.0` | 69 | 0 | no | lake target (lean_lib MaxCardR6) |
| `lean/MaxCardR6Ext.lean` | `lean` | `leanprover/lean4:v4.35.0` | 8 | 0 | no | lake target (lean_lib MaxCardR6Ext) |
| `lean/MultiSpeciesCertData.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib MultiSpeciesCertData) |
| `lean/MultiSpeciesReducibleTower.lean` | `lean` | `leanprover/lean4:v4.35.0` | 11 | 0 | no | lake target (lean_lib MultiSpeciesReducibleTower) |
| `lean/MultiSpeciesShardBHi0.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib MultiSpeciesShardBHi0) |
| `lean/MultiSpeciesShardBHi1.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib MultiSpeciesShardBHi1) |
| `lean/MultiSpeciesShardBHi2.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib MultiSpeciesShardBHi2) |
| `lean/MultiSpeciesShardBHi3.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib MultiSpeciesShardBHi3) |
| `lean/MultiSpeciesShardBHi4.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib MultiSpeciesShardBHi4) |
| `lean/MultiSpeciesShardBLo0.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib MultiSpeciesShardBLo0) |
| `lean/MultiSpeciesShardBLo1.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib MultiSpeciesShardBLo1) |
| `lean/MultiSpeciesShardBLo2.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib MultiSpeciesShardBLo2) |
| `lean/MultiSpeciesShardFHi0.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib MultiSpeciesShardFHi0) |
| `lean/MultiSpeciesShardFHi1.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib MultiSpeciesShardFHi1) |
| `lean/MultiSpeciesShardFHi2.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib MultiSpeciesShardFHi2) |
| `lean/MultiSpeciesShardFHi3.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib MultiSpeciesShardFHi3) |
| `lean/MultiSpeciesShardFLo0.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib MultiSpeciesShardFLo0) |
| `lean/MultiSpeciesShardFLo1.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib MultiSpeciesShardFLo1) |
| `lean/MultiSpeciesShardFLo2.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib MultiSpeciesShardFLo2) |
| `lean/MultiSpeciesShardGHi0.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib MultiSpeciesShardGHi0) |
| `lean/MultiSpeciesShardGHi1.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib MultiSpeciesShardGHi1) |
| `lean/MultiSpeciesShardGHi2.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib MultiSpeciesShardGHi2) |
| `lean/MultiSpeciesShardGHi3.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib MultiSpeciesShardGHi3) |
| `lean/MultiSpeciesShardGHi4.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib MultiSpeciesShardGHi4) |
| `lean/MultiSpeciesShardGLo0.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib MultiSpeciesShardGLo0) |
| `lean/MultiSpeciesShardGLo1.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib MultiSpeciesShardGLo1) |
| `lean/MultiSpeciesShardGLo2.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib MultiSpeciesShardGLo2) |
| `lean/MultiSpeciesTheory.lean` | `lean` | `leanprover/lean4:v4.35.0` | 7 | 0 | no | lake target (lean_lib MultiSpeciesTheory) |
| `lean/NegativeTamperCD26.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | in project dir; not a declared lake target |
| `lean/NegativeTamperCapSetDeg6.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | in project dir; not a declared lake target |
| `lean/NegativeTamperNeon4.lean` | `lean` | `leanprover/lean4:v4.35.0` | 4 | 0 | no | in project dir; not a declared lake target |
| `lean/NegativeTamperTest.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | in project dir; not a declared lake target |
| `lean/NegativeTamperV21.lean` | `lean` | `leanprover/lean4:v4.35.0` | 4 | 0 | no | in project dir; not a declared lake target |
| `lean/NonAbelianInfiniteAP4.lean` | `lean` | `leanprover/lean4:v4.35.0` | 62 | 0 | no | lake target (lean_lib NonAbelianInfiniteAP4) |
| `lean/NonAbelianOrder16Atlas.lean` | `lean` | `leanprover/lean4:v4.35.0` | 32 | 0 | no | lake target (lean_lib NonAbelianOrder16Atlas) |
| `lean/NonAbelianOrder16Defs.lean` | `lean` | `leanprover/lean4:v4.35.0` | 67 | 0 | no | lake target (lean_lib NonAbelianOrder16Defs) |
| `lean/NonAbelianOrder16PartA.lean` | `lean` | `leanprover/lean4:v4.35.0` | 27 | 0 | no | lake target (lean_lib NonAbelianOrder16PartA) |
| `lean/NonAbelianOrder32CertG19.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib NonAbelianOrder32CertG19) |
| `lean/NonAbelianOrder32CertG38.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib NonAbelianOrder32CertG38) |
| `lean/NonAbelianOrder32CertsA.lean` | `lean` | `leanprover/lean4:v4.35.0` | 8 | 0 | no | lake target (lean_lib NonAbelianOrder32CertsA) |
| `lean/NonAbelianOrder32CertsC.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib NonAbelianOrder32CertsC) |
| `lean/NonAbelianOrder32Defs.lean` | `lean` | `leanprover/lean4:v4.35.0` | 57 | 0 | no | lake target (lean_lib NonAbelianOrder32Defs) |
| `lean/NonAbelianOrder32PackEngine.lean` | `lean` | `leanprover/lean4:v4.35.0` | 19 | 0 | no | lake target (lean_lib NonAbelianOrder32PackEngine) |
| `lean/NonAbelianOrder32Splitting.lean` | `lean` | `leanprover/lean4:v4.35.0` | 41 | 0 | no | lake target (lean_lib NonAbelianOrder32Splitting) |
| `lean/OppositeRegime.lean` | `lean` | `leanprover/lean4:v4.35.0` | 11 | 0 | no | lake target (lean_lib OppositeRegime) |
| `lean/Order64Abelian.lean` | `lean` | `leanprover/lean4:v4.35.0` | 58 | 0 | no | lake target (lean_lib Order64Abelian) |
| `lean/Order64AbelianComplete.lean` | `lean` | `leanprover/lean4:v4.35.0` | 76 | 0 | no | lake target (lean_lib Order64AbelianComplete) |
| `lean/Order64AbelianExt.lean` | `lean` | `leanprover/lean4:v4.35.0` | 111 | 0 | no | lake target (lean_lib Order64AbelianExt) |
| `lean/Order64CommutatorStaircase.lean` | `lean` | `leanprover/lean4:v4.35.0` | 7 | 0 | no | lake target (lean_lib Order64CommutatorStaircase) |
| `lean/Order64DataZ4xZ16.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Order64DataZ4xZ16) |
| `lean/Order64DataZ64.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Order64DataZ64) |
| `lean/Order64DataZ8xZ8.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Order64DataZ8xZ8) |
| `lean/Order64Exponent4Classification.lean` | `lean` | `leanprover/lean4:v4.35.0` | 92 | 0 | no | lake target (lean_lib Order64Exponent4Classification) |
| `lean/Order64H4Def.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Order64H4Def) |
| `lean/Order64H4HalfLRAT.lean` | `lean` | `leanprover/lean4:v4.35.0` | 24 | 0 | no | lake target (lean_lib Order64H4HalfLRAT) |
| `lean/Order64H4LRAT.lean` | `lean` | `leanprover/lean4:v4.35.0` | 4 | 0 | no | lake target (lean_lib Order64H4LRAT) |
| `lean/Order64H4Shard0.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib Order64H4Shard0) |
| `lean/Order64H4Shard0F.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib Order64H4Shard0F) |
| `lean/Order64H4Shard0T.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib Order64H4Shard0T) |
| `lean/Order64H4Shard1.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib Order64H4Shard1) |
| `lean/Order64H4Shard2.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib Order64H4Shard2) |
| `lean/Order64H4Shard2aa.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib Order64H4Shard2aa) |
| `lean/Order64H4Shard2ab.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib Order64H4Shard2ab) |
| `lean/Order64H4Shard2abF.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib Order64H4Shard2abF) |
| `lean/Order64H4Shard2abT.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib Order64H4Shard2abT) |
| `lean/Order64H4Shard2ba.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib Order64H4Shard2ba) |
| `lean/Order64H4Shard2bb.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib Order64H4Shard2bb) |
| `lean/Order64H4Shard3.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib Order64H4Shard3) |
| `lean/Order64H4Shard4.lean` | `lean` | `leanprover/lean4:v4.35.0` | 4 | 0 | no | lake target (lean_lib Order64H4Shard4) |
| `lean/Order64H4Shard5.lean` | `lean` | `leanprover/lean4:v4.35.0` | 4 | 0 | no | lake target (lean_lib Order64H4Shard5) |
| `lean/Order64LRAT.lean` | `lean` | `leanprover/lean4:v4.35.0` | 42 | 0 | no | lake target (lean_lib Order64LRAT) |
| `lean/Order64N8Engine.lean` | `lean` | `leanprover/lean4:v4.35.0` | 26 | 0 | no | lake target (lean_lib Order64N8Engine) |
| `lean/Order64OrbitTables.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Order64OrbitTables) |
| `lean/Order64TreeEngine.lean` | `lean` | `leanprover/lean4:v4.35.0` | 49 | 0 | no | lake target (lean_lib Order64TreeEngine) |
| `lean/Order64Twist2Def.lean` | `lean` | `leanprover/lean4:v4.35.0` | 14 | 0 | no | lake target (lean_lib Order64Twist2Def) |
| `lean/Order64Twist2LRAT.lean` | `lean` | `leanprover/lean4:v4.35.0` | 4 | 0 | no | lake target (lean_lib Order64Twist2LRAT) |
| `lean/Order64Twist2Shard0.lean` | `lean` | `leanprover/lean4:v4.35.0` | 4 | 0 | no | lake target (lean_lib Order64Twist2Shard0) |
| `lean/Order64Twist2Shard1.lean` | `lean` | `leanprover/lean4:v4.35.0` | 4 | 0 | no | lake target (lean_lib Order64Twist2Shard1) |
| `lean/Order64Twist2Shard2.lean` | `lean` | `leanprover/lean4:v4.35.0` | 4 | 0 | no | lake target (lean_lib Order64Twist2Shard2) |
| `lean/Order64Twist2Shard3.lean` | `lean` | `leanprover/lean4:v4.35.0` | 4 | 0 | no | lake target (lean_lib Order64Twist2Shard3) |
| `lean/Order64Twist2Shard4.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib Order64Twist2Shard4) |
| `lean/Order64Twist2Shard4F.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib Order64Twist2Shard4F) |
| `lean/Order64Twist2Shard4T.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib Order64Twist2Shard4T) |
| `lean/Order64Twist2Shard5.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib Order64Twist2Shard5) |
| `lean/Order64Twist2Shard5a.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib Order64Twist2Shard5a) |
| `lean/Order64Twist2Shard5b.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib Order64Twist2Shard5b) |
| `lean/Order64Twist2Shard5bF.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib Order64Twist2Shard5bF) |
| `lean/Order64Twist2Shard5bT.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib Order64Twist2Shard5bT) |
| `lean/Order64VerifyZ4xZ16A.lean` | `lean` | `leanprover/lean4:v4.35.0` | 13 | 0 | no | lake target (lean_lib Order64VerifyZ4xZ16A) |
| `lean/Order64VerifyZ4xZ16B.lean` | `lean` | `leanprover/lean4:v4.35.0` | 16 | 0 | no | lake target (lean_lib Order64VerifyZ4xZ16B) |
| `lean/Order64VerifyZ64.lean` | `lean` | `leanprover/lean4:v4.35.0` | 20 | 0 | no | lake target (lean_lib Order64VerifyZ64) |
| `lean/Order64VerifyZ8xZ8.lean` | `lean` | `leanprover/lean4:v4.35.0` | 29 | 0 | no | lake target (lean_lib Order64VerifyZ8xZ8) |
| `lean/Order64_Z8xZ8_LRAT.lean` | `lean` | `leanprover/lean4:v4.35.0` | 54 | 0 | no | lake target (lean_lib Order64_Z8xZ8_LRAT) |
| `lean/Order64_Z8xZ8_LRAT_Certs.lean` | `lean` | `leanprover/lean4:v4.35.0` | 12 | 0 | no | lake target (lean_lib Order64_Z8xZ8_LRAT_Certs) |
| `lean/Order64_Z8xZ8_LRAT_Data.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Order64_Z8xZ8_LRAT_Data) |
| `lean/PSDSeparation.lean` | `lean` | `leanprover/lean4:v4.35.0` | 39 | 0 | no | lake target (lean_lib PSDSeparation) |
| `lean/PSDSeparationTheory.lean` | `lean` | `leanprover/lean4:v4.35.0` | 22 | 0 | no | lake target (lean_lib PSDSeparationTheory) |
| `lean/PotentialWindowTransfer.lean` | `lean` | `leanprover/lean4:v4.35.0` | 5 | 0 | no | lake target (lean_lib PotentialWindowTransfer) |
| `lean/PrimeBaseSaturation.lean` | `lean` | `leanprover/lean4:v4.35.0` | 46 | 0 | no | lake target (lean_lib PrimeBaseSaturation) |
| `lean/ProductPotentialTransfer.lean` | `lean` | `leanprover/lean4:v4.35.0` | 11 | 0 | no | lake target (lean_lib ProductPotentialTransfer) |
| `lean/ProgressionClauses.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib ProgressionClauses) |
| `lean/Q8ExactThresholdCert.lean` | `lean` | `leanprover/lean4:v4.35.0` | 27 | 0 | no | lake target (lean_lib Q8ExactThresholdCert) |
| `lean/RationalPotentialDiscretization.lean` | `lean` | `leanprover/lean4:v4.35.0` | 33 | 0 | no | lake target (lean_lib RationalPotentialDiscretization) |
| `lean/RookFolnerExactExt.lean` | `lean` | `leanprover/lean4:v4.35.0` | 65 | 0 | no | lake target (lean_lib RookFolnerExactExt) |
| `lean/RookFolnerFast.lean` | `lean` | `leanprover/lean4:v4.35.0` | 61 | 0 | no | lake target (lean_lib RookFolnerFast) |
| `lean/RookFolnerFastAnyR.lean` | `lean` | `leanprover/lean4:v4.35.0` | 72 | 0 | no | lake target (lean_lib RookFolnerFastAnyR) |
| `lean/RookFolnerFourLevel.lean` | `lean` | `leanprover/lean4:v4.35.0` | 19 | 0 | no | lake target (lean_lib RookFolnerFourLevel) |
| `lean/RookFolnerSA.lean` | `lean` | `leanprover/lean4:v4.35.0` | 102 | 0 | no | lake target (lean_lib RookFolnerSA) |
| `lean/RookFolnerSA4Tower.lean` | `lean` | `leanprover/lean4:v4.35.0` | 21 | 0 | no | lake target (lean_lib RookFolnerSA4Tower) |
| `lean/RookFolnerSAExt.lean` | `lean` | `leanprover/lean4:v4.35.0` | 69 | 0 | no | lake target (lean_lib RookFolnerSAExt) |
| `lean/RookFolnerTower.lean` | `lean` | `leanprover/lean4:v4.35.0` | 15 | 0 | no | lake target (lean_lib RookFolnerTower) |
| `lean/RothEscape.lean` | `lean` | `leanprover/lean4:v4.35.0` | 48 | 0 | no | lake target (lean_lib RothEscape) |
| `lean/RothEscapeCascade.lean` | `lean` | `leanprover/lean4:v4.35.0` | 44 | 0 | no | lake target (lean_lib RothEscapeCascade) |
| `lean/RothEscapeD12.lean` | `lean` | `leanprover/lean4:v4.35.0` | 9 | 0 | no | lake target (lean_lib RothEscapeD12) |
| `lean/RothEscapeD13.lean` | `lean` | `leanprover/lean4:v4.35.0` | 19 | 0 | no | lake target (lean_lib RothEscapeD13) |
| `lean/Round3SATowerSharp.lean` | `lean` | `leanprover/lean4:v4.35.0` | 15 | 0 | no | lake target (lean_lib Round3SATowerSharp) |
| `lean/SA2Cert40.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib SA2Cert40) |
| `lean/SA2CertDataA.lean` | `lean` | `leanprover/lean4:v4.35.0` | 6 | 0 | no | lake target (lean_lib SA2CertDataA) |
| `lean/SA2CertDataB.lean` | `lean` | `leanprover/lean4:v4.35.0` | 3 | 0 | no | lake target (lean_lib SA2CertDataB) |
| `lean/SA2CertDataC.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib SA2CertDataC) |
| `lean/SA2CertDataD.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib SA2CertDataD) |
| `lean/SA2CertEngine.lean` | `lean` | `leanprover/lean4:v4.35.0` | 42 | 0 | no | lake target (lean_lib SA2CertEngine) |
| `lean/SA2CertsKernel.lean` | `lean` | `leanprover/lean4:v4.35.0` | 6 | 0 | no | lake target (lean_lib SA2CertsKernel) |
| `lean/SA2CertsPart1.lean` | `lean` | `leanprover/lean4:v4.35.0` | 15 | 0 | no | lake target (lean_lib SA2CertsPart1) |
| `lean/SA2CertsPart2.lean` | `lean` | `leanprover/lean4:v4.35.0` | 12 | 0 | no | lake target (lean_lib SA2CertsPart2) |
| `lean/SA2CertsPart3.lean` | `lean` | `leanprover/lean4:v4.35.0` | 9 | 0 | no | lake target (lean_lib SA2CertsPart3) |
| `lean/SA2DualSoundness.lean` | `lean` | `leanprover/lean4:v4.35.0` | 16 | 0 | no | lake target (lean_lib SA2DualSoundness) |
| `lean/SA2ExactH8.lean` | `lean` | `leanprover/lean4:v4.35.0` | 5 | 0 | no | lake target (lean_lib SA2ExactH8) |
| `lean/SA2ExactLadderExt.lean` | `lean` | `leanprover/lean4:v4.35.0` | 17 | 0 | no | lake target (lean_lib SA2ExactLadderExt) |
| `lean/SA2ExactLimit.lean` | `lean` | `leanprover/lean4:v4.35.0` | 67 | 0 | no | lake target (lean_lib SA2ExactLimit) |
| `lean/SA2ExactSixThirteenths.lean` | `lean` | `leanprover/lean4:v4.35.0` | 48 | 0 | no | lake target (lean_lib SA2ExactSixThirteenths) |
| `lean/SA2FullCertEngine.lean` | `lean` | `leanprover/lean4:v4.35.0` | 30 | 0 | no | lake target (lean_lib SA2FullCertEngine) |
| `lean/SA2FullCerts.lean` | `lean` | `leanprover/lean4:v4.35.0` | 22 | 0 | no | lake target (lean_lib SA2FullCerts) |
| `lean/SA2PrimeResonanceAllOddP.lean` | `lean` | `leanprover/lean4:v4.35.0` | 41 | 0 | no | lake target (lean_lib SA2PrimeResonanceAllOddP) |
| `lean/SA2PrimeResonanceClosure.lean` | `lean` | `leanprover/lean4:v4.35.0` | 15 | 0 | no | lake target (lean_lib SA2PrimeResonanceClosure) |
| `lean/SA2UnbrokenLadder15.lean` | `lean` | `leanprover/lean4:v4.35.0` | 19 | 0 | no | lake target (lean_lib SA2UnbrokenLadder15) |
| `lean/SA2UniversalAndK11Exact.lean` | `lean` | `leanprover/lean4:v4.35.0` | 43 | 0 | no | lake target (lean_lib SA2UniversalAndK11Exact) |
| `lean/SAFrontierExact.lean` | `lean` | `leanprover/lean4:v4.35.0` | 23 | 0 | no | lake target (lean_lib SAFrontierExact) |
| `lean/SAFrontierH16AndRound3.lean` | `lean` | `leanprover/lean4:v4.35.0` | 18 | 0 | no | lake target (lean_lib SAFrontierH16AndRound3) |
| `lean/SAHierarchyBlindness.lean` | `lean` | `leanprover/lean4:v4.35.0` | 40 | 0 | no | lake target (lean_lib SAHierarchyBlindness) |
| `lean/SAHierarchyExact.lean` | `lean` | `leanprover/lean4:v4.35.0` | 64 | 0 | no | lake target (lean_lib SAHierarchyExact) |
| `lean/SabatiniBaerTransfer.lean` | `lean` | `leanprover/lean4:v4.35.0` | 66 | 0 | no | lake target (lean_lib SabatiniBaerTransfer) |
| `lean/SabatiniEvenBaerTransfer.lean` | `lean` | `leanprover/lean4:v4.35.0` | 106 | 0 | no | lake target (lean_lib SabatiniEvenBaerTransfer) |
| `lean/SabatiniNilpotentBridge.lean` | `lean` | `leanprover/lean4:v4.35.0` | 93 | 0 | no | lake target (lean_lib SabatiniNilpotentBridge) |
| `lean/SatPrefixCounter.lean` | `lean` | `leanprover/lean4:v4.35.0` | 10 | 0 | no | lake target (lean_lib SatPrefixCounter) |
| `lean/SaturationCensusCriterion.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib SaturationCensusCriterion) |
| `lean/SaturationEndpoints.lean` | `lean` | `leanprover/lean4:v4.35.0` | 14 | 0 | no | lake target (lean_lib SaturationEndpoints) |
| `lean/SaturationEnergyGap.lean` | `lean` | `leanprover/lean4:v4.35.0` | 37 | 0 | no | lake target (lean_lib SaturationEnergyGap) |
| `lean/SaturationIncidence.lean` | `lean` | `leanprover/lean4:v4.35.0` | 11 | 0 | no | lake target (lean_lib SaturationIncidence) |
| `lean/SaturationK4CertsA.lean` | `lean` | `leanprover/lean4:v4.35.0` | 48 | 0 | no | lake target (lean_lib SaturationK4CertsA) |
| `lean/SaturationK4CertsB1.lean` | `lean` | `leanprover/lean4:v4.35.0` | 9 | 0 | no | lake target (lean_lib SaturationK4CertsB1) |
| `lean/SaturationK4CertsB2.lean` | `lean` | `leanprover/lean4:v4.35.0` | 6 | 0 | no | lake target (lean_lib SaturationK4CertsB2) |
| `lean/SaturationK4CertsB3.lean` | `lean` | `leanprover/lean4:v4.35.0` | 3 | 0 | no | lake target (lean_lib SaturationK4CertsB3) |
| `lean/SaturationK4Exact.lean` | `lean` | `leanprover/lean4:v4.35.0` | 29 | 0 | no | lake target (lean_lib SaturationK4Exact) |
| `lean/SaturationK4Theory.lean` | `lean` | `leanprover/lean4:v4.35.0` | 15 | 0 | no | lake target (lean_lib SaturationK4Theory) |
| `lean/SharpIntervalSaturation.lean` | `lean` | `leanprover/lean4:v4.35.0` | 40 | 0 | no | lake target (lean_lib SharpIntervalSaturation) |
| `lean/SheraliAdams1.lean` | `lean` | `leanprover/lean4:v4.35.0` | 35 | 0 | no | lake target (lean_lib SheraliAdams1) |
| `lean/SheraliAdams1Certs.lean` | `lean` | `leanprover/lean4:v4.35.0` | 52 | 0 | no | lake target (lean_lib SheraliAdams1Certs) |
| `lean/SheraliAdamsBarrier.lean` | `lean` | `leanprover/lean4:v4.35.0` | 31 | 0 | no | lake target (lean_lib SheraliAdamsBarrier) |
| `lean/SheraliAdamsHierarchyBarrier.lean` | `lean` | `leanprover/lean4:v4.35.0` | 43 | 0 | no | lake target (lean_lib SheraliAdamsHierarchyBarrier) |
| `lean/SheraliAdamsUniversal.lean` | `lean` | `leanprover/lean4:v4.35.0` | 46 | 0 | no | lake target (lean_lib SheraliAdamsUniversal) |
| `lean/SliceRankObstruction.lean` | `lean` | `leanprover/lean4:v4.35.0` | 76 | 0 | no | lake target (lean_lib SliceRankObstruction) |
| `lean/SliceRankTorusDecay.lean` | `lean` | `leanprover/lean4:v4.35.0` | 84 | 0 | no | lake target (lean_lib SliceRankTorusDecay) |
| `lean/SosDegree6AdditiveEnergy.lean` | `lean` | `leanprover/lean4:v4.35.0` | 13 | 0 | no | lake target (lean_lib SosDegree6AdditiveEnergy) |
| `lean/Staircase64M255Split.lean` | `lean` | `leanprover/lean4:v4.35.0` | 6 | 0 | no | lake target (lean_lib Staircase64M255Split) |
| `lean/Staircase64Q8Z4Z2.lean` | `lean` | `leanprover/lean4:v4.35.0` | 15 | 0 | no | lake target (lean_lib Staircase64Q8Z4Z2) |
| `lean/Staircase64SplitEngine.lean` | `lean` | `leanprover/lean4:v4.35.0` | 29 | 0 | no | lake target (lean_lib Staircase64SplitEngine) |
| `lean/Staircase64Z4Cube.lean` | `lean` | `leanprover/lean4:v4.35.0` | 8 | 0 | no | lake target (lean_lib Staircase64Z4Cube) |
| `lean/StrictPrefixCertEngine.lean` | `lean` | `leanprover/lean4:v4.35.0` | 43 | 0 | no | lake target (lean_lib StrictPrefixCertEngine) |
| `lean/StrictPrefixReduction.lean` | `lean` | `leanprover/lean4:v4.35.0` | 17 | 0 | no | lake target (lean_lib StrictPrefixReduction) |
| `lean/SubKrawtchoukCapAndH3Loc.lean` | `lean` | `leanprover/lean4:v4.35.0` | 30 | 0 | no | lake target (lean_lib SubKrawtchoukCapAndH3Loc) |
| `lean/SubKrawtchoukH4Loc.lean` | `lean` | `leanprover/lean4:v4.35.0` | 43 | 0 | no | lake target (lean_lib SubKrawtchoukH4Loc) |
| `lean/SubKrawtchoukUniversalLoc.lean` | `lean` | `leanprover/lean4:v4.35.0` | 30 | 0 | no | lake target (lean_lib SubKrawtchoukUniversalLoc) |
| `lean/Szekeres.lean` | `lean` | `leanprover/lean4:v4.35.0` | 8 | 0 | no | lake target (lean_lib Szekeres) |
| `lean/ThinnedTowerPotential.lean` | `lean` | `leanprover/lean4:v4.35.0` | 37 | 0 | no | lake target (lean_lib ThinnedTowerPotential) |
| `lean/TiltedReducibleTower.lean` | `lean` | `leanprover/lean4:v4.35.0` | 8 | 0 | no | lake target (lean_lib TiltedReducibleTower) |
| `lean/TiltedTowerCertData.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib TiltedTowerCertData) |
| `lean/TiltedTowerShardHi0.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib TiltedTowerShardHi0) |
| `lean/TiltedTowerShardHi1.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib TiltedTowerShardHi1) |
| `lean/TiltedTowerShardHi2.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib TiltedTowerShardHi2) |
| `lean/TiltedTowerShardHi3.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib TiltedTowerShardHi3) |
| `lean/TiltedTowerShardHi4.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib TiltedTowerShardHi4) |
| `lean/TiltedTowerShardHi5.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib TiltedTowerShardHi5) |
| `lean/TiltedTowerShardHi6.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib TiltedTowerShardHi6) |
| `lean/TiltedTowerShardLo0.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib TiltedTowerShardLo0) |
| `lean/TiltedTowerShardLo1.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib TiltedTowerShardLo1) |
| `lean/TiltedTowerShardLo2.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib TiltedTowerShardLo2) |
| `lean/TiltedTowerShardLo3.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib TiltedTowerShardLo3) |
| `lean/TiltedTowerTheory.lean` | `lean` | `leanprover/lean4:v4.35.0` | 84 | 0 | no | lake target (lean_lib TiltedTowerTheory) |
| `lean/UniversalBattleCertificate.lean` | `lean` | `leanprover/lean4:v4.35.0` | 13 | 0 | no | lake target (lean_lib UniversalBattleCertificate) |
| `lean/UniversalBattleCore.lean` | `lean` | `leanprover/lean4:v4.35.0` | 5 | 0 | no | lake target (lean_lib UniversalBattleCore) |
| `lean/UniversalBattleExtrema.lean` | `lean` | `leanprover/lean4:v4.35.0` | 12 | 0 | no | lake target (lean_lib UniversalBattleExtrema) |
| `lean/UniversalBattleNumberTheory.lean` | `lean` | `leanprover/lean4:v4.35.0` | 7 | 0 | no | lake target (lean_lib UniversalBattleNumberTheory) |
| `lean/UniversalBattleRamsey.lean` | `lean` | `leanprover/lean4:v4.35.0` | 11 | 0 | no | lake target (lean_lib UniversalBattleRamsey) |
| `lean/UniversalCriticalLasserre.lean` | `lean` | `leanprover/lean4:v4.35.0` | 47 | 0 | no | lake target (lean_lib UniversalCriticalLasserre) |
| `lean/UniversalRookDuality.lean` | `lean` | `leanprover/lean4:v4.35.0` | 49 | 0 | no | lake target (lean_lib UniversalRookDuality) |
| `lean/UniversalRookDualityAllR.lean` | `lean` | `leanprover/lean4:v4.35.0` | 46 | 0 | no | lake target (lean_lib UniversalRookDualityAllR) |
| `lean/VerifyAG26UnifiedAxioms.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyAG26UnifiedAxioms) |
| `lean/VerifyAG27Axioms.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyAG27Axioms) |
| `lean/VerifyAxioms.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | in project dir; not a declared lake target |
| `lean/VerifyBattleAxioms.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyBattleAxioms) |
| `lean/VerifyBehrendTransferAxioms.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyBehrendTransferAxioms) |
| `lean/VerifyCapSetDeg6ClosureAxioms.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyCapSetDeg6ClosureAxioms) |
| `lean/VerifyCapSetDeg6SandwichAxioms.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib VerifyCapSetDeg6SandwichAxioms) |
| `lean/VerifyCapSetPhaseAxioms.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyCapSetPhaseAxioms) |
| `lean/VerifyChainV22Axioms.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyChainV22Axioms) |
| `lean/VerifyCriticalDiagV23Axioms.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib VerifyCriticalDiagV23Axioms) |
| `lean/VerifyDegree6ChainAxioms.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyDegree6ChainAxioms) |
| `lean/VerifyFiniteAxioms.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyFiniteAxioms) |
| `lean/VerifyFrontierV21Axioms.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyFrontierV21Axioms) |
| `lean/VerifyHierarchyBoundariesAxioms.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyHierarchyBoundariesAxioms) |
| `lean/VerifyHigherLasserreAxioms.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | in project dir; not a declared lake target |
| `lean/VerifyL3H3SAFrontierAxioms.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyL3H3SAFrontierAxioms) |
| `lean/VerifyLinearL2Axioms.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | in project dir; not a declared lake target |
| `lean/VerifyObstructionChainAxioms.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | in project dir; not a declared lake target |
| `lean/VerifyStaircaseAxioms.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyStaircaseAxioms) |
| `lean/VerifyUnifiedBarrierAxioms.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyUnifiedBarrierAxioms) |
| `lean/VerifyUniversalBarriersAxioms.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyUniversalBarriersAxioms) |
| `lean/VerifyV021Axioms.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyV021Axioms) |
| `lean/VerifyV022Axioms.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyV022Axioms) |
| `lean/VerifyV022UnifiedAxioms.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyV022UnifiedAxioms) |
| `lean/VerifyV023Axioms.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyV023Axioms) |
| `lean/VerifyV023CriticalDualityAxioms.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyV023CriticalDualityAxioms) |
| `lean/VerifyV023CriticalSoSAxioms.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyV023CriticalSoSAxioms) |
| `lean/VerifyV023UnifiedAxioms.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyV023UnifiedAxioms) |
| `lean/VerifyV024RescuedAxioms.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib VerifyV024RescuedAxioms) |
| `lean/Z4ExponentialDrop.lean` | `lean` | `leanprover/lean4:v4.35.0` | 56 | 0 | no | lake target (lean_lib Z4ExponentialDrop) |
| `lean/Z4HadamardRankCollapse.lean` | `lean` | `leanprover/lean4:v4.35.0` | 29 | 0 | no | lake target (lean_lib Z4HadamardRankCollapse) |
| `lean/Z4Pow4Exact128.lean` | `lean` | `leanprover/lean4:v4.35.0` | 75 | 0 | no | lake target (lean_lib Z4Pow4Exact128) |
| `lean/Z4Pow4Exact128_Certs.lean` | `lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib Z4Pow4Exact128_Certs) |
| `lean/Z4Pow4ExactAndHadamard.lean` | `lean` | `leanprover/lean4:v4.35.0` | 92 | 0 | no | lake target (lean_lib Z4Pow4ExactAndHadamard) |
| `lean/Z4Pow4LRATData.lean` | `lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Z4Pow4LRATData) |
| `lean/Z4Pow5AllHalf_Certs.lean` | `lean` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib Z4Pow5AllHalf_Certs) |
| `lean/Z4PowZeroGapPhaseTransition.lean` | `lean` | `leanprover/lean4:v4.35.0` | 41 | 0 | no | lake target (lean_lib Z4PowZeroGapPhaseTransition) |
| `lean/Z4RankObstruction.lean` | `lean` | `leanprover/lean4:v4.35.0` | 61 | 0 | no | lake target (lean_lib Z4RankObstruction) |
| `lean/Z4SurplusCollapse.lean` | `lean` | `leanprover/lean4:v4.35.0` | 47 | 0 | no | lake target (lean_lib Z4SurplusCollapse) |
| `lean/Z4WalshHoffmanCollapse.lean` | `lean` | `leanprover/lean4:v4.35.0` | 45 | 0 | no | lake target (lean_lib Z4WalshHoffmanCollapse) |
| `lean/ZeHuaLuCapSetCert.lean` | `lean` | `leanprover/lean4:v4.35.0` | 42 | 0 | no | lake target (lean_lib ZeHuaLuCapSetCert) |
| `lean/palomar_ag26_universal/AdversarialTests.lean` | `lean/palomar_ag26_universal` | `leanprover/lean4:v4.35.0` | 5 | 0 | no | lake target (lean_lib AdversarialTests) |
| `lean/palomar_ag26_universal/Challenge.lean` | `lean/palomar_ag26_universal` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Challenge) |
| `lean/palomar_ag26_universal/NonVacuity.lean` | `lean/palomar_ag26_universal` | `leanprover/lean4:v4.35.0` | 4 | 0 | no | lake target (lean_lib NonVacuity) |
| `lean/palomar_ag26_universal/Solution.lean` | `lean/palomar_ag26_universal` | `leanprover/lean4:v4.35.0` | 11 | 0 | no | lake target (lean_lib Solution) |
| `lean/palomar_ag27_spectral_sos/AdversarialTests.lean` | `lean/palomar_ag27_spectral_sos` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib AdversarialTests) |
| `lean/palomar_ag27_spectral_sos/Challenge.lean` | `lean/palomar_ag27_spectral_sos` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Challenge) |
| `lean/palomar_ag27_spectral_sos/NonVacuity.lean` | `lean/palomar_ag27_spectral_sos` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib NonVacuity) |
| `lean/palomar_ag27_spectral_sos/Solution.lean` | `lean/palomar_ag27_spectral_sos` | `leanprover/lean4:v4.35.0` | 34 | 0 | no | lake target (lean_lib Solution) |
| `lean/palomar_capset_deg6_sandwich/AdversarialTests.lean` | `lean/palomar_capset_deg6_sandwich` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib AdversarialTests) |
| `lean/palomar_capset_deg6_sandwich/Challenge.lean` | `lean/palomar_capset_deg6_sandwich` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Challenge) |
| `lean/palomar_capset_deg6_sandwich/NegativeTamperPalomar.lean` | `lean/palomar_capset_deg6_sandwich` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | in project dir; not a declared lake target |
| `lean/palomar_capset_deg6_sandwich/NonVacuity.lean` | `lean/palomar_capset_deg6_sandwich` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib NonVacuity) |
| `lean/palomar_capset_deg6_sandwich/Solution.lean` | `lean/palomar_capset_deg6_sandwich` | `leanprover/lean4:v4.35.0` | 37 | 0 | no | lake target (lean_lib Solution) |
| `lean/palomar_capset_degree6/AdversarialTests.lean` | `lean/palomar_capset_degree6` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib AdversarialTests) |
| `lean/palomar_capset_degree6/Challenge.lean` | `lean/palomar_capset_degree6` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Challenge) |
| `lean/palomar_capset_degree6/Falsify/NegativeTamper.lean` | `lean/palomar_capset_degree6` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | in project dir; not a declared lake target |
| `lean/palomar_capset_degree6/NonVacuity.lean` | `lean/palomar_capset_degree6` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib NonVacuity) |
| `lean/palomar_capset_degree6/Solution.lean` | `lean/palomar_capset_degree6` | `leanprover/lean4:v4.35.0` | 33 | 0 | no | lake target (lean_lib Solution) |
| `lean/palomar_capset_l3/Challenge.lean` | `lean/palomar_capset_l3` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Challenge) |
| `lean/palomar_capset_l3/Falsify/NegControlLineZero.lean` | `lean/palomar_capset_l3` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | in project dir; not a declared lake target |
| `lean/palomar_capset_l3/NonVacuity.lean` | `lean/palomar_capset_l3` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib NonVacuity) |
| `lean/palomar_capset_l3/Solution.lean` | `lean/palomar_capset_l3` | `leanprover/lean4:v4.35.0` | 15 | 0 | no | lake target (lean_lib Solution) |
| `lean/palomar_critical_diagonal_v23/AdversarialTests.lean` | `lean/palomar_critical_diagonal_v23` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib AdversarialTests) |
| `lean/palomar_critical_diagonal_v23/Challenge.lean` | `lean/palomar_critical_diagonal_v23` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Challenge) |
| `lean/palomar_critical_diagonal_v23/NonVacuity.lean` | `lean/palomar_critical_diagonal_v23` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib NonVacuity) |
| `lean/palomar_critical_diagonal_v23/Solution.lean` | `lean/palomar_critical_diagonal_v23` | `leanprover/lean4:v4.35.0` | 12 | 0 | no | lake target (lean_lib Solution) |
| `lean/palomar_critical_lasserre/Challenge.lean` | `lean/palomar_critical_lasserre` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Challenge) |
| `lean/palomar_critical_lasserre/Falsify/NegControlBadZero.lean` | `lean/palomar_critical_lasserre` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | in project dir; not a declared lake target |
| `lean/palomar_critical_lasserre/HigherOrderLib.lean` | `lean/palomar_critical_lasserre` | `leanprover/lean4:v4.35.0` | 90 | 0 | no | lake target (lean_lib HigherOrderLib) |
| `lean/palomar_critical_lasserre/NonVacuity.lean` | `lean/palomar_critical_lasserre` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib NonVacuity) |
| `lean/palomar_critical_lasserre/Solution.lean` | `lean/palomar_critical_lasserre` | `leanprover/lean4:v4.35.0` | 68 | 0 | no | lake target (lean_lib Solution) |
| `lean/palomar_critical_sos/AdversarialTests.lean` | `lean/palomar_critical_sos` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib AdversarialTests) |
| `lean/palomar_critical_sos/Challenge.lean` | `lean/palomar_critical_sos` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Challenge) |
| `lean/palomar_critical_sos/NonVacuity.lean` | `lean/palomar_critical_sos` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib NonVacuity) |
| `lean/palomar_critical_sos/Solution.lean` | `lean/palomar_critical_sos` | `leanprover/lean4:v4.35.0` | 9 | 0 | no | lake target (lean_lib Solution) |
| `lean/palomar_frontier_chain/Challenge.lean` | `lean/palomar_frontier_chain` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Challenge) |
| `lean/palomar_frontier_chain/Falsify.lean` | `lean/palomar_frontier_chain` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Falsify) |
| `lean/palomar_frontier_chain/Falsify/NegControlV021.lean` | `lean/palomar_frontier_chain` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib Falsify) |
| `lean/palomar_frontier_chain/NonVacuity.lean` | `lean/palomar_frontier_chain` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib NonVacuity) |
| `lean/palomar_frontier_chain/Solution.lean` | `lean/palomar_frontier_chain` | `leanprover/lean4:v4.35.0` | 11 | 0 | no | lake target (lean_lib Solution) |
| `lean/palomar_frontier_chain/VerifyAxioms.lean` | `lean/palomar_frontier_chain` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | in project dir; not a declared lake target |
| `lean/palomar_higher_lasserre/Challenge.lean` | `lean/palomar_higher_lasserre` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Challenge) |
| `lean/palomar_higher_lasserre/Falsify/NegControlBadZero.lean` | `lean/palomar_higher_lasserre` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | in project dir; not a declared lake target |
| `lean/palomar_higher_lasserre/NonVacuity.lean` | `lean/palomar_higher_lasserre` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib NonVacuity) |
| `lean/palomar_higher_lasserre/Solution.lean` | `lean/palomar_higher_lasserre` | `leanprover/lean4:v4.35.0` | 101 | 0 | no | lake target (lean_lib Solution) |
| `lean/palomar_multispecies_chain/AdversarialTests.lean` | `lean/palomar_multispecies_chain` | `leanprover/lean4:v4.35.0` | 4 | 0 | no | lake target (lean_lib AdversarialTests) |
| `lean/palomar_multispecies_chain/Challenge.lean` | `lean/palomar_multispecies_chain` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Challenge) |
| `lean/palomar_multispecies_chain/NonVacuity.lean` | `lean/palomar_multispecies_chain` | `leanprover/lean4:v4.35.0` | 4 | 0 | no | lake target (lean_lib NonVacuity) |
| `lean/palomar_multispecies_chain/Solution.lean` | `lean/palomar_multispecies_chain` | `leanprover/lean4:v4.35.0` | 13 | 0 | no | lake target (lean_lib Solution) |
| `lean/palomar_obstruction_chain/Challenge.lean` | `lean/palomar_obstruction_chain` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Challenge) |
| `lean/palomar_obstruction_chain/Falsify/NegControls.lean` | `lean/palomar_obstruction_chain` | `leanprover/lean4:v4.35.0` | 4 | 0 | no | in project dir; not a declared lake target |
| `lean/palomar_obstruction_chain/NonVacuity.lean` | `lean/palomar_obstruction_chain` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib NonVacuity) |
| `lean/palomar_obstruction_chain/Solution.lean` | `lean/palomar_obstruction_chain` | `leanprover/lean4:v4.35.0` | 212 | 0 | no | lake target (lean_lib Solution) |
| `lean/palomar_tilted_unified/AdversarialTests.lean` | `lean/palomar_tilted_unified` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib AdversarialTests) |
| `lean/palomar_tilted_unified/Challenge.lean` | `lean/palomar_tilted_unified` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Challenge) |
| `lean/palomar_tilted_unified/NonVacuity.lean` | `lean/palomar_tilted_unified` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib NonVacuity) |
| `lean/palomar_tilted_unified/Solution.lean` | `lean/palomar_tilted_unified` | `leanprover/lean4:v4.35.0` | 13 | 0 | no | lake target (lean_lib Solution) |
| `lean/palomar_v021/Challenge.lean` | `lean/palomar_v021` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Challenge) |
| `lean/palomar_v021/Falsify.lean` | `lean/palomar_v021` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Falsify) |
| `lean/palomar_v021/Falsify/NegControl3APNonZero.lean` | `lean/palomar_v021` | `leanprover/lean4:v4.35.0` | 2 | 0 | no | lake target (lean_lib Falsify) |
| `lean/palomar_v021/NegativeTamperTest.lean` | `lean/palomar_v021` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | in project dir; not a declared lake target |
| `lean/palomar_v021/NonVacuity.lean` | `lean/palomar_v021` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib NonVacuity) |
| `lean/palomar_v021/Solution.lean` | `lean/palomar_v021` | `leanprover/lean4:v4.35.0` | 176 | 0 | no | lake target (lean_lib Solution) |
| `lean/palomar_v021/VerifyAxioms.lean` | `lean/palomar_v021` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | in project dir; not a declared lake target |
| `lean/palomar_v023_critical_duality/AdversarialTests.lean` | `lean/palomar_v023_critical_duality` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib AdversarialTests) |
| `lean/palomar_v023_critical_duality/Challenge.lean` | `lean/palomar_v023_critical_duality` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Challenge) |
| `lean/palomar_v023_critical_duality/NonVacuity.lean` | `lean/palomar_v023_critical_duality` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib NonVacuity) |
| `lean/palomar_v023_critical_duality/Solution.lean` | `lean/palomar_v023_critical_duality` | `leanprover/lean4:v4.35.0` | 50 | 0 | no | lake target (lean_lib Solution) |
| `lean/palomar_z4_hadamard/Challenge.lean` | `lean/palomar_z4_hadamard` | `leanprover/lean4:v4.35.0` | 12 | 0 | no | lake target (lean_lib Challenge) |
| `lean/palomar_z4_hadamard/Falsify/NegControlTamper129.lean` | `lean/palomar_z4_hadamard` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | in project dir; not a declared lake target |
| `lean/palomar_z4_hadamard/NonVacuity.lean` | `lean/palomar_z4_hadamard` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib NonVacuity) |
| `lean/palomar_z4_hadamard/Solution.lean` | `lean/palomar_z4_hadamard` | `leanprover/lean4:v4.35.0` | 74 | 0 | no | lake target (lean_lib Solution) |
| `neon4-dossier/lean/NegativeTamperTest.lean` | `neon4-dossier/lean` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | in project dir; not a declared lake target |
| `neon4-dossier/lean/Neon4Erdos142.lean` | `neon4-dossier/lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Neon4Erdos142) |
| `neon4-dossier/lean/Neon4Erdos142/Base4Saturation.lean` | `neon4-dossier/lean` | `leanprover/lean4:v4.35.0` | 16 | 0 | no | lake target (lean_lib Neon4Erdos142) |
| `neon4-dossier/lean/Neon4Erdos142/Base5Saturation4.lean` | `neon4-dossier/lean` | `leanprover/lean4:v4.35.0` | 19 | 0 | no | lake target (lean_lib Neon4Erdos142) |
| `neon4-dossier/lean/Neon4Erdos142/Core.lean` | `neon4-dossier/lean` | `leanprover/lean4:v4.35.0` | 19 | 0 | no | lake target (lean_lib Neon4Erdos142) |
| `neon4-dossier/lean/Neon4Erdos142/ErdosSelfridgeKAP.lean` | `neon4-dossier/lean` | `leanprover/lean4:v4.35.0` | 91 | 0 | no | lake target (lean_lib Neon4Erdos142) |
| `neon4-dossier/lean/Neon4Erdos142/ExactWitnesses.lean` | `neon4-dossier/lean` | `leanprover/lean4:v4.35.0` | 7 | 0 | no | lake target (lean_lib Neon4Erdos142) |
| `neon4-dossier/lean/Neon4Erdos142/Exponent4GroupBound.lean` | `neon4-dossier/lean` | `leanprover/lean4:v4.35.0` | 22 | 0 | no | lake target (lean_lib Neon4Erdos142) |
| `neon4-dossier/lean/Neon4Erdos142/Extraspecial3APEscape.lean` | `neon4-dossier/lean` | `leanprover/lean4:v4.35.0` | 68 | 0 | no | lake target (lean_lib Neon4Erdos142) |
| `neon4-dossier/lean/Neon4Erdos142/FormalAudit.lean` | `neon4-dossier/lean` | `leanprover/lean4:v4.35.0` | 6 | 0 | no | lake target (lean_lib Neon4Erdos142) |
| `neon4-dossier/lean/Neon4Erdos142/HeisenbergH5.lean` | `neon4-dossier/lean` | `leanprover/lean4:v4.35.0` | 54 | 0 | no | lake target (lean_lib Neon4Erdos142) |
| `neon4-dossier/lean/Neon4Erdos142/HigherCutoffs.lean` | `neon4-dossier/lean` | `leanprover/lean4:v4.35.0` | 7 | 0 | no | lake target (lean_lib Neon4Erdos142) |
| `neon4-dossier/lean/Neon4Erdos142/K6RothEscape.lean` | `neon4-dossier/lean` | `leanprover/lean4:v4.35.0` | 51 | 0 | no | lake target (lean_lib Neon4Erdos142) |
| `neon4-dossier/lean/Neon4Erdos142/LratSoundness.lean` | `neon4-dossier/lean` | `leanprover/lean4:v4.35.0` | 28 | 0 | no | lake target (lean_lib Neon4Erdos142) |
| `neon4-dossier/lean/Neon4Erdos142/Order64Abelian.lean` | `neon4-dossier/lean` | `leanprover/lean4:v4.35.0` | 58 | 0 | no | lake target (lean_lib Neon4Erdos142) |
| `neon4-dossier/lean/Neon4Erdos142/PatchedGrammarRefutation.lean` | `neon4-dossier/lean` | `leanprover/lean4:v4.35.0` | 3 | 0 | no | lake target (lean_lib Neon4Erdos142) |
| `neon4-dossier/lean/Neon4Erdos142/PsdSeparation.lean` | `neon4-dossier/lean` | `leanprover/lean4:v4.35.0` | 63 | 0 | no | lake target (lean_lib Neon4Erdos142) |
| `neon4-dossier/lean/Neon4Erdos142/PsdSeparationData.lean` | `neon4-dossier/lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Neon4Erdos142) |
| `neon4-dossier/lean/Neon4Erdos142/Reductions.lean` | `neon4-dossier/lean` | `leanprover/lean4:v4.35.0` | 5 | 0 | no | lake target (lean_lib Neon4Erdos142) |
| `neon4-dossier/lean/Neon4Erdos142/RothEscape.lean` | `neon4-dossier/lean` | `leanprover/lean4:v4.35.0` | 48 | 0 | no | lake target (lean_lib Neon4Erdos142) |
| `neon4-dossier/lean/Neon4Erdos142/SatTotalizerSound.lean` | `neon4-dossier/lean` | `leanprover/lean4:v4.35.0` | 10 | 0 | no | lake target (lean_lib Neon4Erdos142) |
| `neon4-dossier/lean/Neon4Erdos142/Saturation.lean` | `neon4-dossier/lean` | `leanprover/lean4:v4.35.0` | 8 | 0 | no | lake target (lean_lib Neon4Erdos142) |
| `neon4-dossier/lean/Neon4Erdos142/SaturationAsymptotics.lean` | `neon4-dossier/lean` | `leanprover/lean4:v4.35.0` | 23 | 0 | no | lake target (lean_lib Neon4Erdos142) |
| `neon4-dossier/lean/Neon4Erdos142/SoSBarrier.lean` | `neon4-dossier/lean` | `leanprover/lean4:v4.35.0` | 5 | 0 | no | lake target (lean_lib Neon4Erdos142) |
| `neon4-dossier/lean/Neon4Erdos142/TranscriptUnstudiedAudits.lean` | `neon4-dossier/lean` | `leanprover/lean4:v4.35.0` | 28 | 0 | no | lake target (lean_lib Neon4Erdos142) |
| `neon4-dossier/lean/Neon4Erdos142/Z4RankObstruction.lean` | `neon4-dossier/lean` | `leanprover/lean4:v4.35.0` | 61 | 0 | no | lake target (lean_lib Neon4Erdos142) |
| `neon4-dossier/lean/VerifyAxioms.lean` | `neon4-dossier/lean` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | in project dir; not a declared lake target |
| `palomar-package/AdversarialTests.lean` | `palomar-package` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib AdversarialTests) |
| `palomar-package/Challenge.lean` | `palomar-package` | `leanprover/lean4:v4.35.0` | 0 | 0 | no | lake target (lean_lib Challenge) |
| `palomar-package/NonVacuity.lean` | `palomar-package` | `leanprover/lean4:v4.35.0` | 1 | 0 | no | lake target (lean_lib NonVacuity) |
| `palomar-package/Solution.lean` | `palomar-package` | `leanprover/lean4:v4.35.0` | 88 | 0 | no | lake target (lean_lib Solution) |
| `atlas-suite/proof-packets/4c-affine-defect-moments-2026-12-25/Dot-4c-DFlow-Carry-Moments-2026-12-25/CarryMoments.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-bohr-slope-potential-2026-12-25/Dot-4c-Odd-Cyclic-Modulus-Potential-2026-12-25/OddCyclicModulus.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-c07-all-six-assembly-incoming-formal-2026-12-26/incoming-formal/C07ActualPackedIncoming.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-c07-all-six-assembly-incoming-formal-2026-12-26/incoming-formal/C07ActualPrefixBinding.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-c07-all-six-assembly-incoming-formal-2026-12-26/incoming-formal/C07IncomingPrefixInduction.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-c07-all-six-assembly-incoming-formal-2026-12-26/incoming-formal/C07PackedLookupBinding.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-c07-all-six-assembly-incoming-formal-2026-12-26/incoming-formal/C07PackedPrefixCode.lean` | _(none)_ | _(none)_ | 1 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-c07-all-six-assembly-incoming-formal-2026-12-26/mathematical-assembly/C07LiteralFinalReduction.lean` | _(none)_ | _(none)_ | 1 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-carry-automaton-2026-12-25/PermutationTraps.lean` | _(none)_ | _(none)_ | 16 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-carry-height-amplification-2026-12-25/Dot-4c-DFlow-Torus-Box-Height-2026-12-25/TorusBox.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-carry-height-amplification-2026-12-25/Dot-4c-Factorized-Matrix-Carry-2026-12-25/Gaussian.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-carry-height-amplification-2026-12-25/Dot-C07-ActualMarkedChamber-2026-12-25/BernsteinCheck.lean` | _(none)_ | _(none)_ | 78 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-carry-score-lexicographic-slice-2026-12-25/Dot-4c-Universal-Carry-Score-2026-12-25/UniversalCarryScore.lean` | _(none)_ | _(none)_ | 9 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-complete-level-tower-2026-12-25/Dot-4c-Independent-Free-Operator-2026-12-25/FreeOperator.lean` | _(none)_ | _(none)_ | 9 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-dflow-alln-direction-2026-12-25/Dot-4c-DFlow-AllN-2026-12-25/DFlowAllN.lean` | _(none)_ | _(none)_ | 45 | 0 | yes | not in any Lake project |
| `atlas-suite/proof-packets/4c-dflow-alln-direction-2026-12-25/Dot-4c-DFlow-AllN-2026-12-25/WordRothJoin.lean` | _(none)_ | _(none)_ | 8 | 0 | yes | not in any Lake project |
| `atlas-suite/proof-packets/4c-dflow-crtcover-variable-seam-2026-12-26/crtcover/CRTCover.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-dflow-cubic-state-width-2026-12-25/Dot-4c-DFlow-State-Width-2026-12-25/StateWidth.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-dflow-hybrid-structured-low-2026-12-25/Dot-4c-DFlow-Hybrid-Chunks-2026-12-25/HybridCarry.lean` | _(none)_ | _(none)_ | 1 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-dflow-joint-shell-skew-2026-12-25/Dot-4c-DFlow-Joint-Shell-Concentration-2026-12-25/ScalarChecks.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-dflow-partial-stateful-2026-12-25/Dot-4c-DFlow-Stateful-Search-2026-12-25/ThickCarry.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-dflow-residue-conflict-gates-2026-12-25/Dot-4c-DFlow-Thin-Residue-2026-12-25/ResidueCarry.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-earlier-2026-12-25/formal/BehrendLossScale.lean` | _(none)_ | _(none)_ | 6 | 0 | yes | not in any Lake project |
| `atlas-suite/proof-packets/4c-earlier-2026-12-25/formal/ExactScaleTransfer.lean` | _(none)_ | _(none)_ | 3 | 0 | yes | not in any Lake project |
| `atlas-suite/proof-packets/4c-earlier-2026-12-25/formal/SeparableShellBarrier.lean` | _(none)_ | _(none)_ | 5 | 0 | yes | not in any Lake project |
| `atlas-suite/proof-packets/4c-enclosure-composition-score-2026-12-25/Dot-4c-DFlow-Periodic-Composition-2026-12-25/PeriodicComposition.lean` | _(none)_ | _(none)_ | 10 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-enclosure-composition-score-2026-12-25/Dot-4c-Universal-Additive-Score-2026-12-25/ScoreBarrier.lean` | _(none)_ | _(none)_ | 14 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-every-fibre-binary-crt-2026-12-26/crt-automaton/AllLength.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-every-fibre-binary-crt-2026-12-26/crt-automaton/CRTCarryRepair.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-gamma-targets-2026-12-25/targets/CarryTargets.lean` | _(none)_ | _(none)_ | 11 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-hill112-2026-12-25/formal/Hill112.lean` | _(none)_ | _(none)_ | 12 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-joint-kl-block-rank-shuffle-2026-12-26/Dot-4c-Joint-Linear-Quadratic-Bins-2026-12-25/JointLinearQuadraticBins.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-joint-kl-block-rank-shuffle-2026-12-26/Dot-4c-Joint-Linear-Quadratic-Bins-2026-12-25/ScalarCertificate.lean` | _(none)_ | _(none)_ | 18 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-memory-envelope-signed-badstep-2026-12-25/Dot-4c-Edge-Feature-Circulation-2026-12-25/EdgeFeatureCirculation.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-ordinary-residue-halffiber-2026-12-25/Dot-4c-Partial-Residue-Marker-2026-12-25/PartialResidueMarker.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-overlap-incidence-tagged-2026-12-26/overlap-rank/OverlapHash.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-parity-lifts-2026-12-25/Dot-4c-Odd-Shell-Rate-2026-12-25/OddShell.lean` | _(none)_ | _(none)_ | 10 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-parity-lifts-2026-12-25/Dot-4c-ParitySignatureBarrier-2026-12-25/ParitySignature.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-physical-child-integration-cyclic-reset-2026-12-25/Dot-4c-Cyclic-Reset-Order-2026-12-25/CyclicResetOrder.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-product-signed-row-2026-12-25/Dot-4c-Signed-Row-Envelope-2026-12-25/RowEnvelope.lean` | _(none)_ | _(none)_ | 10 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-profile-geometry-2026-12-25/atg-labelled-carry/CarryATG.lean` | _(none)_ | _(none)_ | 22 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-profile-geometry-2026-12-25/atg-labelled-carry/CarryInvariant.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-profile-geometry-2026-12-25/cyclic-product/CyclicProduct.lean` | _(none)_ | _(none)_ | 10 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-profile-geometry-2026-12-25/growing-period/GrowingPeriod.lean` | _(none)_ | _(none)_ | 17 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-quarter-statewidth-dyadic-singular-2026-12-26/dyadic-singular/DyadicAlias.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-quarter-statewidth-dyadic-singular-2026-12-26/quarter-statewidth/BlockArithmetic.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-scattered-norm-largest-bin-2026-12-25/Dot-4c-Scattered-Norm-Largest-Bin-2026-12-25/ScatteredNormLargestBin.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-selected-bin-refined-full-rows-2026-12-25/Dot-4c-Selected-Norm-Bin-2026-12-25/SelectedNormBin.lean` | _(none)_ | _(none)_ | 4 | 0 | yes | not in any Lake project |
| `atlas-suite/proof-packets/4c-selective-rank-m04-exact22-2026-12-25/Dot-M04-F7-Exact22-2026-12-25/F7Exact22.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-single-norm-kl-frontier-2026-12-26/ScalarCertificate.lean` | _(none)_ | _(none)_ | 81 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-symbolic-coloring-2026-12-25/Dot-4c-CyclicColoringBridge-2026-12-25/CyclicColoring.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-symbolic-coloring-2026-12-25/Dot-4c-Universal-Additive-Score-2026-12-25/ScoreBarrier.lean` | _(none)_ | _(none)_ | 14 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-value-coupling-2026-12-25/Dot-4c-ChecksumCapacity-2026-12-25/ChecksumCapacity.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-value-coupling-2026-12-25/Dot-4c-LabelSequence-2026-12-25/CellUnion.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/4c-zero-defect-repair-2026-12-25/Dot-4c-Zero-Defect-Repair-2026-12-25/ZeroDefectRepair.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/auxiliary-2026-12-25/B17/PairwiseMajorant.lean` | _(none)_ | _(none)_ | 19 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/auxiliary-2026-12-25/B19/RankRounding.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/auxiliary-2026-12-25/B19/RealCalibration.lean` | _(none)_ | _(none)_ | 5 | 0 | yes | not in any Lake project |
| `atlas-suite/proof-packets/auxiliary-2026-12-25/B19/SourceDomain.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/auxiliary-2026-12-25/B21/ExponentComposition.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/auxiliary-2026-12-25/B23/GeneralIntersection.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/auxiliary-2026-12-25/B23/Intersection.lean` | _(none)_ | _(none)_ | 18 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/auxiliary-2026-12-25/M19/Cyclic5Continuation.lean` | _(none)_ | _(none)_ | 13 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/adaptive/AdaptiveBounds.lean` | _(none)_ | _(none)_ | 37 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/adaptive/AdaptiveR4.lean` | _(none)_ | _(none)_ | 17 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/density-band/DensityBand.lean` | _(none)_ | _(none)_ | 14 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/density-band/baseline/FiniteRemainders.lean` | _(none)_ | _(none)_ | 118 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/density-band/baseline/KFreeUpperBounds.lean` | _(none)_ | _(none)_ | 44 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/oai-rate/RateArithmetic.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/rank-filter/MultiBlock.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/rank-filter/ProductCounts.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/rank-filter/RankFilter.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/relative-mixing/RelativeMixing.lean` | _(none)_ | _(none)_ | 22 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/relative-mixing/Wave8Apex/Core.lean` | _(none)_ | _(none)_ | 111 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/reset-barrier/BandTargets.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/reset-barrier/ResetBridge.lean` | _(none)_ | _(none)_ | 14 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/reverse-transfer/KFreeUpperBounds.lean` | _(none)_ | _(none)_ | 44 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/reverse-transfer/ReverseTransfer.lean` | _(none)_ | _(none)_ | 27 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/BalancedWeighted.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/DensityWeights.lean` | _(none)_ | _(none)_ | 10 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/WeightedGVN.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/WeightedR4.lean` | _(none)_ | _(none)_ | 59 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/baseline/Wave8Crowns/AdditiveCore.lean` | _(none)_ | _(none)_ | 76 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/baseline/Wave8Crowns/BSGAndRuzsaModel.lean` | _(none)_ | _(none)_ | 15 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/baseline/Wave8Crowns/BertrandPrimes.lean` | _(none)_ | _(none)_ | 31 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/baseline/Wave8Crowns/BohrSets.lean` | _(none)_ | _(none)_ | 59 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/baseline/Wave8Crowns/ExactRat.lean` | _(none)_ | _(none)_ | 52 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/baseline/Wave8Crowns/FourierHelpers.lean` | _(none)_ | _(none)_ | 21 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/baseline/Wave8Crowns/Gowers1998R4Z.lean` | _(none)_ | _(none)_ | 58 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/baseline/Wave8Crowns/GowersU3InverseZ.lean` | _(none)_ | _(none)_ | 37 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/baseline/Wave8Crowns/HeilbronnAndBertrand.lean` | _(none)_ | _(none)_ | 15 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/baseline/Wave8Crowns/RationalDFT.lean` | _(none)_ | _(none)_ | 39 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/baseline/Wave8Crowns/RationalFourier.lean` | _(none)_ | _(none)_ | 58 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/triplet-shannon-2026-12-25/4a/BinaryFlags/BinaryFlags.lean` | _(none)_ | _(none)_ | 10 | 0 | yes | not in any Lake project |
| `atlas-suite/proof-packets/triplet-shannon-2026-12-25/4a/ConservativeTransfer/ConservativeTransfer.lean` | _(none)_ | _(none)_ | 5 | 0 | yes | not in any Lake project |
| `atlas-suite/proof-packets/triplet-shannon-2026-12-25/4a/MarginalCoupling/MarginalCoupling.lean` | _(none)_ | _(none)_ | 2 | 0 | yes | not in any Lake project |
| `atlas-suite/proof-packets/triplet-shannon-2026-12-25/4a/SparseDirectionBarrier/SparseDirectionBarrier.lean` | _(none)_ | _(none)_ | 23 | 0 | yes | not in any Lake project |
| `atlas-suite/proof-packets/triplet-shannon-2026-12-25/4b/GlobalShiftBarrier/GlobalShiftBarrier.lean` | _(none)_ | _(none)_ | 3 | 0 | yes | not in any Lake project |
| `atlas-suite/proof-packets/triplet-shannon-2026-12-25/4b/PaleyProductBarrier/PaleyProductBarrier.lean` | _(none)_ | _(none)_ | 10 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/triplet-shannon-2026-12-25/4b/RefinedCrossing/RefinedCrossing.lean` | _(none)_ | _(none)_ | 15 | 0 | no | not in any Lake project |
| `atlas-suite/proof-packets/triplet-shannon-2026-12-25/shannon/ShannonEnvelope/ShannonEnvelope.lean` | _(none)_ | _(none)_ | 11 | 0 | no | not in any Lake project |
| `docs/research/HistoricalFindings.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project; CI driver reference: grok-dossier/lean-ci/run_all.sh (leanprover/lean4:v4.33.1) |
| `docs/research/interrupted-audit/AtlasStatements.lean` | _(none)_ | _(none)_ | 16 | 0 | no | not in any Lake project; CI driver reference: grok-dossier/lean-ci/check_statements.py (leanprover/lean4:v4.33.1) |
| `docs/research/interrupted-audit/CountDoubling.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project; CI driver reference: grok-dossier/lean-ci/check_statements.py (leanprover/lean4:v4.33.1) |
| `docs/research/interrupted-audit/Escape.lean` | _(none)_ | _(none)_ | 97 | 0 | no | not in any Lake project |
| `docs/research/interrupted-audit/FullLimit.lean` | _(none)_ | _(none)_ | 25 | 0 | no | not in any Lake project; CI driver reference: grok-dossier/lean-ci/check_full_ci.py (leanprover/lean4:v4.33.1) |
| `docs/research/interrupted-audit/RawCount.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project; CI driver reference: grok-dossier/lean-ci/check_statements.py (leanprover/lean4:v4.33.1) |
| `docs/research/paper-corrections/PeriodEight.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `docs/research/variant-bounds/Threshold.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `erdos142-opus-computation/lean_drafts/FV142BridgeA.lean` | _(none)_ | _(none)_ | 14 | 0 | yes | not in any Lake project; CI driver reference: grok-dossier/lean-ci/run_all.sh (leanprover/lean4:v4.33.1) |
| `erdos142-opus-computation/lean_drafts/FV142BridgeB.lean` | _(none)_ | _(none)_ | 16 | 0 | yes | not in any Lake project; CI driver reference: grok-dossier/lean-ci/run_all.sh (leanprover/lean4:v4.33.1) |
| `erdos142-opus-computation/lean_drafts/FV142Variants.lean` | _(none)_ | _(none)_ | 14 | 7 | yes | not in any Lake project; CI driver reference: grok-dossier/lean-ci/run_all.sh (leanprover/lean4:v4.33.1) |
| `erdos142-opus-computation/lean_drafts/scratch_elab/FV142BridgeA.lean` | _(none)_ | _(none)_ | 12 | 1 | yes | not in any Lake project |
| `erdos142-opus-computation/lean_drafts/scratch_elab/FV142BridgeB.lean` | _(none)_ | _(none)_ | 16 | 0 | yes | not in any Lake project |
| `erdos142-opus-computation/lean_drafts/scratch_elab/FV142Variants.lean` | _(none)_ | _(none)_ | 14 | 7 | yes | not in any Lake project |
| `grok-dossier/lean-core/GrokFinite.lean` | _(none)_ | _(none)_ | 70 | 0 | no | not in any Lake project; CI driver reference: grok-dossier/lean-core/run.sh (leanprover/lean4:v4.35.0) |
| `grok-dossier/lean-core/GrokWitness.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project; CI driver reference: grok-dossier/lean-core/run.sh (leanprover/lean4:v4.35.0) |
| `grok-dossier/lean-core/TamperMustFail.lean` | _(none)_ | _(none)_ | 1 | 0 | no | not in any Lake project; CI driver reference: grok-dossier/lean-core/run.sh (leanprover/lean4:v4.35.0) |
| `grok-dossier/tsotchke-lab/moonlab/RosenbergAP3.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/ci.yml (leanprover/lean4:v4.35.0) |
| `lab/CutoffDoubling.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/ci.yml (leanprover/lean4:v4.35.0) |
| `lab/adjacent_coefficients/Averaged.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `lab/adjacent_coefficients/Cancel.lean` | _(none)_ | _(none)_ | 3 | 0 | yes | not in any Lake project |
| `lab/adjacent_coefficients/Extension.lean` | _(none)_ | _(none)_ | 5 | 0 | yes | not in any Lake project |
| `lab/adjacent_coefficients/Moment.lean` | _(none)_ | _(none)_ | 3 | 0 | yes | not in any Lake project |
| `lab/adjacent_coefficients/ShadowBound.lean` | _(none)_ | _(none)_ | 6 | 0 | yes | not in any Lake project |
| `lab/adjacent_coefficients/Steps.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/adjacent_coefficients/Stride.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/adjacent_coefficients/Survival.lean` | _(none)_ | _(none)_ | 3 | 0 | yes | not in any Lake project |
| `lab/adjacent_coefficients/Upper.lean` | _(none)_ | _(none)_ | 3 | 0 | yes | not in any Lake project |
| `lab/adjacent_persistence/Consequence.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/adjacent_persistence/Endpoint.lean` | _(none)_ | _(none)_ | 1 | 0 | yes | not in any Lake project |
| `lab/adjacent_persistence/Gap.lean` | _(none)_ | _(none)_ | 12 | 0 | no | not in any Lake project |
| `lab/adjacent_persistence/Persistence.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/adjacent_persistence/Selection.lean` | _(none)_ | _(none)_ | 9 | 0 | no | not in any Lake project |
| `lab/adjacent_windows/Switch.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project; CI driver reference: scripts/verify_frontier_lean.py (leanprover/lean4:v4.35.0) |
| `lab/adjacent_windows/Windows.lean` | _(none)_ | _(none)_ | 19 | 0 | no | not in any Lake project; CI driver reference: scripts/verify_frontier_lean.py (leanprover/lean4:v4.35.0) |
| `lab/affine_ceiling/Budget.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/affine_ceiling/Ceiling.lean` | _(none)_ | _(none)_ | 10 | 0 | no | not in any Lake project |
| `lab/affine_ceiling/Contraction.lean` | _(none)_ | _(none)_ | 22 | 0 | no | not in any Lake project |
| `lab/affine_ceiling/Feedback.lean` | _(none)_ | _(none)_ | 11 | 0 | no | not in any Lake project |
| `lab/affine_ceiling/IntegratedTight.lean` | _(none)_ | _(none)_ | 3 | 0 | yes | not in any Lake project |
| `lab/affine_ceiling/Iteration.lean` | _(none)_ | _(none)_ | 11 | 0 | yes | not in any Lake project |
| `lab/affine_ceiling/Layers.lean` | _(none)_ | _(none)_ | 7 | 0 | yes | not in any Lake project |
| `lab/affine_ceiling/Mass.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/affine_ceiling/MixtureTight.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/affine_ceiling/Notch.lean` | _(none)_ | _(none)_ | 6 | 0 | yes | not in any Lake project |
| `lab/affine_ceiling/Operator.lean` | _(none)_ | _(none)_ | 22 | 0 | no | not in any Lake project |
| `lab/affine_ceiling/Setup.lean` | _(none)_ | _(none)_ | 0 | 0 | no | not in any Lake project |
| `lab/affine_ceiling/Shape.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/affine_ceiling/Suffix.lean` | _(none)_ | _(none)_ | 1 | 0 | yes | not in any Lake project |
| `lab/affine_ceiling/Tight.lean` | _(none)_ | _(none)_ | 18 | 0 | yes | not in any Lake project |
| `lab/ag3q_barrier/Barrier.lean` | _(none)_ | _(none)_ | 14 | 0 | no | not in any Lake project |
| `lab/ag3q_barrier/NoCertificate734.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/ag3q_barrier/NoParity734.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `lab/ag3q_barrier/VerifyBarrier.lean` | _(none)_ | _(none)_ | 0 | 0 | no | not in any Lake project |
| `lab/ag3q_farkas_records/Affine3DGeom.lean` | _(none)_ | _(none)_ | 46 | 0 | no | not in any Lake project |
| `lab/ag3q_farkas_records/AsymptoticBound.lean` | _(none)_ | _(none)_ | 24 | 0 | no | not in any Lake project |
| `lab/ag3q_farkas_records/FiniteFieldBridge.lean` | _(none)_ | _(none)_ | 110 | 0 | no | not in any Lake project |
| `lab/ag3q_farkas_records/JamisonBrouwerSchrijver.lean` | _(none)_ | _(none)_ | 111 | 0 | no | not in any Lake project |
| `lab/ag3q_farkas_records/Order19.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/ag3q_farkas_records/ParityFarkasCerts.lean` | _(none)_ | _(none)_ | 23 | 0 | no | not in any Lake project |
| `lab/ag3q_farkas_records/ResidueEnvelope.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/ag3q_farkas_records/VerifyAxioms.lean` | _(none)_ | _(none)_ | 0 | 0 | no | not in any Lake project |
| `lab/ag3q_plane_profiles/PlaneProfiles.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `lab/ag3q_plane_profiles/ProfileWitness.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/ag3q_plane_profiles/VerifyProfiles.lean` | _(none)_ | _(none)_ | 0 | 0 | no | not in any Lake project |
| `lab/angle16/Angle16Cyclic.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/angle16/Angle16Interval.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/angle16/Angle16Primal.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/angle16/IntervalEightLower.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `lab/angle16/IntervalEightUpper.lean` | _(none)_ | _(none)_ | 13 | 0 | no | not in any Lake project |
| `lab/angle16/RunCyclic.lean` | _(none)_ | _(none)_ | 0 | 0 | no | not in any Lake project |
| `lab/angle16_kernel/Anchor.lean` | _(none)_ | _(none)_ | 14 | 0 | no | not in any Lake project |
| `lab/angle16_kernel/Audit23.lean` | _(none)_ | _(none)_ | 0 | 0 | no | not in any Lake project |
| `lab/angle16_kernel/Audit29.lean` | _(none)_ | _(none)_ | 0 | 0 | no | not in any Lake project |
| `lab/angle16_kernel/Controls23.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `lab/angle16_kernel/Controls29.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `lab/angle16_kernel/Digits23.lean` | _(none)_ | _(none)_ | 25 | 0 | no | not in any Lake project |
| `lab/angle16_kernel/Digits29.lean` | _(none)_ | _(none)_ | 38 | 0 | no | not in any Lake project |
| `lab/angle16_kernel/Dominance23.lean` | _(none)_ | _(none)_ | 48 | 0 | no | not in any Lake project |
| `lab/angle16_kernel/Dominance29.lean` | _(none)_ | _(none)_ | 74 | 0 | no | not in any Lake project |
| `lab/angle16_kernel/Floor23.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/angle16_kernel/Floor29.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/angle16_kernel/Gap23.lean` | _(none)_ | _(none)_ | 1 | 0 | no | not in any Lake project |
| `lab/angle16_kernel/Gap29.lean` | _(none)_ | _(none)_ | 1 | 0 | no | not in any Lake project |
| `lab/angle16_kernel/Kernel23.lean` | _(none)_ | _(none)_ | 0 | 0 | no | not in any Lake project |
| `lab/angle16_kernel/Kernel29.lean` | _(none)_ | _(none)_ | 0 | 0 | no | not in any Lake project |
| `lab/angle16_kernel/LocalLimit.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `lab/angle16_kernel/Lower23.lean` | _(none)_ | _(none)_ | 1 | 0 | no | not in any Lake project |
| `lab/angle16_kernel/Lower29.lean` | _(none)_ | _(none)_ | 1 | 0 | no | not in any Lake project |
| `lab/angle16_kernel/PackedDot.lean` | _(none)_ | _(none)_ | 18 | 0 | no | not in any Lake project |
| `lab/angle16_kernel/Preflight23.lean` | _(none)_ | _(none)_ | 271 | 0 | no | not in any Lake project |
| `lab/angle16_kernel/Preflight29.lean` | _(none)_ | _(none)_ | 530 | 0 | no | not in any Lake project |
| `lab/angle16_kernel/Squares23.lean` | _(none)_ | _(none)_ | 0 | 0 | no | not in any Lake project |
| `lab/angle16_kernel/Squares29.lean` | _(none)_ | _(none)_ | 0 | 0 | no | not in any Lake project |
| `lab/angle16_kernel/Transfer.lean` | _(none)_ | _(none)_ | 10 | 0 | no | not in any Lake project |
| `lab/angle16_kernel/Upper23.lean` | _(none)_ | _(none)_ | 29 | 0 | no | not in any Lake project |
| `lab/angle16_kernel/Upper29.lean` | _(none)_ | _(none)_ | 63 | 0 | no | not in any Lake project |
| `lab/angle23/P23Doubling.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `lab/angle23/RothInterval59.lean` | _(none)_ | _(none)_ | 82 | 0 | no | not in any Lake project |
| `lab/angle28/Ceiling.lean` | _(none)_ | _(none)_ | 11 | 0 | yes | not in any Lake project |
| `lab/angle28/Dips.lean` | _(none)_ | _(none)_ | 11 | 0 | no | not in any Lake project |
| `lab/angle28/Profile.lean` | _(none)_ | _(none)_ | 13 | 0 | no | not in any Lake project |
| `lab/angle28/RampCriterion.lean` | _(none)_ | _(none)_ | 19 | 0 | no | not in any Lake project |
| `lab/angle28/Train.lean` | _(none)_ | _(none)_ | 17 | 0 | yes | not in any Lake project |
| `lab/astra_heisenberg/CosetCounterexample.lean` | _(none)_ | _(none)_ | 11 | 0 | no | not in any Lake project; CI driver reference: scripts/verify_frontier_lean.py (leanprover/lean4:v4.35.0) |
| `lab/astra_heisenberg/CosetRelaxation.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project; CI driver reference: scripts/verify_frontier_lean.py (leanprover/lean4:v4.35.0) |
| `lab/astra_heisenberg/FiveTerm.lean` | _(none)_ | _(none)_ | 12 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/ci.yml (leanprover/lean4:v4.35.0); scripts/verify_frontier_lean.py (leanprover/lean4:v4.35.0) |
| `lab/astra_heisenberg/FiveTermIncrements.lean` | _(none)_ | _(none)_ | 26 | 0 | no | not in any Lake project; CI driver reference: scripts/verify_frontier_lean.py (leanprover/lean4:v4.35.0) |
| `lab/astra_heisenberg/OddCoordinates.lean` | _(none)_ | _(none)_ | 7 | 0 | yes | not in any Lake project |
| `lab/atlas_review_20261130/CyclicDensity.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/ci.yml (leanprover/lean4:v4.35.0); scripts/verify_frontier_lean.py (leanprover/lean4:v4.35.0) |
| `lab/atlas_review_20261130/FiveTermCutoffs.lean` | _(none)_ | _(none)_ | 14 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/ci.yml (leanprover/lean4:v4.35.0) |
| `lab/atlas_review_20261130/StrictPrefix28.lean` | _(none)_ | _(none)_ | 9 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/ci.yml (leanprover/lean4:v4.35.0) |
| `lab/attack18/Attack18.lean` | _(none)_ | _(none)_ | 12 | 0 | no | not in any Lake project |
| `lab/attack18/PrefixPacking.lean` | _(none)_ | _(none)_ | 9 | 0 | no | not in any Lake project |
| `lab/attack18/ternary_faces/TernaryObstruction.lean` | _(none)_ | _(none)_ | 34 | 0 | no | not in any Lake project |
| `lab/behrend_4c/Asymptotic.lean` | _(none)_ | _(none)_ | 3 | 0 | yes | not in any Lake project |
| `lab/behrend_4c/GreenWolfAsymptotic.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/behrend_4c/GreenWolfHalfCircle.lean` | _(none)_ | _(none)_ | 5 | 0 | yes | not in any Lake project |
| `lab/behrend_4c/GreenWolfMeasure.lean` | _(none)_ | _(none)_ | 12 | 0 | no | not in any Lake project |
| `lab/behrend_4c/GreenWolfProduct.lean` | _(none)_ | _(none)_ | 5 | 0 | yes | not in any Lake project |
| `lab/behrend_4c/GreenWolfTorus.lean` | _(none)_ | _(none)_ | 8 | 0 | yes | not in any Lake project |
| `lab/behrend_4c/LogSeries.lean` | _(none)_ | _(none)_ | 9 | 0 | no | not in any Lake project |
| `lab/behrend_4c/NotchHeight.lean` | _(none)_ | _(none)_ | 4 | 0 | yes | not in any Lake project |
| `lab/behrend_4c/TowerLimit.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/behrend_depth5/Arithmetic.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/behrend_depth5/Secant.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/behrend_depth5/Seeds.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `lab/behrend_depth_limit/Area.lean` | _(none)_ | _(none)_ | 4 | 0 | yes | not in any Lake project |
| `lab/behrend_depth_limit/Contraction.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `lab/behrend_depth_limit/DepthLimit.lean` | _(none)_ | _(none)_ | 48 | 0 | yes | not in any Lake project |
| `lab/behrend_depth_limit/Limit.lean` | _(none)_ | _(none)_ | 11 | 0 | no | not in any Lake project |
| `lab/behrend_depth_limit/Mesh.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/behrend_depth_limit/Rows.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `lab/behrend_depth_limit/Sharp.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/behrend_depth_limit/Total.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/behrend_depth_limit/Upper.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `lab/behrend_integer_transfer/BehrendIntegerTransfer.lean` | _(none)_ | _(none)_ | 52 | 0 | no | not in any Lake project |
| `lab/behrend_signed_radius/SignedRadius.lean` | _(none)_ | _(none)_ | 54 | 0 | yes | not in any Lake project |
| `lab/capset_lu_transfer/CapSetLuTransfer.lean` | _(none)_ | _(none)_ | 48 | 0 | no | not in any Lake project |
| `lab/capset_packing/CapTransfer.lean` | _(none)_ | _(none)_ | 14 | 0 | no | not in any Lake project |
| `lab/capset_world_record/Alphabets7D.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/capset_world_record/BootstrapRecord.lean` | _(none)_ | _(none)_ | 15 | 0 | no | not in any Lake project |
| `lab/capset_world_record/CapSetTransfer.lean` | _(none)_ | _(none)_ | 38 | 0 | no | not in any Lake project |
| `lab/capset_world_record/FlagTable22222.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/capset_world_record/PivotCodeS28.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/capset_world_record/Sync27.lean` | _(none)_ | _(none)_ | 11 | 0 | no | not in any Lake project |
| `lab/capset_world_record/VerifyAxioms.lean` | _(none)_ | _(none)_ | 0 | 0 | no | not in any Lake project |
| `lab/comb042_replay/ReturnCone.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project; CI driver reference: scripts/verify_frontier_lean.py (leanprover/lean4:v4.35.0) |
| `lab/comb042_replay/WalkRankings.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/ci.yml (leanprover/lean4:v4.35.0) |
| `lab/cutoff27-period54/kernel/Cap27.lean` | _(none)_ | _(none)_ | 18 | 0 | no | not in any Lake project |
| `lab/cutoff27-period54/kernel/Cap27Witness.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/cutoff27-period54/kernel/Cycle54Blocks.lean` | _(none)_ | _(none)_ | 1 | 0 | no | not in any Lake project |
| `lab/cutoff27-period54/kernel/Cycle54Boundary.lean` | _(none)_ | _(none)_ | 1 | 0 | no | not in any Lake project |
| `lab/cutoff27-period54/kernel/Cycle54Bridge.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `lab/cutoff27-period54/kernel/Cycle54Exact.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/cutoff27-period54/kernel/Cycle54Formula.lean` | _(none)_ | _(none)_ | 1 | 0 | no | not in any Lake project |
| `lab/cutoff27-period54/kernel/Cycle54Parity.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `lab/cutoff27-period54/kernel/Cycle54Tail12.lean` | _(none)_ | _(none)_ | 9 | 0 | no | not in any Lake project |
| `lab/cutoff27-period54/kernel/Cycle54Tail15.lean` | _(none)_ | _(none)_ | 9 | 0 | no | not in any Lake project |
| `lab/cutoff27-period54/kernel/Cycle54Tail8.lean` | _(none)_ | _(none)_ | 10 | 0 | no | not in any Lake project |
| `lab/dflow17/DFlow17.lean` | _(none)_ | _(none)_ | 13 | 0 | no | not in any Lake project |
| `lab/dyadic_regularity/Binary.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `lab/dyadic_regularity/Budget.lean` | _(none)_ | _(none)_ | 19 | 0 | no | not in any Lake project |
| `lab/dyadic_regularity/Curvature.lean` | _(none)_ | _(none)_ | 19 | 0 | yes | not in any Lake project |
| `lab/dyadic_regularity/Cutoffs.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/ci.yml (leanprover/lean4:v4.35.0) |
| `lab/dyadic_regularity/Dyadic.lean` | _(none)_ | _(none)_ | 15 | 0 | yes | not in any Lake project |
| `lab/dyadic_regularity/Entropy.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/dyadic_regularity/Maximal.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `lab/dyadic_regularity/Power.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `lab/dyadic_regularity/Product.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `lab/dyadic_regularity/ShellSum.lean` | _(none)_ | _(none)_ | 13 | 0 | no | not in any Lake project |
| `lab/dyadic_regularity/Uniform.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/dyadic_sampling/Sampling.lean` | _(none)_ | _(none)_ | 156 | 0 | yes | not in any Lake project |
| `lab/dyadic_splits/Blocks.lean` | _(none)_ | _(none)_ | 4 | 0 | yes | not in any Lake project |
| `lab/dyadic_splits/Curvature.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `lab/dyadic_splits/Cuts.lean` | _(none)_ | _(none)_ | 9 | 0 | no | not in any Lake project |
| `lab/dyadic_splits/Energy.lean` | _(none)_ | _(none)_ | 11 | 0 | no | not in any Lake project |
| `lab/dyadic_splits/Envelopes.lean` | _(none)_ | _(none)_ | 10 | 0 | no | not in any Lake project |
| `lab/dyadic_splits/EverySplit.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/dyadic_splits/Extremal.lean` | _(none)_ | _(none)_ | 17 | 0 | yes | not in any Lake project |
| `lab/dyadic_splits/Interval.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `lab/dyadic_splits/LogBudget.lean` | _(none)_ | _(none)_ | 6 | 0 | yes | not in any Lake project |
| `lab/dyadic_splits/Moment.lean` | _(none)_ | _(none)_ | 12 | 0 | no | not in any Lake project |
| `lab/dyadic_splits/RampCriterion.lean` | _(none)_ | _(none)_ | 19 | 0 | no | not in any Lake project |
| `lab/dyadic_splits/Sampling.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `lab/dyadic_splits/Sharp.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/edge_moments/Alternating.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/edge_moments/ExactOrder.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/edge_moments/MomentBounds.lean` | _(none)_ | _(none)_ | 6 | 0 | yes | not in any Lake project |
| `lab/edge_moments/Separation.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/edge_moments/SlackSum.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/edge_moments/SquareRow.lean` | _(none)_ | _(none)_ | 1 | 0 | yes | not in any Lake project |
| `lab/edge_moments/Weights.lean` | _(none)_ | _(none)_ | 2 | 0 | yes | not in any Lake project |
| `lab/edge_transfer/Collision.lean` | _(none)_ | _(none)_ | 12 | 0 | yes | not in any Lake project |
| `lab/edge_transfer/Compose.lean` | _(none)_ | _(none)_ | 1 | 0 | yes | not in any Lake project |
| `lab/edge_transfer/Context.lean` | _(none)_ | _(none)_ | 4 | 0 | yes | not in any Lake project |
| `lab/edge_transfer/Degree.lean` | _(none)_ | _(none)_ | 8 | 0 | yes | not in any Lake project |
| `lab/edge_transfer/EdgeTransfer.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/edge_transfer/Frontier.lean` | _(none)_ | _(none)_ | 7 | 0 | yes | not in any Lake project |
| `lab/edge_transfer/Interp.lean` | _(none)_ | _(none)_ | 6 | 0 | yes | not in any Lake project |
| `lab/edge_transfer/Inverse.lean` | _(none)_ | _(none)_ | 3 | 0 | yes | not in any Lake project |
| `lab/edge_transfer/InverseCutoff.lean` | _(none)_ | _(none)_ | 1 | 0 | no | not in any Lake project |
| `lab/edge_transfer/Limit.lean` | _(none)_ | _(none)_ | 2 | 0 | yes | not in any Lake project |
| `lab/edge_transfer/Obstruction.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `lab/edge_transfer/RankBound.lean` | _(none)_ | _(none)_ | 2 | 0 | yes | not in any Lake project |
| `lab/edge_transfer/Squared.lean` | _(none)_ | _(none)_ | 3 | 0 | yes | not in any Lake project |
| `lab/edge_transfer/Threshold.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `lab/edge_transfer/TwoSquares.lean` | _(none)_ | _(none)_ | 4 | 0 | yes | not in any Lake project |
| `lab/endpoint_saturation_k45/Endpoint142.lean` | _(none)_ | _(none)_ | 76 | 0 | no | not in any Lake project |
| `lab/entropy_distance/CycleCount.lean` | _(none)_ | _(none)_ | 6 | 0 | yes | not in any Lake project |
| `lab/entropy_distance/CycleCover.lean` | _(none)_ | _(none)_ | 12 | 0 | yes | not in any Lake project |
| `lab/entropy_distance/CycleWitness.lean` | _(none)_ | _(none)_ | 10 | 0 | no | not in any Lake project |
| `lab/entropy_distance/Deletion.lean` | _(none)_ | _(none)_ | 10 | 0 | yes | not in any Lake project |
| `lab/entropy_distance/Main.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/entropy_distance/Price.lean` | _(none)_ | _(none)_ | 6 | 0 | yes | not in any Lake project |
| `lab/entropy_distance/RealEndpoint.lean` | _(none)_ | _(none)_ | 5 | 0 | yes | not in any Lake project |
| `lab/entropy_distance/Threshold.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `lab/entropy_distance/Triangle.lean` | _(none)_ | _(none)_ | 11 | 0 | yes | not in any Lake project |
| `lab/entropy_e1/Cover.lean` | _(none)_ | _(none)_ | 6 | 0 | yes | not in any Lake project |
| `lab/entropy_e1/Crossing.lean` | _(none)_ | _(none)_ | 3 | 0 | yes | not in any Lake project |
| `lab/entropy_e1/Scalar.lean` | _(none)_ | _(none)_ | 1 | 0 | yes | not in any Lake project |
| `lab/entropy_e1/Stability.lean` | _(none)_ | _(none)_ | 9 | 0 | yes | not in any Lake project |
| `lab/entropy_exchange/ExchangeBounds.lean` | _(none)_ | _(none)_ | 212 | 0 | no | not in any Lake project |
| `lab/entropy_sharp/Accounting.lean` | _(none)_ | _(none)_ | 7 | 0 | yes | not in any Lake project |
| `lab/entropy_sharp/Average.lean` | _(none)_ | _(none)_ | 10 | 0 | no | not in any Lake project |
| `lab/entropy_sharp/BiasedPair.lean` | _(none)_ | _(none)_ | 9 | 0 | no | not in any Lake project |
| `lab/entropy_sharp/CoverMatching.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/entropy_sharp/Credit.lean` | _(none)_ | _(none)_ | 10 | 0 | no | not in any Lake project |
| `lab/entropy_sharp/Finner.lean` | _(none)_ | _(none)_ | 8 | 0 | yes | not in any Lake project |
| `lab/entropy_sharp/HighDegree.lean` | _(none)_ | _(none)_ | 17 | 0 | yes | not in any Lake project |
| `lab/entropy_sharp/Masks.lean` | _(none)_ | _(none)_ | 9 | 0 | no | not in any Lake project |
| `lab/entropy_sharp/Matching.lean` | _(none)_ | _(none)_ | 18 | 0 | yes | not in any Lake project |
| `lab/entropy_sharp/Perfect.lean` | _(none)_ | _(none)_ | 10 | 0 | no | not in any Lake project |
| `lab/entropy_sharp/Ports.lean` | _(none)_ | _(none)_ | 11 | 0 | yes | not in any Lake project |
| `lab/entropy_sharp/Residual.lean` | _(none)_ | _(none)_ | 12 | 0 | no | not in any Lake project |
| `lab/entropy_sharp/Unmatched.lean` | _(none)_ | _(none)_ | 9 | 0 | no | not in any Lake project |
| `lab/entropy_stability/SharpAvoidance.lean` | _(none)_ | _(none)_ | 147 | 0 | no | not in any Lake project |
| `lab/entropy_transfer/Host.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/entropy_transfer/Peeling.lean` | _(none)_ | _(none)_ | 33 | 0 | no | not in any Lake project |
| `lab/entropy_transfer/SamplingDeletion.lean` | _(none)_ | _(none)_ | 11 | 0 | no | not in any Lake project |
| `lab/erdos142_sa_suite/FiveThirteenths.lean` | _(none)_ | _(none)_ | 15 | 0 | no | not in any Lake project |
| `lab/erdos142_sa_suite/IntervalBounds.lean` | _(none)_ | _(none)_ | 61 | 0 | no | not in any Lake project |
| `lab/erdos142_sa_suite/ProgressionBounds.lean` | _(none)_ | _(none)_ | 84 | 0 | no | not in any Lake project |
| `lab/erdos142_sa_suite/ProgressionFrontier.lean` | _(none)_ | _(none)_ | 101 | 0 | no | not in any Lake project |
| `lab/exact_cardinality/BlockBound.lean` | _(none)_ | _(none)_ | 4 | 0 | yes | not in any Lake project |
| `lab/exact_cardinality/Budget.lean` | _(none)_ | _(none)_ | 4 | 0 | yes | not in any Lake project |
| `lab/exact_cardinality/FourierBound.lean` | _(none)_ | _(none)_ | 5 | 0 | yes | not in any Lake project |
| `lab/exact_cardinality/Gram.lean` | _(none)_ | _(none)_ | 3 | 0 | yes | not in any Lake project |
| `lab/exact_cardinality/Homogeneous.lean` | _(none)_ | _(none)_ | 2 | 0 | yes | not in any Lake project |
| `lab/exact_cardinality/Kernel.lean` | _(none)_ | _(none)_ | 8 | 0 | yes | not in any Lake project |
| `lab/exact_cardinality/Shift.lean` | _(none)_ | _(none)_ | 6 | 0 | yes | not in any Lake project |
| `lab/exact_cardinality/Transfer.lean` | _(none)_ | _(none)_ | 8 | 0 | yes | not in any Lake project |
| `lab/exact_cardinality/Weights.lean` | _(none)_ | _(none)_ | 5 | 0 | yes | not in any Lake project |
| `lab/exceptional_cutoffs/Burst.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/exceptional_cutoffs/CyclicLift.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `lab/exceptional_cutoffs/Packing.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `lab/exceptional_cutoffs/SparseDips.lean` | _(none)_ | _(none)_ | 9 | 0 | no | not in any Lake project |
| `lab/fibre_growth/Amplify.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/fibre_growth/Box.lean` | _(none)_ | _(none)_ | 3 | 0 | yes | not in any Lake project |
| `lab/fibre_growth/CubeBounds.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/fibre_growth/Exact.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `lab/fibre_growth/MissingFibre.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/finite_windows/Density.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/ci.yml (leanprover/lean4:v4.35.0); scripts/verify_frontier_lean.py (leanprover/lean4:v4.35.0) |
| `lab/finite_windows/Finite.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project; CI driver reference: grok-dossier/lean-core/run.sh (leanprover/lean4:v4.35.0) |
| `lab/finite_windows/Run.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/five_blocks/Lower.lean` | _(none)_ | _(none)_ | 35 | 0 | no | not in any Lake project |
| `lab/five_fronts/concentration/Bound.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/concentration/Concentrated.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/concentration/DigitsWide.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/concentration/Extremal.lean` | _(none)_ | _(none)_ | 16 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/concentration/Fibre.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/concentration/Five.lean` | _(none)_ | _(none)_ | 17 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/concentration/FiveAsymptotic.lean` | _(none)_ | _(none)_ | 13 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/concentration/FiveTransfer.lean` | _(none)_ | _(none)_ | 11 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/concentration/FiveUniform.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/concentration/Inner.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/concentration/Outer.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/concentration/Packing.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/concentration/SharpReal.lean` | _(none)_ | _(none)_ | 9 | 0 | yes | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/concentration/SharpShell.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/concentration/Spread.lean` | _(none)_ | _(none)_ | 3 | 0 | yes | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/digits/BalanceExact.lean` | _(none)_ | _(none)_ | 1 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/digits/Blocks.lean` | _(none)_ | _(none)_ | 9 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/digits/Cut.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/digits/LinearGrid.lean` | _(none)_ | _(none)_ | 20 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/digits/Realize.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/digits/Rows.lean` | _(none)_ | _(none)_ | 0 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/digits/Seed.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/digits/SharpBound.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/digits/SingleWeight.lean` | _(none)_ | _(none)_ | 18 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/digits/Transfer.lean` | _(none)_ | _(none)_ | 12 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/matching/Ceiling.lean` | _(none)_ | _(none)_ | 3 | 0 | yes | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/matching/Scalar.lean` | _(none)_ | _(none)_ | 6 | 0 | yes | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/transfer/RowMemoryBehrend/Defs.lean` | _(none)_ | _(none)_ | 11 | 0 | yes | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/transfer/RowMemoryBehrend/LatticeBridge.lean` | _(none)_ | _(none)_ | 16 | 0 | yes | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/transfer/SignedHeight.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/transfer/Transfer.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_thirds/Envelope.lean` | _(none)_ | _(none)_ | 21 | 0 | no | not in any Lake project |
| `lab/five_uniform/Asymptotic.lean` | _(none)_ | _(none)_ | 9 | 0 | yes | not in any Lake project |
| `lab/five_uniform/FiveUniform.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `lab/fixed_cutoff/FixedCutoff.lean` | _(none)_ | _(none)_ | 22 | 0 | no | not in any Lake project |
| `lab/four_ap_signed_circle/FourAPSignedCircle.lean` | _(none)_ | _(none)_ | 39 | 0 | no | not in any Lake project |
| `lab/growth_bridge/GrowthBridge.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `lab/h5_five/AffineRealization.lean` | _(none)_ | _(none)_ | 102 | 0 | no | not in any Lake project |
| `lab/h5_five/Chart5.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `lab/h5_five/Counter.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/h5_five/ExportPairs.lean` | _(none)_ | _(none)_ | 0 | 0 | no | not in any Lake project |
| `lab/h5_five/OrbitCover5.lean` | _(none)_ | _(none)_ | 55 | 0 | no | not in any Lake project |
| `lab/h5_five/OrbitCover5Data.lean` | _(none)_ | _(none)_ | 0 | 0 | no | not in any Lake project |
| `lab/h5_five/Pencil54.lean` | _(none)_ | _(none)_ | 11 | 0 | no | not in any Lake project |
| `lab/h5_five/Placement.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `lab/h5_five/Residual.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/h5_five/Sections.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/h5_five/Witness70.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/half_prime/Endpoint.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/half_prime/HalfPrime.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/half_prime/Internal.lean` | _(none)_ | _(none)_ | 2 | 0 | yes | not in any Lake project |
| `lab/half_prime/Remainder.lean` | _(none)_ | _(none)_ | 1 | 0 | no | not in any Lake project |
| `lab/heisenberg_h5/plane_bound/PlaneCeiling.lean` | _(none)_ | _(none)_ | 14 | 0 | no | not in any Lake project |
| `lab/interval_growth/IntervalGrowth.lean` | _(none)_ | _(none)_ | 42 | 0 | no | not in any Lake project |
| `lab/interval_l2_13/AffineInterval.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `lab/interval_l2_13/AffineSeventh.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `lab/interval_l2_13/Check17.lean` | _(none)_ | _(none)_ | 1 | 0 | no | not in any Lake project |
| `lab/interval_l2_13/Numerics.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/interval_l2_13/Projection8.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/interval_shape/Moment.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/interval_shape/Rows.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/interval_shape/Shadow.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `lab/interval_shape/Singleton.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/klein_bottle_immunity/KleinBottleImmunity.lean` | _(none)_ | _(none)_ | 33 | 0 | no | not in any Lake project |
| `lab/lasserre_fourier/Absorption.lean` | _(none)_ | _(none)_ | 12 | 0 | no | not in any Lake project |
| `lab/lasserre_fourier/Crossing.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/lasserre_fourier/Frequency.lean` | _(none)_ | _(none)_ | 12 | 0 | yes | not in any Lake project |
| `lab/lasserre_fourier/Overlap.lean` | _(none)_ | _(none)_ | 3 | 0 | yes | not in any Lake project |
| `lab/lasserre_fourier/SliceParseval.lean` | _(none)_ | _(none)_ | 4 | 0 | yes | not in any Lake project |
| `lab/limsup/Limsup.lean` | _(none)_ | _(none)_ | 18 | 0 | yes | not in any Lake project |
| `lab/local_curvature/BlockRigidity.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/local_curvature/Census.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/local_curvature/Covariance.lean` | _(none)_ | _(none)_ | 5 | 0 | yes | not in any Lake project |
| `lab/local_curvature/Envelope.lean` | _(none)_ | _(none)_ | 7 | 0 | yes | not in any Lake project |
| `lab/local_curvature/Extension.lean` | _(none)_ | _(none)_ | 5 | 0 | yes | not in any Lake project |
| `lab/local_curvature/MixedRigidity.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/local_curvature/Pairs.lean` | _(none)_ | _(none)_ | 6 | 0 | yes | not in any Lake project |
| `lab/mb5_boundary/BreakerFirst.lean` | _(none)_ | _(none)_ | 12 | 0 | no | not in any Lake project |
| `lab/mb5_boundary/Menu.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `lab/mb5_boundary/Pairing.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/mesh_barrier/MeshBarrier.lean` | _(none)_ | _(none)_ | 11 | 0 | no | not in any Lake project |
| `lab/midpoint_potentials/Adaptive.lean` | _(none)_ | _(none)_ | 41 | 0 | yes | not in any Lake project |
| `lab/midpoint_potentials/Allowance.lean` | _(none)_ | _(none)_ | 11 | 0 | no | not in any Lake project |
| `lab/midpoint_potentials/Frame.lean` | _(none)_ | _(none)_ | 8 | 0 | yes | not in any Lake project |
| `lab/midpoint_potentials/OneGap.lean` | _(none)_ | _(none)_ | 25 | 0 | yes | not in any Lake project |
| `lab/midpoint_potentials/Tower.lean` | _(none)_ | _(none)_ | 14 | 0 | yes | not in any Lake project |
| `lab/multiband_lifts/MultibandAsymptotic.lean` | _(none)_ | _(none)_ | 24 | 0 | no | not in any Lake project |
| `lab/multiband_lifts/MultibandBound.lean` | _(none)_ | _(none)_ | 50 | 0 | no | not in any Lake project |
| `lab/multiband_lifts/ThreeBandFive.lean` | _(none)_ | _(none)_ | 18 | 0 | no | not in any Lake project |
| `lab/multiband_lifts/TwoBandSevenEight.lean` | _(none)_ | _(none)_ | 35 | 0 | no | not in any Lake project |
| `lab/nearest_dimension/NearestDimension.lean` | _(none)_ | _(none)_ | 14 | 0 | no | not in any Lake project |
| `lab/one_sided/Margin.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `lab/order_criterion/Calibrate.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/order_criterion/Converse.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/order_criterion/Corollary.lean` | _(none)_ | _(none)_ | 1 | 0 | no | not in any Lake project |
| `lab/order_criterion/GeneralRigid.lean` | _(none)_ | _(none)_ | 1 | 0 | yes | not in any Lake project |
| `lab/order_criterion/Identify.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/order_criterion/Linear.lean` | _(none)_ | _(none)_ | 4 | 0 | yes | not in any Lake project |
| `lab/order_criterion/Lower.lean` | _(none)_ | _(none)_ | 1 | 0 | no | not in any Lake project |
| `lab/order_criterion/Order.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/order_criterion/Product.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `lab/order_criterion/Signed.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/order_criterion/Slope.lean` | _(none)_ | _(none)_ | 10 | 0 | yes | not in any Lake project |
| `lab/order_criterion/Smooth.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/order_criterion/Sparse.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/p11_staircase/lean/Digits.lean` | _(none)_ | _(none)_ | 16 | 0 | no | not in any Lake project |
| `lab/p11_staircase/lean/Energy.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `lab/p11_staircase/lean/Four.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `lab/p11_staircase/lean/Lift.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/p11_staircase/lean/StaircaseTableBounds.lean` | _(none)_ | _(none)_ | 9 | 0 | no | not in any Lake project |
| `lab/p11_staircase/lean/Transfer.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/p9/AlmostPeriod.lean` | _(none)_ | _(none)_ | 9 | 0 | no | not in any Lake project |
| `lab/p9/Scale.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/paired_prefix/Burst.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `lab/paired_prefix/Cuts.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `lab/paired_prefix/Infinite.lean` | _(none)_ | _(none)_ | 11 | 0 | no | not in any Lake project |
| `lab/paired_prefix/Limits.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/paired_prefix/Uniform.lean` | _(none)_ | _(none)_ | 24 | 0 | no | not in any Lake project |
| `lab/partition_law/Cell.lean` | _(none)_ | _(none)_ | 9 | 0 | yes | not in any Lake project |
| `lab/partition_law/Endpoint.lean` | _(none)_ | _(none)_ | 4 | 0 | yes | not in any Lake project |
| `lab/partition_law/Energy.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/partition_law/Extrema.lean` | _(none)_ | _(none)_ | 18 | 0 | yes | not in any Lake project |
| `lab/partition_law/Partition.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/partition_law/Sharp.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/partition_law/Smooth.lean` | _(none)_ | _(none)_ | 7 | 0 | yes | not in any Lake project |
| `lab/partition_law/Trace.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/partition_law/Windows.lean` | _(none)_ | _(none)_ | 6 | 0 | yes | not in any Lake project |
| `lab/period_transfer/PeriodTransfer.lean` | _(none)_ | _(none)_ | 24 | 0 | no | not in any Lake project |
| `lab/persistent_gap/PersistentGap.lean` | _(none)_ | _(none)_ | 98 | 0 | yes | not in any Lake project |
| `lab/persistent_rank/PersistentRank.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `lab/planar_notch_blowup/NotchBlowup.lean` | _(none)_ | _(none)_ | 15 | 0 | no | not in any Lake project |
| `lab/planar_notch_blowup/NotchGeometry.lean` | _(none)_ | _(none)_ | 15 | 0 | no | not in any Lake project |
| `lab/planar_notch_blowup/OrderedField.lean` | _(none)_ | _(none)_ | 48 | 0 | no | not in any Lake project |
| `lab/planar_notch_blowup/PlanarNotchBlowup.lean` | _(none)_ | _(none)_ | 25 | 0 | no | not in any Lake project |
| `lab/planar_notch_blowup/VerifyAxioms.lean` | _(none)_ | _(none)_ | 0 | 0 | no | not in any Lake project |
| `lab/post_szekeres_algebra/PostSzekeresAlgebra.lean` | _(none)_ | _(none)_ | 40 | 0 | no | not in any Lake project |
| `lab/power_profiles/Drift.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `lab/power_profiles/Fusion.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `lab/power_profiles/Mass.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/power_profiles/Profile.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `lab/power_profiles/Transition.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `lab/power_residual/Cesaro.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/power_residual/Criterion.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `lab/power_residual/Envelope.lean` | _(none)_ | _(none)_ | 7 | 0 | yes | not in any Lake project |
| `lab/power_residual/Exact.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/power_residual/Forward.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/power_residual/Geometric.lean` | _(none)_ | _(none)_ | 1 | 0 | no | not in any Lake project |
| `lab/power_residual/Harmonic.lean` | _(none)_ | _(none)_ | 1 | 0 | yes | not in any Lake project |
| `lab/power_residual/Interval.lean` | _(none)_ | _(none)_ | 8 | 0 | yes | not in any Lake project |
| `lab/power_residual/Main.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/power_residual/MeanCriterion.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/power_residual/Oscillation.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/power_residual/Rigidity.lean` | _(none)_ | _(none)_ | 11 | 0 | yes | not in any Lake project |
| `lab/power_residual/Scaling.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/power_residual/Weighted.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/prefix_barrier/Balance.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/prefix_barrier/Barrier.lean` | _(none)_ | _(none)_ | 1 | 0 | no | not in any Lake project |
| `lab/prefix_barrier/Digits.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `lab/prefix_barrier/Geometry.lean` | _(none)_ | _(none)_ | 1 | 0 | no | not in any Lake project |
| `lab/prefix_barrier/Patterns.lean` | _(none)_ | _(none)_ | 17 | 0 | no | not in any Lake project |
| `lab/prefix_barrier/Rows.lean` | _(none)_ | _(none)_ | 0 | 0 | no | not in any Lake project |
| `lab/prefix_barrier/Transfer.lean` | _(none)_ | _(none)_ | 12 | 0 | no | not in any Lake project |
| `lab/prefix_profiles/Cluster.lean` | _(none)_ | _(none)_ | 3 | 0 | yes | not in any Lake project |
| `lab/prefix_profiles/Limit.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/prefix_profiles/Peak.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/prefix_profiles/Profile.lean` | _(none)_ | _(none)_ | 2 | 0 | yes | not in any Lake project |
| `lab/prefix_profiles/Roth.lean` | _(none)_ | _(none)_ | 2 | 0 | yes | not in any Lake project |
| `lab/prefix_profiles/Schedule.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `lab/prefix_profiles/Sharp.lean` | _(none)_ | _(none)_ | 5 | 0 | yes | not in any Lake project |
| `lab/prefix_profiles/Shifts.lean` | _(none)_ | _(none)_ | 9 | 0 | no | not in any Lake project |
| `lab/prefix_profiles/Thin.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/prefix_profiles/Uniform.lean` | _(none)_ | _(none)_ | 24 | 0 | no | not in any Lake project |
| `lab/prime_block_doubling/PrimeBlocks.lean` | _(none)_ | _(none)_ | 12 | 0 | no | not in any Lake project |
| `lab/prime_thresholds/GapBudget.lean` | _(none)_ | _(none)_ | 4 | 0 | yes | not in any Lake project |
| `lab/prime_thresholds/GridForced.lean` | _(none)_ | _(none)_ | 1 | 0 | yes | not in any Lake project |
| `lab/prime_thresholds/GridLower.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/prime_thresholds/GridMain.lean` | _(none)_ | _(none)_ | 12 | 0 | yes | not in any Lake project |
| `lab/prime_thresholds/GridStep.lean` | _(none)_ | _(none)_ | 4 | 0 | yes | not in any Lake project |
| `lab/prime_thresholds/Lattice.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/prime_thresholds/LowerLCM.lean` | _(none)_ | _(none)_ | 2 | 0 | yes | not in any Lake project |
| `lab/prime_thresholds/NoCover.lean` | _(none)_ | _(none)_ | 5 | 0 | yes | not in any Lake project |
| `lab/prime_thresholds/ProjectedWitnesses.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/prime_thresholds/Propagation.lean` | _(none)_ | _(none)_ | 5 | 0 | yes | not in any Lake project |
| `lab/prime_thresholds/RunCost.lean` | _(none)_ | _(none)_ | 7 | 0 | yes | not in any Lake project |
| `lab/prime_thresholds/Window.lean` | _(none)_ | _(none)_ | 17 | 0 | no | not in any Lake project |
| `lab/prime_thresholds/allprime/AllPrime.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `lab/prime_thresholds/allprime/Bridge.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/prime_thresholds/allprime/Check13.lean` | _(none)_ | _(none)_ | 1 | 0 | no | not in any Lake project; 1 native_decide |
| `lab/prime_thresholds/allprime/Check17.lean` | _(none)_ | _(none)_ | 1 | 0 | no | not in any Lake project; 1 native_decide |
| `lab/prime_thresholds/allprime/Check19.lean` | _(none)_ | _(none)_ | 1 | 0 | no | not in any Lake project; 1 native_decide |
| `lab/prime_thresholds/allprime/Check23.lean` | _(none)_ | _(none)_ | 1 | 0 | no | not in any Lake project; 1 native_decide |
| `lab/prime_thresholds/allprime/Coloring.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `lab/prime_thresholds/allprime/Fast.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/prime_thresholds/allprime/Packed.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `lab/prime_thresholds/allprime/Universal.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/prime_thresholds/allprime/WordTrie.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/prime_thresholds/kernel11/Exact11.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/prime_thresholds/kernel11/Final11.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/prime_thresholds/kernel11/Mask11.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `lab/prime_thresholds/kernel11/MaskRow0.lean` | _(none)_ | _(none)_ | 12 | 0 | no | not in any Lake project |
| `lab/prime_thresholds/kernel11/MaskRow1.lean` | _(none)_ | _(none)_ | 11 | 0 | no | not in any Lake project |
| `lab/prime_thresholds/kernel11/MaskRow10.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/prime_thresholds/kernel11/MaskRow2.lean` | _(none)_ | _(none)_ | 10 | 0 | no | not in any Lake project |
| `lab/prime_thresholds/kernel11/MaskRow3.lean` | _(none)_ | _(none)_ | 9 | 0 | no | not in any Lake project |
| `lab/prime_thresholds/kernel11/MaskRow4.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `lab/prime_thresholds/kernel11/MaskRow5.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `lab/prime_thresholds/kernel11/MaskRow6.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `lab/prime_thresholds/kernel11/MaskRow7.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/prime_thresholds/kernel11/MaskRow8.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/prime_thresholds/kernel11/MaskRow9.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/prime_thresholds/kernel11/Words11.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/prime_windows/PrimeWindows.lean` | _(none)_ | _(none)_ | 53 | 0 | no | not in any Lake project |
| `lab/profile_supplement/CommonGap.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/profile_supplement/Frequency.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/profile_supplement/Future.lean` | _(none)_ | _(none)_ | 10 | 0 | no | not in any Lake project |
| `lab/profile_supplement/Representation.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/renyi2_entanglement_groups/Renyi2EntanglementGroups.lean` | _(none)_ | _(none)_ | 29 | 0 | no | not in any Lake project |
| `lab/sa2_sparse_steps/Grid.lean` | _(none)_ | _(none)_ | 29 | 0 | no | not in any Lake project |
| `lab/sa2_sparse_steps/Rate.lean` | _(none)_ | _(none)_ | 10 | 0 | no | not in any Lake project |
| `lab/sa2_step_budget/StepBudget.lean` | _(none)_ | _(none)_ | 188 | 0 | no | not in any Lake project |
| `lab/sa3-angle14/AffineReductionSoundness.lean` | _(none)_ | _(none)_ | 28 | 0 | no | not in any Lake project |
| `lab/sa3-angle14/Angle14.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/ci.yml (leanprover/lean4:v4.35.0) |
| `lab/sa3-angle14/RationalWindow.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/ci.yml (leanprover/lean4:v4.35.0) |
| `lab/sa3-angle14/SubadditiveLimit.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/ci.yml (leanprover/lean4:v4.35.0) |
| `lab/saturation_powers/Branch.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/saturation_powers/Center.lean` | _(none)_ | _(none)_ | 1 | 0 | no | not in any Lake project |
| `lab/saturation_powers/Compress.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/saturation_powers/Five.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/saturation_powers/PathBound.lean` | _(none)_ | _(none)_ | 19 | 0 | no | not in any Lake project |
| `lab/saturation_powers/Six.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/scale_growth/Adjacent.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/scale_growth/Growth.lean` | _(none)_ | _(none)_ | 40 | 0 | no | not in any Lake project |
| `lab/scale_growth/Mesh.lean` | _(none)_ | _(none)_ | 11 | 0 | no | not in any Lake project |
| `lab/scale_limits/Deliver.lean` | _(none)_ | _(none)_ | 4 | 0 | yes | not in any Lake project |
| `lab/scale_limits/Intervals.lean` | _(none)_ | _(none)_ | 1 | 0 | no | not in any Lake project |
| `lab/scale_limits/Limits.lean` | _(none)_ | _(none)_ | 16 | 0 | yes | not in any Lake project |
| `lab/scale_limits/Sharp.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/scale_stability/Bound.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/scale_stability/Bridge.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `lab/scale_stability/Decay.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/scale_stability/Dyadic.lean` | _(none)_ | _(none)_ | 25 | 0 | no | not in any Lake project |
| `lab/scale_stability/Equivalence.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/scale_stability/Extremal.lean` | _(none)_ | _(none)_ | 16 | 0 | no | not in any Lake project |
| `lab/scale_stability/Five.lean` | _(none)_ | _(none)_ | 17 | 0 | no | not in any Lake project |
| `lab/scale_stability/FiveAsymptotic.lean` | _(none)_ | _(none)_ | 13 | 0 | no | not in any Lake project |
| `lab/scale_stability/FiveTransfer.lean` | _(none)_ | _(none)_ | 11 | 0 | no | not in any Lake project |
| `lab/scale_stability/Inner.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/scale_stability/Outer.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/scale_stability/Packing.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `lab/scale_stability/Variation.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `lab/scale_windows/Bridge.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/scale_windows/Curvature.lean` | _(none)_ | _(none)_ | 10 | 0 | yes | not in any Lake project |
| `lab/scale_windows/Fixed.lean` | _(none)_ | _(none)_ | 12 | 0 | no | not in any Lake project |
| `lab/scale_windows/Flexible.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/scale_windows/GeneralCover.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `lab/scale_windows/Interface.lean` | _(none)_ | _(none)_ | 0 | 0 | no | not in any Lake project |
| `lab/scale_windows/Inverse.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `lab/scale_windows/Iteration.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/scale_windows/Offset.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/scale_windows/One.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `lab/scale_windows/PathBound.lean` | _(none)_ | _(none)_ | 19 | 0 | no | not in any Lake project |
| `lab/scale_windows/Prime.lean` | _(none)_ | _(none)_ | 14 | 0 | yes | not in any Lake project |
| `lab/scale_windows/Product.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/scale_windows/Recurrence.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `lab/scale_windows/Six.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/scale_windows/Slices.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/scale_windows/Tensor.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `lab/scale_windows/Thin.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/scale_windows/Twelve.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/scale_windows/Two.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/scale_windows/Weight.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/sharp_copies/SharpCopies.lean` | _(none)_ | _(none)_ | 9 | 0 | yes | not in any Lake project |
| `lab/sharp_copies/Window.lean` | _(none)_ | _(none)_ | 3 | 0 | yes | not in any Lake project |
| `lab/short_blocks/Blocks.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/short_blocks/ExactLimit.lean` | _(none)_ | _(none)_ | 3 | 0 | yes | not in any Lake project |
| `lab/short_blocks/GapFamily.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/short_blocks/Growth.lean` | _(none)_ | _(none)_ | 40 | 0 | no | not in any Lake project |
| `lab/short_blocks/ShortBlocks.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/short_blocks/ShortDefect.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/short_blocks/ShortLimit.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/short_blocks/ShortPrefix.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `lab/short_blocks/ShortSphere.lean` | _(none)_ | _(none)_ | 7 | 0 | yes | not in any Lake project |
| `lab/short_blocks/ShortSum.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `lab/short_blocks/TailNat.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/sparse_formal/FormulaAudit.lean` | _(none)_ | _(none)_ | 9 | 0 | yes | not in any Lake project; imports FormalConjectures; CI driver reference: grok-dossier/lean-ci/run_all.sh (leanprover/lean4:v4.33.1) |
| `lab/sparse_formal/LocalWindows.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project; CI driver reference: scripts/verify_frontier_lean.py (leanprover/lean4:v4.35.0) |
| `lab/sparse_formal/OneThreeDensity.lean` | _(none)_ | _(none)_ | 24 | 0 | no | not in any Lake project; CI driver reference: scripts/verify_frontier_lean.py (leanprover/lean4:v4.35.0) |
| `lab/state_complexity/Probe.lean` | _(none)_ | _(none)_ | 47 | 0 | no | not in any Lake project |
| `lab/strict_cube/Capacity.lean` | _(none)_ | _(none)_ | 6 | 0 | yes | not in any Lake project |
| `lab/strict_cube/Rate.lean` | _(none)_ | _(none)_ | 3 | 0 | yes | not in any Lake project |
| `lab/strict_cube/SharpPlane.lean` | _(none)_ | _(none)_ | 5 | 0 | yes | not in any Lake project |
| `lab/strict_cube/StrictProduct.lean` | _(none)_ | _(none)_ | 10 | 0 | yes | not in any Lake project |
| `lab/strict_quarter/Audit.lean` | _(none)_ | _(none)_ | 1 | 0 | no | not in any Lake project; CI driver reference: grok-dossier/lean-ci/run_all.sh (leanprover/lean4:v4.33.1) |
| `lab/strict_quarter/Barrier.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/strict_quarter/Burst.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `lab/strict_quarter/Cuts.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `lab/strict_quarter/Guard.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/strict_quarter/History.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/ci.yml (leanprover/lean4:v4.35.0) |
| `lab/strict_quarter/Pair.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/strict_quarter/Record.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/strict_quarter/Select.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/strict_quarter/Shift.lean` | _(none)_ | _(none)_ | 20 | 0 | no | not in any Lake project |
| `lab/strict_quarter/Smooth.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/strict_quarter/State.lean` | _(none)_ | _(none)_ | 9 | 0 | no | not in any Lake project |
| `lab/strict_quarter/StrictQuarter.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/strict_quarter/Uniform.lean` | _(none)_ | _(none)_ | 24 | 0 | no | not in any Lake project |
| `lab/strict_quarter/Walk.lean` | _(none)_ | _(none)_ | 13 | 0 | no | not in any Lake project |
| `lab/stride_centers/Center.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/stride_centers/Down.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/stride_centers/Examples.lean` | _(none)_ | _(none)_ | 11 | 0 | no | not in any Lake project |
| `lab/stride_centers/Exposed.lean` | _(none)_ | _(none)_ | 12 | 0 | no | not in any Lake project |
| `lab/stride_centers/Leaf.lean` | _(none)_ | _(none)_ | 9 | 0 | no | not in any Lake project |
| `lab/stride_centers/Local.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/stride_centers/Maximal.lean` | _(none)_ | _(none)_ | 9 | 0 | no | not in any Lake project |
| `lab/stride_centers/Mixture.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/stride_centers/Prefix.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/stride_centers/Stride.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/stride_centers/Variance.lean` | _(none)_ | _(none)_ | 19 | 0 | no | not in any Lake project |
| `lab/stride_centers/Variation.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `lab/strip6/Strips.lean` | _(none)_ | _(none)_ | 3 | 0 | yes | not in any Lake project |
| `lab/subquarter_bridges/Erdos160Subquarter.lean` | _(none)_ | _(none)_ | 14 | 0 | no | not in any Lake project |
| `lab/subquarter_bridges/RankinK17Ghost16.lean` | _(none)_ | _(none)_ | 72 | 0 | no | not in any Lake project |
| `lab/three_part_splits/BlockSeven.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `lab/three_part_splits/Charge.lean` | _(none)_ | _(none)_ | 1 | 0 | yes | not in any Lake project |
| `lab/three_part_splits/Endpoint.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/three_part_splits/Gluing.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/three_part_splits/LogStep.lean` | _(none)_ | _(none)_ | 1 | 0 | yes | not in any Lake project |
| `lab/three_part_splits/Pair.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `lab/three_part_splits/Ratios.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/three_part_splits/SmallSide.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/three_part_splits/Three.lean` | _(none)_ | _(none)_ | 11 | 0 | no | not in any Lake project |
| `lab/three_questions/D2/Cyclic.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/three_questions/D2/Interlace.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `lab/three_questions/D2/Matching.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/three_questions/E1/PrimeBudget.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/three_questions/Sites212/Examples.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/three_questions/Sites212/Residues.lean` | _(none)_ | _(none)_ | 11 | 0 | no | not in any Lake project |
| `lab/three_questions/Sites365/TernarySplit.lean` | _(none)_ | _(none)_ | 12 | 0 | no | not in any Lake project |
| `lab/torus7/Collinear.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `lab/torus7/Constraints.lean` | _(none)_ | _(none)_ | 7 | 0 | yes | not in any Lake project |
| `lab/torus7/Grid.lean` | _(none)_ | _(none)_ | 211 | 0 | no | not in any Lake project |
| `lab/torus7/Lines.lean` | _(none)_ | _(none)_ | 5 | 0 | yes | not in any Lake project |
| `lab/torus7/Main.lean` | _(none)_ | _(none)_ | 2 | 0 | no | not in any Lake project |
| `lab/torus7/Plane.lean` | _(none)_ | _(none)_ | 13 | 0 | yes | not in any Lake project |
| `lab/torus7/Projection.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/torus7/Quotient.lean` | _(none)_ | _(none)_ | 6 | 0 | yes | not in any Lake project |
| `lab/torus7/Rigidity.lean` | _(none)_ | _(none)_ | 7 | 0 | no | not in any Lake project |
| `lab/torus7/Triangle.lean` | _(none)_ | _(none)_ | 1 | 0 | no | not in any Lake project |
| `lab/tower_envelope/Certificate.lean` | _(none)_ | _(none)_ | 17 | 0 | no | not in any Lake project |
| `lab/tower_envelope_record/Certificate.lean` | _(none)_ | _(none)_ | 19 | 0 | no | not in any Lake project |
| `lab/tower_envelope_record/IntegerTransfer.lean` | _(none)_ | _(none)_ | 44 | 0 | no | not in any Lake project |
| `lab/translated_gaps/Gap.lean` | _(none)_ | _(none)_ | 12 | 0 | no | not in any Lake project |
| `lab/translated_gaps/Threshold.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/translated_gaps/Window.lean` | _(none)_ | _(none)_ | 11 | 0 | no | not in any Lake project |
| `lab/triangle_criterion/Board.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `lab/triangle_criterion/Budget.lean` | _(none)_ | _(none)_ | 11 | 0 | no | not in any Lake project |
| `lab/triangle_criterion/Count.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project; CI driver reference: grok-dossier/lean-ci/check_statements.py (leanprover/lean4:v4.33.1) |
| `lab/triangle_criterion/Nine.lean` | _(none)_ | _(none)_ | 8 | 0 | no | not in any Lake project |
| `lab/triangle_criterion/Rectangle.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/triangle_criterion/Triangle.lean` | _(none)_ | _(none)_ | 32 | 0 | no | not in any Lake project |
| `lab/two_fibres/MatchingPair.lean` | _(none)_ | _(none)_ | 5 | 0 | no | not in any Lake project |
| `lab/two_fibres/TwoFibres.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/two_schedules/TwoSchedules.lean` | _(none)_ | _(none)_ | 10 | 0 | no | not in any Lake project |
| `lab/two_sided_tower/Comparison.lean` | _(none)_ | _(none)_ | 2 | 0 | yes | not in any Lake project |
| `lab/two_sided_tower/NormGrowth.lean` | _(none)_ | _(none)_ | 5 | 0 | yes | not in any Lake project |
| `lab/two_state_audit/TwoState.lean` | _(none)_ | _(none)_ | 4 | 0 | yes | not in any Lake project |
| `lab/uniform_doubling/Doubling.lean` | _(none)_ | _(none)_ | 29 | 0 | no | not in any Lake project; CI driver reference: .github/workflows/ci.yml (leanprover/lean4:v4.35.0); grok-dossier/lean-ci/check_statements.py (leanprover/lean4:v4.33.1) |
| `lab/uniform_prefix/Attain.lean` | _(none)_ | _(none)_ | 1 | 0 | no | not in any Lake project |
| `lab/uniform_prefix/Blocks.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/uniform_prefix/Costs.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/uniform_prefix/Growth.lean` | _(none)_ | _(none)_ | 40 | 0 | no | not in any Lake project |
| `lab/uniform_prefix/Mesh.lean` | _(none)_ | _(none)_ | 11 | 0 | no | not in any Lake project |
| `lab/uniform_prefix/Obstruction.lean` | _(none)_ | _(none)_ | 12 | 0 | no | not in any Lake project |
| `lab/uniform_prefix/Sharp.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `lab/uniform_prefix/Tracking.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `lab/uniform_prefix/UniformPrefix.lean` | _(none)_ | _(none)_ | 3 | 0 | no | not in any Lake project |
| `lab/uniform_prefix_k4/UniformPrefixK4.lean` | _(none)_ | _(none)_ | 27 | 0 | no | not in any Lake project |
| `lab/uniform_variation/UniformVariation.lean` | _(none)_ | _(none)_ | 92 | 0 | no | not in any Lake project |
| `lab/upper_comparison/Ordering.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `lab/ut4_f2_nonabelian/UT4F2Exact.lean` | _(none)_ | _(none)_ | 24 | 0 | no | not in any Lake project |
| `neon4-dossier/upstream-proposal/FormalConjectures142Patch.lean` | _(none)_ | _(none)_ | 0 | 0 | no | no code: every line is inside a block or line comment; not in any Lake project; CI driver reference: grok-dossier/lean-ci/run_all.sh (leanprover/lean4:v4.33.1) |
| `opus-dossier/lean/Opus142Bridge.lean` | _(none)_ | _(none)_ | 16 | 0 | yes | not in any Lake project; CI driver reference: grok-dossier/lean-ci/run_all.sh (leanprover/lean4:v4.33.1) |
| `opus-dossier/lean/Opus142Vacuity.lean` | _(none)_ | _(none)_ | 12 | 0 | yes | not in any Lake project; CI driver reference: grok-dossier/lean-ci/run_all.sh (leanprover/lean4:v4.33.1) |
| `opus-dossier/lean/Opus142Variants.lean` | _(none)_ | _(none)_ | 2 | 0 | yes | not in any Lake project; CI driver reference: grok-dossier/lean-ci/run_all.sh (leanprover/lean4:v4.33.1) |
| `opus-dossier/lean/TamperMustFail.lean` | _(none)_ | _(none)_ | 1 | 0 | yes | not in any Lake project; CI driver reference: grok-dossier/lean-ci/run_all.sh (leanprover/lean4:v4.33.1) |
| `opus-dossier/sources/lean__ComparatorChallenges__ErdosReciprocal.lean` | _(none)_ | _(none)_ | 1 | 1 | yes | not in any Lake project |
| `opus-dossier/sources/openai_Progressions_Main.lean` | _(none)_ | _(none)_ | 0 | 0 | no | not in any Lake project |
| `opus-dossier/sources/openai_Results_Basic.lean` | _(none)_ | _(none)_ | 13 | 0 | yes | not in any Lake project |
| `opus-dossier/sources/openai_Results_Conclusions.lean` | _(none)_ | _(none)_ | 4 | 0 | no | not in any Lake project |
| `opus-dossier/sources/openai_Results_Reciprocal.lean` | _(none)_ | _(none)_ | 6 | 0 | no | not in any Lake project |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | _(none)_ | _(none)_ | 57 | 40 | yes | not in any Lake project |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches2.lean` | _(none)_ | _(none)_ | 13 | 5 | no | not in any Lake project |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBTamper.lean` | _(none)_ | _(none)_ | 0 | 0 | no | not in any Lake project |

## Every real `sorry`

91 real `sorry` occurrence(s) in 12 file(s). Every one is listed below with its line number and the declaration that encloses it.

| File | Line | Enclosing declaration | Recorded axiom status |
| --- | --- | --- | --- |
| `lab/behrend_4c_signed_asymmetric/lean/Challenge.lean` | 30 | `theorem` `Challenge.t1_asymmetric_lemma1_surplus` | _not recorded by the repository_ |
| `lab/behrend_4c_signed_asymmetric/lean/Challenge.lean` | 42 | `theorem` `Challenge.t2_asymmetric_case1_case2_zeroing` | _not recorded by the repository_ |
| `lab/behrend_4c_signed_asymmetric/lean/Challenge.lean` | 57 | `theorem` `Challenge.t3_carry_exclusion_and_height_gap` | _not recorded by the repository_ |
| `lab/behrend_4c_signed_asymmetric/lean/Challenge.lean` | 69 | `theorem` `Challenge.t4_signed_memory_reduction_algebra` | _not recorded by the repository_ |
| `lab/behrend_4c_signed_asymmetric/lean/Challenge.lean` | 76 | `theorem` `Challenge.t5_world_record_beats_all_and_conversion` | _not recorded by the repository_ |
| `lab/behrend_4c_signed_asymmetric/lean/Challenge.lean` | 85 | `theorem` `Challenge.t6_geometry_plateau_chord_and_concavity` | _not recorded by the repository_ |
| `lab/behrend_4c_signed_asymmetric/lean/PalomarChallenge.lean` | 27 | `theorem` `Behrend4cSigned.Palomar.target_asymmetric_lemma1_surplus` | _not recorded by the repository_ |
| `lab/behrend_4c_signed_asymmetric/lean/PalomarChallenge.lean` | 39 | `theorem` `Behrend4cSigned.Palomar.target_asymmetric_case1_case2_zeroing` | _not recorded by the repository_ |
| `lab/behrend_4c_signed_asymmetric/lean/PalomarChallenge.lean` | 54 | `theorem` `Behrend4cSigned.Palomar.target_carry_exclusion_and_height_gap` | _not recorded by the repository_ |
| `lab/behrend_4c_signed_asymmetric/lean/PalomarChallenge.lean` | 66 | `theorem` `Behrend4cSigned.Palomar.target_signed_memory_reduction_algebra` | _not recorded by the repository_ |
| `lab/behrend_4c_signed_asymmetric/lean/PalomarChallenge.lean` | 73 | `theorem` `Behrend4cSigned.Palomar.target_world_record_beats_all_and_conversion` | _not recorded by the repository_ |
| `lab/behrend_4c_signed_asymmetric/lean/PalomarChallenge.lean` | 82 | `theorem` `Behrend4cSigned.Palomar.target_geometry_plateau_chord_and_concavity` | _not recorded by the repository_ |
| `lab/planar_notch_obstruction/PalomarChallenge.lean` | 87 | `theorem` `PlanarNotch.Palomar.all_beta_uniform_gap_exponential` | depends on axioms: [propext, Classical.choice, Quot.sound] _(recorded in `lab/planar_notch_obstruction/AXIOMS.txt`)_ |
| `lab/planar_notch_obstruction/PalomarChallenge.lean` | 95 | `theorem` `PlanarNotch.Palomar.all_beta_full_domain_impossibility` | depends on axioms: [propext, Classical.choice, Quot.sound] _(recorded in `lab/planar_notch_obstruction/AXIOMS.txt`)_ |
| `lab/planar_notch_obstruction/PalomarChallenge.lean` | 119 | `theorem` `PlanarNotch.Palomar.all_beta_finite_grid_obstruction` | depends on axioms: [propext, Classical.choice, Quot.sound] _(recorded in `lab/planar_notch_obstruction/AXIOMS.txt`)_ |
| `lab/planar_notch_obstruction/PalomarChallenge.lean` | 137 | `theorem` `PlanarNotch.Palomar.all_beta_arbitrary_measurable_deletion_exponential` | depends on axioms: [propext,
 Classical.choice,
 Quot.sound] _(recorded in `lab/planar_notch_obstruction/AXIOMS.txt`)_ |
| `lab/uniform_doubling_k/PalomarChallenge.lean` | 48 | `theorem` `UniformDoublingK.Palomar.all_k_cantor_doubling` | depends on axioms: [propext, Classical.choice, Quot.sound] _(recorded in `lab/uniform_doubling_k/AXIOMS.txt`)_ |
| `lab/uniform_doubling_k/PalomarChallenge.lean` | 59 | `theorem` `UniformDoublingK.Palomar.all_k_general_multiplier_cantor` | depends on axioms: [propext, Classical.choice, Quot.sound] _(recorded in `lab/uniform_doubling_k/AXIOMS.txt`)_ |
| `lab/uniform_doubling_k/PalomarChallenge.lean` | 68 | `theorem` `UniformDoublingK.Palomar.universal_ceiling_all_M` | depends on axioms: [propext, Classical.choice, Quot.sound] _(recorded in `lab/uniform_doubling_k/AXIOMS.txt`)_ |
| `lab/uniform_doubling_k/PalomarChallenge.lean` | 78 | `theorem` `UniformDoublingK.Palomar.all_k_exact_first_order_rate` | depends on axioms: [propext, Classical.choice, Quot.sound] _(recorded in `lab/uniform_doubling_k/AXIOMS.txt`)_ |
| `lab/uniform_doubling_k/PalomarChallenge.lean` | 86 | `theorem` `UniformDoublingK.Palomar.inf_doubling_tends_to_two` | depends on axioms: [propext, Classical.choice, Quot.sound] _(recorded in `lab/uniform_doubling_k/AXIOMS.txt`)_ |
| `lab/uniform_doubling_k/PalomarChallenge.lean` | 100 | `theorem` `UniformDoublingK.Palomar.small_k_sharp_all_N_bounds` | depends on axioms: [propext, Classical.choice, Quot.sound] _(recorded in `lab/uniform_doubling_k/AXIOMS.txt`)_ |
| `lab/uniform_prefix_k3_wall/Challenge.lean` | 38 | `theorem` `UniformPrefixK3Wall.Palomar.target_pure_gap_cumulative_bound` | depends on axioms: [propext, Quot.sound] _(recorded in `lab/uniform_prefix_k3_wall/axioms.txt`)_ |
| `lab/uniform_prefix_k3_wall/Challenge.lean` | 42 | `theorem` `UniformPrefixK3Wall.Palomar.target_pure_gap_quarter_wall` | depends on axioms: [propext, Quot.sound] _(recorded in `lab/uniform_prefix_k3_wall/axioms.txt`)_ |
| `lab/uniform_prefix_k3_wall/Challenge.lean` | 46 | `theorem` `UniformPrefixK3Wall.Palomar.target_base3Schedule_tight` | depends on axioms: [propext, Quot.sound] _(recorded in `lab/uniform_prefix_k3_wall/axioms.txt`)_ |
| `lab/uniform_prefix_k3_wall/Challenge.lean` | 52 | `theorem` `UniformPrefixK3Wall.Palomar.target_mod3_zero_one_no_mixed_ap3` | depends on axioms: [propext, Quot.sound] _(recorded in `lab/uniform_prefix_k3_wall/axioms.txt`)_ |
| `lab/uniform_prefix_k3_wall/Challenge.lean` | 56 | `theorem` `UniformPrefixK3Wall.Palomar.target_parallel_mod3_pythagorean_comma` | does not depend on any axioms _(recorded in `lab/uniform_prefix_k3_wall/axioms.txt`)_ |
| `lab/uniform_prefix_k3_wall/Challenge.lean` | 64 | `theorem` `UniformPrefixK3Wall.Palomar.target_k3_base4_crossing_witness` | depends on axioms: [propext, Quot.sound] _(recorded in `lab/uniform_prefix_k3_wall/axioms.txt`)_ |
| `lab/uniform_prefix_k3_wall/Challenge.lean` | 71 | `theorem` `UniformPrefixK3Wall.Palomar.target_parity_two_block_zero_gap` | depends on axioms: [propext, Quot.sound] _(recorded in `lab/uniform_prefix_k3_wall/axioms.txt`)_ |
| `lean/Erdos142Patched.lean` | 26 | `theorem` `Erdos142Patched.erdos_142_patched` | depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound] _(recorded in `lab/cloud_replay_20261201/out/logs/VerifyAxioms.log`)_ |
| `erdos142-opus-computation/lean_drafts/FV142Variants.lean` | 85 | `theorem` `FV142V.window_three_refereed` | depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound] _(recorded in `erdos142-opus-computation/lean_drafts/scratch_elab/elab_output.txt`)_ |
| `erdos142-opus-computation/lean_drafts/FV142Variants.lean` | 96 | `theorem` `FV142V.window_three_of_raghavan` | _not recorded by the repository_ |
| `erdos142-opus-computation/lean_drafts/FV142Variants.lean` | 102 | `theorem` `FV142V.limsup_rankin` | _not recorded by the repository_ |
| `erdos142-opus-computation/lean_drafts/FV142Variants.lean` | 131 | `theorem` `FV142V.weakRatio_4096` | _not recorded by the repository_ |
| `erdos142-opus-computation/lean_drafts/FV142Variants.lean` | 186 | `theorem` `FV142V.three_noPowerLaw` | _not recorded by the repository_ |
| `erdos142-opus-computation/lean_drafts/FV142Variants.lean` | 191 | `theorem` `FV142V.three_noPolylog` | _not recorded by the repository_ |
| `erdos142-opus-computation/lean_drafts/FV142Variants.lean` | 197 | `theorem` `FV142V.three_noStretchedExp_outside` | _not recorded by the repository_ |
| `erdos142-opus-computation/lean_drafts/scratch_elab/FV142BridgeA.lean` | 179 | `theorem` `FV142A.exists_free_not_summable` | depends on axioms: [propext, Classical.choice, Quot.sound] _(recorded in `grok-dossier/lean-ci/bridge_a3_scout_axioms.txt`)_ |
| `erdos142-opus-computation/lean_drafts/scratch_elab/FV142Variants.lean` | 86 | `theorem` `FV142V.window_three_refereed` | depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound] _(recorded in `erdos142-opus-computation/lean_drafts/scratch_elab/elab_output.txt`)_ |
| `erdos142-opus-computation/lean_drafts/scratch_elab/FV142Variants.lean` | 97 | `theorem` `FV142V.window_three_of_raghavan` | _not recorded by the repository_ |
| `erdos142-opus-computation/lean_drafts/scratch_elab/FV142Variants.lean` | 103 | `theorem` `FV142V.limsup_rankin` | _not recorded by the repository_ |
| `erdos142-opus-computation/lean_drafts/scratch_elab/FV142Variants.lean` | 132 | `theorem` `FV142V.weakRatio_4096` | _not recorded by the repository_ |
| `erdos142-opus-computation/lean_drafts/scratch_elab/FV142Variants.lean` | 187 | `theorem` `FV142V.three_noPowerLaw` | _not recorded by the repository_ |
| `erdos142-opus-computation/lean_drafts/scratch_elab/FV142Variants.lean` | 192 | `theorem` `FV142V.three_noPolylog` | _not recorded by the repository_ |
| `erdos142-opus-computation/lean_drafts/scratch_elab/FV142Variants.lean` | 198 | `theorem` `FV142V.three_noStretchedExp_outside` | _not recorded by the repository_ |
| `opus-dossier/sources/lean__ComparatorChallenges__ErdosReciprocal.lean` | 38 | `theorem` `OAI.Erdos3.manuscriptReciprocalProgressionTheorem` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 39 | `theorem` `LB.rd_eq_rO` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 98 | `theorem` `LB.LB_E004_maxCard_one` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 99 | `theorem` `LB.LB_E004_extremalNumber_one` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 100 | `theorem` `LB.LB_E004_disagree` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 105 | `theorem` `LB.LB_E005_opposite_regime` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 120 | `theorem` `LB.LB_E008_r3_100` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 121 | `theorem` `LB.LB_E008_r3_150` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 124 | `theorem` `LB.LB_V001_r3_211` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 125 | `theorem` `LB.LB_V002_r3_212` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 127 | `theorem` `LB.LB_V003_szekeres_lower` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 128 | `theorem` `LB.LB_V003_szekeres_122` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 129 | `theorem` `LB.LB_V004_frontier` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 131 | `theorem` `LB.LB_V005_pegg_false` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 135 | `theorem` `LB.LB_D001_fb_subadditive` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 140 | `theorem` `LB.LB_D002_upper` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 144 | `theorem` `LB.LB_D003_roth_escape` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 149 | `theorem` `LB.LB_D004_upper` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 155 | `theorem` `LB.LB_D005_upper` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 161 | `theorem` `LB.LB_D006_upper` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 167 | `theorem` `LB.LB_D007_beta4_22` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 171 | `theorem` `LB.LB_D008_beta4_23_26` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 174 | `theorem` `LB.LB_D011_steps13` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 175 | `theorem` `LB.LB_D011_n5` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 178 | `theorem` `LB.LB_L001_mono` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 179 | `theorem` `LB.LB_L001_succ` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 180 | `theorem` `LB.LB_L001_subadd` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 183 | `theorem` `LB.LB_L002_lemmaG` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 189 | `theorem` `LB.LB_L003_dyadic_criterion` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 201 | `theorem` `LB.LB_L004_weak_ratio` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 205 | `theorem` `LB.LB_L005_threshold` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 218 | `theorem` `LB.LB_L007_rv_equiv` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 221 | `theorem` `LB.LB_L008_digit_product` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 224 | `theorem` `LB.LB_L010_no_power_law` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 227 | `theorem` `LB.LB_L010_no_polylog` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 234 | `theorem` `LB.LB_F001_bridgeA` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 237 | `theorem` `LB.LB_F002_bridgeB` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 239 | `theorem` `LB.LB_F003_maxCard_eq_rO` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 241 | `theorem` `LB.LB_F004_roth_bridge` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 246 | `theorem` `LB.LB_F005_behrend_sharp` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 275 | `theorem` `LB.LB_B001_window_lower` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches2.lean` | 23 | `theorem` `LB.LB_F007_paper_implies_lean` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches2.lean` | 27 | `theorem` `LB.LB_F007_infinitely_many_j` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches2.lean` | 31 | `theorem` `LB.LB_F013_555tery` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches2.lean` | 55 | `theorem` `LB.LB_T001_upper_of_unsat` | _not recorded by the repository_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches2.lean` | 64 | `theorem` `LB.LB_T003_density_of_affine` | _not recorded by the repository_ |

## Files with no code

1 file(s) contain no Lean code at all: every line sits inside a block comment or a line comment. Text that looks like a theorem or a `sorry` in such a file is not Lean code, so this index counts neither.

- `neon4-dossier/upstream-proposal/FormalConjectures142Patch.lean`

## Files not in any Lake project

760 files lie outside the detected Lake projects. This table lists references in the build scripts and workflows inspected by the index. For Five Fronts, the index reads the module lists in `lab/five_fronts/replay.py` and the selected projects in `.github/workflows/five-fronts.yml`. Check the logs for the revision in question to establish whether a build passed. A blank entry leaves the build status undetermined.

| Path | Declarations | `sorry` | Mathlib | CI driver reference |
| --- | --- | --- | --- | --- |
| `atlas-suite/proof-packets/4c-affine-defect-moments-2026-12-25/Dot-4c-DFlow-Carry-Moments-2026-12-25/CarryMoments.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-bohr-slope-potential-2026-12-25/Dot-4c-Odd-Cyclic-Modulus-Potential-2026-12-25/OddCyclicModulus.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-c07-all-six-assembly-incoming-formal-2026-12-26/incoming-formal/C07ActualPackedIncoming.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-c07-all-six-assembly-incoming-formal-2026-12-26/incoming-formal/C07ActualPrefixBinding.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-c07-all-six-assembly-incoming-formal-2026-12-26/incoming-formal/C07IncomingPrefixInduction.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-c07-all-six-assembly-incoming-formal-2026-12-26/incoming-formal/C07PackedLookupBinding.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-c07-all-six-assembly-incoming-formal-2026-12-26/incoming-formal/C07PackedPrefixCode.lean` | 1 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-c07-all-six-assembly-incoming-formal-2026-12-26/mathematical-assembly/C07LiteralFinalReduction.lean` | 1 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-carry-automaton-2026-12-25/PermutationTraps.lean` | 16 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-carry-height-amplification-2026-12-25/Dot-4c-DFlow-Torus-Box-Height-2026-12-25/TorusBox.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-carry-height-amplification-2026-12-25/Dot-4c-Factorized-Matrix-Carry-2026-12-25/Gaussian.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-carry-height-amplification-2026-12-25/Dot-C07-ActualMarkedChamber-2026-12-25/BernsteinCheck.lean` | 78 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-carry-score-lexicographic-slice-2026-12-25/Dot-4c-Universal-Carry-Score-2026-12-25/UniversalCarryScore.lean` | 9 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-complete-level-tower-2026-12-25/Dot-4c-Independent-Free-Operator-2026-12-25/FreeOperator.lean` | 9 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-dflow-alln-direction-2026-12-25/Dot-4c-DFlow-AllN-2026-12-25/DFlowAllN.lean` | 45 | 0 | yes | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-dflow-alln-direction-2026-12-25/Dot-4c-DFlow-AllN-2026-12-25/WordRothJoin.lean` | 8 | 0 | yes | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-dflow-crtcover-variable-seam-2026-12-26/crtcover/CRTCover.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-dflow-cubic-state-width-2026-12-25/Dot-4c-DFlow-State-Width-2026-12-25/StateWidth.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-dflow-hybrid-structured-low-2026-12-25/Dot-4c-DFlow-Hybrid-Chunks-2026-12-25/HybridCarry.lean` | 1 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-dflow-joint-shell-skew-2026-12-25/Dot-4c-DFlow-Joint-Shell-Concentration-2026-12-25/ScalarChecks.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-dflow-partial-stateful-2026-12-25/Dot-4c-DFlow-Stateful-Search-2026-12-25/ThickCarry.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-dflow-residue-conflict-gates-2026-12-25/Dot-4c-DFlow-Thin-Residue-2026-12-25/ResidueCarry.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-earlier-2026-12-25/formal/BehrendLossScale.lean` | 6 | 0 | yes | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-earlier-2026-12-25/formal/ExactScaleTransfer.lean` | 3 | 0 | yes | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-earlier-2026-12-25/formal/SeparableShellBarrier.lean` | 5 | 0 | yes | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-enclosure-composition-score-2026-12-25/Dot-4c-DFlow-Periodic-Composition-2026-12-25/PeriodicComposition.lean` | 10 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-enclosure-composition-score-2026-12-25/Dot-4c-Universal-Additive-Score-2026-12-25/ScoreBarrier.lean` | 14 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-every-fibre-binary-crt-2026-12-26/crt-automaton/AllLength.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-every-fibre-binary-crt-2026-12-26/crt-automaton/CRTCarryRepair.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-gamma-targets-2026-12-25/targets/CarryTargets.lean` | 11 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-hill112-2026-12-25/formal/Hill112.lean` | 12 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-joint-kl-block-rank-shuffle-2026-12-26/Dot-4c-Joint-Linear-Quadratic-Bins-2026-12-25/JointLinearQuadraticBins.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-joint-kl-block-rank-shuffle-2026-12-26/Dot-4c-Joint-Linear-Quadratic-Bins-2026-12-25/ScalarCertificate.lean` | 18 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-memory-envelope-signed-badstep-2026-12-25/Dot-4c-Edge-Feature-Circulation-2026-12-25/EdgeFeatureCirculation.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-ordinary-residue-halffiber-2026-12-25/Dot-4c-Partial-Residue-Marker-2026-12-25/PartialResidueMarker.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-overlap-incidence-tagged-2026-12-26/overlap-rank/OverlapHash.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-parity-lifts-2026-12-25/Dot-4c-Odd-Shell-Rate-2026-12-25/OddShell.lean` | 10 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-parity-lifts-2026-12-25/Dot-4c-ParitySignatureBarrier-2026-12-25/ParitySignature.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-physical-child-integration-cyclic-reset-2026-12-25/Dot-4c-Cyclic-Reset-Order-2026-12-25/CyclicResetOrder.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-product-signed-row-2026-12-25/Dot-4c-Signed-Row-Envelope-2026-12-25/RowEnvelope.lean` | 10 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-profile-geometry-2026-12-25/atg-labelled-carry/CarryATG.lean` | 22 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-profile-geometry-2026-12-25/atg-labelled-carry/CarryInvariant.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-profile-geometry-2026-12-25/cyclic-product/CyclicProduct.lean` | 10 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-profile-geometry-2026-12-25/growing-period/GrowingPeriod.lean` | 17 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-quarter-statewidth-dyadic-singular-2026-12-26/dyadic-singular/DyadicAlias.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-quarter-statewidth-dyadic-singular-2026-12-26/quarter-statewidth/BlockArithmetic.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-scattered-norm-largest-bin-2026-12-25/Dot-4c-Scattered-Norm-Largest-Bin-2026-12-25/ScatteredNormLargestBin.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-selected-bin-refined-full-rows-2026-12-25/Dot-4c-Selected-Norm-Bin-2026-12-25/SelectedNormBin.lean` | 4 | 0 | yes | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-selective-rank-m04-exact22-2026-12-25/Dot-M04-F7-Exact22-2026-12-25/F7Exact22.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-single-norm-kl-frontier-2026-12-26/ScalarCertificate.lean` | 81 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-symbolic-coloring-2026-12-25/Dot-4c-CyclicColoringBridge-2026-12-25/CyclicColoring.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-symbolic-coloring-2026-12-25/Dot-4c-Universal-Additive-Score-2026-12-25/ScoreBarrier.lean` | 14 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-value-coupling-2026-12-25/Dot-4c-ChecksumCapacity-2026-12-25/ChecksumCapacity.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-value-coupling-2026-12-25/Dot-4c-LabelSequence-2026-12-25/CellUnion.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/4c-zero-defect-repair-2026-12-25/Dot-4c-Zero-Defect-Repair-2026-12-25/ZeroDefectRepair.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/auxiliary-2026-12-25/B17/PairwiseMajorant.lean` | 19 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/auxiliary-2026-12-25/B19/RankRounding.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/auxiliary-2026-12-25/B19/RealCalibration.lean` | 5 | 0 | yes | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/auxiliary-2026-12-25/B19/SourceDomain.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/auxiliary-2026-12-25/B21/ExponentComposition.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/auxiliary-2026-12-25/B23/GeneralIntersection.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/auxiliary-2026-12-25/B23/Intersection.lean` | 18 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/auxiliary-2026-12-25/M19/Cyclic5Continuation.lean` | 13 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/adaptive/AdaptiveBounds.lean` | 37 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/adaptive/AdaptiveR4.lean` | 17 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/density-band/DensityBand.lean` | 14 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/density-band/baseline/FiniteRemainders.lean` | 118 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/density-band/baseline/KFreeUpperBounds.lean` | 44 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/oai-rate/RateArithmetic.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/rank-filter/MultiBlock.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/rank-filter/ProductCounts.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/rank-filter/RankFilter.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/relative-mixing/RelativeMixing.lean` | 22 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/relative-mixing/Wave8Apex/Core.lean` | 111 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/reset-barrier/BandTargets.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/reset-barrier/ResetBridge.lean` | 14 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/reverse-transfer/KFreeUpperBounds.lean` | 44 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/reverse-transfer/ReverseTransfer.lean` | 27 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/BalancedWeighted.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/DensityWeights.lean` | 10 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/WeightedGVN.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/WeightedR4.lean` | 59 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/baseline/Wave8Crowns/AdditiveCore.lean` | 76 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/baseline/Wave8Crowns/BSGAndRuzsaModel.lean` | 15 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/baseline/Wave8Crowns/BertrandPrimes.lean` | 31 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/baseline/Wave8Crowns/BohrSets.lean` | 59 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/baseline/Wave8Crowns/ExactRat.lean` | 52 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/baseline/Wave8Crowns/FourierHelpers.lean` | 21 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/baseline/Wave8Crowns/Gowers1998R4Z.lean` | 58 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/baseline/Wave8Crowns/GowersU3InverseZ.lean` | 37 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/baseline/Wave8Crowns/HeilbronnAndBertrand.lean` | 15 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/baseline/Wave8Crowns/RationalDFT.lean` | 39 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/m03-2026-12-25/weighted/baseline/Wave8Crowns/RationalFourier.lean` | 58 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/triplet-shannon-2026-12-25/4a/BinaryFlags/BinaryFlags.lean` | 10 | 0 | yes | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/triplet-shannon-2026-12-25/4a/ConservativeTransfer/ConservativeTransfer.lean` | 5 | 0 | yes | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/triplet-shannon-2026-12-25/4a/MarginalCoupling/MarginalCoupling.lean` | 2 | 0 | yes | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/triplet-shannon-2026-12-25/4a/SparseDirectionBarrier/SparseDirectionBarrier.lean` | 23 | 0 | yes | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/triplet-shannon-2026-12-25/4b/GlobalShiftBarrier/GlobalShiftBarrier.lean` | 3 | 0 | yes | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/triplet-shannon-2026-12-25/4b/PaleyProductBarrier/PaleyProductBarrier.lean` | 10 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/triplet-shannon-2026-12-25/4b/RefinedCrossing/RefinedCrossing.lean` | 15 | 0 | no | _not referenced by a CI driver_ |
| `atlas-suite/proof-packets/triplet-shannon-2026-12-25/shannon/ShannonEnvelope/ShannonEnvelope.lean` | 11 | 0 | no | _not referenced by a CI driver_ |
| `docs/research/HistoricalFindings.lean` | 4 | 0 | no | grok-dossier/lean-ci/run_all.sh (leanprover/lean4:v4.33.1) |
| `docs/research/interrupted-audit/AtlasStatements.lean` | 16 | 0 | no | grok-dossier/lean-ci/check_statements.py (leanprover/lean4:v4.33.1) |
| `docs/research/interrupted-audit/CountDoubling.lean` | 6 | 0 | no | grok-dossier/lean-ci/check_statements.py (leanprover/lean4:v4.33.1) |
| `docs/research/interrupted-audit/Escape.lean` | 97 | 0 | no | _not referenced by a CI driver_ |
| `docs/research/interrupted-audit/FullLimit.lean` | 25 | 0 | no | grok-dossier/lean-ci/check_full_ci.py (leanprover/lean4:v4.33.1) |
| `docs/research/interrupted-audit/RawCount.lean` | 8 | 0 | no | grok-dossier/lean-ci/check_statements.py (leanprover/lean4:v4.33.1) |
| `docs/research/paper-corrections/PeriodEight.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `docs/research/variant-bounds/Threshold.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `erdos142-opus-computation/lean_drafts/FV142BridgeA.lean` | 14 | 0 | yes | grok-dossier/lean-ci/run_all.sh (leanprover/lean4:v4.33.1) |
| `erdos142-opus-computation/lean_drafts/FV142BridgeB.lean` | 16 | 0 | yes | grok-dossier/lean-ci/run_all.sh (leanprover/lean4:v4.33.1) |
| `erdos142-opus-computation/lean_drafts/FV142Variants.lean` | 14 | 7 | yes | grok-dossier/lean-ci/run_all.sh (leanprover/lean4:v4.33.1) |
| `erdos142-opus-computation/lean_drafts/scratch_elab/FV142BridgeA.lean` | 12 | 1 | yes | _not referenced by a CI driver_ |
| `erdos142-opus-computation/lean_drafts/scratch_elab/FV142BridgeB.lean` | 16 | 0 | yes | _not referenced by a CI driver_ |
| `erdos142-opus-computation/lean_drafts/scratch_elab/FV142Variants.lean` | 14 | 7 | yes | _not referenced by a CI driver_ |
| `grok-dossier/lean-core/GrokFinite.lean` | 70 | 0 | no | grok-dossier/lean-core/run.sh (leanprover/lean4:v4.35.0) |
| `grok-dossier/lean-core/GrokWitness.lean` | 6 | 0 | no | grok-dossier/lean-core/run.sh (leanprover/lean4:v4.35.0) |
| `grok-dossier/lean-core/TamperMustFail.lean` | 1 | 0 | no | grok-dossier/lean-core/run.sh (leanprover/lean4:v4.35.0) |
| `grok-dossier/tsotchke-lab/moonlab/RosenbergAP3.lean` | 5 | 0 | no | .github/workflows/ci.yml (leanprover/lean4:v4.35.0) |
| `lab/CutoffDoubling.lean` | 2 | 0 | no | .github/workflows/ci.yml (leanprover/lean4:v4.35.0) |
| `lab/adjacent_coefficients/Averaged.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `lab/adjacent_coefficients/Cancel.lean` | 3 | 0 | yes | _not referenced by a CI driver_ |
| `lab/adjacent_coefficients/Extension.lean` | 5 | 0 | yes | _not referenced by a CI driver_ |
| `lab/adjacent_coefficients/Moment.lean` | 3 | 0 | yes | _not referenced by a CI driver_ |
| `lab/adjacent_coefficients/ShadowBound.lean` | 6 | 0 | yes | _not referenced by a CI driver_ |
| `lab/adjacent_coefficients/Steps.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/adjacent_coefficients/Stride.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/adjacent_coefficients/Survival.lean` | 3 | 0 | yes | _not referenced by a CI driver_ |
| `lab/adjacent_coefficients/Upper.lean` | 3 | 0 | yes | _not referenced by a CI driver_ |
| `lab/adjacent_persistence/Consequence.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/adjacent_persistence/Endpoint.lean` | 1 | 0 | yes | _not referenced by a CI driver_ |
| `lab/adjacent_persistence/Gap.lean` | 12 | 0 | no | _not referenced by a CI driver_ |
| `lab/adjacent_persistence/Persistence.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/adjacent_persistence/Selection.lean` | 9 | 0 | no | _not referenced by a CI driver_ |
| `lab/adjacent_windows/Switch.lean` | 2 | 0 | no | scripts/verify_frontier_lean.py (leanprover/lean4:v4.35.0) |
| `lab/adjacent_windows/Windows.lean` | 19 | 0 | no | scripts/verify_frontier_lean.py (leanprover/lean4:v4.35.0) |
| `lab/affine_ceiling/Budget.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/affine_ceiling/Ceiling.lean` | 10 | 0 | no | _not referenced by a CI driver_ |
| `lab/affine_ceiling/Contraction.lean` | 22 | 0 | no | _not referenced by a CI driver_ |
| `lab/affine_ceiling/Feedback.lean` | 11 | 0 | no | _not referenced by a CI driver_ |
| `lab/affine_ceiling/IntegratedTight.lean` | 3 | 0 | yes | _not referenced by a CI driver_ |
| `lab/affine_ceiling/Iteration.lean` | 11 | 0 | yes | _not referenced by a CI driver_ |
| `lab/affine_ceiling/Layers.lean` | 7 | 0 | yes | _not referenced by a CI driver_ |
| `lab/affine_ceiling/Mass.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/affine_ceiling/MixtureTight.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/affine_ceiling/Notch.lean` | 6 | 0 | yes | _not referenced by a CI driver_ |
| `lab/affine_ceiling/Operator.lean` | 22 | 0 | no | _not referenced by a CI driver_ |
| `lab/affine_ceiling/Setup.lean` | 0 | 0 | no | _not referenced by a CI driver_ |
| `lab/affine_ceiling/Shape.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/affine_ceiling/Suffix.lean` | 1 | 0 | yes | _not referenced by a CI driver_ |
| `lab/affine_ceiling/Tight.lean` | 18 | 0 | yes | _not referenced by a CI driver_ |
| `lab/ag3q_barrier/Barrier.lean` | 14 | 0 | no | _not referenced by a CI driver_ |
| `lab/ag3q_barrier/NoCertificate734.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/ag3q_barrier/NoParity734.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `lab/ag3q_barrier/VerifyBarrier.lean` | 0 | 0 | no | _not referenced by a CI driver_ |
| `lab/ag3q_farkas_records/Affine3DGeom.lean` | 46 | 0 | no | _not referenced by a CI driver_ |
| `lab/ag3q_farkas_records/AsymptoticBound.lean` | 24 | 0 | no | _not referenced by a CI driver_ |
| `lab/ag3q_farkas_records/FiniteFieldBridge.lean` | 110 | 0 | no | _not referenced by a CI driver_ |
| `lab/ag3q_farkas_records/JamisonBrouwerSchrijver.lean` | 111 | 0 | no | _not referenced by a CI driver_ |
| `lab/ag3q_farkas_records/Order19.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/ag3q_farkas_records/ParityFarkasCerts.lean` | 23 | 0 | no | _not referenced by a CI driver_ |
| `lab/ag3q_farkas_records/ResidueEnvelope.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/ag3q_farkas_records/VerifyAxioms.lean` | 0 | 0 | no | _not referenced by a CI driver_ |
| `lab/ag3q_plane_profiles/PlaneProfiles.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `lab/ag3q_plane_profiles/ProfileWitness.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/ag3q_plane_profiles/VerifyProfiles.lean` | 0 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16/Angle16Cyclic.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16/Angle16Interval.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16/Angle16Primal.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16/IntervalEightLower.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16/IntervalEightUpper.lean` | 13 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16/RunCyclic.lean` | 0 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16_kernel/Anchor.lean` | 14 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16_kernel/Audit23.lean` | 0 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16_kernel/Audit29.lean` | 0 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16_kernel/Controls23.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16_kernel/Controls29.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16_kernel/Digits23.lean` | 25 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16_kernel/Digits29.lean` | 38 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16_kernel/Dominance23.lean` | 48 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16_kernel/Dominance29.lean` | 74 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16_kernel/Floor23.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16_kernel/Floor29.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16_kernel/Gap23.lean` | 1 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16_kernel/Gap29.lean` | 1 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16_kernel/Kernel23.lean` | 0 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16_kernel/Kernel29.lean` | 0 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16_kernel/LocalLimit.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16_kernel/Lower23.lean` | 1 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16_kernel/Lower29.lean` | 1 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16_kernel/PackedDot.lean` | 18 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16_kernel/Preflight23.lean` | 271 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16_kernel/Preflight29.lean` | 530 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16_kernel/Squares23.lean` | 0 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16_kernel/Squares29.lean` | 0 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16_kernel/Transfer.lean` | 10 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16_kernel/Upper23.lean` | 29 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle16_kernel/Upper29.lean` | 63 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle23/P23Doubling.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle23/RothInterval59.lean` | 82 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle28/Ceiling.lean` | 11 | 0 | yes | _not referenced by a CI driver_ |
| `lab/angle28/Dips.lean` | 11 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle28/Profile.lean` | 13 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle28/RampCriterion.lean` | 19 | 0 | no | _not referenced by a CI driver_ |
| `lab/angle28/Train.lean` | 17 | 0 | yes | _not referenced by a CI driver_ |
| `lab/astra_heisenberg/CosetCounterexample.lean` | 11 | 0 | no | scripts/verify_frontier_lean.py (leanprover/lean4:v4.35.0) |
| `lab/astra_heisenberg/CosetRelaxation.lean` | 8 | 0 | no | scripts/verify_frontier_lean.py (leanprover/lean4:v4.35.0) |
| `lab/astra_heisenberg/FiveTerm.lean` | 12 | 0 | no | .github/workflows/ci.yml (leanprover/lean4:v4.35.0); scripts/verify_frontier_lean.py (leanprover/lean4:v4.35.0) |
| `lab/astra_heisenberg/FiveTermIncrements.lean` | 26 | 0 | no | scripts/verify_frontier_lean.py (leanprover/lean4:v4.35.0) |
| `lab/astra_heisenberg/OddCoordinates.lean` | 7 | 0 | yes | _not referenced by a CI driver_ |
| `lab/atlas_review_20261130/CyclicDensity.lean` | 8 | 0 | no | .github/workflows/ci.yml (leanprover/lean4:v4.35.0); scripts/verify_frontier_lean.py (leanprover/lean4:v4.35.0) |
| `lab/atlas_review_20261130/FiveTermCutoffs.lean` | 14 | 0 | no | .github/workflows/ci.yml (leanprover/lean4:v4.35.0) |
| `lab/atlas_review_20261130/StrictPrefix28.lean` | 9 | 0 | no | .github/workflows/ci.yml (leanprover/lean4:v4.35.0) |
| `lab/attack18/Attack18.lean` | 12 | 0 | no | _not referenced by a CI driver_ |
| `lab/attack18/PrefixPacking.lean` | 9 | 0 | no | _not referenced by a CI driver_ |
| `lab/attack18/ternary_faces/TernaryObstruction.lean` | 34 | 0 | no | _not referenced by a CI driver_ |
| `lab/behrend_4c/Asymptotic.lean` | 3 | 0 | yes | _not referenced by a CI driver_ |
| `lab/behrend_4c/GreenWolfAsymptotic.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/behrend_4c/GreenWolfHalfCircle.lean` | 5 | 0 | yes | _not referenced by a CI driver_ |
| `lab/behrend_4c/GreenWolfMeasure.lean` | 12 | 0 | no | _not referenced by a CI driver_ |
| `lab/behrend_4c/GreenWolfProduct.lean` | 5 | 0 | yes | _not referenced by a CI driver_ |
| `lab/behrend_4c/GreenWolfTorus.lean` | 8 | 0 | yes | _not referenced by a CI driver_ |
| `lab/behrend_4c/LogSeries.lean` | 9 | 0 | no | _not referenced by a CI driver_ |
| `lab/behrend_4c/NotchHeight.lean` | 4 | 0 | yes | _not referenced by a CI driver_ |
| `lab/behrend_4c/TowerLimit.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/behrend_depth5/Arithmetic.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/behrend_depth5/Secant.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/behrend_depth5/Seeds.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `lab/behrend_depth_limit/Area.lean` | 4 | 0 | yes | _not referenced by a CI driver_ |
| `lab/behrend_depth_limit/Contraction.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `lab/behrend_depth_limit/DepthLimit.lean` | 48 | 0 | yes | _not referenced by a CI driver_ |
| `lab/behrend_depth_limit/Limit.lean` | 11 | 0 | no | _not referenced by a CI driver_ |
| `lab/behrend_depth_limit/Mesh.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/behrend_depth_limit/Rows.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `lab/behrend_depth_limit/Sharp.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/behrend_depth_limit/Total.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/behrend_depth_limit/Upper.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `lab/behrend_integer_transfer/BehrendIntegerTransfer.lean` | 52 | 0 | no | _not referenced by a CI driver_ |
| `lab/behrend_signed_radius/SignedRadius.lean` | 54 | 0 | yes | _not referenced by a CI driver_ |
| `lab/capset_lu_transfer/CapSetLuTransfer.lean` | 48 | 0 | no | _not referenced by a CI driver_ |
| `lab/capset_packing/CapTransfer.lean` | 14 | 0 | no | _not referenced by a CI driver_ |
| `lab/capset_world_record/Alphabets7D.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/capset_world_record/BootstrapRecord.lean` | 15 | 0 | no | _not referenced by a CI driver_ |
| `lab/capset_world_record/CapSetTransfer.lean` | 38 | 0 | no | _not referenced by a CI driver_ |
| `lab/capset_world_record/FlagTable22222.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/capset_world_record/PivotCodeS28.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/capset_world_record/Sync27.lean` | 11 | 0 | no | _not referenced by a CI driver_ |
| `lab/capset_world_record/VerifyAxioms.lean` | 0 | 0 | no | _not referenced by a CI driver_ |
| `lab/comb042_replay/ReturnCone.lean` | 5 | 0 | no | scripts/verify_frontier_lean.py (leanprover/lean4:v4.35.0) |
| `lab/comb042_replay/WalkRankings.lean` | 7 | 0 | no | .github/workflows/ci.yml (leanprover/lean4:v4.35.0) |
| `lab/cutoff27-period54/kernel/Cap27.lean` | 18 | 0 | no | _not referenced by a CI driver_ |
| `lab/cutoff27-period54/kernel/Cap27Witness.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/cutoff27-period54/kernel/Cycle54Blocks.lean` | 1 | 0 | no | _not referenced by a CI driver_ |
| `lab/cutoff27-period54/kernel/Cycle54Boundary.lean` | 1 | 0 | no | _not referenced by a CI driver_ |
| `lab/cutoff27-period54/kernel/Cycle54Bridge.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `lab/cutoff27-period54/kernel/Cycle54Exact.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/cutoff27-period54/kernel/Cycle54Formula.lean` | 1 | 0 | no | _not referenced by a CI driver_ |
| `lab/cutoff27-period54/kernel/Cycle54Parity.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `lab/cutoff27-period54/kernel/Cycle54Tail12.lean` | 9 | 0 | no | _not referenced by a CI driver_ |
| `lab/cutoff27-period54/kernel/Cycle54Tail15.lean` | 9 | 0 | no | _not referenced by a CI driver_ |
| `lab/cutoff27-period54/kernel/Cycle54Tail8.lean` | 10 | 0 | no | _not referenced by a CI driver_ |
| `lab/dflow17/DFlow17.lean` | 13 | 0 | no | _not referenced by a CI driver_ |
| `lab/dyadic_regularity/Binary.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `lab/dyadic_regularity/Budget.lean` | 19 | 0 | no | _not referenced by a CI driver_ |
| `lab/dyadic_regularity/Curvature.lean` | 19 | 0 | yes | _not referenced by a CI driver_ |
| `lab/dyadic_regularity/Cutoffs.lean` | 2 | 0 | no | .github/workflows/ci.yml (leanprover/lean4:v4.35.0) |
| `lab/dyadic_regularity/Dyadic.lean` | 15 | 0 | yes | _not referenced by a CI driver_ |
| `lab/dyadic_regularity/Entropy.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/dyadic_regularity/Maximal.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `lab/dyadic_regularity/Power.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `lab/dyadic_regularity/Product.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `lab/dyadic_regularity/ShellSum.lean` | 13 | 0 | no | _not referenced by a CI driver_ |
| `lab/dyadic_regularity/Uniform.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/dyadic_sampling/Sampling.lean` | 156 | 0 | yes | _not referenced by a CI driver_ |
| `lab/dyadic_splits/Blocks.lean` | 4 | 0 | yes | _not referenced by a CI driver_ |
| `lab/dyadic_splits/Curvature.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `lab/dyadic_splits/Cuts.lean` | 9 | 0 | no | _not referenced by a CI driver_ |
| `lab/dyadic_splits/Energy.lean` | 11 | 0 | no | _not referenced by a CI driver_ |
| `lab/dyadic_splits/Envelopes.lean` | 10 | 0 | no | _not referenced by a CI driver_ |
| `lab/dyadic_splits/EverySplit.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/dyadic_splits/Extremal.lean` | 17 | 0 | yes | _not referenced by a CI driver_ |
| `lab/dyadic_splits/Interval.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `lab/dyadic_splits/LogBudget.lean` | 6 | 0 | yes | _not referenced by a CI driver_ |
| `lab/dyadic_splits/Moment.lean` | 12 | 0 | no | _not referenced by a CI driver_ |
| `lab/dyadic_splits/RampCriterion.lean` | 19 | 0 | no | _not referenced by a CI driver_ |
| `lab/dyadic_splits/Sampling.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `lab/dyadic_splits/Sharp.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/edge_moments/Alternating.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/edge_moments/ExactOrder.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/edge_moments/MomentBounds.lean` | 6 | 0 | yes | _not referenced by a CI driver_ |
| `lab/edge_moments/Separation.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/edge_moments/SlackSum.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/edge_moments/SquareRow.lean` | 1 | 0 | yes | _not referenced by a CI driver_ |
| `lab/edge_moments/Weights.lean` | 2 | 0 | yes | _not referenced by a CI driver_ |
| `lab/edge_transfer/Collision.lean` | 12 | 0 | yes | _not referenced by a CI driver_ |
| `lab/edge_transfer/Compose.lean` | 1 | 0 | yes | _not referenced by a CI driver_ |
| `lab/edge_transfer/Context.lean` | 4 | 0 | yes | _not referenced by a CI driver_ |
| `lab/edge_transfer/Degree.lean` | 8 | 0 | yes | _not referenced by a CI driver_ |
| `lab/edge_transfer/EdgeTransfer.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/edge_transfer/Frontier.lean` | 7 | 0 | yes | _not referenced by a CI driver_ |
| `lab/edge_transfer/Interp.lean` | 6 | 0 | yes | _not referenced by a CI driver_ |
| `lab/edge_transfer/Inverse.lean` | 3 | 0 | yes | _not referenced by a CI driver_ |
| `lab/edge_transfer/InverseCutoff.lean` | 1 | 0 | no | _not referenced by a CI driver_ |
| `lab/edge_transfer/Limit.lean` | 2 | 0 | yes | _not referenced by a CI driver_ |
| `lab/edge_transfer/Obstruction.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `lab/edge_transfer/RankBound.lean` | 2 | 0 | yes | _not referenced by a CI driver_ |
| `lab/edge_transfer/Squared.lean` | 3 | 0 | yes | _not referenced by a CI driver_ |
| `lab/edge_transfer/Threshold.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `lab/edge_transfer/TwoSquares.lean` | 4 | 0 | yes | _not referenced by a CI driver_ |
| `lab/endpoint_saturation_k45/Endpoint142.lean` | 76 | 0 | no | _not referenced by a CI driver_ |
| `lab/entropy_distance/CycleCount.lean` | 6 | 0 | yes | _not referenced by a CI driver_ |
| `lab/entropy_distance/CycleCover.lean` | 12 | 0 | yes | _not referenced by a CI driver_ |
| `lab/entropy_distance/CycleWitness.lean` | 10 | 0 | no | _not referenced by a CI driver_ |
| `lab/entropy_distance/Deletion.lean` | 10 | 0 | yes | _not referenced by a CI driver_ |
| `lab/entropy_distance/Main.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/entropy_distance/Price.lean` | 6 | 0 | yes | _not referenced by a CI driver_ |
| `lab/entropy_distance/RealEndpoint.lean` | 5 | 0 | yes | _not referenced by a CI driver_ |
| `lab/entropy_distance/Threshold.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `lab/entropy_distance/Triangle.lean` | 11 | 0 | yes | _not referenced by a CI driver_ |
| `lab/entropy_e1/Cover.lean` | 6 | 0 | yes | _not referenced by a CI driver_ |
| `lab/entropy_e1/Crossing.lean` | 3 | 0 | yes | _not referenced by a CI driver_ |
| `lab/entropy_e1/Scalar.lean` | 1 | 0 | yes | _not referenced by a CI driver_ |
| `lab/entropy_e1/Stability.lean` | 9 | 0 | yes | _not referenced by a CI driver_ |
| `lab/entropy_exchange/ExchangeBounds.lean` | 212 | 0 | no | _not referenced by a CI driver_ |
| `lab/entropy_sharp/Accounting.lean` | 7 | 0 | yes | _not referenced by a CI driver_ |
| `lab/entropy_sharp/Average.lean` | 10 | 0 | no | _not referenced by a CI driver_ |
| `lab/entropy_sharp/BiasedPair.lean` | 9 | 0 | no | _not referenced by a CI driver_ |
| `lab/entropy_sharp/CoverMatching.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/entropy_sharp/Credit.lean` | 10 | 0 | no | _not referenced by a CI driver_ |
| `lab/entropy_sharp/Finner.lean` | 8 | 0 | yes | _not referenced by a CI driver_ |
| `lab/entropy_sharp/HighDegree.lean` | 17 | 0 | yes | _not referenced by a CI driver_ |
| `lab/entropy_sharp/Masks.lean` | 9 | 0 | no | _not referenced by a CI driver_ |
| `lab/entropy_sharp/Matching.lean` | 18 | 0 | yes | _not referenced by a CI driver_ |
| `lab/entropy_sharp/Perfect.lean` | 10 | 0 | no | _not referenced by a CI driver_ |
| `lab/entropy_sharp/Ports.lean` | 11 | 0 | yes | _not referenced by a CI driver_ |
| `lab/entropy_sharp/Residual.lean` | 12 | 0 | no | _not referenced by a CI driver_ |
| `lab/entropy_sharp/Unmatched.lean` | 9 | 0 | no | _not referenced by a CI driver_ |
| `lab/entropy_stability/SharpAvoidance.lean` | 147 | 0 | no | _not referenced by a CI driver_ |
| `lab/entropy_transfer/Host.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/entropy_transfer/Peeling.lean` | 33 | 0 | no | _not referenced by a CI driver_ |
| `lab/entropy_transfer/SamplingDeletion.lean` | 11 | 0 | no | _not referenced by a CI driver_ |
| `lab/erdos142_sa_suite/FiveThirteenths.lean` | 15 | 0 | no | _not referenced by a CI driver_ |
| `lab/erdos142_sa_suite/IntervalBounds.lean` | 61 | 0 | no | _not referenced by a CI driver_ |
| `lab/erdos142_sa_suite/ProgressionBounds.lean` | 84 | 0 | no | _not referenced by a CI driver_ |
| `lab/erdos142_sa_suite/ProgressionFrontier.lean` | 101 | 0 | no | _not referenced by a CI driver_ |
| `lab/exact_cardinality/BlockBound.lean` | 4 | 0 | yes | _not referenced by a CI driver_ |
| `lab/exact_cardinality/Budget.lean` | 4 | 0 | yes | _not referenced by a CI driver_ |
| `lab/exact_cardinality/FourierBound.lean` | 5 | 0 | yes | _not referenced by a CI driver_ |
| `lab/exact_cardinality/Gram.lean` | 3 | 0 | yes | _not referenced by a CI driver_ |
| `lab/exact_cardinality/Homogeneous.lean` | 2 | 0 | yes | _not referenced by a CI driver_ |
| `lab/exact_cardinality/Kernel.lean` | 8 | 0 | yes | _not referenced by a CI driver_ |
| `lab/exact_cardinality/Shift.lean` | 6 | 0 | yes | _not referenced by a CI driver_ |
| `lab/exact_cardinality/Transfer.lean` | 8 | 0 | yes | _not referenced by a CI driver_ |
| `lab/exact_cardinality/Weights.lean` | 5 | 0 | yes | _not referenced by a CI driver_ |
| `lab/exceptional_cutoffs/Burst.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/exceptional_cutoffs/CyclicLift.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `lab/exceptional_cutoffs/Packing.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `lab/exceptional_cutoffs/SparseDips.lean` | 9 | 0 | no | _not referenced by a CI driver_ |
| `lab/fibre_growth/Amplify.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/fibre_growth/Box.lean` | 3 | 0 | yes | _not referenced by a CI driver_ |
| `lab/fibre_growth/CubeBounds.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/fibre_growth/Exact.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `lab/fibre_growth/MissingFibre.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/finite_windows/Density.lean` | 7 | 0 | no | .github/workflows/ci.yml (leanprover/lean4:v4.35.0); scripts/verify_frontier_lean.py (leanprover/lean4:v4.35.0) |
| `lab/finite_windows/Finite.lean` | 6 | 0 | no | grok-dossier/lean-core/run.sh (leanprover/lean4:v4.35.0) |
| `lab/finite_windows/Run.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/five_blocks/Lower.lean` | 35 | 0 | no | _not referenced by a CI driver_ |
| `lab/five_fronts/concentration/Bound.lean` | 4 | 0 | no | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/concentration/Concentrated.lean` | 2 | 0 | no | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/concentration/DigitsWide.lean` | 4 | 0 | no | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/concentration/Extremal.lean` | 16 | 0 | no | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/concentration/Fibre.lean` | 3 | 0 | no | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/concentration/Five.lean` | 17 | 0 | no | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/concentration/FiveAsymptotic.lean` | 13 | 0 | no | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/concentration/FiveTransfer.lean` | 11 | 0 | no | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/concentration/FiveUniform.lean` | 7 | 0 | no | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/concentration/Inner.lean` | 3 | 0 | no | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/concentration/Outer.lean` | 4 | 0 | no | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/concentration/Packing.lean` | 7 | 0 | no | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/concentration/SharpReal.lean` | 9 | 0 | yes | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/concentration/SharpShell.lean` | 4 | 0 | no | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/concentration/Spread.lean` | 3 | 0 | yes | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/digits/BalanceExact.lean` | 1 | 0 | no | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/digits/Blocks.lean` | 9 | 0 | no | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/digits/Cut.lean` | 2 | 0 | no | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/digits/LinearGrid.lean` | 20 | 0 | no | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/digits/Realize.lean` | 2 | 0 | no | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/digits/Rows.lean` | 0 | 0 | no | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/digits/Seed.lean` | 5 | 0 | no | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/digits/SharpBound.lean` | 6 | 0 | no | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/digits/SingleWeight.lean` | 18 | 0 | no | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/digits/Transfer.lean` | 12 | 0 | no | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/matching/Ceiling.lean` | 3 | 0 | yes | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/matching/Scalar.lean` | 6 | 0 | yes | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/transfer/RowMemoryBehrend/Defs.lean` | 11 | 0 | yes | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/transfer/RowMemoryBehrend/LatticeBridge.lean` | 16 | 0 | yes | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/transfer/SignedHeight.lean` | 3 | 0 | no | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_fronts/transfer/Transfer.lean` | 2 | 0 | no | .github/workflows/five-fronts.yml (leanprover/lean4:v4.35.0) |
| `lab/five_thirds/Envelope.lean` | 21 | 0 | no | _not referenced by a CI driver_ |
| `lab/five_uniform/Asymptotic.lean` | 9 | 0 | yes | _not referenced by a CI driver_ |
| `lab/five_uniform/FiveUniform.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `lab/fixed_cutoff/FixedCutoff.lean` | 22 | 0 | no | _not referenced by a CI driver_ |
| `lab/four_ap_signed_circle/FourAPSignedCircle.lean` | 39 | 0 | no | _not referenced by a CI driver_ |
| `lab/growth_bridge/GrowthBridge.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `lab/h5_five/AffineRealization.lean` | 102 | 0 | no | _not referenced by a CI driver_ |
| `lab/h5_five/Chart5.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `lab/h5_five/Counter.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/h5_five/ExportPairs.lean` | 0 | 0 | no | _not referenced by a CI driver_ |
| `lab/h5_five/OrbitCover5.lean` | 55 | 0 | no | _not referenced by a CI driver_ |
| `lab/h5_five/OrbitCover5Data.lean` | 0 | 0 | no | _not referenced by a CI driver_ |
| `lab/h5_five/Pencil54.lean` | 11 | 0 | no | _not referenced by a CI driver_ |
| `lab/h5_five/Placement.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `lab/h5_five/Residual.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/h5_five/Sections.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/h5_five/Witness70.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/half_prime/Endpoint.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/half_prime/HalfPrime.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/half_prime/Internal.lean` | 2 | 0 | yes | _not referenced by a CI driver_ |
| `lab/half_prime/Remainder.lean` | 1 | 0 | no | _not referenced by a CI driver_ |
| `lab/heisenberg_h5/plane_bound/PlaneCeiling.lean` | 14 | 0 | no | _not referenced by a CI driver_ |
| `lab/interval_growth/IntervalGrowth.lean` | 42 | 0 | no | _not referenced by a CI driver_ |
| `lab/interval_l2_13/AffineInterval.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `lab/interval_l2_13/AffineSeventh.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `lab/interval_l2_13/Check17.lean` | 1 | 0 | no | _not referenced by a CI driver_ |
| `lab/interval_l2_13/Numerics.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/interval_l2_13/Projection8.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/interval_shape/Moment.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/interval_shape/Rows.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/interval_shape/Shadow.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `lab/interval_shape/Singleton.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/klein_bottle_immunity/KleinBottleImmunity.lean` | 33 | 0 | no | _not referenced by a CI driver_ |
| `lab/lasserre_fourier/Absorption.lean` | 12 | 0 | no | _not referenced by a CI driver_ |
| `lab/lasserre_fourier/Crossing.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/lasserre_fourier/Frequency.lean` | 12 | 0 | yes | _not referenced by a CI driver_ |
| `lab/lasserre_fourier/Overlap.lean` | 3 | 0 | yes | _not referenced by a CI driver_ |
| `lab/lasserre_fourier/SliceParseval.lean` | 4 | 0 | yes | _not referenced by a CI driver_ |
| `lab/limsup/Limsup.lean` | 18 | 0 | yes | _not referenced by a CI driver_ |
| `lab/local_curvature/BlockRigidity.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/local_curvature/Census.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/local_curvature/Covariance.lean` | 5 | 0 | yes | _not referenced by a CI driver_ |
| `lab/local_curvature/Envelope.lean` | 7 | 0 | yes | _not referenced by a CI driver_ |
| `lab/local_curvature/Extension.lean` | 5 | 0 | yes | _not referenced by a CI driver_ |
| `lab/local_curvature/MixedRigidity.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/local_curvature/Pairs.lean` | 6 | 0 | yes | _not referenced by a CI driver_ |
| `lab/mb5_boundary/BreakerFirst.lean` | 12 | 0 | no | _not referenced by a CI driver_ |
| `lab/mb5_boundary/Menu.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `lab/mb5_boundary/Pairing.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/mesh_barrier/MeshBarrier.lean` | 11 | 0 | no | _not referenced by a CI driver_ |
| `lab/midpoint_potentials/Adaptive.lean` | 41 | 0 | yes | _not referenced by a CI driver_ |
| `lab/midpoint_potentials/Allowance.lean` | 11 | 0 | no | _not referenced by a CI driver_ |
| `lab/midpoint_potentials/Frame.lean` | 8 | 0 | yes | _not referenced by a CI driver_ |
| `lab/midpoint_potentials/OneGap.lean` | 25 | 0 | yes | _not referenced by a CI driver_ |
| `lab/midpoint_potentials/Tower.lean` | 14 | 0 | yes | _not referenced by a CI driver_ |
| `lab/multiband_lifts/MultibandAsymptotic.lean` | 24 | 0 | no | _not referenced by a CI driver_ |
| `lab/multiband_lifts/MultibandBound.lean` | 50 | 0 | no | _not referenced by a CI driver_ |
| `lab/multiband_lifts/ThreeBandFive.lean` | 18 | 0 | no | _not referenced by a CI driver_ |
| `lab/multiband_lifts/TwoBandSevenEight.lean` | 35 | 0 | no | _not referenced by a CI driver_ |
| `lab/nearest_dimension/NearestDimension.lean` | 14 | 0 | no | _not referenced by a CI driver_ |
| `lab/one_sided/Margin.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `lab/order_criterion/Calibrate.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/order_criterion/Converse.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/order_criterion/Corollary.lean` | 1 | 0 | no | _not referenced by a CI driver_ |
| `lab/order_criterion/GeneralRigid.lean` | 1 | 0 | yes | _not referenced by a CI driver_ |
| `lab/order_criterion/Identify.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/order_criterion/Linear.lean` | 4 | 0 | yes | _not referenced by a CI driver_ |
| `lab/order_criterion/Lower.lean` | 1 | 0 | no | _not referenced by a CI driver_ |
| `lab/order_criterion/Order.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/order_criterion/Product.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `lab/order_criterion/Signed.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/order_criterion/Slope.lean` | 10 | 0 | yes | _not referenced by a CI driver_ |
| `lab/order_criterion/Smooth.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/order_criterion/Sparse.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/p11_staircase/lean/Digits.lean` | 16 | 0 | no | _not referenced by a CI driver_ |
| `lab/p11_staircase/lean/Energy.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `lab/p11_staircase/lean/Four.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `lab/p11_staircase/lean/Lift.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/p11_staircase/lean/StaircaseTableBounds.lean` | 9 | 0 | no | _not referenced by a CI driver_ |
| `lab/p11_staircase/lean/Transfer.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/p9/AlmostPeriod.lean` | 9 | 0 | no | _not referenced by a CI driver_ |
| `lab/p9/Scale.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/paired_prefix/Burst.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `lab/paired_prefix/Cuts.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `lab/paired_prefix/Infinite.lean` | 11 | 0 | no | _not referenced by a CI driver_ |
| `lab/paired_prefix/Limits.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/paired_prefix/Uniform.lean` | 24 | 0 | no | _not referenced by a CI driver_ |
| `lab/partition_law/Cell.lean` | 9 | 0 | yes | _not referenced by a CI driver_ |
| `lab/partition_law/Endpoint.lean` | 4 | 0 | yes | _not referenced by a CI driver_ |
| `lab/partition_law/Energy.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/partition_law/Extrema.lean` | 18 | 0 | yes | _not referenced by a CI driver_ |
| `lab/partition_law/Partition.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/partition_law/Sharp.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/partition_law/Smooth.lean` | 7 | 0 | yes | _not referenced by a CI driver_ |
| `lab/partition_law/Trace.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/partition_law/Windows.lean` | 6 | 0 | yes | _not referenced by a CI driver_ |
| `lab/period_transfer/PeriodTransfer.lean` | 24 | 0 | no | _not referenced by a CI driver_ |
| `lab/persistent_gap/PersistentGap.lean` | 98 | 0 | yes | _not referenced by a CI driver_ |
| `lab/persistent_rank/PersistentRank.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `lab/planar_notch_blowup/NotchBlowup.lean` | 15 | 0 | no | _not referenced by a CI driver_ |
| `lab/planar_notch_blowup/NotchGeometry.lean` | 15 | 0 | no | _not referenced by a CI driver_ |
| `lab/planar_notch_blowup/OrderedField.lean` | 48 | 0 | no | _not referenced by a CI driver_ |
| `lab/planar_notch_blowup/PlanarNotchBlowup.lean` | 25 | 0 | no | _not referenced by a CI driver_ |
| `lab/planar_notch_blowup/VerifyAxioms.lean` | 0 | 0 | no | _not referenced by a CI driver_ |
| `lab/post_szekeres_algebra/PostSzekeresAlgebra.lean` | 40 | 0 | no | _not referenced by a CI driver_ |
| `lab/power_profiles/Drift.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `lab/power_profiles/Fusion.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `lab/power_profiles/Mass.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/power_profiles/Profile.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `lab/power_profiles/Transition.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `lab/power_residual/Cesaro.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/power_residual/Criterion.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `lab/power_residual/Envelope.lean` | 7 | 0 | yes | _not referenced by a CI driver_ |
| `lab/power_residual/Exact.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/power_residual/Forward.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/power_residual/Geometric.lean` | 1 | 0 | no | _not referenced by a CI driver_ |
| `lab/power_residual/Harmonic.lean` | 1 | 0 | yes | _not referenced by a CI driver_ |
| `lab/power_residual/Interval.lean` | 8 | 0 | yes | _not referenced by a CI driver_ |
| `lab/power_residual/Main.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/power_residual/MeanCriterion.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/power_residual/Oscillation.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/power_residual/Rigidity.lean` | 11 | 0 | yes | _not referenced by a CI driver_ |
| `lab/power_residual/Scaling.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/power_residual/Weighted.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/prefix_barrier/Balance.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/prefix_barrier/Barrier.lean` | 1 | 0 | no | _not referenced by a CI driver_ |
| `lab/prefix_barrier/Digits.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `lab/prefix_barrier/Geometry.lean` | 1 | 0 | no | _not referenced by a CI driver_ |
| `lab/prefix_barrier/Patterns.lean` | 17 | 0 | no | _not referenced by a CI driver_ |
| `lab/prefix_barrier/Rows.lean` | 0 | 0 | no | _not referenced by a CI driver_ |
| `lab/prefix_barrier/Transfer.lean` | 12 | 0 | no | _not referenced by a CI driver_ |
| `lab/prefix_profiles/Cluster.lean` | 3 | 0 | yes | _not referenced by a CI driver_ |
| `lab/prefix_profiles/Limit.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/prefix_profiles/Peak.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/prefix_profiles/Profile.lean` | 2 | 0 | yes | _not referenced by a CI driver_ |
| `lab/prefix_profiles/Roth.lean` | 2 | 0 | yes | _not referenced by a CI driver_ |
| `lab/prefix_profiles/Schedule.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `lab/prefix_profiles/Sharp.lean` | 5 | 0 | yes | _not referenced by a CI driver_ |
| `lab/prefix_profiles/Shifts.lean` | 9 | 0 | no | _not referenced by a CI driver_ |
| `lab/prefix_profiles/Thin.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/prefix_profiles/Uniform.lean` | 24 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_block_doubling/PrimeBlocks.lean` | 12 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/GapBudget.lean` | 4 | 0 | yes | _not referenced by a CI driver_ |
| `lab/prime_thresholds/GridForced.lean` | 1 | 0 | yes | _not referenced by a CI driver_ |
| `lab/prime_thresholds/GridLower.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/GridMain.lean` | 12 | 0 | yes | _not referenced by a CI driver_ |
| `lab/prime_thresholds/GridStep.lean` | 4 | 0 | yes | _not referenced by a CI driver_ |
| `lab/prime_thresholds/Lattice.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/LowerLCM.lean` | 2 | 0 | yes | _not referenced by a CI driver_ |
| `lab/prime_thresholds/NoCover.lean` | 5 | 0 | yes | _not referenced by a CI driver_ |
| `lab/prime_thresholds/ProjectedWitnesses.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/Propagation.lean` | 5 | 0 | yes | _not referenced by a CI driver_ |
| `lab/prime_thresholds/RunCost.lean` | 7 | 0 | yes | _not referenced by a CI driver_ |
| `lab/prime_thresholds/Window.lean` | 17 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/allprime/AllPrime.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/allprime/Bridge.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/allprime/Check13.lean` | 1 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/allprime/Check17.lean` | 1 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/allprime/Check19.lean` | 1 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/allprime/Check23.lean` | 1 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/allprime/Coloring.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/allprime/Fast.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/allprime/Packed.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/allprime/Universal.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/allprime/WordTrie.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/kernel11/Exact11.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/kernel11/Final11.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/kernel11/Mask11.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/kernel11/MaskRow0.lean` | 12 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/kernel11/MaskRow1.lean` | 11 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/kernel11/MaskRow10.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/kernel11/MaskRow2.lean` | 10 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/kernel11/MaskRow3.lean` | 9 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/kernel11/MaskRow4.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/kernel11/MaskRow5.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/kernel11/MaskRow6.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/kernel11/MaskRow7.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/kernel11/MaskRow8.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/kernel11/MaskRow9.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_thresholds/kernel11/Words11.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/prime_windows/PrimeWindows.lean` | 53 | 0 | no | _not referenced by a CI driver_ |
| `lab/profile_supplement/CommonGap.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/profile_supplement/Frequency.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/profile_supplement/Future.lean` | 10 | 0 | no | _not referenced by a CI driver_ |
| `lab/profile_supplement/Representation.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/renyi2_entanglement_groups/Renyi2EntanglementGroups.lean` | 29 | 0 | no | _not referenced by a CI driver_ |
| `lab/sa2_sparse_steps/Grid.lean` | 29 | 0 | no | _not referenced by a CI driver_ |
| `lab/sa2_sparse_steps/Rate.lean` | 10 | 0 | no | _not referenced by a CI driver_ |
| `lab/sa2_step_budget/StepBudget.lean` | 188 | 0 | no | _not referenced by a CI driver_ |
| `lab/sa3-angle14/AffineReductionSoundness.lean` | 28 | 0 | no | _not referenced by a CI driver_ |
| `lab/sa3-angle14/Angle14.lean` | 5 | 0 | no | .github/workflows/ci.yml (leanprover/lean4:v4.35.0) |
| `lab/sa3-angle14/RationalWindow.lean` | 7 | 0 | no | .github/workflows/ci.yml (leanprover/lean4:v4.35.0) |
| `lab/sa3-angle14/SubadditiveLimit.lean` | 7 | 0 | no | .github/workflows/ci.yml (leanprover/lean4:v4.35.0) |
| `lab/saturation_powers/Branch.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/saturation_powers/Center.lean` | 1 | 0 | no | _not referenced by a CI driver_ |
| `lab/saturation_powers/Compress.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/saturation_powers/Five.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/saturation_powers/PathBound.lean` | 19 | 0 | no | _not referenced by a CI driver_ |
| `lab/saturation_powers/Six.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_growth/Adjacent.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_growth/Growth.lean` | 40 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_growth/Mesh.lean` | 11 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_limits/Deliver.lean` | 4 | 0 | yes | _not referenced by a CI driver_ |
| `lab/scale_limits/Intervals.lean` | 1 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_limits/Limits.lean` | 16 | 0 | yes | _not referenced by a CI driver_ |
| `lab/scale_limits/Sharp.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_stability/Bound.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_stability/Bridge.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_stability/Decay.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_stability/Dyadic.lean` | 25 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_stability/Equivalence.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_stability/Extremal.lean` | 16 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_stability/Five.lean` | 17 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_stability/FiveAsymptotic.lean` | 13 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_stability/FiveTransfer.lean` | 11 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_stability/Inner.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_stability/Outer.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_stability/Packing.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_stability/Variation.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_windows/Bridge.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_windows/Curvature.lean` | 10 | 0 | yes | _not referenced by a CI driver_ |
| `lab/scale_windows/Fixed.lean` | 12 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_windows/Flexible.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_windows/GeneralCover.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_windows/Interface.lean` | 0 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_windows/Inverse.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_windows/Iteration.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_windows/Offset.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_windows/One.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_windows/PathBound.lean` | 19 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_windows/Prime.lean` | 14 | 0 | yes | _not referenced by a CI driver_ |
| `lab/scale_windows/Product.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_windows/Recurrence.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_windows/Six.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_windows/Slices.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_windows/Tensor.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_windows/Thin.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_windows/Twelve.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_windows/Two.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/scale_windows/Weight.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/sharp_copies/SharpCopies.lean` | 9 | 0 | yes | _not referenced by a CI driver_ |
| `lab/sharp_copies/Window.lean` | 3 | 0 | yes | _not referenced by a CI driver_ |
| `lab/short_blocks/Blocks.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/short_blocks/ExactLimit.lean` | 3 | 0 | yes | _not referenced by a CI driver_ |
| `lab/short_blocks/GapFamily.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/short_blocks/Growth.lean` | 40 | 0 | no | _not referenced by a CI driver_ |
| `lab/short_blocks/ShortBlocks.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/short_blocks/ShortDefect.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/short_blocks/ShortLimit.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/short_blocks/ShortPrefix.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `lab/short_blocks/ShortSphere.lean` | 7 | 0 | yes | _not referenced by a CI driver_ |
| `lab/short_blocks/ShortSum.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `lab/short_blocks/TailNat.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/sparse_formal/FormulaAudit.lean` | 9 | 0 | yes | grok-dossier/lean-ci/run_all.sh (leanprover/lean4:v4.33.1) |
| `lab/sparse_formal/LocalWindows.lean` | 4 | 0 | no | scripts/verify_frontier_lean.py (leanprover/lean4:v4.35.0) |
| `lab/sparse_formal/OneThreeDensity.lean` | 24 | 0 | no | scripts/verify_frontier_lean.py (leanprover/lean4:v4.35.0) |
| `lab/state_complexity/Probe.lean` | 47 | 0 | no | _not referenced by a CI driver_ |
| `lab/strict_cube/Capacity.lean` | 6 | 0 | yes | _not referenced by a CI driver_ |
| `lab/strict_cube/Rate.lean` | 3 | 0 | yes | _not referenced by a CI driver_ |
| `lab/strict_cube/SharpPlane.lean` | 5 | 0 | yes | _not referenced by a CI driver_ |
| `lab/strict_cube/StrictProduct.lean` | 10 | 0 | yes | _not referenced by a CI driver_ |
| `lab/strict_quarter/Audit.lean` | 1 | 0 | no | grok-dossier/lean-ci/run_all.sh (leanprover/lean4:v4.33.1) |
| `lab/strict_quarter/Barrier.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/strict_quarter/Burst.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `lab/strict_quarter/Cuts.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `lab/strict_quarter/Guard.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/strict_quarter/History.lean` | 8 | 0 | no | .github/workflows/ci.yml (leanprover/lean4:v4.35.0) |
| `lab/strict_quarter/Pair.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/strict_quarter/Record.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/strict_quarter/Select.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/strict_quarter/Shift.lean` | 20 | 0 | no | _not referenced by a CI driver_ |
| `lab/strict_quarter/Smooth.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/strict_quarter/State.lean` | 9 | 0 | no | _not referenced by a CI driver_ |
| `lab/strict_quarter/StrictQuarter.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/strict_quarter/Uniform.lean` | 24 | 0 | no | _not referenced by a CI driver_ |
| `lab/strict_quarter/Walk.lean` | 13 | 0 | no | _not referenced by a CI driver_ |
| `lab/stride_centers/Center.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/stride_centers/Down.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/stride_centers/Examples.lean` | 11 | 0 | no | _not referenced by a CI driver_ |
| `lab/stride_centers/Exposed.lean` | 12 | 0 | no | _not referenced by a CI driver_ |
| `lab/stride_centers/Leaf.lean` | 9 | 0 | no | _not referenced by a CI driver_ |
| `lab/stride_centers/Local.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/stride_centers/Maximal.lean` | 9 | 0 | no | _not referenced by a CI driver_ |
| `lab/stride_centers/Mixture.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/stride_centers/Prefix.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/stride_centers/Stride.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/stride_centers/Variance.lean` | 19 | 0 | no | _not referenced by a CI driver_ |
| `lab/stride_centers/Variation.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `lab/strip6/Strips.lean` | 3 | 0 | yes | _not referenced by a CI driver_ |
| `lab/subquarter_bridges/Erdos160Subquarter.lean` | 14 | 0 | no | _not referenced by a CI driver_ |
| `lab/subquarter_bridges/RankinK17Ghost16.lean` | 72 | 0 | no | _not referenced by a CI driver_ |
| `lab/three_part_splits/BlockSeven.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `lab/three_part_splits/Charge.lean` | 1 | 0 | yes | _not referenced by a CI driver_ |
| `lab/three_part_splits/Endpoint.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/three_part_splits/Gluing.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/three_part_splits/LogStep.lean` | 1 | 0 | yes | _not referenced by a CI driver_ |
| `lab/three_part_splits/Pair.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `lab/three_part_splits/Ratios.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/three_part_splits/SmallSide.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/three_part_splits/Three.lean` | 11 | 0 | no | _not referenced by a CI driver_ |
| `lab/three_questions/D2/Cyclic.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/three_questions/D2/Interlace.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `lab/three_questions/D2/Matching.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/three_questions/E1/PrimeBudget.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/three_questions/Sites212/Examples.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/three_questions/Sites212/Residues.lean` | 11 | 0 | no | _not referenced by a CI driver_ |
| `lab/three_questions/Sites365/TernarySplit.lean` | 12 | 0 | no | _not referenced by a CI driver_ |
| `lab/torus7/Collinear.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `lab/torus7/Constraints.lean` | 7 | 0 | yes | _not referenced by a CI driver_ |
| `lab/torus7/Grid.lean` | 211 | 0 | no | _not referenced by a CI driver_ |
| `lab/torus7/Lines.lean` | 5 | 0 | yes | _not referenced by a CI driver_ |
| `lab/torus7/Main.lean` | 2 | 0 | no | _not referenced by a CI driver_ |
| `lab/torus7/Plane.lean` | 13 | 0 | yes | _not referenced by a CI driver_ |
| `lab/torus7/Projection.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/torus7/Quotient.lean` | 6 | 0 | yes | _not referenced by a CI driver_ |
| `lab/torus7/Rigidity.lean` | 7 | 0 | no | _not referenced by a CI driver_ |
| `lab/torus7/Triangle.lean` | 1 | 0 | no | _not referenced by a CI driver_ |
| `lab/tower_envelope/Certificate.lean` | 17 | 0 | no | _not referenced by a CI driver_ |
| `lab/tower_envelope_record/Certificate.lean` | 19 | 0 | no | _not referenced by a CI driver_ |
| `lab/tower_envelope_record/IntegerTransfer.lean` | 44 | 0 | no | _not referenced by a CI driver_ |
| `lab/translated_gaps/Gap.lean` | 12 | 0 | no | _not referenced by a CI driver_ |
| `lab/translated_gaps/Threshold.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/translated_gaps/Window.lean` | 11 | 0 | no | _not referenced by a CI driver_ |
| `lab/triangle_criterion/Board.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `lab/triangle_criterion/Budget.lean` | 11 | 0 | no | _not referenced by a CI driver_ |
| `lab/triangle_criterion/Count.lean` | 5 | 0 | no | grok-dossier/lean-ci/check_statements.py (leanprover/lean4:v4.33.1) |
| `lab/triangle_criterion/Nine.lean` | 8 | 0 | no | _not referenced by a CI driver_ |
| `lab/triangle_criterion/Rectangle.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/triangle_criterion/Triangle.lean` | 32 | 0 | no | _not referenced by a CI driver_ |
| `lab/two_fibres/MatchingPair.lean` | 5 | 0 | no | _not referenced by a CI driver_ |
| `lab/two_fibres/TwoFibres.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/two_schedules/TwoSchedules.lean` | 10 | 0 | no | _not referenced by a CI driver_ |
| `lab/two_sided_tower/Comparison.lean` | 2 | 0 | yes | _not referenced by a CI driver_ |
| `lab/two_sided_tower/NormGrowth.lean` | 5 | 0 | yes | _not referenced by a CI driver_ |
| `lab/two_state_audit/TwoState.lean` | 4 | 0 | yes | _not referenced by a CI driver_ |
| `lab/uniform_doubling/Doubling.lean` | 29 | 0 | no | .github/workflows/ci.yml (leanprover/lean4:v4.35.0); grok-dossier/lean-ci/check_statements.py (leanprover/lean4:v4.33.1) |
| `lab/uniform_prefix/Attain.lean` | 1 | 0 | no | _not referenced by a CI driver_ |
| `lab/uniform_prefix/Blocks.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/uniform_prefix/Costs.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/uniform_prefix/Growth.lean` | 40 | 0 | no | _not referenced by a CI driver_ |
| `lab/uniform_prefix/Mesh.lean` | 11 | 0 | no | _not referenced by a CI driver_ |
| `lab/uniform_prefix/Obstruction.lean` | 12 | 0 | no | _not referenced by a CI driver_ |
| `lab/uniform_prefix/Sharp.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `lab/uniform_prefix/Tracking.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `lab/uniform_prefix/UniformPrefix.lean` | 3 | 0 | no | _not referenced by a CI driver_ |
| `lab/uniform_prefix_k4/UniformPrefixK4.lean` | 27 | 0 | no | _not referenced by a CI driver_ |
| `lab/uniform_variation/UniformVariation.lean` | 92 | 0 | no | _not referenced by a CI driver_ |
| `lab/upper_comparison/Ordering.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `lab/ut4_f2_nonabelian/UT4F2Exact.lean` | 24 | 0 | no | _not referenced by a CI driver_ |
| `neon4-dossier/upstream-proposal/FormalConjectures142Patch.lean` | 0 | 0 | no | grok-dossier/lean-ci/run_all.sh (leanprover/lean4:v4.33.1) |
| `opus-dossier/lean/Opus142Bridge.lean` | 16 | 0 | yes | grok-dossier/lean-ci/run_all.sh (leanprover/lean4:v4.33.1) |
| `opus-dossier/lean/Opus142Vacuity.lean` | 12 | 0 | yes | grok-dossier/lean-ci/run_all.sh (leanprover/lean4:v4.33.1) |
| `opus-dossier/lean/Opus142Variants.lean` | 2 | 0 | yes | grok-dossier/lean-ci/run_all.sh (leanprover/lean4:v4.33.1) |
| `opus-dossier/lean/TamperMustFail.lean` | 1 | 0 | yes | grok-dossier/lean-ci/run_all.sh (leanprover/lean4:v4.33.1) |
| `opus-dossier/sources/lean__ComparatorChallenges__ErdosReciprocal.lean` | 1 | 1 | yes | _not referenced by a CI driver_ |
| `opus-dossier/sources/openai_Progressions_Main.lean` | 0 | 0 | no | _not referenced by a CI driver_ |
| `opus-dossier/sources/openai_Results_Basic.lean` | 13 | 0 | yes | _not referenced by a CI driver_ |
| `opus-dossier/sources/openai_Results_Conclusions.lean` | 4 | 0 | no | _not referenced by a CI driver_ |
| `opus-dossier/sources/openai_Results_Reciprocal.lean` | 6 | 0 | no | _not referenced by a CI driver_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean` | 57 | 40 | yes | _not referenced by a CI driver_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches2.lean` | 13 | 5 | no | _not referenced by a CI driver_ |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LBTamper.lean` | 0 | 0 | no | _not referenced by a CI driver_ |

## Limits

- This is a **static lexical scan**, not a kernel run. Nothing here was elaborated, type-checked, or replayed by the Lean kernel.
- A file listed as clean (no `sorry`, no custom `axiom`, no `native_decide`) may still fail to compile. Absence of `sorry` is a necessary, not a sufficient, condition for a checked proof.
- A `sorry` that is not visible to this scan - for example one introduced by a macro, a `variable` elaboration, or a syntax extension Lean can only resolve by elaborating - would not be reported. The scan reads source text, not the elaborated term.
- Declaration counting is lexical: a `theorem` or `lemma` written at the start of a line is counted, and `example` statements are not counted as declarations. Macro-generated declarations are not counted.
- The enclosing declaration of a `sorry` is resolved with an indentation stack, so it is the innermost declaration open at that point. It is a good approximation, not a parse.
- Toolchain versions are read from each project's `lean-toolchain` file. They say which compiler the project pins, not which compiler was actually available when the recorded results were produced.
- Recorded axiom status is only what the repository already wrote down, in `*.log` / `*.txt` evidence files. A declaration with no recorded report is marked *not recorded*, which is not the same as *axiom-free*.
- A recorded axiom report is matched by **declaration name**, not by file. The same name can appear in more than one file with different proofs, so the report may describe a different file's version of that declaration. Each row names the evidence file it came from; check that file before relying on the report.

## Provenance

- Enumeration: every `.lean` file Git knows about (tracked, plus untracked-but-not-ignored), excluding `.lake` build output. 1560 files.
- Lexer: `scripts/lean_source.py::mask_noncode`, the same masking used by `scripts/lean_sorry_fence_audit.py`.
- Machine-readable twin of this document: `docs/LEAN_FENCE.tsv` (one row per `.lean` file).
