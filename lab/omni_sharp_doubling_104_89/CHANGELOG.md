# Changelog

All notable changes to this repository are documented in this file.

## 1.0.1 · Correction of 17 December 2026

- Corrected two normalization errors in the printed vertex conditions. Added a stand-alone proof of the two counterexamples.
- Replaced the dependency on List.nodup_range with a direct induction. The original audit included Classical.choice in four of 19 reports. The revised set has 19 profile reports and six additional erratum reports, all using only propext and Quot.sound.
- Distinguished the comparison obstruction from the unresolved optimum and the actual interval ratio.
- Made both Python verification scripts exit with an error if any lift or cap test fails.

## [1.0.0] - 2026-12-15

### Added
- Zero-Mathlib Lean 4 (`v4.35.0`) formalization (`SharpDoublingBarrier/PeriodicPWL.lean`, `Barriers.lean`, `RothFiniteCert.lean`, `VerifyAxioms.lean`) with 19 initial dependency reports.
- Exact rational Python verification scripts (`verify_exact_104_89.py`, `verify_all_lean_conditions.py`) and finite branch-and-bound proof-tree generators (`gen_r3_trees.py`, `emit_roth_cert.py`).
- Publication-ready 5-page AMS-LaTeX white paper (`paper/main.tex`, `paper/main.pdf`) compiled via Tectonic with zero overfull hboxes and visually audited page-by-page.
- Build Standard v1.2.0 governance, claims ledger, fidelity audit, replication protocol, and SHA-256 manifest.
