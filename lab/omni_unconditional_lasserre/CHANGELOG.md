# Changelog

All notable changes to this repository are documented in this file.

## [1.0.0] - 2026-12-15
### Added
- Complete six-module unconditional Lean 4 formalization (`UnconditionalLasserre`): `Constants.lean`, `DominatingLaw.lean`, `CharacterAndOverlap.lean`, `LinearIndepToggle.lean`, `FourierExtraction.lean`, `MainBarrier.lean`, and `VerifyAxioms.lean`.
- Four machine-checked headline theorems: `unconditional_lasserre_finite_field`, `unconditional_lasserre_interval`, `unconditional_lasserre_capset_degree`, and `unconditional_lasserre_localizing`.
- Independent Python exact-rational / exhaustive oracle (`verify_lasserre_small.py`).
- Publication-ready 6-page AMS-LaTeX white paper (`paper/main.tex`, `paper/main.pdf`), visually inspected page-by-page with zero overfull hboxes.
- Build Standard v1.2.0 compliance documentation and SHA-256 checksum manifest (`CHECKSUMS.sha256`).
