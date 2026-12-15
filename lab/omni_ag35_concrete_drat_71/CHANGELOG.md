# Changelog

All notable changes to this repository are documented in this file.

## [1.0.0] - 2026-12-15
### Added
- Zero-Mathlib Lean 4 library `ConcreteAG35` (`Affine2D.lean`, `Affine3D.lean`, `VerifyAxioms.lean`) proving `ag25_blocker_ge_9`, `ag35_B53_forced_large_plane`, `ag35_B53_canonical_split`, and `ag35_B54_forced_large_plane` directly on concrete `Fin 5²` and `Fin 5³`.
- Complete 2,759/2,759 `drat-trim` UNSAT certification of `|B| = 53` (`b53_drat_certification_receipt.json`, `1,485,349,746` verified DRAT steps, master SHA-256 `b79ee0025824793115a5a661015a2ef8c067ba57c6e08d2157b393e18cfb68e1`).
- Independent replay receipt for 25/25 archived ASCII `.cnf`/`.drat` specimens (`drat_specimens_replay_receipt.json`).
- 5-page publication-ready AMS-LaTeX white paper (`paper/main.tex`, `paper/main.pdf`), visually audited page-by-page.
- Build Standard v1.2.0 compliance suite and SHA-256 checksum manifest (`CHECKSUMS.sha256`).
