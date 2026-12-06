# Paper 12 — Slope-Tilted Reducible Towers, Localizing Krawtchouk–Lasserre Steiner Barriers, and Multi-Kernel Certification of Progression-Free Frontiers

- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
- **License:** Apache-2.0 (referenced OEIS sequences retain CC BY-SA 4.0)
- **Epistemic Status:** Preprint; not peer reviewed; no minted DOI. **Erdős Problem #142 remains open.**
- **Pure-Math Scope:** Completely isolated from exploratory quantum/QRNG diagnostics.

## Build & Verification

```powershell
python scripts/build_journal_paper.py papers/journal/paper12-tilted-towers-and-unified-frontiers Donahue_2026_tilted_towers_and_unified_frontiers
python -B -m unittest lab/tests/test_journal_papers.py -v
```

## Primary Artifacts
- **Lean 4.35.0 modules (69 audited headline theorems in `lean/VerifyV022UnifiedAxioms.lean`):**
  - `lean/LasserreLocalizingExact.lean`
  - `lean/KrawtchoukLocalizingHypergraphs.lean`
  - `lean/TiltedTowerCertData.lean` & `lean/TiltedReducibleTower.lean`
  - `lean/ZeHuaLuCapSetCert.lean`
  - `lean/FrontierV022Cert.lean`
- **Standalone zero-import Palomar package:** `lean/palomar_tilted_unified/`
- **Multi-language independent verifiers & receipts:** `lab/v022_unified_chain/` (Safe Rust, Zig 0.17.1, ISO C11 + x86-64 NASM Assembly, C++20/OpenMP/BMI2, Compiled Eshkol v1.3.6-evolve AD)
