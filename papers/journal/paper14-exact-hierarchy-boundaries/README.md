# Paper 14 — Universal All-Order Rook-Duality, Sub-Critical Localizing Lasserre Barriers Beyond $k = 2t$, and Exact Closure of the Order-2 Threshold $N_0 = 50$

- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
- **License:** Apache-2.0 (referenced OEIS sequences retain CC BY-SA 4.0)
- **Epistemic Status:** Preprint; not peer reviewed; no minted DOI. **Erdős Problem #142 remains open.**
- **Pure-Math Scope:** Pure-mathematics algebraic, combinatorial, and formal-proof exposition; completely isolated from exploratory laboratory probes.

## Build & Verification

```powershell
python -B scripts/build_journal_paper.py papers/journal/paper14-exact-hierarchy-boundaries Donahue_2026_exact_hierarchy_boundaries
python -B -m unittest lab/tests/test_journal_papers.py lab/tests/test_hierarchy_boundaries.py -v
```

## Primary Artifacts
- **Lean 4.35.0 modules (40 audited headline theorems in `lean/VerifyHierarchyBoundariesAxioms.lean`):**
  - `lean/UniversalRookDualityAllR.lean`
  - `lean/Lasserre2LocalizingCapSet.lean`
  - `lean/Lasserre2LocalizingH3.lean`
  - `lean/Lasserre3LocalizingH4.lean`
  - `lean/Q8ExactThresholdCert.lean`
- **Lossless exact-integer Q8 certificates (`1 ≤ N ≤ 50`, `N_0 = 50`):** `lab/hierarchy_boundaries/receipts/q8_n{12,19,23,25,29,31,35,39,40,49}_sos_dual.bin.xz` and `q8_n50_primal_pd.bin.xz`
- **Multi-language independent verifiers & receipts:** `lab/hierarchy_boundaries/` (ISO C11 + x86-64 inline ASM, Safe Rust `#![forbid(unsafe_code)]`, Zig `-OReleaseSafe`, ISO C++20/BMI2, Compiled Eshkol v1.3.6-evolve LLVM AD)
