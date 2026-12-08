# Paper 15: Decoupled Multi-Species Slope-Tilted Reducible Towers, Sub-Krawtchouk Full-Localizing Lasserre Barriers, and Exact Progression-Free Frontiers

- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
- **License:** Apache-2.0 (referenced OEIS sequences retain CC BY-SA 4.0)
- **Epistemic Status:** Pure-mathematics preprint; not peer reviewed; no minted DOI. **Erdős Problem #142 remains open.**
- **Scope Isolation:** Pure mathematics and multi-kernel Lean 4.35.0 / native-language verification only; exploratory quantum/QRNG diagnostics are strictly quarantined in `lab/v023_multispecies_chain/` and excluded from this manuscript.

## Build & Verification

```powershell
python scripts/build_journal_paper.py papers/journal/paper15-multispecies-towers-and-subkrawtchouk-sos Donahue_2026_multispecies_towers_and_subkrawtchouk_sos
python -B -m unittest lab/tests/test_journal_papers.py lab/tests/test_v023_multispecies_chain.py -v
```

## Primary Lean 4.35.0 Artifacts (`53/53` Standard-Axiom Theorems, 6/6 Kernels)

- `lean/MultiSpeciesCertData.lean`, `lean/MultiSpeciesReducibleTower.lean` — 3-species decoupled tilted tower `(B_d, G_d, F_d)` (`0.559472 <= r_inf <= 0.559714`, `c = 0.559472`, `C < 2.58900`, `C' < 2.15549` conditional on the unformalized transfer, unrefereed)
- `lean/SubKrawtchoukCapAndH3Loc.lean` — `L_2^{loc+}(Cap(F_3^n)) >= 3^{n-1}` and `L_2^{loc+}(H_3(N)) >= N/10`
- `lean/SubKrawtchoukUniversalLoc.lean` — universal all-order `L_t^{loc+}(E)` for every `t >= 2`, `k >= t + 2` (`L_3^{loc+}(H_5)`, `L_4^{loc+}(H_6)`, `L_5^{loc+}(H_7)`)
- `lean/SubKrawtchoukH4Loc.lean` — critical-diagonal degree-6 `L_3^{loc+}(H_4(N)) >= N/17`
- `lean/FrontierV023Cert.lean` — universal prime-square collapse, unconditional `beta_9(1..2) = 8/9` and `beta_9(3..6) = 6/7` (`cert146K9D3`), period-27 `beta_9(7..8) >= 22/27`, and composite `beta_8(10) >= 43/56`
- `lean/VerifyV023UnifiedAxioms.lean` & standalone zero-import `lean/palomar_multispecies_chain/`
