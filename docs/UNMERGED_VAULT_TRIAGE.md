# Local Multi-Drive Unmerged Vault Triage & Rescue Ledger (`v0.27.0`)

**Date:** 2026-12-15  
**Scope:** Forensic resolution of unmerged vault works `U1`–`U12` identified in the 2026-12-14 local multi-drive audit.

| ID | Source | Disposition in Atlas `v0.27.0` | Verification / Quarantine Status |
|---|---|---|---|
| **U1** | `Standalone_Manuscripts_and_TeX/UpperBounds-2026-12-12/` (`Expansion.tex` $3/17$ draft) | **Quarantined outside proved tier** (`F-CON-03`) | Hostile line-by-line audit (lines 1–705) completed; arithmetic slip at line 563 (`2^{-14}s → 2^{-13}s`) patched in draft and `Referee.md` updated to match `2^{-29}`. Remains strictly **unrefereed private draft** (probabilistic, Bohr, and Fourier local-spectrum steps are prose-only outside Lean). |
| **U2** | `03_Dyadic_Blocks_and_Prefix/Endpoint142/` | **Rescued** to `lab/endpoint_saturation_k45/` | Zero-Mathlib Lean 4.35.0 (`Endpoint142.lean`, 898 lines, 0 `sorry`) + `Endpoint142.pdf` + `verify.py` proving $s_4(N) < \frac{3}{2} N^{\log_5 3}$ and $s_5(N) < \frac{3}{2} N^{\log_{45} 20}$ for all $N \ge 1$. |
| **U3** | `research/joint-frontier-v3/` | **Rescued** to `lab/joint_frontier_v3/` | Zero-Mathlib Lean 4.35.0 (`Radix.lean`, `Higher.lean`, `LogTransfer.lean`, `Twelve.lean`, 2,050 lines, 0 `sorry`) + `main.pdf` + `verify_digits.py` (PASS) + `SHA256SUMS.ots` + `SWHIDS.txt`. |
| **U4** | `archive/local-10d9b27c-pre-sync` (`lab/midpoint_potentials/`) | **Verified byte-identical on `main`** | All 21 files in `lab/midpoint_potentials/`, `.github/workflows/midpoint-potentials.yml`, and `seats/codex-one-sided.tsv` confirmed present and identical on `main`. |
| **U5** | `origin/research/torus-seven-strips-59c6f4067` (`lab/strip6/`) | **Verified byte-identical on `main`** | All 11 files in `lab/strip6/` and `docs/TORUS_REPLAY.md` confirmed present and identical on `main`. |
| **U6** | `dossier` `archive/local-59af3efa-pre-sync` | **Rescued into `erdos-142-frontier-dossier` `main`** | `notes/ONE_SIDED_POTENTIALS.md` confirmed present; 3 missing cross-link sections merged into `notes/BEHREND_4C.md`, `notes/REMARK67.md`, and `lab/issue6_review/README.md`. |
| **U7** | `04_Round3_SparseSteps_and_SA/Erdos142-SA/` | **Rescued** to `lab/erdos142_sa_suite/` | 4 zero-Mathlib Lean 4.35.0 files (3,715 lines, 0 `sorry`), 3 LaTeX drafts, and 10 Node verifiers rescued cleanly. |
| **U8** | `05_Frontier_Scales_and_Probes/unknown142-analytic/` | **Verified merged into `lab/period_transfer/`** | Core 5 files (`PeriodTransfer.lean`, `PeriodTransfer.tex`, `checks.py`, `proof.log`, `README.md`) hash-matched identically in `lab/period_transfer/`. |
| **U9** | `Coordination_Notes/NotchReview142.md` ($\beta = 1/10$ note) | **Superseded & upgraded to Breakthrough Suite 2 (`lab/planar_notch_obstruction/`)** | Generalized from single point $\beta = 1/10$ to the entire continuous parameter interval $\beta \in (1/12, 1/8]$ and fully formalized in Lean 4.37.0-rc1 + Mathlib (directly over Mathlib $\mathbb{R}^2$ and 2D Lebesgue outer measure) + AMS-LaTeX white paper. |
