# Roadmap

**[Atlas v0.25.0](docs/RELEASE_v0.25.0.md) · 12 December 2026.** See the [review of items 8–28](lab/scale_windows/AUDIT.md), [findings](FINDINGS.tsv), [bounds](BOUND_ZOO.csv) and [changelog](CHANGELOG.md) for current evidence. The checklist below records the 7 December 2026 snapshot.

## Now

- [x] Correct the frontier to Raghavan 1/6; archive the 1/9 snapshot.
- [x] Build the findings register (154 rows in v0.1; the live count is printed by `scripts/gen_tables.py`).
- [x] Build the bound zoo, 80 lenses and the portals (42 bounds and 60 portals in v0.1; live counts are printed by `scripts/gen_tables.py`).
- [x] Run the lab: exact values, defect, β_3(D), dedupe 54/202 (β_3(D) now through D=18 in `lab/out/beta3.csv`).
- [x] Write the Lean vacuity audit and the `3≤k` patch proposal.
- [x] Add the seats and merge protocol.
- [x] Register the Elsholtz–Roth lower bound (arXiv:2611.40206v1, reported) and the Yang counting application (arXiv:2611.39808v1, reported): BOUND_ZOO ERB01–ERB04, YAB01.

## Next

- [x] Extend β_3(D) to D=14..20 (P1). Now exact through **`D=84`** (`14/65`, `14/69`, `1/5`; `Cutoff69Plateau.lean`), plus `β_4(1..34)`, `β_5(1..24)` (`[5/9,11/19]` at `25..26`), and [`β_6(1..11)`](lab/dflow17/README.md) (`118` additional exact entries beyond Raff–Zeilberger 2009).
- [ ] Test slow variation β(2D)/β(D) (P2). Ratios are tabulated in `lab/out/results.json` (`slow_variation`) and `seats/astra-cutoff-doubling.md`; no theorem.
- [ ] Audit Raghavan/Kıral constants (P9).
- [ ] Submit the Lean `3≤k` fix (P10). Patch drafted in `neon4-dossier/upstream-proposal/`; not yet merged upstream.
- [x] Implement `lab/dedupe.py` and run it on the findings register (P14).
- [x] Compute `I_3(N)` for N≤30 and test the entropy ratio (P4). Full `I_3(N)` extended to `N=52` (`1,278,115,032`), top-tail counts triple-verified through `N=100` (closing `OI24`), plus quadruple-corroborated new log-concavity failure at `N=104` (`ρ = 0.937430`).
- [ ] Replay or referee-check the Elsholtz–Roth constant (their ancillary programs are exact-integer C; see `docs/research/AUDIT_20261201_laneE.md`).

## Later

- [x] Lasserre level-2/3 and higher-order half-plane (P7). **Q6 CLOSED EXACT: `lim UFull(N)/N = 6/13`** (`SA2ExactLimit.lean` + `SA2ExactSixThirteenths.lean`), exact all-`k` `SA_1`, **Rook-Placement SA law** (`RookFolnerSA.lean`, `RookFolnerExactExt.lean`, `SA2UniversalAndK11Exact.lean`: unbroken exact `SA_2(H_3..H_12)` including `SA_2(H_11)=910/1021` plus world-record `SA_2(H_14)=2041/2224`, universal all-`k` non-symmetric `SA_2(K_{k+2}^{(k)})/(k+2) = R(k,2)` & infinite prime-cyclic `H_k(Z/(k+2)Z)` family, `SA_3(H_3) ≤ 188/487 < 2/5`), **Q7 COMPLETE CLOSED HALF-PLANE LASSERRE LINEAR BLINDNESS & SUB-DIAGONAL CAP-SET $\Omega(N^{3/4}) > N^{2/3}$** (`Lasserre2LinearBarrier.lean`, `HigherOrderLasserreBarrier.lean`, `CriticalLasserreLinearBarrier.lean`, `Lasserre3CapSetBarrier.lean` + Palomar packages: unconditional `L_r^+(H_k(N)) = Ω_{r,k}(N)` for EVERY `r ≥ 1, k ≥ max(3, r+1)`, and unconditional all-`n` `L_3^+(H_3(F_3^n)) ≥ (1/698) N^{3/4}` [`≥ (1/13) N^{3/4}` & `> N^{2/3}` for all `n ≥ 28`]), **strict `L_3^+(Z_13) < L_2^+(Z_13)`** (`Lasserre3CyclicSOS.lean`), and cyclic `p=5..41` gap; lifting `L_3(H_3(N))` above `N^{2/3}` or `L_3(H_3(F_3^n))` past Ellenberg–Gijswijt `2.756^n` remains open.
- [ ] Half-extension table beyond 50 cases (P5).
- [ ] Saturation minimum for N≤100 (P6). Exact `s_3(1..65)` (Safe Rust) and `s_4(1..46)` (Zig 0.17.0 + `30/30` CaDiCaL LRAT + LeanLRAT `s_4(1..22)` in `SaturationK4Exact.lean`); Lean proves `√(2N/3) ≤ s_3(N) ≤ 2√N`, prime-base `p=k+1` lifting and first infinite sub-`N^{4/5}` `k=5` bound **`s_5(43^t) ≤ 20^t ≈ N^{0.796483}`** (`PrimeBaseSaturation.lean`), and super-`√N` separation `s_k(N)/√N → ∞` (`∀ k ≥ 4`, `SaturationEnergyGap.lean`).
- [ ] Countermodel formalization (P8).
- [x] Constant search below 2.220 (P12). Met externally: 555tery 2.219010 (kernel-checked), Elsholtz–Roth < 2.17035 (reported). The open target is below 2.17035.
- [ ] Belief market with four seats and experts (P13).
- [x] Full PDF/HTML pack with manifests: `white-paper/` (10-format v0.23.0 academic pack, A24 `≤ 5 MiB`), `papers/suite/` (5-volume Edition 11.0 PDFs), and 13 single-topic journal manuscripts in `papers/journal/`, built and verified with `scripts/build_white_paper.py`, `papers/suite/build.py`, and `lab/tests/test_journal_papers.py`.

## Not planned

- A claimed asymptotic formula. The problem is open.
- A peer-reviewed publication. This is a working atlas.
- A dependency-heavy stack. The lab is standard library only.
- PRs and feature branches. Work goes straight to main.
