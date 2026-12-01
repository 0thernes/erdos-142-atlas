# Roadmap

*Status refreshed 2026-12-01 (Lane E audit). The original v0.1 checklist is kept below as history; each item now carries its outcome. Live state is in `FINDINGS.tsv`, `BOUND_ZOO.csv` and `CHANGELOG.md`.*

## Now

- [x] Correct the frontier to Raghavan 1/6; archive the 1/9 snapshot.
- [x] Build the findings register (154 rows in v0.1; the live count is printed by `scripts/gen_tables.py`).
- [x] Build the bound zoo, 80 lenses and the portals (42 bounds and 60 portals in v0.1; live counts are printed by `scripts/gen_tables.py`).
- [x] Run the lab: exact values, defect, β_3(D), dedupe 54/202 (β_3(D) now through D=18 in `lab/out/beta3.csv`).
- [x] Write the Lean vacuity audit and the `3≤k` patch proposal.
- [x] Add the seats and merge protocol.
- [x] Register the Elsholtz–Roth lower bound (arXiv:2611.40206v1, reported) and the Yang counting application (arXiv:2611.39808v1, reported): BOUND_ZOO ERB01–ERB04, YAB01.

## Next

- [x] Extend β_3(D) to D=14..20 (P1). Done through the cutoff ladder; see `lab/out/beta3.csv` and the cutoff certificates listed in `AGENTS.md`.
- [ ] Test slow variation β(2D)/β(D) (P2). Ratios are tabulated in `lab/out/results.json` (`slow_variation`); no theorem.
- [ ] Audit Raghavan/Kıral constants (P9).
- [ ] Submit the Lean `3≤k` fix (P10).
- [x] Implement `lab/dedupe.py` and run it on the findings register (P14).
- [x] Compute `I_3(N)` for N≤30 and test the entropy ratio (P4). `lab/out/entropy.json` reaches N=32; the ratio `log₂ I_3/r_3` is 1.60–1.78 at N=20..32.
- [ ] Replay or referee-check the Elsholtz–Roth constant (their ancillary programs are exact-integer C; see `docs/research/AUDIT_20261201_laneE.md`).

## Later

- [ ] Lasserre level-2/3 for N≤20 (P7).
- [ ] Half-extension table beyond 50 cases (P5).
- [ ] Saturation minimum for N≤100 (P6).
- [ ] Countermodel formalisation (P8).
- [x] Constant search below 2.220 (P12). Met externally: 555tery 2.219010 (kernel-checked), Elsholtz–Roth < 2.17035 (reported). The open target is below 2.17035.
- [ ] Belief market with four seats and experts (P13).
- [x] Full PDF/HTML pack with manifests: `white-paper/`, built by `scripts/build_white_paper.py`.

## Not planned

- A claimed asymptotic formula. The problem is open.
- A peer-reviewed publication. This is a working atlas.
- A dependency-heavy stack. The lab is standard library only.
- PRs and feature branches. Work goes straight to main.
