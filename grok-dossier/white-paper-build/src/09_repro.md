# Reproducibility

**Repository.** `github.com/0thernes/erdos-142-atlas`, branch `main`. This edition is tagged `v0.3.6`. The previous attested release (Astra, `RELEASE_AUDIT.md`, source commit `d671df9`) is tagged `v0.3.5`. `MANIFEST.sha256` and `MANIFEST.json` (`scripts/make_manifest.py`, which hashes the `HEAD` tree) give a digest for every tracked file.

**One command.** `just reproduce` runs the recipes `tables standard lab test verify halves crosscheck pack manifest`. Without `just`: `python scripts/gen_tables.py`, `python scripts/make_standard_docs.py`, `python -m unittest discover -s lab/tests`, then the verifiers below.

**Continuous integration** (informational by design: "a red run is a finding, not a barrier"). `.github/workflows/ci.yml` has these jobs. *lab*: regenerates the registers and checks the fixed point (`git diff --exit-code` on `FINDINGS.tsv`, `BOUND_ZOO.csv`, `ZONES.csv`, `PORTALS.csv`), runs the lab and the tests, re-verifies the prior certificates, the cutoff-28 enumeration, the all-length linear relaxation, the half-extension and the sparse-difference certificates, and verifies both sets of second-round SA certificates with `--require-below-half`. It also runs the Lean sorry/axiom fence audit, the novelty and citation-integrity checks, the MCode cross-check and the Build Standard audit. *cross-platform*: generates the tables and runs the tests on Ubuntu, Windows and macOS. *lean*: a Lean 4.35.0 kernel audit of `neon4-dossier` with a negative tamper test. Further jobs build the docs site and, on a `release` event, attest release hashes. `grok-novelty-gate.yml` fails on uncited novelty claims and replays the Grok $\beta_3$ ladder. `grok-lean-mathlib.yml` (optional) compiles the Mathlib-dependent Lean files unchanged against Lean 4.33.1 and the pinned formal-conjectures commit `72c0a46`.

**Verifier commands behind §6.**

| claim | command (repository root) | expected |
|---|---|---|
| second-round SA certificates (Table 5) | `python -B neon4-dossier/lab/verify_sa_round2_certs.py --require-below-half grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N*.json` | `VERIFIED` for every file (box re-run, 30 Nov) |
| $\beta_3$ ladder, $D\le38$ | `python -B grok-dossier/beta_ladder/verify.py` | agrees with `ladder.json` |
| $\beta_k$, $k\ge4$ | `python -B grok-dossier/beta_ladder/verify_k.py` | agrees with `k_ladder.json` |
| cutoff 39–51 | `lab/astra_prefix_crosscheck/check.cpp`, `layers39.cpp` (README there) | `cutoff39.tsv`, `receipt.tsv` |
| finite $r_k$ proofs | `just verify` (Codex `finite_range.py verify`, `constraint_cores.py verify`) | pass |
| 312 SAT proofs | Astra's replay (CHANGELOG, Unreleased; `docs/research/SCIENTIFIC_REVIEW.md:67`) | 312 hashes match; `drat-trim` accepts |
| Lean (Mathlib files) | `grok-dossier/lean-ci/run_all.sh` | 8 files compile; `TamperMustFail.lean` fails (`results_box_2026-11-30.txt`) |
| LC rows | `grok-dossier/tsotchke-lab/c/lc_scan2.sh` (calls `apfree_count`) | `results/c_lc_*.out` |

**What the repository alone cannot reproduce.** (i) The Eshkol and Moonlab runs need the Tsotchke toolchains (`grok-dossier/tsotchke-lab/README.md`). Their outputs are cross-checks, not primary evidence. (ii) The $L_2$ bounds rest on rationalised SDP solutions. The exact check can be re-run; the solver run is not bit-for-bit. (iii) The `drat-trim` → LRAT → `cake_lpr` chain (a formally verified checker) has **not** been run, so SAT acceptance rests on `drat-trim`, which is unverified C. (iv) The 8 quarantined `sorry`s in the Mathlib-dependent drafts are not discharged (`grok-dossier/lean-ci/README.md`).

**Box jobs at writing time (30 Nov 2026, about 10:50 PST).** The $N=26$ second-round SA certificate (started 09:30 PST) was still running and is not used. The top-coefficient counts for $N=83$ and $N=86$ finished during the release (both pass; Table 6). $N=85$ and $N=88$ were still running (3000 s time-outs) and are not used. A completed job will be recorded in `grok-dossier/tsotchke-lab/results/` and in the changelog. It will not be added to Table 5 or 6 without notice.
