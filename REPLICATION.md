# Replication protocol — Erdős #142 Atlas

The document a reviewer follows to reproduce every number, formal proof, certificate, and publication in this repository from a clean clone. It exists because Build Standard v1.2.0 asks for it (B43) and because an atlas that cannot be re-derived is only a collection of claims.

## 0. Environment

- **Python 3.12** (standard library for the lab, tests, and checkers; optional hash-locked `requirements.lock` for the 10-format academic pack and five-paper suite).
- **Lean 4.35.0** via `elan` (pinned in `lean/lean-toolchain` and `lab/neon_spectral_sos/lean/lean-toolchain`) for the zero-Mathlib proof suite (`126` default targets, `313` proved-tier files, `5,619` proved theorems across 4 Lake projects); **Lean 4.33.1** (pinned in `grok-dossier/lean-ci/lean-toolchain`) for the optional Mathlib wave suite.
- **No network access** is required for the lab, tests, table generation, Lean kernel checks (zero-Mathlib), or publication verification.
- The five-paper PDF build additionally uses Pandoc 3.2+, Tectonic (or XeLaTeX + BibTeX), and Graphviz `dot`; the Build Standard audit uses PowerShell (`pwsh`) or Bash.

## 1. Regenerate the registers

    python -B scripts/gen_tables.py
    python -B scripts/make_standard_docs.py --claims-and-data

Writes `FINDINGS.tsv` (669 rows), `BOUND_ZOO.csv` (181 rows), `ZONES.csv` (80 rows), `PORTALS.csv` (88 rows), `CLAIMS.md`, `data/MANIFEST.sha256`, `grok-dossier/OPEN_ISSUES_REGISTER.md`, and `docs/ERRATA.md`.

## 2. Run the lab and test suites (287 core unit tests across 7 suites; 301+ incl. script suites)

    python -B lab/analysis.py
    python -B -m unittest discover -s lab/tests -v
    python -B -m unittest discover -s lab/sat -v
    python -B -m unittest discover -s site -v

Expected: all unit tests pass, including registry-schema whitelists, prose lint gates, Lean-will fixed points, differential SAT/RUP/LRAT verifiers, four-pillar and chained-frontier verifiers, and site XML/HTML checks.

## 3. Verify Lean 4.35.0 proofs, axioms, and fence audit

    python -B scripts/lean_sorry_fence_audit.py
    cd lean && lake build && lake env lean -DwarningAsError=true VerifyFiniteAxioms.lean && lake env lean -DwarningAsError=true VerifyStaircaseAxioms.lean
    cd ../lab/neon_spectral_sos/lean && lake build && lake env lean -DwarningAsError=true VerifyAxioms.lean

Expected: `0` sorries, `0` custom axioms, `0` admits, `0` `native_decide`, `0` violations across `313` proved-tier files (`5,619` theorems); every audited theorem (`411 + 39`, `450` total) depends strictly on subsets of `[propext, Classical.choice, Quot.sound]`; negative tamper controls fail as required.

## 4. Verify finite-range, SAT/LRAT, and independent solver certificates

    python -B grok-dossier/certs/inventory.py --check
    python -B grok-dossier/lean-coverage/lean_coverage.py
    cd erdos142-codex-computation && python -B finite_range.py verify && python -B constraint_cores.py verify
    cd .. && python -B verify_halves.py
    python -B mcode-lab/probe/mcode_verify.py --all

The MCode verifier re-derives the bounded-difference densities with an independent tropical max-cycle-mean solver and cross-checks against a HiGHS integer program. `inventory.py --check` audits all 37 verified certificate rows, including the 312 `cake_lpr`, 110 Verified-LRAT, 345 pure-RUP LRAT, `Order64_Z8xZ8_LRAT`, and 30 `s_4` LRAT suites.

## 5. Verify publications, typography, and SHA-256 manifests

    python -B scripts/check_front_door.py
    python -B scripts/novelty_gate.py
    python -B scripts/repo_map.py --check
    python -B site/build_site.py --check
    python -B papers/suite/tools/lint_text.py --repo
    python -B papers/suite/tools/check_numbers.py
    python -B papers/suite/tools/check_constants.py
    python -B papers/suite/tools/verify_appendices.py --pdf
    python -B papers/suite/tools/verify_glyphs.py
    python -B scripts/verify_academic_pack.py . --strict-current --require-zip
    python -B scripts/make_manifest.py --check

## 6. Audit against Build Standard v1.2.0

    pwsh scripts/Audit-Repo.ps1 -Path . -Json .tmp/audit.json

Report only; never edits a file and never blocks a commit or push.

## Independent replication log

| Date | Who | What was replicated | Result | Notes |
|---|---|---|---|---|
| 2026-11-30 | MCode seat (independent solver, three routes) | 24 certificates, 13 + 19 frontier lists, 256 families, 69 $r_k$ values, 48 brute-force comparisons | PASS, 0 conflicts | independent implementation, not a re-run |
| 2026-11-30 | Grok seat (DRAT/LRAT via `drat-trim` + `cake_lpr`) | exact $r_k$ for $k \in \{3,4,5,6\}$ up to $N = 77, 67, 102, 80$ (312 UNSAT proofs) | PASS | `cake_lpr` VERIFIED UNSAT 312/312 |
| 2026-11-30 | Neon4 seat (Rust solver + Rust verifier + Astra C++ replay) | $\beta_3(D) = 8/27$ for $19 \le D \le 26$ | PASS | 14,273,328 vertices, 19,925,242 edges |
| 2026-12-01 | Astra + Grok replay (`replay-2026-12-01/`) | all 312 finite interval SAT proofs + 26 cyclic proofs + 326 lower witnesses | PASS | exact LRAT digest match |
| 2026-12-02 | Multi-language & 5/6-kernel Lean (`v0.14`–`v0.19`) | $\beta_3(52\text{--}84)$ (ASM/Rust/Zig), $\beta_4(27\text{--}34)$ (Rust/Go), $\beta_6(7\text{--}10)$ (ASM/C++20/Rust/Zig), $H_5 = 42$ (Rust/Go), dual exact `Q6 = 6/13` (`SA2ExactLimit` + `SA2ExactSixThirteenths`), `RookFolnerSA`, `Lasserre3CyclicSOS`, 18-module `lab/neon_spectral_sos/`, `PrimeBaseSaturation`, 11/11 order-64 Lean + 345 pure-RUP LRAT, 5-group Order-64 Commutator Staircase (`36,36,36,34,32` + `Q_8 × Q_8 = 28`), Avoider–Enforcer parity oscillations (Zig/C++20/Lean), exact `s_4(1..46)` (Zig/30 LRAT/Lean), 51-group order-32 Zig/Lean atlas, $N = 87\text{--}100$ & $N = 104$ (C++20/Zig/Rust) | PASS, 0 conflicts | 5/6 independent Lean kernels + multi-language checkers |

**Open:** external replication and line-by-line review by an independent human mathematician outside this repository. Until then, the atlas is internally cross-checked and machine-verified, not externally peer-reviewed.
