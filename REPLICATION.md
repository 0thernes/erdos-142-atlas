# Replication Protocol — Erdős #142 Atlas

The document a reviewer follows to reproduce every number in this repository from a clean
clone. It exists because the standard asks for it (B43) and because an atlas that cannot
be re-derived is a collection of claims.

## 0. Environment

- Python 3.12. The repo's own code is standard-library only, except the optional
  PyYAML, openpyxl and markdown used to render the white-paper pack.
- No network access is needed for the lab, the tests, table generation or the audit.
- The white-paper PDF additionally needs markdown and yaml; the audit needs pwsh
  (PowerShell 7) or bash.

## 1. Regenerate the registers

    python scripts/gen_tables.py

Writes FINDINGS.tsv, BOUND_ZOO.csv, ZONES.csv, PORTALS.csv. The generator is the source
of truth; the registers are outputs.

## 2. Run the lab

    python lab/analysis.py

Reads the cached per-cutoff records in lab/out/beta3_D*.json. Writes lab/out/results.json,
lab/out/beta3.csv and lab/out/summary.md. The failure records at cutoffs 19 and 20
preserve the Python diagnostics. See B052 for the independent result.

## 3. Run the tests

    python -m unittest discover -s lab/tests -v

Expected: all tests pass, including the registry-schema guard (class, label and status
whitelists) and the output-based regression tests over lab/out/.

## 4. Verify the pre-existing finite-range certificates

    cd erdos142-codex-computation && python -B finite_range.py verify
    cd erdos142-codex-computation && python -B constraint_cores.py verify

## 5. Verify the half-extension experiment

    python -B verify_halves.py

## 6. Independent cross-check (the MCode seat)

    python mcode-lab/probe/mcode_verify.py --all

This re-derives the bounded-difference densities with a different solver (a numpy tropical
max-cycle-mean with a potential certificate), cross-checks them against a HiGHS integer
program over the cyclic group, and re-checks every stored witness. It is the independent
oracle for the D-flow rows: if the two routes disagree, the row is wrong.

## 7. Rebuild the white-paper pack and the manifests

    python scripts/build_white_paper.py
    python scripts/make_standard_docs.py
    python scripts/make_manifest.py

## 8. Audit against the Build Standard

    pwsh scripts/Audit-Repo.ps1 -Path . -Json audit.json

Report only; it never edits a file and never blocks anything.

## Independent replication log

| Date | Who | What was replicated | Result | Notes |
|---|---|---|---|---|
| 2026-11-30 | MCode seat (independent solver, three routes) | 24 certificates, 13 + 19 frontier lists, 256 families, 69 r_k values, 48 brute-force comparisons | PASS, 0 conflicts | a different implementation, not a re-run |
| 2026-11-30 | Grok seat (DRAT/LRAT via drat-trim) | exact r_k for k = 3,4,5,6 up to N = 77, 67, 102, 80 | PASS | certificates external (arXiv 2606.04016) |
| 2026-11-30 | Neon4 seat (Rust solver + Rust verifier + C++ replay) | beta_3(D) = 8/27 for 19 ≤ D ≤ 26 | PASS | 14,273,328 vertices, 19,925,242 edges |

Open: an external replication by someone who did not build any of this. Until then the
atlas is internally cross-checked, not independently replicated.
