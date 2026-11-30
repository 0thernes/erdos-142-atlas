# Examples

Small, runnable entry points. Every command runs from the repository root with Python 3.12 and the standard library unless noted.

| What | Command | Output |
|---|---|---|
| Regenerate the lab outputs | `python lab/analysis.py` | `lab/out/` |
| Run the regression tests | `python -m unittest discover -s lab/tests` | test report |
| Regenerate the registers (fixed point) | `python scripts/gen_tables.py && git diff --exit-code` | no diff |
| Prior-art gate | `python scripts/novelty_gate.py` | pass/fail per flagged row |
| Build Standard audit | `bash scripts/audit-repo.sh` (or `pwsh scripts/Audit-Repo.ps1`) | per-item table |
| Open issues register and errata | `python grok-dossier/tools/make_open_issues.py --check` | no stale file |
| Check the Grok dossier hashes | `cd grok-dossier && sha256sum -c MANIFEST.sha256` | all OK |
| Full reproduction | `just reproduce` | everything above |

The worked research examples live with their evidence: for instance `lab/astra_prefix_crosscheck/cutoff39.md` (a bounded-difference density proof with replay) and `grok-dossier/tsotchke-lab/` (independent recounts with their logs).
