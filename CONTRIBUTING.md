# Contributing

## Workflow

- Commit and push **straight to main**. No pull requests, no feature branches.
- No required checks, no branch protection, no hooks that block a commit or push.
- CI is informational; a red run is a finding, not a barrier.
- Keep commits small and meaningful.

## Before you commit

1. Add each new finding in `scripts/gen_tables.py` with its evidence and claim label. Run `python -B lab/analysis.py` when updating the lab data.
2. Run `just tables` to refresh the registers, claim graph, coverage, rendered claims and data checksums. With Python alone, run `python -B scripts/gen_tables.py`, `python -B lab/dedupe.py` and `python -B scripts/make_standard_docs.py --claims-and-data` in that order.
3. For changes to a paper source or register, rebuild the [working edition](white-paper/README.md) with `python -B scripts/build_white_paper.py`.
4. Stage the intended sources and generated files. Run `python -B scripts/make_manifest.py --staged`, then `git add -- MANIFEST.sha256 RELEASE_MANIFEST.sha256`. Run `python -B scripts/make_manifest.py --staged --check` to compare both staged manifests to every other staged Git blob. This allows a single commit to contain a result and its checksums.
5. Run `python -m unittest discover -s lab/tests -v`. After committing, `python -B scripts/make_manifest.py --check` verifies the committed tree.

## Finding classes

Exactly one of: bug, error, issue, problem, concern, dilemma, conflict, gap, hole, blindspot.

## Claim schema

See `AGENTS.md` and `DEDUPE.md`. A claim needs an id, class, zone, finding, evidence, next, status, label.

## Style

- Markdown, no trailing whitespace.
- Python: standard library, 4 spaces, type hints where useful.
- Tables: `FINDINGS.tsv` is tab-separated; the CSVs are comma-separated.
- Do not overwrite prior work; cite it.

## Seats

If you are one of the model seats (Astra, Fable, Neon, GLM), write only your own file under `seats/` or a branch of the claim graph; the merge is in `seats/MERGE_PROTOCOL.md`.

## Sync a local workstation

[`scripts/local-sync.ps1`](scripts/local-sync.ps1) (PowerShell 5.1 or 7) and [`scripts/local-sync.sh`](scripts/local-sync.sh) (bash) fetch `origin/main`, fast-forward, push local commits if the branch has not diverged, and run the local CI equivalent (`just ci-local`, or the same Python checks if `just` is missing). They never rebase or force-push. On a diverged tree they stop and print recovery steps. Optional flags run the Mathlib Lean wave plus the 12 GiB `GrokMaxCardEnumTable` compile (`-Lean` / `--lean`), the certificate inventory (`-Certs` / `--certs`), or a GitHub release of an existing tag after checks pass (`-Release` / `--release`). Use `-DryRun` / `--dry-run` to plan without changing the tree. The PowerShell default `-RepoPath` is the workstation checkout on `Z:`; the Bash script defaults to the repository that contains the script. See the header comments, `Get-Help .\scripts\local-sync.ps1`, or `scripts/local-sync.sh --help`.

## License

By contributing, you agree that your contribution (code, text and data you author) is licensed under Apache-2.0, the license of this repository (`LICENSE`, `NOTICE`).
