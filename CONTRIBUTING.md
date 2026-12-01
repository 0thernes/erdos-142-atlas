# Contributing

## Workflow

- Commit and push **straight to main**. No pull requests, no feature branches.
- No required checks, no branch protection, no hooks that block a commit or push.
- CI is informational; a red run is a finding, not a barrier.
- Keep commits small and meaningful.

## Before you commit

1. Run `python scripts/gen_tables.py` if you changed a table.
2. Run `python lab/analysis.py` if you changed the lab.
3. Run `python -m unittest discover -s lab/tests -v`.
4. Add or update a `FINDINGS.tsv` row for every new finding.
5. Label every claim: verified, proof-checked, paper-only, computer-assisted, conjecture, speculation, reported, derived, unverified.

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

## License

By contributing, you agree that your contribution (code, text and data you author) is licensed under Apache-2.0, the licence of this repository (`LICENSE`, `NOTICE`).
