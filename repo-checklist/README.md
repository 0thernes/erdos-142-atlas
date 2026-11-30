# Repository checklist (canonical, Z: drive)

This folder is the **canonical** copy of the Build Standard audit for the Erdős #142
atlas. The canonical repository is:

`Z:\[Vibe Coded (AI)]\OpenCode & Abliterated Heretic Uncensored\Erdos 142`

The `white-paper/` folder is also canonical here in Z:; `I:\White Papers` is only a
read-only mirror, never a build location.

## Current audit

## Build Standard v1.2.0 audit

Structure **100.0%** · Completion **100.0%** · Core complete **100.0%** · pass 69, partial 0, fail 0, n/a 21, unknown 0

**Final tally:** 69 pass, 21 not-applicable, 0 partial, 0 fail (90 items).

## Files

| File | What it is |
|---|---|
| `BUILD_STANDARD.md` | the vendored Build Standard v1.2.0 (CC BY 4.0) |
| `audit-checks.tsv` | the 90-item machine-check table |
| `CHECKLIST.tsv` | this repo's status for every item, generated from `repo.yaml` |
| `AUDIT.md` | the audit narrative, fixes, and evidence |

## Commands

```powershell
python scripts/audit_build_standard.py
python -m unittest discover -s lab/tests -v
python scripts/novelty_gate.py
```

The audit is report-only; it never gates a commit or push.
