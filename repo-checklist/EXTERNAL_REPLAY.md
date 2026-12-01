# Independent checklist replay at b4fa3e9

Both Build Standard v1.2.0 PowerShell checkers examined the same clean, full-history checkout of `main` on Z:. The original standard came from the I: reference folder. Each process started in the audited checkout. The receipt records the Git revision, both checkers' and rule tables' SHA-256 digests, all 90 outcomes for each run, the item-level differences and the PowerShell version. [Audited revision](https://github.com/0thernes/erdos-142-atlas/tree/b4fa3e9d66973045a8cbb106c07eae2c22184331) · [Full receipt](EXTERNAL_REPLAY.json)

| Source of rules | Pass | Fail | Partial | Inapplicable | Unknown | Applicable core passes |
|---|---:|---:|---:|---:|---:|---:|
| Original I: standard | 68 | 1 | 0 | 21 | 0 | 30/30 |
| Vendored Z: standard | 69 | 0 | 0 | 21 | 0 | 30/30 |

The sole discrepancy is **A25, cross-platform CI**. The original rule recognizes only `windows-latest` or `macos-latest`. The workflow at the audited revision specifies `windows-2025` and `macos-15` alongside `ubuntu-24.04`. The vendored rule recognizes the versioned names. Both checkers count 12 passes from manual declarations. The 21 inapplicable results comprise 19 declared exclusions and two automatic decisions. Each judgment concerns the inspected commit. [CI matrix at the audited revision](https://github.com/0thernes/erdos-142-atlas/blob/b4fa3e9d66973045a8cbb106c07eae2c22184331/.github/workflows/ci.yml) · [Rule text and outcome details](EXTERNAL_REPLAY.json)

## Reproduction

Run the comparison script from the Z: working repository. Supply a separate clean checkout on `main` at the desired revision and an output directory on Z: outside that checkout. The original checker must sit beside its own rule table. Select a new output filename to retain an earlier receipt.

```powershell
python -B scripts/compare_checklist_sources.py `
    --repo $cleanCheckoutOnZ `
    --external-script 'I:/All GH Repos/Repo Checklist/repo-template/scripts/Audit-Repo.ps1' `
    --output $receiptPathOnZ
```
