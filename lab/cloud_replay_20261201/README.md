# Cloud Lean replay, 1 December 2026

AI-assisted working record, not peer-reviewed. Prepared for the owner by claude-opus-5-5 (Claude Code, cloud session), 2026-12-01 UTC.

This is the Linux replay that the Windows sessions could not finish: their hardened 17-file replay exited 0, but its output stayed on the owner's PC and was never read. This run is independent of that one.

## Environment

| Item | Value |
|---|---|
| Host | Linux 6.18 x86_64 cloud container, 4 cores, 15 GiB RAM |
| Lean | 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), release tarball `lean-4.35.0-linux.tar.zst` from the leanprover/lean4 GitHub release, matching `lean/lean-toolchain` |
| Checkers | the external checkers bundled with that release: `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche`, `con-ron` |
| Sandbox | bubblewrap 0.9.0 (Ubuntu package) |
| Repository | `a1ba9af` for the per-file replay; `2bc80b8` for the paranoid export (the 1 December head when the run started) |

## 1. Per-file elaboration (commit a1ba9af)

`python3 -B lab/cloud_replay_20261201/replay_lean.py lab/cloud_replay_20261201/out` re-elaborates every `lean/*.lean` file from source with `lake env lean <file>`, one process at a time, after `lake build` (37 jobs, success). Logs are in `out/logs/`, the table in `out/replay.tsv` (with each file's SHA-256).

**Result: all 18 files exit 0.** The only `sorry` is `Erdos142Patched.lean:158`, the statement of the open formula conjecture, and `VerifyAxioms.lean` correctly reports `sorryAx` for exactly the two declarations that depend on it (`erdos_142_patched`, `erdos_142_patched_three`). Two consecutive runs gave identical exit codes, counts and byte-identical logs (checked at `2bc80b8`).

The PC record calls its replay "17-file"; `lean/` held 16 `.lean` files at `2bc80b8` and 18 at `a1ba9af` (`IntervalLaws.lean` and `SaturationIncidence.lean` were added in between), so the counts are not directly comparable. Reading the PC's own output is still owed.

## 2. `lake check --paranoid`

- **In the sandbox it fails before checking anything** (`out/lake_check_sandbox.log`): `lakefile.toml` declares libraries whose `srcDir` is outside the package root (`../lab/atlas_review_20261130`, `../lab/cutoff22-future`, `../lab/cutoff22-lower`, `../lab/witness211`), and the bwrap sandbox only exposes the package, so `CutoffDensity`, `BlockInduction`, `Compression`, `Witness211` and `Period78` "could not be read". This is a packaging defect, not a proof defect.
- **From an export it runs.** `lake env leanexport <the 18 library modules>` (595 MB NDJSON, SHA-256 in `out/export.sha256`), then `lake check --from-export=<file> --paranoid` (`out/lake_check_paranoid_from_export.log`):

| Checker | Verdict | Note |
|---|---|---|
| Lean paranoid kernel (`leanchecker-paranoid`) | accepts | |
| lean4lean | accepts | 101,223 declarations |
| Lean default kernel | accepts | |
| con-leche `--verified` | rejects | only for `sorryAx` in `Erdos142Patched.erdos_142_patched` (the open conjecture statement) |
| con-ron `--verified` | rejects | same declaration, same reason |
| nanoda | killed (exit 137) | out of memory while other jobs shared the container; to re-run alone |

The rejections are expected: `IntervalMaximum.lean` and `ProgressionClauses.lean` import `Erdos142Patched`, so the open statement's `sorry` is inside every export that includes them. Moving the two conjecture statements into a module that no proof imports would let all six checkers run on a `sorry`-free export. A control project (`theorem t : 2 + 2 = 4 := by decide`) passed all six checkers in the same setup, so the toolchain itself works here.

## Labels

Per-file elaboration: **verified** (exit status and logs, two runs). Kernel acceptance by three independent kernels: **proof-checked** for the declarations in the export, apart from the one open statement. This replay says nothing about the asymptotic question, which remains open.
