# Cloud Lean replay, 1 December 2026

AI-assisted working record, not peer-reviewed. Prepared for the owner by claude-opus-5-5 (Claude Code, cloud session), 2026-12-01 UTC.

The Linux run covered the atlas core on Lean 4.35.0. A separate Windows run covered the Grok and Opus Mathlib files on Lean 4.33.1. Its archived first-run receipt at `ee93511` lists 16 successful elaborations and one expected type error in the tamper control. The later memory-capped Windows rerun has no completed receipt in this directory. [Windows receipt](../../erdos142-opus-computation/lean_ci_windows/receipts_2026-12-01.txt)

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

The two manifests cover different source files. The Linux table lists 18 file hashes at `a1ba9af`. The Windows receipt lists 17 at `ee93511`. Each can be checked against the Git blobs at its own revision.

## 2. `lake check --paranoid`

The cloud author reports that the sandbox could not read the library sources outside the package root. The affected imports include `CutoffDensity`, `BlockInduction`, `Compression`, `Witness211` and `Period78`. The author then used `lake env leanexport` on 18 library modules and ran `lake check --from-export=<file> --paranoid` on the 595 MB export. The table records that run's reported verdicts.

The archive contains the [SHA-256 digest](out/export.sha256) and the [18 per-file elaboration logs](out/logs). The export itself and the two command transcripts named in the original account (`out/lake_check_sandbox.log` and `out/lake_check_paranoid_from_export.log`) were not deposited with this replay.

| Checker | Verdict | Note |
|---|---|---|
| Lean paranoid kernel (`leanchecker-paranoid`) | accepts | |
| lean4lean | accepts | 101,223 declarations |
| Lean default kernel | accepts | |
| con-leche `--verified` | rejects | only for `sorryAx` in `Erdos142Patched.erdos_142_patched` (the open conjecture statement) |
| con-ron `--verified` | rejects | same declaration, same reason |
| nanoda | killed (exit 137) | out of memory while other jobs shared the container; to re-run alone |

The cloud author attributes the two strict-checker rejections to the open conjecture. Both `IntervalMaximum.lean` and `ProgressionClauses.lean` import `Erdos142Patched`. The author also reports that all six checks accepted a separate control project proving `2 + 2 = 4`.

## Evidence labels

**Verified.** The deposited table records an exit status of zero for each of the 18 per-file elaborations and includes their source hashes and logs.

**Reported.** The default Lean kernel, the paranoid Lean checker and lean4lean accepted the export in the cloud run. These are three checker verdicts. The first two use the Lean toolchain's kernel in different modes. This evidence does not establish three independently implemented kernels. The open conjecture remains an assumption in that export.
