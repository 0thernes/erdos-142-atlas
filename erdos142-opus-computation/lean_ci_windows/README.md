AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (repo campaign, Lean build tooling), 2026-12-01 PT.

# Windows replay of the Mathlib Lean CI

`grok-dossier/lean-ci/run_all.sh` compiles the repository's Mathlib-dependent Lean files, unmodified, against one pinned dependency set: Lean v4.33.1, formal-conjectures `72c0a4648ab62d881b1d133312509813a348d6fd` and the Mathlib it pins, `0df444a360eaa60ab8c11dca51a86af692955474`. `expect.sh` then checks one `RESULT` line per file.

Both are bash scripts, and `run_all.sh` does not work on Windows:

- It extends `LEAN_PATH` with `:`. Lean on Windows separates `LEAN_PATH` entries with `;`, and Windows paths contain `:` themselves.
- It relies on the work folder lying inside `lean-ci/`. Lean 4.33 refuses an input file outside its root directory, which defaults to the working directory, and derives the module name (`import FV142BridgeB`) from the path under that root.

This folder holds a PowerShell port. It reads the source manifest from `run_all.sh` itself (all numbered `WAVE` lists in the order declared by `FILES`), compiles in the same dependency waves, writes the same `RESULT` lines, and applies the acceptance rules of `expect.sh`. It edits no source file.

Use `pwsh -NoProfile -File lean_ci_replay.ps1 -Root <atlas> -ListSources` to inspect the ordered manifest. The runner checks the declared waves and paths before preparing the work directory. It hashes the copies supplied to Lean.

| File | What it does |
|---|---|
| `lean_ci_replay.ps1` | The port of `run_all.sh` and `expect.sh`. Copies the manifest files into a work folder, builds the one formal-conjectures prerequisite, compiles each file with `lean --root=<work> -o <work>\X.olean <work>\X.lean`, and writes `results.txt`, `expect.txt`, one `X.log` per file, `SOURCES.sha256` and `ENV.txt`. |
| `lean_elab.ps1` | Elaborates your own files against the same Mathlib: copy them into a folder, list them in dependency order, and it prints one `RESULT` line per file. |
| `mathlib_lock.ps1` | A named mutex shared by Windows sessions and checkouts of the same user. The two Lean entry points use it to serialize Mathlib work. Windows releases an abandoned mutex when its owner exits. |
| `run_capped.ps1`, `capped_common.ps1`, `capped_worker.ps1` | Run a native command and its descendants inside a Windows Job Object. A small worker waits for the controller to assign it to the job before starting the command. |
| `test_windows_replay.py` | Exercises process-tree memory limits, reservations, argument and exit-code handling, and both Lean entry points on a core-only fixture. |
| `receipts_2026-12-01.txt` | The first complete run, with timings and source hashes. |

## Why one file at a time

`import Mathlib` needs about 5 to 6 GB of commit memory per process on Windows. The first attempt compiled three files in parallel on a machine with about 13 GB of free commit memory: four of the first seven files stopped with `libc++abi: terminating due to uncaught exception of type std::bad_alloc`, and the files that import them failed in turn. One at a time, every file compiled. Each takes 20 to 30 seconds, about 7 minutes for the whole manifest.

## Usage

Fetch the pinned Mathlib once, from the official cache (about 6 GB):

```powershell
Set-Location grok-dossier\lean-ci
lake exe cache get
Set-Location ..\..
```

Replay the manifest. The default output directory is `work\` next to the script. The runner can clear a previous managed replay directory. If that directory contains unrelated files, supply an empty directory with `-Work`.

```powershell
pwsh -NoProfile -File erdos142-opus-computation\lean_ci_windows\lean_ci_replay.ps1 -Root .
```

Elaborate files of your own (put each file and its local imports in one folder first):

```powershell
pwsh -NoProfile -File erdos142-opus-computation\lean_ci_windows\lean_elab.ps1 -Folder <folder> -Files A.lean,B.lean
```

## Memory limits and verification

The December 1 hardening recovers Claude Opus 5.5's staged Job Object and comma-list changes. Codex revised the process launch and reservation handling and tested them with PowerShell 7, Python 3.12 and Lean 4.33.1. The two Lean entry points default to a 6–10 GiB job limit and 5 GiB of free commit headroom. The shared scheduler subtracts the full reserved limit of another running job and permits at most two reservations. These limits apply to the combined commit of the worker and its descendants. Other Windows applications can consume the remaining headroom during a run.

The cap includes version and environment queries, the Lake prerequisite build and the compiler calls. A file that cannot reserve enough memory receives a skipped receipt and a failing exit status. The runner requires zero admissions in the current Bridge A source. Use `py -3.12 -B test_windows_replay.py -v` from this directory to reproduce the controls. The historical 17-source receipt below predates the caps.

**Verified · gap.** The December 1 attempt on the updated 23-source manifest stopped before the first compiler command. After a one-minute wait the admission check recorded 10.903 GiB of free commit against the required 11 GiB. [Revisions, command and admission record](admission_2026-12-01.txt)

**Verified run outcome.** A subsequent Windows run completed the 1,032-job prerequisite and attempted all 23 sources with Lean 4.33.1. Three elaborated. Fifteen workers reported file-read errors, and five could not import modules whose producers had failed. Every named cache file could subsequently be read and hashed. Thirteen of the fifteen workers peaked within 0.001 GiB of the assigned memory cap. The measurements leave the cause of the read errors open. The tamper control stopped during import, before reaching the intended type mismatch. [Per-source outcomes, caps, runner and log hashes](windows_mathlib_replay_20261201.json)

To run a standalone tool with the same cap, put one native argument per line in a UTF-8 file, then pass it with `-ArgsFile`. A blank line represents an empty argument. The runner returns the native exit code, or 3 if no memory slot is available.

```powershell
pwsh -NoProfile -File run_capped.ps1 -Exe lean -ArgsFile arguments.txt -LogFile lean.log
```

## The first run

Origin/main `ee93511`, 2026-12-01 10:39 to 10:46 PT: all 17 receipts were accepted ("Verified 17 Lean compilation receipts."). Details in `receipts_2026-12-01.txt`.

- Every Grok proof file compiles with no `sorry`. In particular `GrokFV.exists_free_not_summable`, the proposed proof of the lemma our `FV142BridgeA.lean` still leaves as `sorry` (step A3), and the end-to-end bridge `GrokFV.variants_lower_of_erdos3` depend only on `propext`, `Classical.choice` and `Quot.sound`.
- Our drafts keep their quarantined gaps: `FV142BridgeA.lean` has 1 `sorry` (line 174, so `FV142A.summable_dyadic_of_erdos3At` and `FV142A.variants_lower_of_erdos3` depend on `sorryAx`), and `FV142Variants.lean` has 7.
- `opus-dossier/lean/TamperMustFail.lean` fails with the required type mismatch on `IsEquivalent.refl`.

Compiling is not the same as checking that a statement says what its prose claims; the statement-fidelity review of these files is separate work.

## Recovered Windows results from December 1, 2026

The [four-source replay](windows_import_replay_20261201.json) and [two targeted checks](windows_targeted_replay_20261201.json) record five successful compilations and the expected type error for the false equivalence. Their source hashes identify the historical files. The current manifest also includes later additions. A new run needs its own complete set of results.
