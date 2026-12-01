AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (repo campaign, Lean build tooling), 2026-12-01 PT.

# Windows replay of the Mathlib Lean CI

`grok-dossier/lean-ci/run_all.sh` compiles the repository's Mathlib-dependent Lean files, unmodified, against one pinned dependency set: Lean v4.33.1, formal-conjectures `72c0a4648ab62d881b1d133312509813a348d6fd` and the Mathlib it pins, `0df444a360eaa60ab8c11dca51a86af692955474`. `expect.sh` then checks one `RESULT` line per file.

Both are bash scripts, and `run_all.sh` does not work on Windows:

- It extends `LEAN_PATH` with `:`. Lean on Windows separates `LEAN_PATH` entries with `;`, and Windows paths contain `:` themselves.
- It relies on the work folder lying inside `lean-ci/`. Lean 4.33 refuses an input file outside its root directory, which defaults to the working directory, and derives the module name (`import FV142BridgeB`) from the path under that root.

This folder holds a PowerShell port. It reads the source manifest from `run_all.sh` itself (the `WAVE1` to `WAVE4` lists), compiles in the same dependency waves, writes the same `RESULT` lines, and applies the acceptance rules of `expect.sh`. It edits no source file.

| File | What it does |
|---|---|
| `lean_ci_replay.ps1` | The port of `run_all.sh` and `expect.sh`. Copies the manifest files into a work folder, builds the one formal-conjectures prerequisite, compiles each file with `lean --root=<work> -o <work>\X.olean <work>\X.lean`, and writes `results.txt`, `expect.txt`, one `X.log` per file, `SOURCES.sha256` and `ENV.txt`. |
| `lean_elab.ps1` | Elaborates your own files against the same Mathlib: copy them into a folder, list them in dependency order, and it prints one `RESULT` line per file. |
| `mathlib_lock.ps1` | A machine-wide lock so that only one Mathlib-importing `lean.exe` runs at a time. Both scripts above take it. |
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

Replay the manifest (the work folder defaults to `work\` next to the script; it is deleted and recreated on each run):

```powershell
pwsh -NoProfile -File erdos142-opus-computation\lean_ci_windows\lean_ci_replay.ps1 -Root .
```

Elaborate files of your own (put each file and its local imports in one folder first):

```powershell
pwsh -NoProfile -File erdos142-opus-computation\lean_ci_windows\lean_elab.ps1 -Folder <folder> -Files A.lean,B.lean
```

## The first run

Origin/main `ee93511`, 2026-12-01 10:39 to 10:46 PT: all 17 receipts were accepted ("Verified 17 Lean compilation receipts."). Details in `receipts_2026-12-01.txt`.

- Every Grok proof file compiles with no `sorry`. In particular `GrokFV.exists_free_not_summable`, the proposed proof of the lemma our `FV142BridgeA.lean` still leaves as `sorry` (step A3), and the end-to-end bridge `GrokFV.variants_lower_of_erdos3` depend only on `propext`, `Classical.choice` and `Quot.sound`.
- Our drafts keep their quarantined gaps: `FV142BridgeA.lean` has 1 `sorry` (line 174, so `FV142A.summable_dyadic_of_erdos3At` and `FV142A.variants_lower_of_erdos3` depend on `sorryAx`), and `FV142Variants.lean` has 7.
- `opus-dossier/lean/TamperMustFail.lean` fails with the required type mismatch on `IsEquivalent.refl`.

Compiling is not the same as checking that a statement says what its prose claims; the statement-fidelity review of these files is separate work.
