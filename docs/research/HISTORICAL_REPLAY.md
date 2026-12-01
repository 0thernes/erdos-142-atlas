# Later dispositions for historical findings

The [disposition table](finding_dispositions.tsv) records outcomes for the
actions requested by the original [findings](../../FINDINGS.tsv). The source
register retains the original observations, including failed attempts. The
December audit read all 379 rows with source status `open`. An absent
disposition leaves the row unadjudicated.

## Formal statements

**proof-checked.** [HistoricalFindings.lean](HistoricalFindings.lean) uses
Lean 4.33.1 and the pinned [Mathlib harness](../../grok-dossier/lean-ci/README.md).
For every natural length \(N\), including zero, the actual formal-conjectures
maximum for triples on \([1,N]\) equals Mathlib's `rothNumberNat N` on
\([0,N)\). Grok's earlier comparison gave
\(R(N)\le r_3(N)\le R(N+1)\). For the improved upper inequality, place each
progression-free set in the half-open interval \([1,N+1)\) and apply Mathlib's
`addRothNumber_Ico`, which identifies the Roth number of this translated
interval with \(R(N)\). The earlier lower inequality supplies the reverse
direction. This exact bridge transfers theorems about either finite object.

The same source proves eventual strict positivity of a real candidate
equivalent to \(r_k\), positivity of the natural common difference at lengths
\(k\ge2\), and invariance of a finite integer progression's occupied set
under reversal of its step. The last theorem prints `[propext, Quot.sound]`.
The other three print `[propext, Classical.choice, Quot.sound]`. The earlier
Grok A3 and non-power-law replacement proofs replayed with the latter list.
The owner drafts still admit eight declarations. The replacement proofs and
the exact interval bridge leave the other analytic admissions outstanding.

After running the harness with its locked dependencies, replay the additional
four declarations from the repository root in a POSIX shell.

```sh
cd grok-dossier/lean-ci
cp ../../docs/research/HistoricalFindings.lean work/
lake env bash -c 'export LEAN_PATH="$PWD/work:$LEAN_PATH"; cd work && lean -DwarningAsError=true -o HistoricalFindings.olean HistoricalFindings.lean && leanchecker HistoricalFindings'
```

The direct replay also rebuilt the official pinned AP definition. Its module
`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean` at
`72c0a4648ab62d881b1d133312509813a348d6fd` has LF SHA-256
`62f0a0987d49c5dbfd7b4f82a4f3dd4faba7ad545c676df06d0cda009567b5c3`.

## Publication dependencies and cleanup

**verified.** A fresh Python 3.12 virtual environment on the checkout drive
installed every package from [requirements.lock](../../requirements.lock) with
hash enforcement. All eight distributions satisfied `pip check`. The builder
loaded and the 14 academic-pack regression tests passed. Reproduce on Windows
from the repository root with these PowerShell commands.

```powershell
py -3.12 -m venv .tmp/disposition-venv
$python = '.tmp/disposition-venv/Scripts/python.exe'
& $python -m pip install --require-hashes -r requirements.lock
& $python -m pip check
& $python -B scripts/build_white_paper.py --help
& $python -B -m unittest discover -s scripts -p test_academic_pack.py -q
```

Inspection of the [clean recipe](../../justfile) found two removal targets,
recursive matches for `__pycache__` and the root `.pytest_cache`. The
finding concerns the previous removal of research outputs and registers.

## Numerical cross-checks

**computer-assisted.** The 19–26 plateau replay reconstructed 14,273,328
vertices, 19,925,242 edges and 129 synchronous relaxation rounds. It checked
702 cyclic start/step combinations for the matching witness. The cutoff-27
replay reconstructed 79,685 positive-prefix words including the empty word,
with maximum score 30 and the first empty level at 63. It tested 756 triples
in the matching period-28 construction. [Plateau replay](../../lab/neon_plateau_replay/replay.py)
· [Cutoff-27 checker](../../lab/astra_cyclic27/strict_prefix.py)

```sh
python -B lab/neon_plateau_replay/replay.py
python -B lab/astra_cyclic27/strict_prefix.py
```

**verified.** Entries 100, 123, 150 and 211 of the archived OEIS A003002
b-file give 27, 32, 35 and 43. These comparisons establish transcription
fidelity. The underlying data retain their OEIS attribution. The status of
length 212 remains open. [OEIS b-file](../../opus-dossier/data/b003002.txt)
· [Transcript corrections](../../google-ai-search/FIDELITY.md)
