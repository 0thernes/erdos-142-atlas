# Replaying the scale limits

Use Python 3.9 or later, Git, and Lean **4.35.0** with Lake. The Python
script uses only the standard library. Keep these six sources in place.

```text
lab/
  scale_growth/  Growth.lean  Mesh.lean
  scale_limits/  Intervals.lean  Deliver.lean  Limits.lean  Sharp.lean  replay.py
```

## Prepare the dependencies

Start in `lab/scale_limits`. The example uses a new sibling directory
outside the repository for the dependency clones. Change the path if needed.
If you have clean checkouts at these revisions with the mathlib cache already
populated, skip to the replay commands.

```sh
elan toolchain install leanprover/lean4:v4.35.0
mkdir ../../../scale-deps
git clone https://github.com/leanprover-community/mathlib4.git ../../../scale-deps/mathlib
git -C ../../../scale-deps/mathlib checkout --detach 56a005855ea17e0b0958f73ec801ae140b0a1679
git clone https://github.com/AlexKontorovich/PrimeNumberTheoremAnd.git ../../../scale-deps/PNT
git -C ../../../scale-deps/PNT checkout --detach a4fb6989b07e9c76b511807ae93e33e25b820e9b
git clone https://github.com/hanwenzhu/LeanArchitect.git ../../../scale-deps/arch
git -C ../../../scale-deps/arch checkout --detach 9f3bb53916b9d6fa05b7777389e1844f82b1c9a6
```

In the mathlib checkout run `lake exe cache get` to fetch the full cache.
For a smaller download, use one of the following commands from
`lab/scale_limits` instead. The script lists the 38 direct Mathlib and
Batteries imports. The cache tool fetches their dependencies as well.
Keep the checked-in Lake manifest unchanged.

### POSIX shell

```sh
deps=../../../scale-deps
targets=$(python3 replay.py --mathlib "$deps/mathlib" --pnt "$deps/PNT" --arch "$deps/arch" --cache-targets) &&
  (cd "$deps/mathlib" && lake exe cache get $targets)
```

### PowerShell

```powershell
$deps = "../../../scale-deps"
$targets = python replay.py --mathlib "$deps/mathlib" --pnt "$deps/PNT" --arch "$deps/arch" --cache-targets
if ($LASTEXITCODE -ne 0) { throw "Cannot enumerate imports" }
$modules = $targets.Split(" ")
Push-Location -LiteralPath "$deps/mathlib"
try {
    lake exe cache get @modules
    if ($LASTEXITCODE -ne 0) { throw "Cache fetch failed" }
} finally {
    Pop-Location
}
```

## Run the replay

From `lab/scale_limits`, use your Python 3 executable in place of `python`
if necessary. The first command is an optional preflight. Only the second
compiles the proofs.

```sh
python replay.py --mathlib ../../../scale-deps/mathlib --pnt ../../../scale-deps/PNT --arch ../../../scale-deps/arch --check-only
python replay.py --mathlib ../../../scale-deps/mathlib --pnt ../../../scale-deps/PNT --arch ../../../scale-deps/arch
```

The script checks the three Git revisions, the eight package revisions in
mathlib's manifest, clean Git status, the Lean version and the presence of
the direct cache targets. Preflight cannot detect a missing transitive object
or an unreadable cache file. If Lean reports one, repair the cache in the
mathlib checkout and rerun the replay.

It copies the 18 required external sources unchanged into a fresh temporary
directory, builds them in import order, then builds `Growth`, `Mesh`,
`Intervals`, `Deliver`, `Limits` and `Sharp` with
`-DwarningAsError=true`. The build uses one Lean thread. It replaces
`LEAN_PATH` with the temporary build and the mathlib cache paths, so it
does not reuse existing local, PNT or Architect objects. Files in the
temporary directory are removed at exit.

Pass `--lean PATH` to select a particular executable and `--scratch DIR`
to place the temporary directory under an existing writable directory.
`--growth-dir` and `--limits-dir` override the locations of the first
and last pairs of source files. A split mathlib cache can use
`--cache-overlay DIR` for a second tree containing `.lake/build/lib/lean`
and package builds. It takes precedence over the base cache. Use only
trusted cache files for these exact revisions. Git checks verify the
sources, and the replay trusts the compiled mathlib and package objects.

## Read the result

At the pinned PNT revision, `PrimeNumberTheoremAnd/Wiener.lean` warns
about `sorry` in `prelim_decay_2` and `prelim_decay_3`. The script
leaves those declarations and warnings intact. A fresh Lean file imports
`Sharp` and runs `#print axioms` on all five declarations below.

- `chebyshev_asymptotic`
- `ScaleGrowth.supply`
- `ScaleGrowth.sharp_windows`
- `ScaleGrowth.sharp_doubling`
- `ScaleGrowth.sharp_infimum`

Each report must contain exactly `propext`, `Classical.choice` and
`Quot.sound`. Any missing report or additional axiom, including
`sorryAx`, fails the run. A successful replay therefore excludes dependence
on those two unfinished proofs for the five named results. It makes no claim
about all theorems in the upstream project.

The expected final line is `PASS: 24 modules built, 5 axiom reports checked`.
