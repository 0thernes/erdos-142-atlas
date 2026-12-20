# Replaying the SP-13(c) state count

[Study and scope](../lab/state_complexity/README.md) · [Paper](../lab/state_complexity/Probe.pdf) · [LaTeX](../lab/state_complexity/Probe.tex) · [Lean](../lab/state_complexity/Probe.lean) · [Replay script](../scripts/check_sp13.py) · [Tests](../tests/test_sp13.py)

For arithmetic progressions of fixed length and bounded positive step, the proof bounds the number of different continuation languages of valid prefixes. It also identifies the sharp threshold for one family of tests. The count excludes the rejecting state. It does not determine the exact count for every pair of parameters or solve Erdős problem 142.

## What each command checks

Run from the repository root with Python 3.12. The working files are copies in a new temporary directory. The runner checks the original study again before reporting success.

~~~sh
python -B tests/test_sp13.py -v
python -B scripts/check_sp13.py
python -B scripts/check_sp13.py --lean
~~~

The default run checks the nine file hashes and pins the manifest to [the reviewed edition](https://github.com/0thernes/erdos-142-atlas/tree/a49224ae5d0b6823e2edced1273397fb20c8d2ac/lab/state_complexity). It checks the dated receipt against the Lean source, including the names of the eleven target declarations, the reported axioms and the hashes of the three altered statements. It regenerates the complete finite comparison from source, checks the parameter grid and all four inequalities, and compares all six rows printed in the paper with the regenerated data. It requires the regenerated JSON to match byte for byte.

The Lean option also compiles the source with warnings treated as errors and checks the eleven fresh dependency reports. Elan selects Lean 4.35.0 from the copied toolchain file. Only the Lean standard library is required. The [GitHub workflow](../.github/workflows/sp13.yml) runs the tests and this Lean option on changes to the study or its verification files.

## Compiler compatibility

The hosted workflow also checks the same source with Lean [4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0) and [4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1). Run either check independently with Elan. A first run can download the requested release.

~~~sh
python -B scripts/check_sp13.py --compat 4.36.0
python -B scripts/check_sp13.py --compat 4.37.1
~~~

Each check changes the toolchain file in a temporary directory, verifies the compiler version, treats warnings as errors and checks all eleven axiom reports. The same option accepts 4.37.0 for comparison. The six-checker export and its archived hash remain specific to 4.35.0.

## Extended replay and paper comparison

~~~sh
python -B scripts/check_sp13.py --extended
python -B scripts/check_sp13.py --paper
~~~

The extended option runs [the original verifier](../lab/state_complexity/verify.py) on a separate copy. Its executables are Lean 4.35.0, leanchecker, leanchecker-paranoid, leanexport, con-leche, con-ron and nanoda_bin. Use the matching distribution and put additional binaries on PATH. Set PROBE_TOOLCHAIN to the directory containing bin and lib for a custom installation. The two leanchecker modes share code. Counts of declarations include dependencies. The export is compared by length and SHA-256 with the archived run, while timestamps and platform-specific executable hashes may differ.

The paper option requires Tectonic with its bundle already cached and PyMuPDF in the Python environment. It rebuilds the paper offline and compares extracted text and external links page by page. The comparison does not certify layout or require byte-identical PDF metadata. It can be combined with either proof option. Neither optional check runs in the hosted workflow.

## How the check can fail

The tests reject an incomplete manifest, a modified proof with recomputed checksums, an altered axiom list, a missing checker, a changed table cell, and a negative control that fails for a syntax error. A new edition requires review of its mathematical statements and evidence before changing the manifest pin. The hashes detect changes relative to a trusted revision. They do not identify an author.

The asymptotic corollary uses [Morris, Ortega and Rué, Theorem 1.4](https://arxiv.org/abs/2607.17746v1). The external theorem and that corollary remain outside the scope of the Lean proof.
