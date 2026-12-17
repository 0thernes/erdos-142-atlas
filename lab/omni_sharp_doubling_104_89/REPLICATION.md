# Replication protocol

Use Lean 4.35.0 and Python 3.10 or later. The proofs require no Mathlib. Tectonic builds the manuscript. Run the commands from this package root, using a clean checkout and Python with assertions enabled.

~~~sh
sha256sum -c CHECKSUMS.sha256
lake build SharpDoublingBarrier SharpDoublingBarrier.VerifyAxioms
lean -j1 -DwarningAsError=true -o KnotErratum.olean KnotErratum.lean
LEAN_PATH=. leanchecker KnotErratum
lake env leanchecker SharpDoublingBarrier.RothFiniteCert
python -B verify_exact_104_89.py
python -B verify_all_lean_conditions.py
tectonic paper/main.tex
~~~

In PowerShell use `$env:LEAN_PATH=(Get-Location).Path` before `leanchecker KnotErratum`. The two proof runs print 19 and six dependency reports respectively. Each revised report uses only propext and Quot.sound. A mismatch, an assertion failure or a nonzero exit code requires investigation. The Python checks are supplementary. The PDF digest is for the distributed file and can change with font and timestamp metadata on recompilation.
