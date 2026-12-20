# Integer transfer for the corrected signed-memory tower

The [paper](paper.pdf) and [source](paper.tex) give a computer-assisted argument for the asymptotic integer inequality at every fixed C above sqrt(8 log₂(1/λ)), using λ = 580518449/1000000000. This includes C = 2.505332198192. The paper is an unrefereed research draft. It depends on the finite exact comparisons in the pinned v3 witness. No priority, optimality or full Lean formalization is claimed.

## What is checked

* [Original verifier output](original.log) records the corrected signed-memory finite witness, 67,915 ordinary nodes, 19 marked knots and rejection of all eight controls. These checks alone do not imply the integer bound.
* [SignedHeight](SignedHeight.lean) proves the ordered-energy compactness and lattice-block reduction. [Transfer](Transfer.lean) derives the eventual lower bound on Mathlib's rothNumberNat from compact row data of mass at least K times L to the dimension with fixed positive K and L. The hypotheses remain explicit. The compile transcript [compile.txt](compile.txt) records compilation and a successful leanchecker --fresh Transfer replay. Only propext, Classical.choice and Quot.sound were reported by #print axioms.
* The paper supplies the profile comparison, interpolation and marked concavity, positive measure, carry argument and compact row data. See the identity (1) for the cancellation, (6) for partial derivatives and (7) for the integrated curvature. In the negative-carry case with diverged states it is essential to terminate the prefix immediately BEFORE the negative carry.
* The previous tower has different numerical parameters. The generic bridge is pinned by the normalized hashes in [the original transcript](compile.txt) and the [study manifest](../CHECKSUMS.sha256). The unneeded odd-modulus suffix is omitted. The generated prefix retains the original Apache-2.0 attribution.

## Reproduction

Use a built Mathlib tree at 56a005855ea17e0b0958f73ec801ae140b0a1679 with Lean 4.35.0. The supplied RowMemoryBehrend directory retains Defs and the first 527 lines of LatticeBridge with the namespace closed. See the accompanying [license](LICENSE). The [original transcript](compile.txt) lists both the full LatticeBridge input hash and the trimmed file hash. The study manifest covers the included trimmed file. The replay compiles it from source and checks each module separately.

The [v3 input](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/tree/785182aff1b6a3ab93450a113e1a50b3d26dbe70) is pinned by commit and file contents. A clone containing that revision and the same two input files works without moving HEAD. Consult the erratum and proxy notes alongside the historical manuscript. Set V3_DIR and MATHLIB_DIR to the two checkout roots. From this directory in a POSIX shell run

~~~sh
python -I -B check_margins.py "$V3_DIR"
python -I -B "$V3_DIR/verify_independent.py" --witness "$V3_DIR/witness_n73728.json" --expected-sha256 273f0c2e220721a35fcfe86e580237ee57ccaa78a8995b7ab9031c005ad12fdc --controls
python -B replay.py
tectonic paper.tex
~~~

[Margin checks](check_margins.py) reproduce the chord slacks, marked curvature bound and strict logarithmic comparison by rational arithmetic. Compare [the recorded output](margins.log). The supplied analytic derivative bounds enter as hypotheses. The finite verifier separately checks the nodes and knots. The integer transfer theorem in Lean takes compact row data as an explicit hypothesis. The full calculation requires all three arguments.
