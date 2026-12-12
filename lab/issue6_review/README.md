# Independent arithmetic replay of the bound in Atlas issue 6

**12 December 2026 · computer-assisted · gap**

The [10 December update by 555tery](https://github.com/0thernes/erdos-142-atlas/issues/6#issuecomment-7586066305) reports a two-state construction for a Behrend-type lower bound on $r_3(N)$. The [pinned proof and parameters](https://github.com/555tery/quandle-orbit-series/blob/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367/PROOF.md) credit Deldor14 for the tower geometry and height argument. This directory records an AI-assisted reimplementation of the arithmetic using those published parameters. Attribution of the construction stays with its authors.

## What reproduced

* [witness.cpp](witness.cpp) reconstructed the seven normalized power iterations from a constant initial vector. The resulting bytes matched the [published SHA-256](https://github.com/555tery/quandle-orbit-series/blob/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367/verification.log).
* [verify.py](verify.py) recomputed the four endpoints in integer coordinates directly from the rational chart. For each interpolation row it formed the trapezoid prefix sums and integrated the linear interpolant at inward-rounded endpoints. Python integers were used throughout the nodal test. All 4,227,201 inequalities passed. The smallest residual after the 20-unit interpolation allowance was 4, first at zero-based node $(0,128)$ in column-major traversal. See [the run output](results.txt).
* A rational series with explicit tail bounds for each logarithm gives
  $2.5053671905 < 2\sqrt{2\log_2(10^8/58050963)} < 2.5053671906$.
  This brackets the numerical expression in the reported upper bound. The lower endpoint gives no lower bound on the optimal coefficient.

## Reproduction

Use a little-endian machine with a C++17 compiler supporting signed 128-bit integers and Python 3.10 or later. Run in a fresh copy of this directory. The generator writes a temporary 33,817,608-byte file named `witness.bin`. The verifier rejects any different digest. The upstream scripts and their binaries are unnecessary.

```sh
g++ -std=c++17 -O3 -static witness.cpp -o witness
./witness
python -B verify.py
```

The verifier checks positivity, the prescribed upper bound, both coordinate finite-difference maxima, the allowance computed with the published derivative constants, all node margins and the numerical coefficient. The continuous interpolation argument, derivative constants, geometry, trimming, probabilistic passage to the integers and limiting argument remain subject to mathematical review. The programs share the published parameters and formulas, so a common modeling error could survive. This is a finite arithmetic replay. It establishes neither a Lean proof of the external theorem nor the fixed-length asymptotic formula in [Erdős problem 142](https://www.erdosproblems.com/142).
