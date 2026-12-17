# Five-term digit tests with a single upper-half count

[Paper](paper.pdf) · [TeX](paper.tex) · [Finite lists](certificates.tex) · [Replay](replay.py)

For radix q, use whole digit cells lying on either side of 1/2. Count upper-half digits once per word. Whenever five words of the same count form a positive-step arithmetic progression, each coordinate of their doubles, reduced to the word length, must be affine.

* For q = 63t and integer t ≥ 1 the digits in [0,30t), [32t,36t) and [57t,61t) pass at every depth. Their density 38/63 exceeds 3/5 by 1/315. For odd t, doubling modulo a radix power is injective. Deleting digits preserves the test. Deleting one interior digit at each of finitely many well-separated points therefore gives any fixed number of intervals ≥ 3 with the same limiting density. Optimality for general alphabets remains open.
* With one interval in each half, every passing alphabet has size at most 3q/5 + 1. At q = 5 the digits 0,1,3,4 attain equality because even a single positive-step five-term progression is impossible at any depth. This proves the best additive constant uniformly over all radices and over all odd radices. The best eventual error is a separate question.

## Evidence and prior work

[SingleWeight.lean](SingleWeight.lean) adapts the [Atlas digit argument](https://github.com/0thernes/erdos-142-atlas/tree/3d84b66a678c2cabe984d8d3dd3ed3d53c7589d5/lab/scale_stability). The three-band density 17/28 in [earlier work](https://github.com/0thernes/erdos-142-atlas/blob/3d84b66a678c2cabe984d8d3dd3ed3d53c7589d5/lab/multiband_lifts/ThreeBandFive.lean) uses two labels to be counted separately. The improvement here concerns the original single count.

[SharpBound.lean](SharpBound.lean) proves the uniform upper bound and its sharpness. Rows and Transfer reproduce the test from the [previous proof with allowance 20](https://github.com/0thernes/erdos-142-atlas/tree/f351a595c3b3a21bff4e5ba3331e5bd1cf0ec76a/lab/prefix_barrier). The proof uses signed half-integer steps, an alternating digit, and a balancing argument across blocks. This bounds a class of digit tests. It gives no upper bound on the size of an arbitrary progression-free subset of an interval.

## Reproduction

From this folder with Python 3.9 or newer and elan with Lean 4.35.0, run

```sh
python -B replay.py
```

The script uses the standard library, builds ten modules in an empty directory, checks named dependency reports, runs leanchecker and runs the independent exact enumeration in [cells.py](cells.py). The enumeration alone is available via `python -B cells.py`. See [proof-receipt.txt](proof-receipt.txt) for the retained build and resumed kernel replay. Only propext, Classical.choice and Quot.sound are permitted in the reports.

Keep certificates.tex beside paper.tex and use `tectonic paper.tex` to compile. The manuscript is unrefereed. No claim of priority or solution of Erdős #142 is made.
