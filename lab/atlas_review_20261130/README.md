# Independent finite checks

The interval has sites 0 through N−1. Every checked three-term progression has a positive common difference. The polynomial computation uses every possible difference. The cutoff certificate uses only differences 1 through 28.

## Coefficient tails

A C++20 compiler with unsigned 128-bit integers is required. The two compiled programs count all completions capable of reaching the specified minimum size. Output columns are interval length, occupied cardinality and number of subsets. The reflected implementation also accumulates results for shorter intervals in the same traversal. These are research counters with unsigned 64-bit result cells. The validated runs below are limited to the stated lengths and thresholds.

```sh
g++ -O3 -std=c++20 ap_profile.cpp -o ap_profile
g++ -O3 -std=c++20 coeff_wide.cpp -o coeff_wide
./ap_profile 74 20
./coeff_wide 75 20 74
```

To replay all five upper tails, use the first program with threshold 19 for N=71,72,73, then threshold 20 for N=74,75. Run the reflected program with arguments `73 19 71` and `75 20 74`. Both return 79166,278,1 at degrees 20,21,22 for N=74. Small calibration used full powersets through N=16 and the published tables through N=70. [Expected rows and checks](validated.json) · [OEIS A334187](https://oeis.org/A334187)

## Cyclic densities from interval certificates

The [all-period cyclic comparison](CyclicDensity.lean) proves that the maximum density over cyclically triple-free periods of length at least 13 is 6/19, conditional on the two finite-range certificates. At cutoff 12 the interval inequality is 177 times the number of occupied sites at most 56 times the interval length plus 632. At cutoff 13 the corresponding coefficients are 19, 6 and 68. Repeating a period removes the additive error. Lean checks the period-19 equality witness and handles period 13 by the cutoff-12 inequality. The endpoint and the two archived cyclic tables also have a [direct finite check](verify_cyclic_coverage.py).

Run `lean +leanprover/lean4:v4.35.0 -DwarningAsError=true lab/atlas_review_20261130/CyclicDensity.lean` from the root. The three axiom queries for the generic bound, the witness and the sharp theorem print only `propext` and `Quot.sound`. From `erdos142-codex-computation/`, run `python -B finite_range.py verify` to check the external certificates.

## Cutoff 28

```sh
python3 verify_cutoff28_bits.py
lean +leanprover/lean4:v4.35.0 StrictPrefix28.lean
```

Use Python 3.10 or later and run the Python checker with assertions enabled. It independently checks every level of the strictly positive-prefix tree, the peak surplus, and the periodic lower construction. The Lean proof is standalone on the standard library. Its theorem statement explicitly assumes two finite obligations. The Python computation supplies their evidence independently of the Lean kernel. [Witness and level counts](words-28-8-29.json)
