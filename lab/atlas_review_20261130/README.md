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

## Cutoff 28

```sh
python3 verify_cutoff28_bits.py
lean +leanprover/lean4:v4.35.0 StrictPrefix28.lean
```

Use Python 3.10 or later and run the Python checker with assertions enabled. It independently checks every level of the strictly positive-prefix tree, the peak surplus, and the periodic lower construction. The Lean proof is standalone on the standard library. Its theorem statement explicitly assumes two finite obligations. The Python computation supplies their evidence independently of the Lean kernel. [Witness and level counts](words-28-8-29.json)
