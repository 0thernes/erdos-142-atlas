# Exact 3-AP-free subset enumeration: regression and benchmark

The [item 26 analysis](entropy_e1/README.md) compares these counts with the largest count on an induced host where every point lies in at most one progression. Its [checker](entropy_e1/verify.py) covers lengths through 16 for k = 3 through 6. The all-length ratio remains open.

The [deletion estimate](entropy_distance/README.md) bounds independent-set counts using the minimum number of vertices to remove to leave disjoint progressions. For triples [47789/50000](entropy_distance/threshold.pdf) works per deletion, improving the original 239/250. The proposed 46/49 per deletion fails on six hosts in the [length-19 scan](entropy_distance/checks.txt).

## Scope and invariant

For nonnegative N, the counter enumerates subsets of the zero-based interval [0, N) that contain no triple a, a+d, a+2d with d>0. Relative to the paper's [1, N] convention this is just translation. A branch appends only elements greater than the current maximum. When it appends y, each already chosen a<y marks c=2y-a as forbidden. A future element blocked this way would be the largest of a completed triple; every completed triple would be caught by precisely this rule for its first two terms. Thus the search visits each legal subset once. Count by largest element and prefix-sum those buckets, including the empty set in every prefix.

This is an exact exponential search, not an asymptotic improvement to any theorem or a solution of Erdős #142. The practical improvement comes from avoiding redundant prefix enumerations and unused completion counters. No energy or CPU-wide speedup is claimed.

## Test commands

From the checkout root:

```sh
python -B -m unittest discover -s lab/tests -p test_entropy_count.py -v
python -B lab/entropy_count.py --max-n 32 --out entropy-replayed.json
```

The tests use a separate exhaustive subset-and-explicit-triples oracle through N=12 and match the stored independent Neon expression and known larger prefix counts through N=36. The replay on Python 3.12 matched every field in the committed N=1..32 JSON and passed both stored cross-checks.

## Measured performance

On the MSI host, Windows, Python 3.9.13, the same interpreter process alternated the old and new implementations five times each. Both computed the full vector including N=0 through N=30 and all entries matched.

| Version | Wall seconds, five samples | Median |
|---|---|---:|
| Git baseline `57bf37e:lab/entropy_count.py` | 7.742, 8.541, 8.635, 7.655, 9.101 | 8.541 s |
| One bitset traversal | 0.210, 0.255, 0.259, 0.262, 0.287 | 0.259 s |

The median ratio was 32.95x for this workload. Both returned 880288 at N=30. To repeat, export the baseline source to a file outside the checkout, then use `runpy.run_path` on each file and time only `[1] + [old(k)[-1] for k in range(1,31)]` vs `new(30)` using `time.perf_counter`. Assert equality before interpreting timings.

A second replay used Windows x64 and CPython 3.12.10 and invoked the normal CLI entry point through N=30, including both built-in cross-checks and JSON serialization. Three paired wall-clock samples in seconds were 5.596, 4.923, 5.191 for the baseline and 0.190, 0.183, 0.177 for the bitset version. The ratio of medians was 28.36. Both emitted the same bytes (SHA-256 `014e475f6524eff45a7891aa28b442439497d8e6194e816593acb1a9f89146a0`). The baseline source SHA-256 was `52291f7a7fc39ad36a42f7a5316ca17ca952d22d089759b466ca76dd98dfb598`; the bitset source SHA-256 was `68a02cbe24d5860ccd8b1efb5aee7bf0facd84a70f2224d74a57a475b7adf6fe`. The direct all-subset check covers every prefix through N=12. Independent data and regression checks extend through N=36.
