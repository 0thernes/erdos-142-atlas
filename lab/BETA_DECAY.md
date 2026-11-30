# The beta_3(D) ladder: decay measurement (#3)

Exact values D=1..18 (canonical certificates), D=19..26 = 8/27 (Neon4/Astra), D=27 = 2/7 (Astra strict prefix, 2026-12-01).

| D | beta | G=log(1/beta) | G/sqrt(log D) | G/log D |
|---:|---:|---:|---:|---:|
| 1 | 2/3 | 0.4055 | - | - |
| 2 | 2/3 | 0.4055 | 0.4870 | 0.5850 |
| 3 | 1/2 | 0.6931 | 0.6613 | 0.6309 |
| 4 | 4/9 | 0.8109 | 0.6887 | 0.5850 |
| 5 | 4/9 | 0.8109 | 0.6392 | 0.5039 |
| 6 | 4/9 | 0.8109 | 0.6058 | 0.4526 |
| 7 | 4/9 | 0.8109 | 0.5813 | 0.4167 |
| 8 | 4/9 | 0.8109 | 0.5624 | 0.3900 |
| 9 | 2/5 | 0.9163 | 0.6182 | 0.4170 |
| 10 | 4/11 | 1.0116 | 0.6667 | 0.4393 |
| 11 | 1/3 | 1.0986 | 0.7095 | 0.4582 |
| 12 | 56/177 | 1.1508 | 0.7300 | 0.4631 |
| 13 | 6/19 | 1.1527 | 0.7197 | 0.4494 |
| 14 | 6/19 | 1.1527 | 0.7096 | 0.4368 |
| 15 | 6/19 | 1.1527 | 0.7005 | 0.4256 |
| 16 | 6/19 | 1.1527 | 0.6923 | 0.4157 |
| 17 | 6/19 | 1.1527 | 0.6848 | 0.4068 |
| 18 | 6/19 | 1.1527 | 0.6780 | 0.3988 |
| 19 | 8/27 | 1.2164 | 0.7089 | 0.4131 |
| 20 | 8/27 | 1.2164 | 0.7028 | 0.4060 |
| 21 | 8/27 | 1.2164 | 0.6971 | 0.3995 |
| 22 | 8/27 | 1.2164 | 0.6919 | 0.3935 |
| 23 | 8/27 | 1.2164 | 0.6869 | 0.3879 |
| 24 | 8/27 | 1.2164 | 0.6823 | 0.3827 |
| 25 | 8/27 | 1.2164 | 0.6780 | 0.3779 |
| 26 | 8/27 | 1.2164 | 0.6739 | 0.3733 |
| 27 | 2/7 | 1.2528 | 0.6901 | 0.3801 |

## Fits over D=2..27

| model | slope | intercept | R^2 | n |
|---|---:|---:|---:|---:|
| G_vs_sqrt_logD | 0.8385 | -0.2576 | 0.9369 | 26 |
| G_vs_logD | 0.2970 | 0.3098 | 0.9272 | 26 |
| G_vs_loglogD | 0.5584 | 0.5703 | 0.9245 | 26 |

## Drops

| at D | from | to | drop | relative |
|---:|---:|---:|---:|---:|
| 3 | 0.666667 | 0.500000 | 0.166667 | 0.2500 |
| 4 | 0.500000 | 0.444444 | 0.055556 | 0.1111 |
| 9 | 0.444444 | 0.400000 | 0.044444 | 0.1000 |
| 10 | 0.400000 | 0.363636 | 0.036364 | 0.0909 |
| 11 | 0.363636 | 0.333333 | 0.030303 | 0.0833 |
| 12 | 0.333333 | 0.316384 | 0.016949 | 0.0508 |
| 13 | 0.316384 | 0.315789 | 0.000595 | 0.0019 |
| 19 | 0.315789 | 0.296296 | 0.019493 | 0.0617 |
| 27 | 0.296296 | 0.285714 | 0.010582 | 0.0357 |

## Plateaus

| from | to | value | length |
|---:|---:|---:|---:|
| 1 | 2 | 2/3 | 2 |
| 3 | 3 | 1/2 | 1 |
| 4 | 8 | 4/9 | 5 |
| 9 | 9 | 2/5 | 1 |
| 10 | 10 | 4/11 | 1 |
| 11 | 11 | 1/3 | 1 |
| 12 | 12 | 56/177 | 1 |
| 13 | 18 | 6/19 | 6 |
| 19 | 26 | 8/27 | 8 |
| 27 | 27 | 2/7 | 1 |

## Reading

The certified ladder is too short to distinguish the candidate shapes. Three one-parameter fits on D=2..27 — `G ~ c sqrt(log D)`, `G ~ c log D`, `G ~ c loglog D` — all give R^2 between 0.92 and 0.93; the data cannot separate them. Along the 8/27 plateau the effective `G/sqrt(log D)` drifts down from 0.709 at D=19 to 0.674 at D=26 (and 0.730 at D=12), then rises to 0.690 at D=27: a slow, non-monotone drift consistent with a lower-order correction, not with convergence to a constant.

The comparison with 2.219010 is only heuristic. That constant is the certified coefficient of the **N-flow** defect `log(N/r_3(N)) ~ 2.219010 sqrt(log N)`; the state identity `|states(β_3(D))| = I_3(2D)` links the two flows' *objects*, not their constants. Nothing here proves `log(1/β_3(D)) ~ 2.219010 sqrt(log D)`.

Drops are not monotone. The largest relative drop is D=3 (2/3 to 1/2, 25%), then D=4 (11.1%); the plateau transitions at D=13 (6/19 from 56/177, 0.19%), D=19 (8/27 from 6/19, 6.2%) and D=27 (2/7 from 8/27, 3.7%) are much smaller. There are 9 strict drops and 10 plateaus in D=1..27, including four long plateaus (length >= 2): 2/3 at D=1..2, 4/9 at D=4..8, 6/19 at D=13..18, 8/27 at D=19..26.

**Honest summary:** the ladder is consistent with a stretched-exponential (Behrend-type) decay, but it does not measure the exponent; D=27 is now exact (2/7), which closes the last rung but does not by itself measure the rate; D substantially beyond 27 is still the prerequisite.
