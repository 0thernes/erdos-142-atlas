# Atlas v0.26.0 · Prime-length progressions

12 December 2026 · Unrefereed · Erdős #142 remains open

The [prime-length paper](../lab/prime_thresholds/Grid.pdf) gives a computer-assisted proof of the formula in [Maran, Reddy, Sharma and Tripathi, Conjecture 4.2](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf). For every prime $p>3$, the mixed threshold is $p(p-1)+3$. It fixes the extremal size at two consecutive lengths. The written proof starts at 29. Independent searches treat the smaller primes, with an overlap check at 29.

- [Rigidity argument, explicit constructions and exact counts](../lab/prime_thresholds/README.md)
- [Mixed thresholds and a growing family with exact values](../lab/prime_thresholds/Thresholds.pdf)
- [Sparse curvature and two distinct log-concavity tests](../lab/local_curvature/README.md)

## Verification

The [prime report](../lab/prime_thresholds/verification.json) covers 11 Lean modules and five computation transcripts. The [curvature report](../lab/local_curvature/verification.json) covers seven Lean modules. The 76 declaration reports across the two packages cover components of the manuscripts. The global reduction to three distances and finite exclusion still require formalization.

The [previous release notes](RELEASE_v0.25.0.md) describe the complementary saturation and density-loss work. The fixed-length asymptotic and priority remain open questions for this release.
