# Fixed nonoverlapping nonlinear block scores are still subject to the integer rectangle trade

26 December 2026 UTC. Companion to Dot-4c-Positional-Score-Entropy-2026-12-26, manifest 136c88e1635de307dfa5c46cb2e6404d032feF0b881fa431d9cc224af714c5c4 (SHA hex case irrelevant). It strengthens the previous block-score escape caveat; no changes to sealed prior packet.

Let B even and S above half as before. For ANY positive block width r, interpret D=S^r as an alphabet of integers in [0,Q), Q=B^r. Since S contains antipodal a,b=a+B/2, the alphabet D contains an antipodal pair A,B'=A+Q/2: use any common r−1 lower digits and these two different highest digits. Since S contains adjacent u,v=u+1, D contains U,V=U+1 by changing only its lowest digit. The 4-symbol rectangle trade of the prior packet at base Q, with A,B',U,V, produces a genuine ordinary integer AP of 4r original digits. Each endpoint and midpoint has exactly the same multiset of entire r-digit blocks.

Consequences:
1. Any position-independent score depending only on the complete histogram of nonoverlapping r-digit blocks fails universal protection of all full-product fibres at every length n≥4r with complete blocks and common suffix padding. Blocks may have arbitrary nonlinear internal features; no score range assumption.
2. Position-dependent additive scores of entire blocks are covered by the same subset-sum collision proof: number of independent reset rectangles m=floor(n/(4r)), if image size R has R²<2^m. Any position-independent block-histogram features are free (already equal).
3. Polynomial moment positional weights also fail with the analogous block-aligned Prouhet construction and length factor r. If r grows with n, the explicit witness still applies whenever n≥4r; the low-range theorem needs its stated m condition, not automatically log R=o(n).
4. This does not exclude selected clean bins, arbitrary proper subsets, overlapping windows or genuine nonadditive interaction BETWEEN blocks; no global 4c result.

The nonlinear score 0,1,4,9 on the four original rectangle states is indeed an escape from the original coordinate-additive trade at one fixed length. The present theorem explains why adding nonoverlapping fixed-size nonlinear blocks alone cannot universally solve the full product alphabet architecture: the carry rectangle simply moves across block boundaries.
