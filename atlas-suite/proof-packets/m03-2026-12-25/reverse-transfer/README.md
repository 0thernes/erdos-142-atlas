# M03: quantitative obstruction to direct integer-to-F5 transport

Status: research note, Dec 25, 2026. The finite theorem, its attaining example, residue accounting, and summed loss bound are Lean 4.35.0 checked and freshly kernel replayed. The asymptotic corollary below is a separate elementary analytical derivation, not yet formalized in Lean. No priority or publication claim.

## Statement

For every N and every injective map f:[0,N) -> F_5^n (dimension arbitrary and allowed to depend on N), count a positive-step integer four-term arithmetic progression as preserved exactly when its image in the same order is a proper four-term arithmetic progression. Injectivity makes the field step nonzero.

Let C(m)=2 floor(m/4)+min(m mod 4,2), and L(m)=m-C(m). For consecutive windows there are m=max(N-3,0), of which at most C(m) survive. This bound is sharp with no dimension restriction. The explicit attaining axis path uses four unit steps along each successive coordinate axis, resetting the direction but not the point.

For each d>0 with 3d<N, let M=N-3d, q=floor(M/d), r=M mod d. Then the number of lost progression starts of common difference d is at least
  (d-r)L(q)+rL(q+1).
This is exact as a residue-accounting lower envelope, not an assertion that all strides can attain their envelopes simultaneously.

Summing over d=1,...,floor((N-1)/3), the asymptotic proportion of lost 4-APs has liminf at least 3*pi/4-2 = 0.3561944901923449... . In particular this is >= 35.619449% of all positive-step integer 4-APs asymptotically. For N=100000 the exact summed lower envelope is 593631651 out of 1666616667 progressions (35.6189676%). No numerical claim is extrapolated from this sample.

## Proof

A preserved 4-AP window on a fixed stride chain makes three successive edge differences equal. Any three good windows among four consecutive window starts force at least five consecutive equal edge differences: their edge intervals overlap, and their union contains five edges. In F_5^n five equal edge differences sum to zero, colliding two distinct integer inputs. Thus every four consecutive starts have at most two good windows. Pad invalid starts with false, partition the valid starts into length-four blocks and one remainder, and obtain C(m). The axis path x -> (min(4,max(0,x-4j)))_j (digits read mod 5) is injective on [0,N) for sufficiently many coordinates. Its consecutive good starts are exactly those with x mod 4 in {0,1}; the mask count equals C(m).

For stride d, the valid starts [0,M) split into residue classes mod d. Exactly r classes have q+1 starts; the other d-r have q. Apply the same window bound along each chain and count disjoint classes. Lean verifies both the residue identity and the resulting exact summed lower bound, and separately verifies a simpler aggregate bound >=30% in the asymptotic limit by summing steps <=N/5 (no limiting argument formalized).

For the sharper analytic constant, express
  L(m) = sum_{k>=1} (1_{m>=4k-1} + 1_{m>=4k}).
For fixed t, the number of classes r in [0,d) with at least t valid starts is min(d,max(0,N-(t+2)d)), since r+(t-1)d must be less than M. Scale d=xN. For fixed t, dividing the sum over d by N^2 gives the Riemann sum limit
  integral_0^{1/(t+2)} min(x,1-(t+2)x) dx = 1/(2(t+2)(t+3)).
All terms are nonnegative; take a finite number of pairs t=4k-1,4k and then let the number of pairs grow. The total number of positive-step integer 4-APs is sum_{d=1}^{floor((N-1)/3)}(N-3d)=N^2/6+O(N). Consequently the liminf of the proportion lost is at least
  3 sum_{k>=1}[1/(4k+1)-1/(4k+3)] = 3(pi/4-(1-1/3)) = 3pi/4-2,
using the alternating arctangent series. No assumption on asymptotic existence of extremal embeddings, or simultaneous optimization of different strides, is used. This derives a lower bound, not an exact global extremal constant.

## Scope and implications

This rules out exact pointwise integer-to-fixed-characteristic-5 progression transport on entire intervals, even with unbounded dimension. The previous complementary F5-to-integer full-line result concerns five unordered configurations, loses at least three, and has a different denominator and direction. Neither excludes approximate, distributional, sparse-subset, varying-characteristic, or structured nilsequence transference. Neither establishes a new bound on r4(N), much less solves M03 or Erdos 142.

The relevant benchmarks are Green-Tao 2012 finite-field arXiv:1205.1330 (explicit exponent 2^-22), versus Green-Tao 2017 integer arXiv:1705.01703 (r4(N) << N/(log N)^c for some absolute c>0). Improving the former does not automatically improve the latter. The real next gate is a quantitative integer recurrence/density-increment or energy-decrement theorem, tracking full modulus threshold and local complexity budget. A proof of an explicit exponent >1 would imply the reciprocal-sum 4-AP consequence by dyadic summation, but is not established here.

## Reproduction

Pinned KFreeUpperBounds.lean: source commit 5bb09d11c7ddc6caf0731ce1529f1a7e4aca1058, exact SHA256 in receipt. Rebuild these two files with Lean 4.35.0 and LEAN_PATH pointing to their directory, then run leanchecker --fresh ReverseTransfer. Run replay.py under Python 3.12. All 26 named axiom reports contain only standard Lean axioms (propext, Quot.sound, sometimes Classical.choice); no sorryAx. Independent replay: 15,625 scalar tuples, 120 exact sharp-axis lengths, 1,075 permutation/random embeddings, 8,333 stride checks, 205,425 progression windows, 497 exact triangular formula identities, 6 negative controls.

## Authorship and credit

Research owner: Alexander S. Donahue (ORCID 0009-0006-8168-9648). AI-assisted exploratory derivation, Lean formalization and independent computational replay. No claim of novelty priority after limited literature check. Existing KFreeUpperBounds source credited to its authors and original license preserved. Not submitted, peer reviewed, or registered.

## Published packet replay
See [packet index](../README.md) for the normalized source bundle. Historical references to ZIPs, PDF, build logs and third-party snapshots refer to the original research receipt, not files distributed here. Original source hashes and normalized publication hashes are separate.
