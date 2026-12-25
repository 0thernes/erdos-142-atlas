# Group 26 - Universal carry-score and lexicographic vertical-slice obstructions

Three scoped research packets. No new global 4c coefficient, exact constant, solution to Erdős #142, outside priority or all-C07 closure.

| Packet | Result and boundary |
|---|---|
| Universal Carry Score | Sharp ceil(B/2) necessary support size to have ALL exact histogram-dependent score fibres AP-free at ALL lengths in ordinary integer radix B; same-histogram actual integer AP trades of length 4 (even B) and ≤4s*2^(s-1) (odd B). Nine Lean finite carry arithmetic declarations; general stationary graph and fibre theorem are analytic. Does not rule out selected score bins, partial fibres, or position-dependent scoring. |
| Lexicographic Slice LP | Analytic 2D open torus set area ≤1/3 given vertical fibre lengths ≤1/2 and absence of all proper negative root-carry APs; ≤5/16 for root support width ≤3/4. Exact finite primal/dual LP replay supports only sampled length relaxations; the continuum proof is analytic and sharp only at length-profile relaxation, not actual compatible geometric fibres. No conclusion for compensated mixed carries or general higher-dimensional recursive state geometry. |
| C07 All-Marked Baseline | Complete closed marked lower-expression residual positivity at OLD rate lambda=.580518527690 for 31 distinct class-intervals and all 24 physical bins per class; exact coverage 1. Minimum residual lower approx 2.800612392222487e-11, largest primitive error approx 1.600034176809104e-13. Strong GAP_MARK holds on only 30/31 distinct class intervals (23/24 bins per physical class); final whole chart old-rate positive below stronger threshold. 90 removable endpoint divisions and common-anchor collapsing averages explicitly checked. No complete C07, whole physical lower operator or new Lean/global bound. |

Original manifest/member pins in source-provenance.json. Every original manifest member verified before selecting public-safe author-created notes, exact certificates, and verifiers. No raw logs, compiled binaries, or third-party source/profile redistributed.

## Reproduction

Universal Carry Score: Python 3.12, python -X utf8 -B verify.py; compare exact stdout to replay.json. Lean 4.36.0: lean +leanprover/lean4:v4.36.0 -o UniversalCarryScore.olean UniversalCarryScore.lean, set LEAN_PATH to the disposable directory, then elan run leanprover/lean4:v4.36.0 leanchecker --fresh UniversalCarryScore. Scope finite helper lemmas only; same-kernel replay is not independent kernel implementation.

Lexicographic Slice LP: Python 3.14 standard library, python -X utf8 -B verify.py. This verifies exact feasible primal profiles and nonnegative rational dual combinations, not floating-point discovery solver results. search.py is optional exploratory generator.

C07 all-marked: Python 3.14 standard library, python -X utf8 -B independent_sweep.py path/to/base_profile.json. Exact public profile and upstream source pins in the packet README; no raw profile/source redistributed. Independent arithmetic replay checks all 31 byte-identical chart JSON certificates, 42,976 geometry guards, 2,642 primitive receipts, 146,025 affine-cell comparisons, 150,926 coefficients, 93 source-point enclosures and 31 corrupt-maxdev controls. Original exact source generator receipt is preserved; generator not rerun in this pass.
