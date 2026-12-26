# Group 42: score-aware sparse carry shell barrier

Complete majority-width interval quadratic shells centered at the lower endpoint exclude an explicit central score interval when required to have at most s negative carries: every score in [kM,kM+(d-4k-4)w^2], k=s+1, M=B^2/4+1, contains a proper integer AP violating that cap, for d≥4k+4. This is an obstruction after complete final square-score selection. Under s=o(d) and growing even radix, the remaining extreme tails have vanishing exponential density root. Read analytic-review.md for independent proof checks.

Exact finite arithmetic replay matched all original controls; theorem uses classical Lagrange four-square theorem in the padding step, not a new proof. No Lean or global C4c claim. Reproduction: Python 3.12, python verify.py inside nested packet, compare stdout JSON with result.json. Three original manifest members verified in full, no external data.
