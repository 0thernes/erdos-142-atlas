# Group 41: shifted corners and mixed-category histogram obstructions

Two scoped analytic results. Both independently exact replays matched original sealed receipts.

- Shifted half-bit/next-digit residue lift realizes a literal corners subpattern, not all carry APs. A same-invariant Hamming diameter argument bounds complete lift density by 2^-n V(n,min(2s,n)), for all sparse-negative-carry families in this architecture. The diagonal corner-free label set contains an all-negative carried AP after complete lifting. Primary benchmark verified: Christandl, Fawzi, Ta, Zuiddam (ITCS 2022), Theorems 3 and 26, lower bound (39^(1/3))^n/poly(n), normalized rate 0.8478028607535417. Its hypothetical 4c coefficient 1.380432570984184 is NOT achieved, because the transfer premise fails. Original paper link/DOI in provenance, no raw PDF.
- Mixed same-digit category/residue alphabets have a balanced four-column carry trade whenever >half labels allowed, so no positive-margin telescoping additive label score on every such transition. Complete histogram unions with fixed q,r and s=o(d) have rate at most floor(qr/2)/(qr). Proper subfibers, arbitrary partial selections and unrestricted 4c are not ruled out.

Each packet: Python 3.12, python verify.py; compare stdout JSON to result.json. Original authored proof/code only. No Lean or novelty claims.
