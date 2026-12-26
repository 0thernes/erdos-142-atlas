# Actual q215 compatible-path lexicographic moment certificate

**Scope: fixed full 17-letter kernel powers and all free-digit lifts, not arbitrary proper selected alphabets or global 4b.** The new exact cover uses compatible paths with a 5-coordinate reset and strict first-difference in coordinate 43, despite cycles in each projection. Holder and uniform free-digit sampling give a component upper bound for arbitrary feasible widths. One-block all-depth f ≥ 1/37 fails alpha ≥ .758; mixed depth-two/three gives f ≥ .02652 impossible at alpha ≥ .758076596813 for depth ≥ 2. Existing depth-six q215 contribution .026495054335779 is below the ceiling; not contradicted. The lower schedule on the same actual source kernel at f=1/38 gives strict alpha=.7581 for that component only; no strict total multi-component budget is asserted. No Lean or global record.

- paper.tex / paper.pdf: own mathematical derivation, with wording clarified (independently chosen schedule on actual source K).
- source-provenance.json: immutable public source pin and primary/independent seals. No source kernel bytes are redistributed.
- candidate-2block.json and candidate-widths.json: own exact rational path/width candidates in public source ordering.
- primary-receipt.json and independent-receipt.json: exact aggregate historical results.
- independent-review.md: independent scoped proof review.
- verify.py: portable Python standard-library exact arithmetic and path-coverage tests, no source dependency. It does not validate source graph edges or physical feasibility.
- verify-source.py: full reproducible independent source-linked check. Obtain exact public source from the pinned URL in source-provenance.json (or git show from that commit); save it locally and run `python verify-source.py --source q215_kikuchi_d6.json`. The checker authenticates SHA256 first and independently reconstructs source graph, reset, path factorization and widths. It accepts no optimization claims.

Run `python verify.py` for the portable arithmetic check. MANIFEST.sha256 binds included files. No raw private source rows, logs or machine paths.
