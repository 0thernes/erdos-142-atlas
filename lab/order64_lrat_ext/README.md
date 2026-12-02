# Independent `cake_lpr`-Verified LRAT Refutation Certificates for Order-64 Abelian Groups (`Z_4^3 = 36`)

**Status:** Independent SAT/LRAT refutation receipts verified end-to-end by **three completely independent checkers**:
1. `drat-trim` (`s VERIFIED`),
2. Formally verified CakeML LRAT checker **`cake_lpr`** (`s VERIFIED UNSAT`), and
3. Pure-stdlib Python bitmask LRAT verifier `lab/sat/lrat_bridge.py` (`verify_lrat` & `verify_lrat_bitmask`, `ok=True`).

## Contents

- `z4cube_order64lrat.cnf` — Exact `Order64LRAT.groupTwoCounterCNF` encoding of `α_4(Z_4^3) ≥ 37` after single-orbit `AGL(2, Z_4)` alignment of slice `x = 0` to `0xee4b` (`64/64` size-10 subsets of `Z_4^2` lie in one `AGL(2, Z_4)` orbit!) and vertical shear placing `(1, 0, 0) = 16 ∈ S` (`1,030` vars, `3,766` clauses).
- `z4cube_order64lrat.trimmed.lrat` — Trimmed LRAT refutation (`3,356` add steps, `1,870` delete steps, `121,162` hints), verified `s VERIFIED UNSAT` by `cake_lpr` (`0.39s`), providing an independent SAT/LRAT corroboration of the algebraic Lean proof `Exponent4GroupBound.exact_Z4xZ4xZ4`.
