# Group 35: refined memory gain, score barriers, sparse correction
Four scoped analytical proof components, each with exact reproducible arithmetic controls. No global 4c coefficient, full C07, new Lean result, or claim of novelty.

* Refined memory bonus: nine positive exact rational source margins, source-faithful low-selector arbitrary-memory and upper-envelope inequalities at old lambda only; literal incoming physical profile remains unproved.
* Signed strong convexity: two-copy full-rank law for strict positive/negative smooth interior branches, first-moment scalar-layer obstruction only.
* Finite-vector aggregate: fixed finite dimension, nonaffinity and interior defect-hull hypotheses; first-moment additive layer deletion only. No general deletion lower bound.
* Sparse carry correction: exact conditional checksum construction for sublinear one-sign carries with subexponential redundancy. No improved uniform input family constructed.

## Reproduction
In each standalone subfolder use Python 3.12, run python verify.py and compare exact results with result.json. For RefinedMemoryBonus, use python verify.py MEMORY_RECEIPT COEFFICIENT_JSON in a disposable copy. MEMORY_RECEIPT is previously published Group29 Dot-C07-MemoryShiftEnvelope-2026-12-25/numeric-receipt.json; exact input hash pinned. COEFFICIENT_JSON is scripts/cert_data_12288.json at public repo commit 67b940d126e6a5996c187634c2cc902e290dd00e. The verifier uses gh CLI to retrieve pinned upstream verify.py and verifies its source hash before executing; it compares exact coefficients against the previously validated memory receipt. No raw third-party input is distributed. Original source manifests were checked in full; portability edits only change input paths and expected hash binding.
