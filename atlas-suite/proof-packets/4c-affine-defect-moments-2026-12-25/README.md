# Group 21 — Carry moments, affine-coupled actual-AP obstructions, integrated defect transfer and Gu K3 cancellation cover

Seven scoped proof packets, originally developed in private and approved for publication as validated research components. No new unconditional global bound, exact constant, mathematical priority, independent registration, or complete solution to Erdős #142 is asserted.

| Packet | Scope | Evidence |
| --- | --- | --- |
| Carry Moments | Bounded sign-change moment checks and linear syndrome barrier for specified full-pair-cover architectures; conditional transfer needs a valid high-rate family. | Three finite arithmetic Lean declarations, fresh same-kernel replay and exact Python controls; full VC/graph argument analytic, not end-to-end Lean. |
| Affine Symmetric ActualAP | Sufficient explicit low spectral-complexity conditions force actual no-wrap 3AP in the symmetric affine-coupled partial set. | Analytic Fourier count and exact sector controls, not merely a failed sufficient certificate. |
| Affine Asymmetric ActualAP | Generalization to arbitrary asymmetric B,U under tighter spectral-complexity conditions; actual 3AP existence. | Analytic convolution/autocorrelation lower bound and exact checks; not a universal partial-fiber obstruction. |
| Complementary Translate Gate | Exact carry/residual identities and a sufficient complementary relation gate for translations of low fibers. | Analytic scoped restriction and exact finite positive witness/checks; not a global 4c bound. |
| Integrated Defect Transfer | Conditional vector-score transfer using integrated small-defect mass, not pointwise positivity; requires actual density/tube/score hypotheses. | Analytic proof, exact finite analogue controls; no constructed asymptotic family or Lean claim. |
| Gu K3 Cancellation Cover | Exact regular interior signed-square cancellation and conservative measurable affine-window cover for the pinned Gu depth-three geometry. | Analytic chart bounds plus exact rational verification; not a full Gu theorem replay, not a new 4c coefficient. |

| Polynomial Low Shift ActualAP | Actual ordinary short AP in fixed-degree nonlinear low translations under explicit low-spectral mask hypotheses; arbitrary high-spectral masks not constrained. | Analytic elementary Weyl bound and exact finite controls, not Lean or general 4c proof. |

Original SHA256SUMS for all seven source packets were verified completely; `source-provenance.json` records original manifest and original/public hashes, explicitly excluding the compiled `.olean`. PDF notes are the locally authored mathematical packets, not third-party source PDFs. `portable-replay.json` records independent isolated reruns of all seven scripts with normalized byte-identical result JSON and a fresh same-kernel check of CarryMoments.lean. Same-kernel replay is not an independent kernel implementation.

## Replay

For each subfolder run `python -B verify.py` (Integrated Defect Transfer: `python -B exact-controls.py`), using Python 3.12. The output JSON is expected to match exactly after newline normalization. Run commands in a disposable copy or compare newly generated exact output to the manifest. For Carry Moments run `lean +leanprover/lean4:v4.36.0 -o CarryMoments.olean CarryMoments.lean` and `leanchecker +leanprover/lean4:v4.36.0 --fresh CarryMoments` (directory in LEAN_PATH). Open authored PDFs or corresponding editable LaTeX sources for analytic scope; the Gu K3 HTML is an auxiliary exact visual, not a full source proof.

Gu/Lewis primary sources remain cited at immutable commits; no private originals or third-party source material are redistributed.
