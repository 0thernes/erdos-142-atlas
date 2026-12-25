# Group 22 - Adaptive Bohr obstructions, quadratic slope selectors, finite and torus potentials

Seven scoped research components approved for publication. No new unconditional 4c coefficient, exact constant, world-first claim, independent registration or full solution to Erdős #142 is asserted.

| Packet | Mathematical scope and evidence |
|---|---|
| Adaptive Bohr | Arbitrarily adaptive translated Bohr masks have a common narrower Bohr region after a phase-cell pigeonhole step. Under explicit density/frequency hypotheses this supports a short-step actual AP obstruction. Analytic and exact finite controls only. |
| Slope Selector | Actual repeated-slope AP parameterization and analytic pair-count barrier under the stated spectral hypothesis; proposed construction route remains conditional. |
| Slope Partial Bohr | Vertex-disjoint repeated-pair packing plus a common-mask transfer under the stated Fourier and Bohr assumptions; not a universal restriction. |
| Slope Character Repair | Complete multiplicative-coset obstruction for the indicated quadratic slope architecture; analytic ordinary Weil estimate plus finite algebra/witness checks. Not a universal high-spectral obstruction. |
| Potential Tensor | Exact equality of cap and potential capacities for each fixed odd finite group; finite nonseparable witnesses and compressed integer potentials. Common-offset carry-free thickening has a separate exact density ceiling; no all-N 4c transfer. |
| Torus Potential Half Fiber | Common convex cube barrier and exact half-fiber lift under the indicated hypotheses, analytic with finite controls. |
| Odd Cyclic Modulus Potential | Exact maximum (q+gcd(q,c))/2 for the specified modulus-weighted potential inequalities in odd cyclic groups; balanced zero-cost cycle refutes positive-only peeling characterization. Five Lean arithmetic lemmas, not end-to-end formalization of the group theorem. |

## Reproduction

Originally supplied manifest hashes and original/public member hashes are listed in source-provenance.json. Exact finite scripts and their results are included with locally authored analytic mathematical notes in each README. Run the verifier in a disposable copy using Python 3.14 UTF-8 mode:

- python -X utf8 -B verify.py in each subfolder apart from Odd Cyclic Modulus.
- Potential Tensor also: python -X utf8 -B verify-compressed.py. compress.py and search.py are exploratory generators, not required replay steps; the saved witnesses are what the exact verifiers independently check.
- Odd Cyclic Modulus: python -X utf8 -B replay.py; Lean 4.36.0: lean -o OddCyclicModulus.olean OddCyclicModulus.lean, then leanchecker --fresh OddCyclicModulus with the disposable directory on LEAN_PATH.

portable-replay.json records isolated replay receipts. A same-kernel fresh replay is not an independent kernel implementation. Analytic proof notes remain analytic, and finite checks do not prove universal asymptotic statements. Excluded generated Lean binary; no private source original, third-party PDF or user document redistributed.
