# The Tsotchke Stack: 27 Repos, Mapped to Erdős #142

The November 30, 2026 Pacific audit matched 17 public repositories from the personal account and 10 from the organization against the local corpus. Each GitHub repository ID occurs once. Three are forks and 24 are original repositories under the GitHub fork classification. The corpus holds 27 Git checkouts and four separate website captures. Of the checkouts, 26 matched their public default-branch heads. Universal Law Graph's remote branch was 70 commits ahead of its local checkout. The checked inventory records both revisions, technical source blobs, repository IDs and the scope of each assessment. [Pinned catalog](../seats/astra-tsotchke-catalog.tsv) · [ULG comparison](https://github.com/Tsotchke-Corporation/ulg/compare/d3f7d9180...68093b69)

A second November 30 Pacific check compared all 27 local Git heads with each public default branch using `git ls-remote`. The same 26 matched. ULG had advanced to `44a2e87f686c`, now 75 commits ahead of the local mirror. The three public third-party memberships bring the broader inventory to 30. These checks measure source identity and membership. [ULG comparison at this check](https://github.com/Tsotchke-Corporation/ulg/compare/d3f7d9180104642e81656529cf3ee5f1c0d3d226...44a2e87f686cea9fb2d7028b63334aabb38c0fa0) · [Broader inventory and applications](../docs/research/ECOSYSTEM.md)

The subsequent local fetch brought the ULG bare mirror and the ordinary checkout’s `origin/main` to the upstream revision `44a2e87f686cea9fb2d7028b63334aabb38c0fa0`. All 75 commits are now available locally. The working branch remains at `d3f7d9180104642e81656529cf3ee5f1c0d3d226` because its local edit overlaps the upstream change to `AGENTS.md`. The edit had the same SHA-256 before and after the fetch. This distinguishes the available upstream source from the revision used by experiments in that working checkout.

## Executed experiments and mathematical evidence

- **Bounded differences.** At cutoff 39 Neon obtained the intermediate upper bound 4/17 from 5,926,046 inequalities. The subsequent exact certificate gives $\beta_3(D)=3/13$ for $39\le D\le51$. Its integer verifier and modular lower witness supply the mathematical evidence. [Intermediate receipt](../neon4-dossier/tsotchke-bridge/results/beta3_D39_4_over_17_receipt.tsv) · [Exact theorem and replay](../lab/astra_prefix_crosscheck/cutoff39.md)
- **Independence polynomial.** Neon's C++ enumeration found log-concavity failures in the last three coefficients at $N=63,64,65$. Their respective ratios are approximately 0.3919, 0.4799 and 0.7323. The finite table leaves recurrence at other jumps open. [Coefficient rows](../neon4-dossier/tsotchke-bridge/results/tail_logconcavity_58_66.csv)
- **Lean verification.** Neon reports six verification runs across five checkers for 40 named theorems. The report includes the tamper test and axiom audit. [Run transcript](../neon4-dossier/tsotchke-bridge/results/neon4_six_kernel_audit.txt)
- **Eshkol.** With native automatic differentiation, the recorded gradient for the chosen one-parameter asymptotic digit tilt is zero at the uniform measure and the second derivative is 357. This gives a strict local minimum along that family. At finite dimension 20 the measured derivative at zero is -0.84. The difference matters for interpreting numerical optima. [Program](../neon4-dossier/tsotchke-bridge/eshkol_behrend_variational.esk) · [Numerical receipt](../neon4-dossier/tsotchke-bridge/results/eshkol_behrend_variational.txt)
- **Moonlab.** The compiled CPU library's partial trace reproduces the exact complement-triple statistics of the ten largest 3-AP-free subsets of $[7]$. Among the 21 pairs of sites, precisely the pair $\{3,5\}$ determines the complement-triple count from the two membership bits. [Native readout](../lab/astra_moonlab/README.md)
- **Geometric observables.** Neon's separate spin calculation uses NumPy and SciPy to measure finite-system entanglement, level spacings and fidelity susceptibility. A relation between these observables and extremal density is open. [Numerical implementation](../neon4-dossier/tsotchke-bridge/moonlab_qgt_mbl_3ap.py)

## The one-screen verdict

| Rank | Repo | Machinery | #142 gap it attacks | Concrete experiment | Verdict |
|---:|---|---|---|---|---|
| 1 | **eshkol** | native AD, optimization, tensors, LLVM | the variational-constant measure optimization; digit-weight search | differentiate the discrete digit-tilt model | executed for one family |
| 2 | **moonlab** | Ising/QUBO annealer, statevector, tensor networks | max AP-free set as a 3-body Ising/QUBO; large-N heuristic | classical SA baseline vs exact `r₃(N)`, N=20..40 | 19/21 with independent Python code; native partial trace reported above |
| 3 | **quantum_geometric_tensor** | QGT, Fubini–Study, Fisher, natural gradient | the optimal measure on the sphere; natural-gradient flow | natural-gradient solve of the entropy functional; finite-d correction | high; proposed |
| 4 | **spin_based_neural_network** | NQS/RBM, VMC, Ising, partition functions | entropy bridge `I₃(N)` vs `r₃(N)`; Lee–Yang zeros | fit the closest-zero scaling from exact rows; VMC at N>60 | finite roots fitted in Python; donor RBM untested |
| 5 | **libirrep** | SO(3)/SU(2), spherical harmonics, Wigner-D, CG | Fourier/spherical decomposition of Behrend spheres; spherical designs | irrep content / design strength of the sphere indicator | medium; proposed |
| 6 | **PIMC** | path-integral Monte Carlo | free energy of the hard-core model on the 3-AP hypergraph | imaginary-time estimate of `log I₃(N)` | medium; proposed |
| 7 | **PINN** | PDE residual, inverse problems | Euler–Lagrange equation for the optimal measure | solve the continuum variational PDE | medium; proposed |
| 8 | **tensorcore** | tensor contractions, Apple Silicon kernels | accelerate transfer matrices / exact enumeration / SA_R2 | speed up `I₃(N)` or the SA_R2 certificates | medium; engineering |
| 9 | **rosette-wire** | verifiable execution, replay | certificate provenance and replay | wrap the atlas certificate pipeline | high; engineering |
| 10 | **llm-arbitrator** | multi-model MCP orchestration | seat merge/adversarial review | automate the claim-graph merge | high; engineering |
| 11 | **classical_rng** | fast RNG | randomized construction search (Behrend torus, Salem–Spencer) | variance of random digit-set samples | medium |
| 12 | **Tsotchke-Corporation/quantum-quake** | quantum-inspired engine | independent annealing/QUBO check | cross-check Moonlab baseline | medium |
| 13 | **ulg** | Universal Law Graph browser simulator | numerical run comparisons | inspect its offline scientific calibration framework | method review |
| 14 | **GeoRefine** | bit-exact codec, compression | compressibility of extremal sets; algorithmic information | measure the code length of extremizers | low–medium |
| 15 | **bonsai-fidelity-study** | low-bit fidelity | fidelity of finite approximations to the asymptotic | error analysis of fits | low |
| 16 | **gpt2-basic** | DOS/486 fixed-point inference | low-precision certificate replay | fixed-point replay of a bound | low |
| 17 | **simple_mnist** | minimal C NN | low-memory solver template | none direct | low |
| 18 | **asteroids** | C game loop | engineering template | none direct | none |
| 19 | **quantum_rng** | software RNG and system entropy | randomized search provenance | record inputs and full witnesses | low |
| 20 | **Quantum-RNG-API** | REST randomness | reproducibility | seed provenance | low |
| 21 | **SolanaQuantumFlux** | randomness service | attestation | none direct | low |
| 22 | **pq-consensus-bandwidth** | post-quantum sizes | none | none | none |
| 23 | **logo-lab** | Möbius visual lab | communication | none | none |
| 24 | **homebrew-moonlab** | packaging | reproducibility | install path | low |
| 25 | **homebrew-eshkol** | packaging | reproducibility | install path | low |
| 26 | **OBLITERATUS** | refusal geometry | meta/abliteration | none | none |
| 27 | **.github** | org profile | none | none | none |

## What was actually run

### 1. Annealer baseline (Moonlab / quantum-quake pattern)

`lab/tsotchke_fit/run_fit.py` implements a **3-body simulated annealer with greedy repair** (independent Python, not the Moonlab binary; the Moonlab QUBO/annealer interface is the fit). At N=20..40 it matches the exact `r₃(N)` for **19 of 21** lengths; it misses N=36 and N=37 (finds 13, exact 14). Every returned set is AP-free (checked directly). This is a useful heuristic baseline, not an exact solver, and it says nothing asymptotic.

### 2. Lee–Yang zero scaling (spin-NQS / PIMC pattern)

Neon's exact partition-function rows (`P2A`, N≤24) give the closest zero distance to the positive real axis. A log–log fit gives

`min_dist(N) ≈ 1.127 · N^(−0.627)`, R² = 0.9988 over N=4..24.

The fitted distance decreases on these 21 finite observations. A thermodynamic singularity at positive fugacity would require information about the limiting zero locations and their contribution to normalized free energy. The reported distance alone does not identify a positive limiting point. [Finite data](../lab/out/tsotchke_fit.json)

## Remaining transfer questions

| Idea | Established scope | Open mathematical or engineering dependency |
|---|---|---|
| Optimize digit measures | Native AD evaluated one one-dimensional family and dimension 20. | An improved construction requires a valid progression-free support and a proved count. |
| Anneal the finite extremal problem | A Python three-body model produced legal witnesses at all 21 lengths tested. | Moonlab's pairwise QUBO interface needs a verified quadratization before a binary comparison. |
| Sample the independence polynomial | The atlas imported finite polynomial rows and fitted numerical zeros. Published AP-free set totals reach at least 80. | Calibrating tail estimates requires known coefficients or independently bounded errors at the same length. [OEIS A051013](https://oeis.org/A051013) |
| Decompose an indicator into spherical harmonics | The donor has spherical-harmonic kernels. | A three-dimensional angular diagnostic requires a justified connection to the growing-dimensional digit construction. |
| Attach replay receipts to findings | The catalog identifies Rosette Wire's verified-program example and the arbitrator's decision flow. | A provenance record identifies an execution. Mathematical verification requires the statement, input and checking invariant. |

The unrestricted extremal function $r_k(N)$ requires an asymptotic formula across all positive differences in an interval. Finite witnesses, spectra, stationary points and replayable bounded-difference inequalities answer different mathematical questions. The relation of the experimental observables to the unrestricted asymptotic remains open.
