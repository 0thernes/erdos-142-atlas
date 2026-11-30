# The Tsotchke Stack: 27 Repos, Mapped to Erdős #142

**Audit date:** 2026-12-01. **Source:** GitHub API (`tsotchke`, 17 public repos; `Tsotchke-Corporation`, 10 public repos), plus local copies in `C:\Users\Alexa\black-hole-simulation-lab` (quantum_rng), `C:\Users\Alexa\OneDrive\Pictures\[Coding Exercises]\Eshkol`, and the local mega-atlas. The owner says 30; 27 public repos are visible (the other 3 may be private, archived, or forks not listed). READMEs are saved under `tsotchke/readmes/`; the inventory is `tsotchke/REPOS.tsv`.

**Rule:** a repo is a *fit* only if it supplies a method, a kernel, or a verification pattern that attacks a named gap in `ATLAS.md`, `PROGRAMS.md`, `HYPOTHESES.md`, or `FINDINGS.tsv`. Otherwise it is listed with fit `none`, not inflated.

## Live results from the bridge (Neon 4, 2026-11-30)

- **β₃(39..51)=3/13 exactly**; the cutoff-39 certificate closed 13 cutoffs, and D=52 is the new open rung. The earlier `4/17` step remains an intermediate result (5,926,046 inequalities).
- **Log-concavity failures recur at N=63–65** (ratios 0.3919, 0.4799, 0.7323), at the next crystalline jump.
- **40/40 `Neon4Erdos142` theorems pass five Lean kernels / six runs**; 0 sorry, 0 custom axioms, tamper rejected.
- **Eshkol exact-AD variational audit:** the uniform 1D measure is a strict local minimum (Hessian +357); the ripple coefficient `0.1020148/√ln N → 0`; beating Behrend needs 2D/4D blocks.
- **Moonlab/QGTL/MBL:** extremizer entanglement oscillates 0→5.07 bits; the Pal–Huse ratio approaches the GOE value 0.5307; Fubini–Study peaks at N=9,11,12.

Full report: `neon4-dossier/tsotchke-bridge/TSOTCHKE_ERDOS142_BRIDGE.md`.

## The one-screen verdict

| Rank | Repo | Machinery | #142 gap it attacks | Concrete experiment | Verdict |
|---:|---|---|---|---|---|
| 1 | **eshkol** | native AD, optimization, tensors, LLVM | the variational-constant measure optimization; digit-weight search | maximize entropy with fixed second moment under AD; compare the implied constant to 2.219010 | high; proposed |
| 2 | **moonlab** | Ising/QUBO annealer, statevector, tensor networks | max AP-free set as a 3-body Ising/QUBO; large-N heuristic | classical SA baseline vs exact `r₃(N)`, N=20..40 | high; **tested** (19/21) |
| 3 | **quantum_geometric_tensor** | QGT, Fubini–Study, Fisher, natural gradient | the optimal measure on the sphere; natural-gradient flow | natural-gradient solve of the entropy functional; finite-d correction | high; proposed |
| 4 | **spin_based_neural_network** | NQS/RBM, VMC, Ising, partition functions | entropy bridge `I₃(N)` vs `r₃(N)`; Lee–Yang zeros | fit the closest-zero scaling from exact rows; VMC at N>60 | high; **partially tested** |
| 5 | **libirrep** | SO(3)/SU(2), spherical harmonics, Wigner-D, CG | Fourier/spherical decomposition of Behrend spheres; spherical designs | irrep content / design strength of the sphere indicator | medium; proposed |
| 6 | **PIMC** | path-integral Monte Carlo | free energy of the hard-core model on the 3-AP hypergraph | imaginary-time estimate of `log I₃(N)` | medium; proposed |
| 7 | **PINN** | PDE residual, inverse problems | Euler–Lagrange equation for the optimal measure | solve the continuum variational PDE | medium; proposed |
| 8 | **tensorcore** | tensor contractions, Apple Silicon kernels | accelerate transfer matrices / exact enumeration / SA_R2 | speed up `I₃(N)` or the SA_R2 certificates | medium; engineering |
| 9 | **rosette-wire** | verifiable execution, replay | certificate provenance and replay | wrap the atlas certificate pipeline | high; engineering |
| 10 | **llm-arbitrator** | multi-model MCP orchestration | seat merge/adversarial review | automate the claim-graph merge | high; engineering |
| 11 | **classical_rng** | fast RNG | randomized construction search (Behrend torus, Salem–Spencer) | variance of random digit-set samples | medium |
| 12 | **quantum-quake** | quantum-inspired engine | independent annealing/QUBO check | cross-check Moonlab baseline | medium |
| 13 | **ulg** | Universal Law Graph | invariant/law mining from the registers | mine plateau/period invariants | medium; speculative |
| 14 | **GeoRefine** | bit-exact codec, compression | compressibility of extremal sets; algorithmic information | measure the code length of extremizers | low–medium |
| 15 | **bonsai-fidelity-study** | low-bit fidelity | fidelity of finite approximations to the asymptotic | error analysis of fits | low |
| 16 | **gpt2-basic** | DOS/486 fixed-point inference | low-precision certificate replay | fixed-point replay of a bound | low |
| 17 | **simple_mnist** | minimal C NN | low-memory solver template | none direct | low |
| 18 | **asteroids** | C game loop | engineering template | none direct | none |
| 19 | **quantum_rng** | Bell-verified RNG | reproducible random seeds | seed provenance | low |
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

This is a finite power-law fit, not a phase-transition proof. It is consistent with the zeros approaching the positive real axis, which would make the hard-core model singular at a positive fugacity; the all-N limit is open. The raw rows are in `neon4-dossier/lab/results/probe_spinglass_fourier_games.json`; the fit is in `lab/out/tsotchke_fit.json`.

## The five experiments worth doing next

1. **Eshkol / QGTL natural-gradient variational constant.** Solve the finite-dimensional entropy maximization under a fixed second moment; measure the gap to 2.219010 as `d` grows. This is the cleanest constructive route to the constant.
2. **Moonlab / quantum-quake annealing at N=41..60.** The Python baseline already matches 19/21; test whether the annealer's failure at N=36,37 is a schedule artifact or a ruggedness signal. A QUBO quadratization is required for the literal Moonlab API.
3. **Spin-NQS / PIMC at N>60.** Exact `I₃(N)` stops at 60; a VMC/RBM estimate of `log I₃(N)/r₃(N)` would extend the entropy bridge beyond the exact wall.
4. **libirrep spherical decomposition.** Compute the SO(3) irrep content of the Behrend sphere indicator. If the sphere is concentrated in low irreps, that is a structural reason for its AP-free property; if not, the Fourier route is dead.
5. **Rosette-wire / llm-arbitrator provenance.** Wrap the certificate pipeline and the seat merge in a verifiable replay; this is engineering, but it is what keeps the atlas self-correcting at scale.

## What this stack does **not** do

No repo in the 27 proves an asymptotic, a limit, or a constant for `r_k(N)`. The stack is a set of numerical, geometric, and verification instruments. The fit is real, but the mathematical content still has to be proved; the annealer and the Lee–Yang fit are finite experiments.
