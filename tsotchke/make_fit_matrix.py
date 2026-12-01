# SPDX-License-Identifier: Apache-2.0
import csv
from pathlib import Path

rows = [
    ("tsotchke", "eshkol", "language / AD / optimization", "native automatic differentiation, tensors, LLVM", "variational-constant measure optimization; digit-weight search", "evaluate one-parameter tilt by native AD; broader optimization open", "high", "native experiment, one selected family"),
    ("tsotchke", "moonlab", "quantum simulator / annealer", "Ising/QUBO transverse-field annealer, statevector 32q, tensor networks", "max AP-free set as 3-body Ising/QUBO; large-N heuristic", "classical SA baseline vs exact r3(N), N=20..40", "high", "Python emulation matched 19 of 21 known values; native Moonlab partial trace tested separately on [7]"),
    ("tsotchke", "quantum_geometric_tensor", "quantum geometry", "QGT, Fubini-Study, Fisher, natural gradient", "optimal measure on the sphere; natural-gradient flow", "natural-gradient solve of the entropy functional", "high", "proposed; related spin-path metric evaluated with NumPy and SciPy"),
    ("tsotchke", "spin_based_neural_network", "spin systems / NQS", "RBM/NQS, VMC, Ising, partition functions", "entropy bridge I3(N) vs r3(N); Lee-Yang zeros", "closest-zero scaling; VMC at N>60", "high", "Python fit to finite roots; donor RBM untested"),
    ("tsotchke", "libirrep", "representation theory", "SO(3)/SU(2)/O(3)/SE(3), SH, Wigner-D, CG", "Fourier/spherical decomposition of Behrend spheres", "irrep content / design strength of the sphere indicator", "medium", "proposed"),
    ("tsotchke", "PIMC", "path integral MC", "imaginary-time path integral, partition function", "free energy of the hard-core model on H3(N)", "imaginary-time estimate of log I3(N)", "medium", "proposed"),
    ("tsotchke", "PINN", "physics-informed NN", "PDE residual losses, inverse problems", "Euler-Lagrange equation for the optimal measure", "solve the continuum variational PDE", "medium", "proposed"),
    ("tsotchke", "tensorcore", "tensor acceleration", "simdgroup_matrix / Apple Silicon matmul kernels", "transfer matrices, exact enumeration, SA_R2", "speed up I3(N) or SA_R2 certificates", "medium", "engineering"),
    ("tsotchke", "rosette-wire", "verifiable execution", "replay, provenance, cross-runtime execution", "certificate provenance and replay", "wrap the atlas certificate pipeline", "high", "engineering"),
    ("tsotchke", "llm-arbitrator", "multi-model orchestration", "MCP framework for model arbitration", "seat merge / adversarial review", "automate the claim-graph merge", "high", "engineering"),
    ("tsotchke", "classical_rng", "randomness", "fast C RNG", "randomized construction search", "variance of random digit-set samples", "medium", "proposed"),
    ("Tsotchke-Corporation", "quantum-quake", "quantum-inspired engine", "auditable quantum/quantum-inspired runtime", "independent annealing/QUBO check", "cross-check the Moonlab baseline", "medium", "proposed"),
    ("Tsotchke-Corporation", "ulg", "law graph", "Universal Law Graph runtime", "offline comparison of independent numerical runs", "inspect calibration and error-report design", "medium", "method review; AP-specific implementation open"),
    ("Tsotchke-Corporation", "GeoRefine", "codec / compression", "bit-exact model codec, verification", "compressibility of extremal sets", "measure the code length of extremizers", "low-medium", "proposed"),
    ("Tsotchke-Corporation", "bonsai-fidelity-study", "fidelity study", "low-bit model fidelity analysis", "fidelity of finite approximations", "error analysis of asymptotic fits", "low", "proposed"),
    ("tsotchke", "gpt2-basic", "portable inference", "DOS/486 fixed-point transformer", "low-precision certificate replay", "fixed-point replay of a bound", "low", "proposed"),
    ("tsotchke", "simple_mnist", "minimal C NN", "two-hidden-layer C network", "low-memory solver template", "none direct", "low", "none"),
    ("tsotchke", "asteroids", "C game", "game loop in C", "engineering template", "none direct", "none", "none"),
    ("tsotchke", "quantum_rng", "randomness", "software state-vector sampling with system entropy", "stochastic search provenance", "record full witnesses and random inputs", "low", "proposed"),
    ("Tsotchke-Corporation", "Quantum-RNG-API", "randomness API", "REST API over quantum_rng v3", "reproducibility", "seed provenance", "low", "proposed"),
    ("Tsotchke-Corporation", "SolanaQuantumFlux", "randomness service", "Solana randomness SDK", "attestation", "none direct", "low", "none"),
    ("Tsotchke-Corporation", "pq-consensus-bandwidth", "post-quantum networking", "CometBFT post-quantum sizes", "none", "none", "none", "none"),
    ("Tsotchke-Corporation", "logo-lab", "visual identity", "Möbius material lab", "communication", "none", "none", "none"),
    ("tsotchke", "homebrew-moonlab", "packaging", "Homebrew tap", "reproducibility", "install path", "low", "none"),
    ("tsotchke", "homebrew-eshkol", "packaging", "Homebrew tap", "reproducibility", "install path", "low", "none"),
    ("Tsotchke-Corporation", "OBLITERATUS", "refusal geometry", "mechanistic interpretability fork", "meta/abliteration", "none", "none", "none"),
    ("Tsotchke-Corporation", ".github", "org profile", "organization profile", "none", "none", "none", "none"),
]

out = Path(__file__).resolve().parent / "FIT_MATRIX.tsv"
with out.open("w", encoding="utf-8", newline="") as f:
    w = csv.writer(f, delimiter="\t", lineterminator="\n")
    w.writerow(["owner", "repo", "domain", "machinery", "erdos_gap", "experiment", "fit", "status"])
    w.writerows(rows)
print(f"{len(rows)} rows -> {out}")
