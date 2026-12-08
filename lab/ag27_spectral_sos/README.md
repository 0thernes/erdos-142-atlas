# `AG27` / Paper 19 Four-Link Verification Suite (`lab/ag27_spectral_sos/`)

- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
- **License:** Apache-2.0
- **Companion Paper:** `papers/journal/paper19-walsh-hoffman-and-supercritical-sos/`
- **Primary Lean 4.35.0 Modules:**
  - `lean/Z4WalshHoffmanCollapse.lean` (Link 1: Walsh–Hoffman $\Omega(4^n/n)$ collapse, $(\mathbb{Z}/4\mathbb{Z})^5 \in [428, 488]$, folded 7-cube $22 \le \alpha(\square_7) \le 26$)
  - `lean/LasserreLocalizingCriticalAllR.lean` (Link 2: All-order $r \ge 3$ critical-diagonal full-localizing Lasserre barrier with zero density loss)
  - `lean/LasserreSuperCriticalAllK.lean` (Link 3: Universal $k \ge 3$ super-critical full-localizing Lasserre barrier $L_k^{\mathrm{loc}+}(H_k(N)) = \Omega_k(N^{1-1/k})$)
  - `lean/Lasserre2DPhaseDiagramMaster.lean` (Link 4: Complete 2D full-localizing Lasserre phase diagram for ALL $2 \le r \le k, k \ge 3$ + unified 4-link master theorem)
  - `lean/VerifyAG27Axioms.lean` (`38/38` headline theorems strictly within `[propext, Classical.choice, Quot.sound]`)
  - `lean/palomar_ag27_spectral_sos/` (Standalone zero-import Palomar package: `Challenge`, `Solution`, `NonVacuity`, `AdversarialTests`)

## 8-Toolchain Cross-Verification Matrix

1. **6 Independent Lean 4.35.0 Kernels (`run_six_kernels_ag27.py`):** `lean -DwarningAsError=true`, `leanchecker`, `leanchecker-paranoid`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin` (`unpermitted_axiom_hard_error=true`), plus 2 live mathematical `Type mismatch` negative tamper controls.
2. **Python 3.12 Exact `Fraction` / `int` (`verify_ag27_exact.py`):** Exhaustive $1024 \times 1023$ 4-AP check of the 428 witness (`23×16 + 6×8 + 3×4`), folded 7-cube Parseval identity, projective incidence (`15` per point), macroscopic collapse `n=6..12`, `ceilKthRoot` (`1,005` cases), `kapTwin3` (`1,560` twins incl. sharp `v = 4u` boundary `[0, 2]` at `(1, 4)`), exact Shifted-Bernoulli Möbius Rank-1 identity, and zero-row localizing checks on `H_3(7)` & `H_4(8)`.
3. **Safe Rust `#![forbid(unsafe_code)]` (`verify_ag27_rust.rs`):** Bit-exact cross-check of 428 witness, folded 7-cube, `2,814` `kapTwin3` twins (`0 ≤ u < v < 80`), `i128` Shifted-Bernoulli Möbius Rank-1 identity (`5/5`), and `ceilKthRoot` (`2,505/2,505`).
4. **Zig 0.17 `-OReleaseSafe` + Inline x86-64 `popcntq` ASM (`verify_ag27_zig.zig`):** Independent bit-exact verification using hardware `popcntq`.
5. **C++20/OpenMP + Inline x86-64 `popcntq` ASM + Dense Jacobi Spectral Solver (`verify_ag27_cpp.cpp`):** OpenMP exhaustive 4-AP check + high-precision `long double` Jacobi eigenspectra confirming exact `16` zero eigenvalues on $M_3(H_3(9))$ ($130\times 130$), exact `3` zero eigenvalues on localizing $M_2((2-\sum x_u)\mu)$ ($46\times 46$), and exact `4` zero eigenvalues on critical-diagonal localizing $M_3((3-\sum x_u)\mu)$ ($93\times 93$) with strict positivity on all non-kill rows.
6. **ISO C11 + Inline x86-64 `popcntq` ASM (`verify_ag27_c11.c`):** Minimal clean-room C11 verification of Link 1 witness, folded 7-cube Parseval, and macroscopic collapse integers.
7. **Compiled Eshkol v1.3.6-evolve AOT Higher-Order AD (`eshkol_ag27_ad.esk`):** Exact automatic differentiation of Walsh–Hoffman ratio $\rho(r) = (2r-1)/(4r)$, macroscopic deficit fraction $\delta(n)$, and super-critical exponent $\alpha(k) = 1 - 1/k$.
8. **Strictly Quarantined Tsotchke Moonlab (`libquantumsim.dll`) + QGTL + `quantum_rng` RCT (`moonlab_qgtl_qrng_ag27_rct.c`):** 6-qubit folded 7-cube & 12-qubit $H_3(12)/H_4(12)$ partial-trace checks + 80-trial pre-registered honest null RCT (zero quantum-advantage claim; completely isolated from pure-math Paper 19 and all Lean proofs).

## Reproduction

```powershell
python lab/ag27_spectral_sos/run_six_kernels_ag27.py
python lab/ag27_spectral_sos/run_native_suite_ag27.py
python -B -m unittest lab/tests/test_ag27_spectral_sos.py -v
```

All native executables are compiled inside an ephemeral temporary directory and deleted immediately after execution (zero committed binaries, Build Standard A24).
