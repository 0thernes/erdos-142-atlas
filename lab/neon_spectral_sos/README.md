# Spectral-SoS Phase Transitions, Unconditional Order-2 Lasserre Barriers, and Crystal-Freezing Anomalies in Erdős Problem #142

**Author:** Alexander S. Donahue (`ORCID: 0009-0006-8168-9648`, Independent Researcher, Spokane, WA, USA · research handle: `0thernes`)
**License:** Apache-2.0 (repository code and proofs); OEIS reference data remains CC BY-SA 4.0.
**Preprint:** [`paper/Donahue_2026_erdos142_spectral_sos_frontier.pdf`](paper/Donahue_2026_erdos142_spectral_sos_frontier.pdf) *(Working Preprint — Not Peer Reviewed)*
**Status of Erdős #142:** **OPEN.** No claim is made of solving Erdős Problem #142; this module certifies a linked five-part research chain across open sub-frontiers inside the #142 landscape.

---

## Table of Contents

1. [Verification Boundary & Headline Results](#1-verification-boundary--headline-results)
2. [Directory & Artifact Index](#2-directory--artifact-index)
3. [Multi-Kernel Lean 4.35.0 Formalization](#3-multi-kernel-lean-4350-formalization)
4. [Exact Reproduction Commands](#4-exact-reproduction-commands)
5. [Open Questions & Honest Scope Boundaries](#5-open-questions--honest-scope-boundaries)

---

## 1. Verification Boundary & Headline Results

| Link | Result | Epistemic Label | Primary Verification Chain |
|---|---|---|---|
| **1A** | Exact cyclic $\mathrm{cap}_3(\mathbb{Z}_p)$ & $L_2(\mathbb{Z}_p)$ for all $10$ primes $p = 5 \dots 37$ ($704 \times 704$); $L_2(\mathbb{Z}_{41}) \le 10.848255$ ($862 \times 862$) | `proof-checked` | Pure-kernel Lean 4.35.0 (`Lasserre2CertsA..41`, 0 `sorry`, 0 `native_decide`, 0 Mathlib) + Safe Rust (`-D warnings`) + Zig 0.17.0 `i256` + live tamper controls |
| **1A+** | **Exact first prime integrality gap at $p = 41$:** $\mathrm{cap}_3(\mathbb{Z}_{41}) = 9 < 10 < 10.293788 \le L_2(\mathbb{Z}_{41}) \le 10.848255$ | `computer-assisted` | CaDiCaL 2.1.2 pure-RUP LRAT (`cap3_z41_ge10.lrat`, 6,351 lines, `rat=0`) + Safe Rust exact `i128` Cholesky-DD primal (`verify_p41_primal_gap.rs`) |
| **1B** | **Interval $L_2(H_3(N))$ frontier ($N = 14 \dots 29$):** $\lfloor L_2(H_3(N)) \rfloor = r_3(N)$ for all $16/16$ intervals; breaks $0.400$ at $N = 28$ (`0.393197`) and $N = 29$ (`0.384367`) + plateau-tail gap oscillation | `computer-assisted` | $\mathbb{Z}_2$-reflection ADMM SDP + zero-float exact Python integer SoS dual verifier (`interval_l2_z2.py`) |
| **1C** | **Unconditional all-$N$ Order-2 Lasserre barrier:** $L_2(H_3(N)) \ge \frac{1}{2} N^{2/3}$ for all $N \ge 1000$ (plus explicit all-$N \ge 1$ bound) via exact biased-Fourier single-3-AP cancellation | `proof-checked` | Pure-kernel Lean 4.35.0 (`Lasserre2BernoulliBarrier.lean`, standard 3 axioms, 0 Mathlib, multi-kernel audited) |
| **2** | **World-record top-tail log-concavity failure at $N = 104$:** $c_{26}=76{,}618, c_{27}=268, c_{28}=1 \implies \rho(104) = 0.937430 < 1$, driven by unique double-palindromic Cantor crystal $A_{104}^\star = L_{14} \cup (L_{14}+65)$ | `computer-assisted` + `proof-checked` | Counts: C++20/x86\_64-ASM + Zig 0.17.0 bit-exact + CaDiCaL SAT; crystal 3-AP-freeness, double-palindromicity & inequality: Lean 4.35.0 (`Order64AndN104.lean`, 0 axioms) |
| **3** | **3-AP Avoider–Enforcer parity paradox (both move orders)** & universal 4-AP Maker–Breaker threshold $N_{\mathrm{MB1}}(4) = 13$ ($\forall N \in \mathbb{N}$) | `proof-checked` | Pure-kernel Lean 4.35.0 (`PositionalGamesProofs.lean`, BST strategy DAGs, 0 axioms) |
| **4** | **Order-64 non-abelian Heisenberg $H_4$ commutator collapse:** $\alpha_4(\mathbb{Z}_4^3) = 36 \to \alpha_4(H_4) = 32 = \alpha_4(\mathbb{Z}_2 \times \mathbb{Z}_4 \times \mathbb{Z}_8)$ | `computer-assisted` + `proof-checked` | Upper: CaDiCaL pure-RUP LRAT (`127K`, `725K`, `127K` lines, `rat=0`); associativity, non-commutativity, strict exponent 8, maximal witnesses: Lean 4.35.0 (`Order64AndN104.lean`, 0 axioms) |
| **5** | Eshkol AD root ($3^{-1/3} N^{2/3}$), Moonlab (`libquantumsim.dll`) + QGTL Fubini–Study entanglement collapse ($S_{\mathrm{vN}}=0$ at $N=5,14$ vs $4.51$ bits at $p=13$), seeded QRNG alteration control | `empirical-audit` | Eshkol v1.3.6-evolve JIT AD, Moonlab C11 link, deterministic `quantum_rng.o` (500 trials) |

---

## 2. Directory & Artifact Index

```
lab/neon_spectral_sos/
├── README.md                          # This guide & index
├── CHECKSUMS.sha256                   # SHA-256 manifest for frozen proofs, certs, data & PDF
├── HARDENING_LOG.md                   # 3-cycle 10-class repository hardening audit log
├── lean/                              # Standalone Lean 4.35.0 package (zero Mathlib)
│   ├── lakefile.toml / lean-toolchain # Pin: leanprover/lean4:v4.35.0
│   ├── NeonSpectralSos.lean           # Root aggregator (imports all 18 modules)
│   ├── Challenge.lean / Solution.lean # Palomar statement-fidelity contract
│   ├── VerifyAxioms.lean              # Exhaustive #print axioms audit (46 theorems)
│   ├── NegativeTamperTest.lean        # Live negative control (must FAIL kernel check)
│   ├── STATEMENT_FIDELITY.md          # Statement-by-statement fidelity audit
│   ├── formalization.yaml             # Palomar metadata manifest
│   ├── comparator.json                # Multi-kernel comparator config
│   └── NeonSpectralSos/               # 18 self-contained Lean modules
├── paper/
│   ├── main.tex                       # AMS-LaTeX preprint source (0.00 pt overfull, 0 warnings)
│   ├── build_paper.py                 # Bracket-safe Tectonic compiler & log auditor
│   ├── make_figures.py                # Reproducible 300-DPI PNG + vector PDF figure generator
│   ├── fig1_cyclic_l2_vs_cap3_p41_gap.{png,pdf}
│   ├── fig2_bernoulli_n23_and_interval_l2.{png,pdf}
│   ├── fig3_n104_crystal_and_tail_failure.{png,pdf}
│   ├── fig4_games_h4_moonlab_synthesis.{png,pdf}
│   └── Donahue_2026_erdos142_spectral_sos_frontier.pdf
├── results/
│   ├── cyclic_l2_sos_certs.json       # All 11 AGL(1, Z_p) integer SoS dual certificates
│   ├── p41_first_integrality_gap_witness.json # 862x862 exact i128 Cholesky-DD primal witness
│   ├── interval_l2_z2_frontier.json   # Zero-float interval L_2(H_3(N)) certs, N=14..29
│   ├── tail_logconcavity_double_verified.csv
│   ├── extremal_sets_100_104_105.json # Unique palindromic A_104* and N=100, 105 sets
│   ├── order64_lrat_results.json      # Z_4^3 (36), H_4 (32), Z_2 x Z_4 x Z_8 (32) + SHA-256 pins
│   ├── lrat/                          # DIMACS CNFs, p=41/43 LRATs, .lrat.xz archives (all <5 MB)
│   ├── eshkol_audit.txt               # Eshkol v1.3.6 compiler-native AD output
│   ├── moonlab_qgtl_audit.json        # Moonlab entanglement + QGTL Fubini-Study output
│   ├── qrng_alteration_control.json   # Seeded QRNG alteration benchmark
│   └── six_kernel_audit.txt           # Multi-kernel Lean 4.35.0 certification transcript
├── tests/
│   └── test_neon_spectral_sos.py      # End-to-end automated regression & integrity test suite
├── verify_six_kernels.py              # 6-stage / 5-independent-kernel Lean harness
├── verify_cyclic_sos.rs / .zig        # Independent Safe Rust & Zig i256 zero-float verifiers
├── verify_p41_primal_gap.rs           # Safe Rust i128 Cholesky-DD primal lower-bound verifier
├── interval_l2_z2.py                  # Z_2-reflection ADMM SDP + exact integer SoS dual verifier
├── prove_cap3_p41_lrat.py             # CaDiCaL LRAT prover for cap_3(Z_41) = 9, cap_3(Z_43) = 9
├── prove_order64_lrat.py              # CaDiCaL LRAT prover for Z_4^3, H_4, Z_2 x Z_4 x Z_8
├── logconcavity_asm_omp.cpp / .zig    # Dual-engine C++20/x86_64-ASM & Zig top-tail counters
├── dump_n104_unique.cpp               # Fast bitboard extractor for N=100, 104, 105 extremal sets
├── eshkol_spectral_barrier_audit.esk  # Eshkol compiler-native AD & Taylor-tower script
├── moonlab_cyclic_qgtl_audit.c        # Moonlab libquantumsim.dll + QGTL Fubini-Study C11 audit
└── qrng_alteration_control.c          # Seeded Tsotchke quantum_rng.o empirical control
```

---

## 3. Multi-Kernel Lean 4.35.0 Formalization

The Lean package under [`lean/`](lean/) has **zero external dependencies** (no Mathlib) and is verified across five independent kernels (see [`results/six_kernel_audit.txt`](results/six_kernel_audit.txt)):
1. `lake build --wfail NeonSpectralSos Challenge Solution` + `lean -D warningAsError=true` (`0` warnings).
2. `VerifyAxioms.lean` auditing `46` headline theorems (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, strictly within `[propext, Classical.choice, Quot.sound]`, with `8` zero-axiom `[]` theorems).
3. `leanchecker --fresh NeonSpectralSos`.
4. `leanchecker-paranoid --fresh NeonSpectralSos`.
5. `leanexport` $\to$ external non-Lean-team kernels:
   - `con-leche --verified`: **`59,794` declarations accepted across all 18/18 modules** (including $p = 37, 41$);
   - `con-ron --verified`: **`59,775` declarations accepted across all 16/18 modules** (core, $N^{2/3}$ barrier, games, Order-64/$N=104$, $p = 5 \dots 31$; hits its hardcoded internal `whnfCore` fuel cap on $p = 37$);
   - `nanoda_bin`: **`60,867` declarations checked with zero typechecker errors** (strict 3-axiom allowlist, zero `Lean.trustCompiler`, covering core theory, `Lasserre2BernoulliBarrier`, `PositionalGamesProofs`, `Order64AndN104`, and `Lasserre2CertsA`; larger $p = 37, 41$ lists overflow Windows's 1 MB main-thread stack in `nanoda_bin` and are independently certified by `lean`, `leanchecker`, `leanchecker-paranoid`, and `con-leche --verified`).
6. `NegativeTamperTest.lean` live negative control (cleanly rejected with non-zero exit code).

---

## 4. Exact Reproduction Commands

```powershell
$py = 'C:\Users\Alexa\AppData\Local\Programs\Python\Python312\python.exe'

# 1. Full 6-stage / 5-kernel Lean 4.35.0 certification (includes tamper rejection)
& $py lab\neon_spectral_sos\verify_six_kernels.py

# 2. Safe Rust (-D warnings) & Zig 0.17.0 (i256) zero-float verifiers + live tamper controls
rustc --edition 2021 -O -D warnings lab\neon_spectral_sos\verify_cyclic_sos.rs -o lab\neon_spectral_sos\verify_cyclic_sos_rs.exe
rustc --edition 2021 -O -D warnings lab\neon_spectral_sos\verify_p41_primal_gap.rs -o lab\neon_spectral_sos\verify_p41_primal_gap_rs.exe
Push-Location -LiteralPath 'lab\neon_spectral_sos'
& .\verify_cyclic_sos_rs.exe
& .\verify_cyclic_sos_rs.exe --tamper
& .\verify_p41_primal_gap_rs.exe
& .\verify_cyclic_sos.exe
Pop-Location

# 3. Regression & integrity test suite
& $py -m unittest discover -s lab\neon_spectral_sos\tests -v

# 4. Regenerate figures and compile AMS-LaTeX preprint (0.00 pt overfull)
& $py lab\neon_spectral_sos\paper\make_figures.py
& $py lab\neon_spectral_sos\paper\build_paper.py
```

---

## 5. Open Questions & Honest Scope Boundaries

- **Erdős #142 remains open:** None of the bounds here resolve the asymptotic formula for $r_k(N)$.
- **Linear-density Order-2 Lasserre barrier:** Our Lean theorem proves $L_2(H_3(N)) \ge \frac{1}{2} N^{2/3}$ ($\forall N \ge 1000$), separating Order-2 Lasserre from $\Theta(N^{1/2})$ random alteration by $N^{1/6}$. Whether fixed-level $L_2(H_3(N))$ reaches $\Omega(N)$ remains open.
- **First interval floor gap:** All $14 \le N \le 29$ satisfy $\lfloor L_2(H_3(N)) \rfloor = r_3(N)$; the smallest $N \ge 30$ with a floor-level gap remains open.
- **Abelian $\mathbb{Z}_8^2$:** $\alpha_4(\mathbb{Z}_8^2) \in \{28, 29, 30\}$ remains open for full symmetry-broken LRAT closure.
