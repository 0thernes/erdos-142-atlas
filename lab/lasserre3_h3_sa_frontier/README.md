# Degree-6 Sum-of-Squares ($L_3$), Sherali--Adams ($k = 3\text{--}10$), and Q8 Interval Frontier Verification Suite

Standalone verification, multi-kernel certification, exact integer SDP certification, and multi-language differential cross-check artifacts for the linked Lasserre/SoS and Sherali--Adams obstruction chain in the Erdős #142 Atlas (`v0.22.0`).

- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA (`0_0@0thernes.art`)
- **License:** Apache-2.0 (referenced OEIS sequences such as `A003002` retain CC BY-SA 4.0)
- **Epistemic Boundary:** **Erdős Problem #142 on $r_k(N)$ remains open.** Every theorem here concerns lift-and-project relaxation barriers ($L_r$, $\mathrm{SA}_r$) on arithmetic-progression hypergraphs $H_k(N)$, not new asymptotic bounds on $r_k(N)$.

---

## 1. Linked Six-Module Zero-Mathlib Lean 4.35.0 Chain

All six modules compile under `Lean 4.35.0` with `autoImplicit = false`, `relaxedAutoImplicit = false`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, and are audited in [`../../lean/VerifyL3H3SAFrontierAxioms.lean`](../../lean/VerifyL3H3SAFrontierAxioms.lean) (`28/28` theorems strictly within `[propext, Classical.choice, Quot.sound]`):

| Module | Headline Machine-Checked Results | Kernels Verified |
|---|---|---|
| [`lean/Lasserre3BarrierH3.lean`](../../lean/Lasserre3BarrierH3.lean) | **First unconditional all-$N$ Order-3 Lasserre (Degree-6 SoS) barrier on Roth's 3-AP hypergraph:** $L_3(H_3(N)) \ge L_3^+(H_3(N)) \ge N / (1 + 1{,}500{,}000\,\lceil N^{1/3}\rceil) = \Omega(N^{2/3})$ (`lasserre3_H3_two_thirds_all_N`, `lasserre3_H3_omega_N_two_thirds`, `nonvacuity_L3_H3_N8`). | **6/6** (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`) |
| [`lean/LasserreUniversalBarrier.lean`](../../lean/LasserreUniversalBarrier.lean) | Exact arbitrary-order integer Walsh diagonalization (`bern_walsh_diag`), $L_r^+(H_{2r}(N)) \ge \frac{1}{3}N$ ($\forall r \ge 4$), $\liminf_{r\to\infty}\inf_N L_r^+(H_{2r}(N))/N \ge \frac{1}{2}$ (`lasserre_even_half_density_asymptotic`). | **6/6** |
| [`lean/LasserreKMinus2Barrier.lean`](../../lean/LasserreKMinus2Barrier.lean) | Zero-denominator integer Walsh inversion (`walsh_inversion`), sharp $L_3^+(H_6(N)) \ge \frac{11}{31}N$ (`lasserre3_H6_eleven_thirtyfirsts_all_N`, within $1.34 \times 10^{-4}$ of $1/(1+6^{1/3})$), $L_3^+(H_5(N)) \ge \frac{1}{5}N$ (`lasserre3_H5_one_fifth_all_N`), $L_r^+(H_{2r}(N)) \ge \frac{1}{3}N$ ($\forall r \ge 3$). | **6/6** |
| [`lean/Lasserre2LinearBarrier10.lean`](../../lean/Lasserre2LinearBarrier10.lean) | Sharp Order-2 Lasserre linear barrier $L_2^+(H_3(N)) \ge N/10$ for all $N$ (`lasserre2_linear_barrier_10_all_N`, 52-point `PtSpec`, $D = 60{,}000$, off-diagonal row sum $416 < 478$). | **6/6** |
| [`lean/SAFrontierExact.lean`](../../lean/SAFrontierExact.lean) | Exact zero-gap Round-2 Sherali--Adams limits $\lim \mathrm{SA}_2(H_7)/N = 186/229$ (closing the prime-5 resonance `13/16` gap), $\lim \mathrm{SA}_2(H_9)/N = 456/529$, $\lim \mathrm{SA}_2(H_{10})/N = 657/748$, plus strict Round-3 separations $\mathrm{SA}_3(H_5) \le 7/10 < 52/73$ and $\mathrm{SA}_3(H_6) \le 3/4 < 105/136$. | **5/6** (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`; `nanoda_bin` hits Windows 1 MiB stack limit `0xC00000FD` during 77-template `H10` list reduction) |
| [`lean/SA2ExactH8.lean`](../../lean/SA2ExactH8.lean) | Exact zero-gap Round-2 limit $\lim \mathrm{SA}_2(H_8(N))/N = 301/358$ (`sa2_H8_exact_limit_301_over_358`), completing all 8 consecutive lengths $k = 3\text{--}10$ matching $R(k,2) = (k-1)(k^2-3k+3)/(k^3-3k^2+5k-2)$. | **6/6** |

Standalone zero-import Palomar package (independently sealed at **6/6 kernels** + live negative tamper control rejected with `rc=1`): [`../../lean/palomar_v021/`](../../lean/palomar_v021/) (`six_kernel_palomar_receipt.json`).

---

## 2. Q8 Interval Order-2 Lasserre Floor-Gap Certification (`N = 1..50`)

- **Receipt:** [`q8_n49_n50_exact_cert.json`](q8_n49_n50_exact_cert.json) and [`../neon_spectral_sos/results/interval_l2_z2_frontier.json`](../neon_spectral_sos/results/interval_l2_z2_frontier.json)
- **Scripts:** [`certify_q8_n49_n50.py`](certify_q8_n49_n50.py), [`certify_q8_n50_dykstra.py`](certify_q8_n50_dykstra.py)
- **Certified Result (zero floating-point trust):**
  - Every integer $1 \le N \le 48$ is floor-tight ($\lfloor L_2(H_3(N)) \rfloor = r_3(N)$), certified via exact integer SoS duals at $N = 1\text{--}35$, $N = 39$ ($14.324633 < 15$, covering $36\text{--}39$ by monotonicity and $40$ by subadditivity), and $N = 48$ ($16.802545 < 17$, covering $41\text{--}48$ since $r_3(41\text{--}48) = 16$).
  - **First strict interval floor gap at $N = 50$:** exact integer $1{,}276 \times 1{,}276$ moment matrix at $D = 10^{10}$, certified strictly positive definite in exact arbitrary-precision integer arithmetic (`radix-2^{15}` split) via Sylvester--Gershgorin congruence on both $\mathbb{Z}_2$ parity blocks ($M_+ \in \mathbb{Z}^{651 \times 651}$, max off/diag $= 0.046422 < 1$; $M_- \in \mathbb{Z}^{625 \times 625}$, max off/diag $= 0.015152 < 1$; zero cross-block), establishing
    $$r_3(50) = 16 \;<\; 17 \;<\; \frac{170{,}958{,}795{,}650}{10^{10}} = 17.095879565 \;\le\; L_2(H_3(50)) \;\le\; 17.302324.$$
  - Tightens the asymptotic interval $L_2$ density corridor from $[1/10, 0.3844]$ to $[0.1000, 0.3461]$ ($17.302324/50 = 0.346046$) and pinpoints the exact smallest floor-gap threshold to $N_0 \in \{49, 50\}$.

---

## 3. Multi-Language Independent Verification & Isolated Diagnostics

All compiled artifacts are built exclusively inside temporary directories (`tempfile.TemporaryDirectory()`), leaving **zero compiled binaries** in the repository (Build Standard A24 compliant).

| File | Toolchain | Scope Verified | Receipt |
|---|---|---|---|
| [`rust_verifier.rs`](rust_verifier.rs) | Safe Rust (`#![forbid(unsafe_code)]`, `--edition=2021 -D warnings -O`) | All 6 `SAFrontierExact` + `SA2ExactH8` rational/Følner certs (`sa_frontier_certs.json`), closed-form $R(k,2)$ ($k = 3\text{--}25$), Lasserre exact inequalities | [`multilang_verification_receipt.json`](multilang_verification_receipt.json) |
| [`zig_verifier.zig`](zig_verifier.zig) | Zig 0.17 (`-OReleaseSafe`, checked `i128`) | Exact integer Walsh diagonalization ($r=2,3$), $H_3$ PSD, $R(k,2)$ ($k=3\text{--}20$), $R(5,3)=136/209$, $R(6,3)=365/501$, `SA3_H5`/`SA3_H6` | [`multilang_verification_receipt.json`](multilang_verification_receipt.json) |
| [`ap_popcnt_x64.asm`](ap_popcnt_x64.asm) + [`c_asm_kap_verifier.c`](c_asm_kap_verifier.c) | NASM (`-f win64`) + ISO C11 (`gcc -O3 -std=c11 -Wall -Wextra -Werror`) | 200,000 differential $k$-AP bitboard checks ($k=3\text{--}6$), exhaustive $r_3(1\text{--}20)$, Cantor-16 witness ($r_3(41\text{--}50)=16$), `H_3(8)` non-vacuity, negative control | [`multilang_verification_receipt.json`](multilang_verification_receipt.json) |
| [`eshkol_lasserre_curves.esk`](eshkol_lasserre_curves.esk) | Eshkol `v1.3.6-evolve` (`eshkol-run -r`) | Rational closed form $R(k,2)$ ($k=3\text{--}14$) and $1/(1+6^{1/3}) - 11/31 \approx 1.3367 \times 10^{-4}$ | [`multilang_verification_receipt.json`](multilang_verification_receipt.json) |
| [`qgtl_qrng_rct.py`](qgtl_qrng_rct.py) | Python (`n=200` paired RCT; **strictly isolated to Paper 6 methodology only**) | Properly powered paired PRNG vs QRNG-seeded greedy search on $H_3(100)$ ($p = 0.0891, d = -0.123$) and $H_6(80)$ ($p = 0.9420, d = +0.007$): **honest null result** | [`qgtl_qrng_rct_receipt.json`](qgtl_qrng_rct_receipt.json) |

---

## 4. Exact Replay Commands

```powershell
$py = 'C:\Users\Alexa\AppData\Local\Programs\Python\Python312\python.exe'

# 1. Build all 6 Lean modules + axiom auditor (zero warnings)
Push-Location lean
& "$env:USERPROFILE\.elan\bin\lake.exe" build LasserreUniversalBarrier LasserreKMinus2Barrier Lasserre3BarrierH3 Lasserre2LinearBarrier10 SAFrontierExact SA2ExactH8 VerifyL3H3SAFrontierAxioms
Pop-Location

# 2. Replay permanent regression & cryptographic parity tests (6/6)
& $py -B -m unittest lab/tests/test_lasserre3_h3_sa_frontier.py -v

# 3. Replay standalone multi-language native verification (Rust, Zig, C11+ASM, Eshkol)
& $py -B lab/lasserre3_h3_sa_frontier/run_multilang_receipt.py

# 4. Replay 6-kernel independent verification receipts (main repo + Palomar v021)
& $py -B lab/lasserre3_h3_sa_frontier/verify_six_kernels_v021.py

# 5. Replay Q8 N=48..50 zero-float Sylvester-Gershgorin SDP certification
& $py -B lab/lasserre3_h3_sa_frontier/certify_q8_n50_dykstra.py
```
