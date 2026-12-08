# Link 4: Native Tsotchke Multi-Language Bridges (`lab/tsotchke_quantum_bridges/`)

Live native execution bridges coupling the Tsotchke toolchain (`eshkol`, `moonlab`, QGTL, `quantum_rng`)
directly to our Erdős #142 chained breakthroughs (Links 1–3) with explicit, non-hyped evidential boundaries.

## Components & Verbatim Receipts

| File | Native Toolchain / Library | Receipt |
|---|---|---|
| [`eshkol_chained_ad_audit.esk`](eshkol_chained_ad_audit.esk) | Compiled **Eshkol v1.3.6-evolve** (`Z:/Tools/eshkol/current/bin/eshkol-run.exe` → native LLVM `a.out.exe`) | [`eshkol_audit_receipt.txt`](eshkol_audit_receipt.txt) |
| [`moonlab_group_qgt_qrng.c`](moonlab_group_qgt_qrng.c) | Native **C11** (`gcc -O3 -std=c11 -Wall -Wextra -Werror`) linked directly to **Moonlab** (`libquantumsim.dll`) AND **Tsotchke Quantum RNG** (`quantum_rng.o`) | [`moonlab_qgt_qrng_receipt.txt`](moonlab_qgt_qrng_receipt.txt) |

## Key Verified Results

### 4A. Eshkol Exact Higher-Order Automatic Differentiation (`eshkol_audit_receipt.txt`)
1. **Link 1 (`Q7` Sherali–Adams All-Level Blindness, $k=3$):**
   - Exact derivatives at round $t=2$: $b_{\mathrm{hyp}}(2) = 2/5 = 0.4$ ($b' = -0.08$, $b'' = +0.032$); $b_{\mathrm{2m}}(2) = 6/13 \approx 0.461538$ ($b' = -16/169 \approx -0.094675$, $b'' = +68/2197 \approx +0.030951$).
   - Asymptotic ratio $b_{\mathrm{2m}}(t) / b_{\mathrm{hyp}}(t) \to 1$ ($1.1538 \to 1.0752 \to 1.0097$ at $t=2, 10, 100$); round sensitivity $dt^*/d\varepsilon = -2/\varepsilon^2 = -20{,}000$ at $\varepsilon = 0.01$.
2. **Link 2 ($\mathbb{Z}_4^n$ Rank-Obstruction Phase Transition at $n=3 \to 4$):**
   - Continuous rank margin $\Delta(x) = 2^x - 2 - 2x$: $\Delta(3) = 0$ (exact equality attained at $\mathbb{Z}_4^3 = 36$), exact AD slope $\Delta'(3) = 8\ln 2 - 2 = +3.545177 > 0$, exact AD curvature $\Delta''(3) = 8(\ln 2)^2 = +3.843624 > 0$, Newton root $x^* = 3.0000000000000004$, confirming strict convex onset of the $\mathbb{F}_2$-rank obstruction for every $n \ge 4$.
3. **Dec 2026 Elsholtz–Roth (`arXiv:2611.40206v1`, paper-only) Crossover Scale:**
   - $C_{\mathrm{ER}} = 2.17035$ doubles Lean-replayed 555tery ($2.219010$) at $\log_{10} N = 88.1229$ ($N \approx 10^{88.12}$), with AD sensitivity $d(\log_{10} N)/dC = +3621.98$, and doubles Behrend ($2.354820$) at $\log_{10} N = 6.1317$ ($N \approx 1.35 \times 10^6$).

### 4B. Moonlab (`libquantumsim.dll`) + QGTL + `tsotchke/quantum_rng` (`moonlab_qgt_qrng_receipt.txt`)
1. **Exact 16-Qubit (`65,536`-Amplitude) Moonlab Bipartite Entanglement & QGTL Peak Susceptibility:**
   - Every diagonal marginal matches exact integer combinatorics to `max_diag_err <= 5.551e-17` (`0.000e+00` on $\mathbb{Z}_4, \mathbb{Z}_8, \mathbb{Z}_{16}, \mathbb{Z}_4^2, \mathbb{Z}_2^4$).
   - **Order-16 structural separation (Link 2 saturation vs cyclic vs elementary abelian):**
     - $\mathbb{Z}_2^4$: $\alpha_4 = 16$, $\mathrm{deg} = 1$, purity $1.000000$, $S_2 = 0.000000$ bits, $g_{\beta\beta}^{\max} = 0.9994$.
     - $\mathbb{Z}_4^2$ (Link 2 $n=2$ saturation): $\alpha_4 = 10$, $\mathrm{deg} = 64$, purity **$1/8 = 0.125000$ exact**, **$S_2 = 3.000000$ bits exact**, $g_{\beta\beta}^{\max} = 4.8421$.
     - $\mathbb{Z}_{16}$ (cyclic): $\alpha_4 = 8$, $\mathrm{deg} = 256$, purity $3/128 = 0.0234375$, $S_2 = 5.415038$ bits, $g_{\beta\beta}^{\max} = 27.4071$ (**$5.66\times$ higher QGTL susceptibility** than $\mathbb{Z}_4^2$).
2. **Pre-Registered `tsotchke/quantum_rng` vs SplitMix64 RCT on $\mathbb{Z}_4^4$ (Order 256, Lean Upper $\le 135$):**
   - `QRNG` ($N=40$): mean $98.950 \pm 7.169$, best $116$.
   - `SplitMix64` ($N=40$): mean $99.175 \pm 7.155$, best **$120$** (statistically equivalent within $0.14\sigma$ — honest null finding: RNG source provides reproducible stochastic exploration, not algebraic proof power).
   - **Verified $\mathbb{Z}_4^4$ Lower Witness (`|S| = 120`, beats product lifts $10 \times 10 = 100$ and $36 \times 3 = 108$):**
     1 full fiber (`ffff`, size 16) + 11 half-cubes (size 8 each) + 4 quarter-cubes (size 4 each), independently verified 4-AP-free over all $256 \times 240$ order-4 progressions (`EXHAUSTIVE_4AP_FREE=TRUE`), bracketing $\alpha_4(\mathbb{Z}_4^4) \in [120, 135]$ alongside Lean's `Z4RankObstruction.upper_Z4Pow4_135`.
