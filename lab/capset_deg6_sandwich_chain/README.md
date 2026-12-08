# Degree-6 Cap-Set Sandwich & Universal Prime-Resonance 4-Link Frontier Chain

**Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`)
**Affiliation:** Independent Researcher, Spokane, WA, USA
**License:** Apache-2.0

## Overview

Polyglot multi-kernel verification suite backing the 4-link frontier chain formalized in zero-Mathlib Lean 4.35.0:

1. **Link 1 (`Lasserre3CapSetCert`, `Lasserre3CapSetPairs`, `Lasserre3CapSetBarrier`):**
   Unconditional all-dimension Degree-6 nonnegative Lasserre cap-set barrier $L_3^+(H_3(\mathbb{F}_3^n)) \ge 3^n / 6$ ($\forall n \in \mathbb{N}$), plus sharp exponential Ellenberg–Gijswijt gap $6 \cdot 2756^n < 3000^n$ ($\forall n \ge 22$).
2. **Link 2 (`Lasserre3CapSetUpper`):**
   Choice-free all-dimension ($n \ge 4$) Shear-Fourier Degree-6 upper bound $L_3^{\mathrm{SF}}(H_3(\mathbb{F}_3^n)) \le \bigl(\frac{47}{200} + \frac{99}{200 \cdot 3^{n-2}}\bigr) 3^n \le \frac{29}{100} \cdot 3^n$, narrowing the asymptotic window of Degree-6 relaxation values by exact ratio $765/287 \approx 2.666\times$ to $[1/6, 47/200]$ (Degree-6 relaxation values: lower point $\mu_{\mathrm{cap},3}$ ($\ge 3^n/6$) for `FeasibleL3PlusF3`; upper $47/200+99/(200\cdot 3^{n-2})$ for `ShearFourierFeasible` ($L_3^{\mathrm{SF}}$, $n\ge 4$); predicates linked only at $n=4$; nestedness for $n\ge 5$ not formalized) and strictly separating Degree-6 below $L_2^{\mathrm{loc}+}(H_3(\mathbb{F}_3^n)) \ge 3^{n-1}$ by at least $\frac{13}{300} \cdot 3^n$, plus direct Link 1 × Link 2 compatibility at $n = 4$.
3. **Link 3 (`Lasserre3CapSetF33Exact`):**
   Exact full-integer floor separation on $\mathbb{F}_3^3$:
   $$\alpha_3(\mathbb{F}_3^3) = 9 \le L_3^{\mathrm{SF}}(H_3(\mathbb{F}_3^3)) \le \frac{91}{10} < 10 < \frac{52}{5} \le L_2^+(H_3(\mathbb{F}_3^3))$$
   via an unconstrained Degree-6 dual (zero nonnegativity assumptions) and a literal zero-symmetry 379-row Order-2 PSD moment matrix.
4. **Link 4 (`SA2PrimeResonanceAllOddP`):**
   Universal infinite-window coprime-step Sherali–Adams Round-2 no-go theorem ($\forall k \ge 5$) with odd unit-determinant convergent law ($p_m R_D - q_m R_N = +1$) and sharp non-coprime break $-(k - 2) < 0$, paired with exact prime rung $\lim \mathrm{SA}_2(H_{17}(N))/N = 3856 / 4129$ (extending the unbroken machine-checked exact $\mathrm{SA}_2$ Rook-Duality ladder across 15 consecutive rungs $3 \le k \le 17$).

## Verification Commands

- Lean 4.35.0 multi-kernel audit + live negative tamper: `python -B lab/capset_deg6_sandwich_chain/run_six_kernels.py`
- Zero-import Palomar bundle (`lean/palomar_capset_deg6_sandwich/`): `python -B lean/palomar_capset_deg6_sandwich/run_palomar_six_kernels.py`
- 6-toolchain polyglot native & exotic verifiers (builds inside temp dir; zero leftover binaries):
  `python -B lab/capset_deg6_sandwich_chain/run_all_verifiers.py`
- Permanent regression tests:
  `python -B -m unittest lab/tests/test_capset_deg6_sandwich_chain.py -v`

## Quarantine Policy

Exploratory quantum/QRNG diagnostics live strictly inside `quantum_quarantine/` and report an honest null RCT (zero quantum-advantage claim). They are completely isolated from the pure-mathematics journal manuscript (`papers/journal/paper21-capset-deg6-sandwich-and-prime-resonance/`).
