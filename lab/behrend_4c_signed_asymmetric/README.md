# Signed One-Sided Second-Order Memory & Decoupled $\sigma$-Asymmetric Behrend $4c$ Candidate ($C_{4c} < 2.505332346$, $C_{\mathrm{nat}} < 2.085826$)

**Author:** Alexander Stephen Donahue ([ORCID `0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648))  
**Affiliation:** Independent Researcher, Spokane, Washington, USA (`0_0@0thernes.art`)  
**Status:** Research preprint (**not peer reviewed**; AI-assisted under human direction). Dated 15 December 2026 candidate. **Erdős Problem #142 remains open.**  
**Licenses:** Code & Lean 4 proofs [`Apache-2.0`](LICENSE) · Manuscript & figures [`CC-BY-4.0`](LICENSE-DOCS)

---

## Dated 15 December 2026 candidate (Entry `4c`)

The live [Tao 4c table](https://github.com/teorth/optimizationproblems/blob/main/constants/4c.md) accessed 21 December 2026 UTC lists later starred smaller candidates. Starred table entries are not refereed world records. The figures below remain the certified conversion of this witness.

$$\lambda = \frac{145{,}129{,}603}{250{,}000{,}000} = 0.580518412 \qquad \bigl(\lfloor 10^{12}\widehat{G}(T)\rfloor = 580{,}518{,}420{,}292\bigr)$$

$$C_{4c} \le \sqrt{8\log_2\!\left(\frac{250{,}000{,}000}{145{,}129{,}603}\right)} < \mathbf{2.505332346} \quad (\text{12-dec: } 2.505332345002)$$

$$C_{\mathrm{nat}} \le \sqrt{8\ln\!\left(\frac{250{,}000{,}000}{145{,}129{,}603}\right)} < \mathbf{2.085825997} < 2.085826 \quad (\text{12-dec: } 2.085825996314)$$

| Construction | Certified $\lambda$ | $\lfloor 10^{12}\widehat{G}(T)\rfloor$ | $C_{4c}$ Bound | $C_{\mathrm{nat}}$ Bound | Verification |
|---|---:|---:|---:|---:|---|
| Alex Gu PR #840 `[Gu2026]` | `0.580518040` | `580,518,193,776` | `2.505333822*` | `2.085827314` | Python `Fraction` |
| Donahue PR #860 `[Don2026-4c]` | `0.580518344` | `580,518,346,587` | `2.505332615*` | `2.085826309` | Lean 4.35 + Python `Fraction` |
| Donahue Pillar 17 (`0TH-DISC-051`) | `0.580518347` | — | `2.505332603` | `2.085826299` | 6-Kernel Lean 4.35 + Python `Fraction` |
| Kawane PR #865 `[Kaw2026b]` | `0.580518375` | `580,518,397,616` | `2.505332492*` | `2.085826118` | Dual Python `Fraction` |
| **This Work (`v1.0.0`, Dec 15, 2026)** | **`0.580518412`** | **`580,518,420,292`** | **`2.505332346`** | **`2.085825997`** | **6-Kernel Lean 4.35 (0 Choice) + Dual Python `Fraction`** |

Even our certified $\lambda = 0.580518412$ strictly surpasses `[Kaw2026b]`'s uncertified $\widehat{G}(T) = 0.580518397616$ by $+1.44 \times 10^{-8}$, while improving the certified constant $C_{4c}$ by $\Delta C_{4c} = -1.46 \times 10^{-7}$ ($\Delta\lambda = +3.70 \times 10^{-8}$) and crossing below $C_{\mathrm{nat}} = 2.085826$.

---

## Five Synergistic Analytic Refinements

1. **Signed One-Sided Second-Order Memory Reduction:** Separates $h > 0$ from $h < 0$, replacing the coarse $A + \kappa$ affine-slope shift by exact integral bounds $A + \kappa/3$ ($h > 0$) and $A$ ($h < 0$), dropping all quadratic/mixed/cubic subtracted terms on $h > 0$ by sign positivity, and isolating $O(\kappa^3)$ cubic feedback on $h < 0$. Slashes $\varepsilon_+ = \varepsilon_- = 7/200{,}000 = 3.5 \times 10^{-5}$ ($57\times$ tighter than $1/500$ and $1{,}428\times$ tighter than Gu's $1/20$).
2. **Continuous Piecewise-Linear $Q_\pm(s)$:** Keeps the exact linear sensitivity-slope term $\kappa\alpha_1 s/(4\lambda)$ on $s < 0$ and drops it cleanly on $s \ge 0$ ($\alpha_1 = -151{,}837/10^6 < 0$).
3. **Decoupled Marked-Boundary Profile ($H(0^+) > W(1/(2B))$):** Respects the genuine asymmetry $\delta(0^+) = d_0 = 21/10{,}000 > 0 = \delta_{\mathrm{unmarked}}$, keeping $H'(t) \le 0.008286 < 1/64$ everywhere while explicitly bounding the single upward derivative jump $+\frac{B}{2}\Delta_H < 3/100{,}000$ at $x_{U,\mathrm{jump}}$ inside the chord allowance.
4. **Closed-Form $\sigma$-Asymmetric Concavity Proof ($\Phi''(t) < 0$):** Exact $z = b(t)x - 2\sigma\delta(t)$ second-derivative decomposition checked identically inside Lean 4.35.0.
5. **Two-Region Chord Allowance at $n = 49{,}152$:** Uses $W \ge 3/20$ on smooth and $x_{U,\mathrm{jump}}$ cells and $W \ge 7/20$ on the single cell containing $x_* = (r - 2/3)/B$, compressing $\Lambda - \lambda$ to $4 \times 10^{-9}$.

---

## One-Command Independent Verification

```bash
# 1. Primary zero-float exact Fraction certifier + 6/6 adversarial negative controls (~40s main, ~4m w/ controls)
python3 -I -B verify.py --dump-witness witness_n49152.json --controls

# 2. Zero-shared-code, zero-`math`, zero-float blind verifier + 6/6 blind controls (~7s main, ~31s w/ controls)
python3 -I -B verify_independent.py witness_n49152.json --controls

# 3. Constructive zero-Mathlib Lean 4.35.0 suite (0 sorry, 0 native_decide, 0 Classical.choice)
cd lean
lake build
lake env lean -DwarningAsError=true VerifyAxioms.lean
lake env leanchecker --fresh PalomarSolution
python3 run_multi_kernel_audit.py
```

See [`CLAIMS.md`](CLAIMS.md), [`LIMITATIONS.md`](LIMITATIONS.md), [`STATEMENT_FIDELITY.md`](STATEMENT_FIDELITY.md), [`REPLICATION.md`](REPLICATION.md), and [`VERIFICATION_RECEIPT.txt`](VERIFICATION_RECEIPT.txt).
