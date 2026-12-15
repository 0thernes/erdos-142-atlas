# `lab/ag3q_farkas_records` — Universal Asymptotic & Finite World Records for Line-Free Sets in $\mathrm{AG}(3, q)$

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`)
- **Affiliation:** Independent Researcher, Spokane, Washington
- **Status:** Not peer reviewed. Developed with AI-assisted formalization and computational search. The asymptotic formula sought in Erdős Problem #142 remains open.

## Headline Results

### 1. Universal All-$q$ Asymptotic World Record (All Prime Powers $q$, Even and Odd)
Using a closed-form **cubic-cancelling quadratic-plus-delta** 3D line-plane flag weight (`nuCubic`) paired with the discrete $1$-secant envelope $(i - 4)(i - 5) \ge 0$ and low-secant pencil exclusion (zero parity, zero DP, zero search), we improve the published state-of-the-art upper bound of Elsholtz–Führer–Füredi–Kovács–Pach–Simon–Velich (*Period. Math. Hungar.* 2025, `arXiv:2310.03382v2`, Theorem 1.5; $r_p(\mathbb{F}_p^3) \le p^3 - 2p^2 - (\sqrt{2}-1)p + 2$, $\sqrt{2}-1 \approx 0.41421$) by **`+43.86%`** in the linear coefficient:

$$r_q(\mathrm{AG}(3, q)) \le q^3 - 2q^2 - (\alpha^* - o(1))\,q,$$

where $\alpha^* = 0.595901014827307\dots$ is the unique root in $(0, 1)$ of the quartic $\alpha^4 - 8\alpha^3 + 2\alpha^2 + 35\alpha - 20 = 0$.

Three explicit all-$q$ theorems are kernel-verified in Lean 4.35.0 (`AsymptoticBound.lean`, zero Mathlib) via reflected trivariate Bernstein homogenization:
- `AG3Q.no_blocker_7_12`: for all $q \ge 300$, $|B| \ge 2q^2 + \lfloor \frac{7}{12} q \rfloor + 1$ ($0.58333\,q$).
- `AG3Q.no_blocker_059`: for all $q \ge 600$, $|B| \ge 2q^2 + \lfloor \frac{59}{100} q \rfloor + 1$ ($0.59000\,q$).
- `AG3Q.no_blocker_0595`: for all $q \ge 15000$, $|B| \ge 2q^2 + \lfloor \frac{119}{200} q \rfloor + 1$ (**$0.59500\,q$**, **`+43.65%`** over Elsholtz et al. 2025).

### 2. Nine Kernel-Verified Finite World Records + Tenth Exact-DP Record ($q = 5, \dots, 25$)
Pairing a first-principles proof of the Odd/Even-Plane Parity Lemma (`Affine3DGeom.lean`) with exact integer Farkas certificates (`ParityFarkasCerts.lean`) yields:

| $q$ | Excl. $b$ | New $r_q(\mathrm{AG}(3,q)) \le$ | Elsholtz Thm 1.5 | Gain | Method | Verification |
|---:|---:|---:|---:|---:|---|---|
| 5 | 52 | 72 | 74 | $-2$ | Exact DP | Lean 4.35.0 (`ag3_5_le_72`) |
| 7 | 101 | **241** | 244 | $-3$ | Zero-DP PA | Lean 4.35.0 (`ag3_7_le_241`) |
| 9 | 166 | **562** | 565 | $-3$ | Zero-DP PA | Lean 4.35.0 (`ag3_9_le_562`) |
| 11 | 247 | **1083** | 1086 | $-3$ | Zero-DP PA | Lean 4.35.0 (`ag3_11_le_1083`) |
| 13 | 344 | **1852** | 1855 | $-3$ | Zero-DP PA | Lean 4.35.0 (`ag3_13_le_1852`) |
| 17 | 587 | **4325** | 4329 | $-4$ | Zero-DP PA | Lean 4.35.0 (`ag3_17_le_4325`) |
| 19 | 732 | **6126** | 6131 | $-5$ | Zero-DP PA | Lean 4.35.0 (`ag3_19_le_6126`) |
| 19 | 733 | **6125** | 6131 | $-6$ | Exact DP | Exact Python (`dp_cert_q19_b733.json`) |
| 23 | 1070 | **11096** | 11101 | $-5$ | Zero-DP PA | Lean 4.35.0 (`ag3_23_le_11096`) |
| 25 | 1263 | **14361** | 14366 | $-5$ | Zero-DP PA | Lean 4.35.0 (`ag3_25_le_14361`) |

*(For $q = 5$, the exact value $r_5(\mathrm{AG}(3,5)) = 70$ is proved separately in `../h5_five/`.)*

## Files & Reproduction

- `lean-toolchain`: `leanprover/lean4:v4.35.0` (zero Mathlib)
- `Affine3DGeom.lean`: Abstract incidence structures, first-principles parity lemmas, and reflected trivariate Bernstein engine (`Poly3`).
- `AsymptoticBound.lean`: Master cubic flag-weight contradiction + three all-$q$ Bernstein theorems.
- `ParityFarkasCerts.lean`: Zero-DP Parity-Affine (`PACert`) and `Option Int` DP (`DPCert`) verifiers + 9 finite theorems.
- `VerifyAxioms.lean` / `AXIOMS.txt`: Axiom audit confirming all 24 exported theorems strictly within `[propext, Classical.choice, Quot.sound]`.
- `dp_cert_q19_b733.json`: Exact integer DP certificate for $r_{19}(\mathrm{AG}(3,19)) \le 6125$.
- `verify_ag3q_records.py`: Zero-dependency Python stdlib exact-integer verification oracle (plus real geometric sanity checks on $\mathrm{AG}(3,3)$, $\mathrm{AG}(3,5)$ and 3 negative tamper controls).
- `AG3QFarkasRecords.tex` / `AG3QFarkasRecords.pdf`: Publication-ready AMS-LaTeX white paper (compiled via Tectonic, 0 warnings/overfull hboxes).
- `SHA256SUMS`: Cryptographic SHA-256 manifest of all deliverable files.

### Reproduce from scratch
```powershell
$env:LEAN_PATH = "."
lean +leanprover/lean4:v4.35.0 -DwarningAsError=true -o Affine3DGeom.olean Affine3DGeom.lean
lean +leanprover/lean4:v4.35.0 -DwarningAsError=true -o AsymptoticBound.olean AsymptoticBound.lean
lean +leanprover/lean4:v4.35.0 -DwarningAsError=true -o ParityFarkasCerts.olean ParityFarkasCerts.lean
lean +leanprover/lean4:v4.35.0 VerifyAxioms.lean
leanchecker +leanprover/lean4:v4.35.0 --fresh Affine3DGeom
leanchecker +leanprover/lean4:v4.35.0 --fresh AsymptoticBound
leanchecker +leanprover/lean4:v4.35.0 --fresh ParityFarkasCerts
python3 verify_ag3q_records.py
tectonic AG3QFarkasRecords.tex
```

## Verification Boundaries
- `Affine3DBlocker` takes the Jamison–Brouwer–Schrijver bound $|P \cap B| \ge 2q - 1$ and the standard 3D affine incidence identities as explicit hypotheses, consistent with the literature; `verify_ag3q_records.py` independently validates every field on concrete blocking sets in $\mathbb{F}_3^3$ ($b = 18$) and $\mathbb{F}_5^3$ ($b = 61$).
- `no_blocker_7_12`, `no_blocker_059`, `no_blocker_0595`, and all 9 finite theorems in `ParityFarkasCerts.lean` are kernel-checked by Lean 4.35.0 and `leanchecker --fresh` (zero `sorry`, zero custom axioms, zero `native_decide`).
- The sharpened DP bound $r_{19} \le 6125$ ($b = 733$) is verified in exact arbitrary-precision integer arithmetic by `verify_ag3q_records.py` (`dp_cert_q19_b733.json`), while $r_{19} \le 6126$ ($b = 732$) is verified in Lean 4.
