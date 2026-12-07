# Paper 9: Zero-Residual Degree-4 and Super-$N^{2/3}$ Degree-6 Sum-of-Squares Cap-Set Barriers on $\mathbb{F}_3^n$ and Standalone Degree-6 Linear Blindness for Four-Term Progressions

- **Author:** Alexander Stephen Donahue (ORCID: `0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
- **License:** Apache-2.0
- **Epistemic Status:** Unrefereed preprint; no minted DOI. **Erdős Problem #142 on $r_k(N)$ remains open.**
- **Target Venue:** *SIAM Journal on Optimization* / *Journal of Combinatorial Theory, Series A* / *Mathematical Programming*

## Primary Machine-Checked Lean 4.35.0 Modules (6 Kernels, Zero-Mathlib, Standard Axioms `[propext, Classical.choice, Quot.sound]`)

1. `lean/Lasserre2CapSetBarrier.lean` — Exact zero-residual 4-term algebraic SoS identity on $H_3(\mathbb{F}_3^n)$ ($D = 162$) proving $L_2(H_3(\mathbb{F}_3^n)) \ge L_2^+(H_3(\mathbb{F}_3^n)) \ge 3^{n-1}$ for all $n \in \mathbb{N}$ and exact integer exponential separation $2756^n < 1000^n \cdot 3^{n-1}$ for all $n \ge 14$.
2. `lean/Lasserre3CapSetPoly.lean`, `lean/Lasserre3CapSetAff.lean`, `lean/Lasserre3CapSetBarrier.lean`, and standalone zero-import `lean/palomar_capset_l3/` — Unconditional all-$n$ Degree-6 SoS cap-set barrier via 7-square centered Möbius lifting and Affine-Dimension-5 Universality ($442$ symbolic orbits in $\mathbb{F}_3^5$) proving $L_3(H_3(\mathbb{F}_3^n)) \ge L_3^+(H_3(\mathbb{F}_3^n)) \ge \frac{1}{698} N^{3/4}$ ($\forall n \ge 0$), $\ge \frac{1}{13} N^{3/4}$ and strictly $> N^{2/3}$ ($\forall n \ge 28$).
3. `lean/Lasserre3H4LinearBarrier.lean` — Standalone physical-space 6-term SoS + 5-set inclusion–exclusion + 4-channel Gershgorin proof ($7{,}626{,}174 > 2{,}434{,}524$) establishing $L_3(H_4(N)) \ge L_3^+(H_4(N)) \ge N/65$ for all $N \in \mathbb{N}$ ($D = 32 \cdot 65^6 = 2{,}413{,}388{,}000{,}000$).
4. `lean/VerifyFrontierV21Axioms.lean` and `lean/VerifyV023Axioms.lean` — Strict `#print axioms` audits across all headline theorems.

## Build & Verification

```powershell
tectonic -X compile main.tex --outdir build --keep-intermediates
```

Clean-room distribution artifacts live under `dist/`:
- `dist/Donahue_2026_capset_sos_and_h4_barrier.pdf`
- `dist/arxiv_submission.tar.gz` (strictly `["main.bbl", "main.tex", "refs.bib"]`)
- `dist/SHA256SUMS`
