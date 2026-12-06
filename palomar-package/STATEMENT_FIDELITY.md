# Statement Fidelity Audit — `palomar-package` (`0thernes-erdos142-slicerank-and-prime-k7-ladder`)

**Author:** Alexander Stephen Donahue (ORCID: `0009-0006-8168-9648`)
**Affiliation:** Independent Researcher, Spokane, WA, USA
**Toolchain:** `leanprover/lean4:v4.35.0` (zero Mathlib, zero imports in `Challenge.lean`)

## Honest Epistemic Boundary

- **Erdős Problem #142 remains OPEN.** Nothing in this package proves or claims an asymptotic formula for $r_k(N)$.
- **Fully unconditional kernel-checked theorems (`Challenges 1–5` and lower/escape half of `Challenge 6`):**
  1. `Challenge_KaringulaLovettMaximal`: Exact zero-Mathlib formalization of Karingula–Lovett (Sep 2026, `arXiv:2609.27044v1`) — for every field $F$ (including $\mathbb{F}_2$), every finite abelian group $G$ of order $N \ge 1$, every $k \ge 4$, and every $k$-AP-supported tensor $T : G^k \to F$ nonvanishing on all $k$-APs, every slice decomposition of $T$ has rank $r \ge N$.
  2. `Challenge_KaringulaLovettDistinct`: Under the same setup, if every nonzero step $d \in G \setminus \{0\}$ generates $k$ pairwise-distinct terms (e.g. $\mathbb{F}_p^n$ or $\mathbb{Z}/p\mathbb{Z}$ for prime $p \ge k$), any tensor supported on $k$-APs and nonvanishing on pairwise-distinct $k$-APs has slice rank $r \ge N - 1$.
  3. `Challenge_F3SqContrast`: Explicit kernel-checked 7-slice decomposition of the 3-AP indicator tensor $1_{x+y+z=0}$ on $\mathbb{F}_3^2$ over $\mathbb{F}_3$, establishing the sharp $k=3$ vs $k=4$ contrast $7 < 9 = \mathrm{sliceRank}(T_{4\text{-AP}}(\mathbb{F}_3^2))$.
  4. `Challenge_PrimeStepExact`: For every prime $p \ge 2$ and every cutoff $1 \le D < p$, the bounded-difference density satisfies $\beta_p(D) = (p - 1)/p$ unconditionally in the literal rational `IsDensity` specification (matching `CutoffDensity.IsDensity`).
  5. `Challenge_PrimeSqCantorLower`: For every prime $p \ge 2$ and every cutoff $D < p^2$, the two-digit base-$p$ Cantor/Stanley word establishes $\beta_p(D) \ge (p - 1)^2 / p^2$ for all interval lengths $n$, with exact step-$p^2$ sharpness.
- **Conditional transfer theorems paired with dual independent native verifiers (`Challenges 6–7`):**
  - `Challenge_K7D7RothSpike` proves unconditionally that $\beta_7(7) \ge 37/49 > 36/49$ via the kernel-checked period-49 witness `mask49_k7` (with explicit step-8 Roth escape), and transfers any finite upper proof $49 f_{7,7}(n) \le 37n + 247$ to `IsDensity 7 7 37 49`.
  - `Challenge_K7D9ToD48Closure` transfers a single $D=9$ finite upper proof $49 f_{7,9}(n) \le 36n + 288$ via monotonicity and `Challenge_PrimeSqCantorLower` to exact `IsDensity 7 D 36 49` for all 40 cutoffs $9 \le D \le 48$.
  - Both finite upper proofs (`120,875` states at $D=7$; `5,243,761` states at $D=9$; plus $D=8$ bracket $31/42$ at `21,382,876` states) are cross-verified bit-for-bit across `30,983,614` transitions in Zig 0.17.1 and Safe Rust 1.94.1 (`lab/k7_exact_ladder/k7_dual_verify_receipt.txt`) — explicitly labeled `computer-assisted`, NOT claimed as in-kernel Lean finite-state searches.

## Non-Vacuity & Adversarial Checks

- `NonVacuity.lean` instantiates the theorems on concrete nontrivial witnesses (`𝔽_3`, `𝔽_3^2`, `p = 7`, `D = 6`, `D = 7`, `D = 48`).
- `AdversarialTests.lean` proves negative controls: a single-bit flip in `mask49_k7` creates a forbidden step-1 7-AP, `IsPrime 4` is provably false, and `IsDensity k D a 0` is provably excluded.
