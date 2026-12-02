# Complete order-64 abelian 4-AP-free census and closure of `Z_64` (`OI07`)

**Problem (P1 Proposition 5.21 / `OI07` / `E22`).** For a finite group $G$ of order $64$, let $\alpha_4(G)$ denote the largest size of a subset $S \subseteq G$ containing no four **distinct** elements in right progression $\{a, ag, ag^2, ag^3\}$. Previously, P1 recorded four abelian controls ($(\mathbb{Z}/4)^3: 36$, $(\mathbb{Z}/8)^2: 28$, $\mathbb{Z}_2^2 \times \mathbb{Z}_{16}: 32$, $\mathbb{Z}_2 \times \mathbb{Z}_4 \times \mathbb{Z}_8: 32$), the Heisenberg group $H_4: 32$, and left $\mathbb{Z}_{64}$ open (`at least 24`, HiGHS time limit).

This package determines **all eleven (11/11) abelian groups of order $64$** (every partition of $6$), closes $\mathbb{Z}_{64}$ at **exact optimum $24/64$**, and proves the exact $\mathbb{Z}_2$-factor doubling law in zero-Mathlib Lean 4.35.0.

## Exact $\mathbb{Z}_2$-factor doubling law (`lean/Order64Abelian.lean`)

**Theorem (`Order64Abelian.z2_doubling`, kernel-checked, zero `sorry`, zero `Classical.choice`).** Let $G$ be any finite group with no element of order $3$ ($\forall g \in G,\, g^3 = 1 \implies g = 1$, which holds for every finite $2$-group, abelian or non-abelian). Then

$$
\alpha_4(\mathbb{Z}_2 \times G) = 2\,\alpha_4(G).
$$

*Proof sketch.* The two cosets $\{0\}\times G$ and $\{1\}\times G$ give $\alpha_4(\mathbb{Z}_2\times G)\le 2\alpha_4(G)$. Conversely, for any 4-AP-free $S\subseteq G$, $\mathbb{Z}_2\times S$ is 4-AP-free: if $\{(b+ic, ag^i):0\le i<4\}$ has four distinct elements in $\mathbb{Z}_2\times G$, then $2c=0$ forces $g^2\neq 1$ (else term 2 equals term 0) and $g^3\neq 1$ (since $G$ has no element of order $3$), so $\{a,ag,ag^2,ag^3\}$ has four distinct elements in $S$. $\square$

Applying `z2_doubling` to kernel-checked exact maxima on small $2$-groups ($\alpha_4(\mathbb{Z}_1)=1$, $\alpha_4(\mathbb{Z}_4)=3$, $\alpha_4(\mathbb{Z}_8)=5$, $\alpha_4(\mathbb{Z}_{16})=8$, $\alpha_4(\mathbb{Z}_4^2)=10$) proves **five** of the eleven order-64 abelian optima directly inside the Lean 4 kernel (`Order64Abelian.exact_Z2_6`, `exact_Z2_4xZ4`, `exact_Z2_3xZ8`, `exact_Z2_2xZ4_2`, `exact_Z2_2xZ16`).

## Complete census of all 11 abelian groups of order 64 (plus $H_4$)

| Partition of 6 | Group $G$ | Distinct 4-APs | Exact $\alpha_4(G)$ | Density | Verification routes |
|---|---|---:|---:|---:|---|
| $1+1+1+1+1+1$ | $\mathbb{Z}_2^6$ | 0 | **64** | 1.0000 | Lean exact (`exact_Z2_6`) |
| $2+1+1+1+1$ | $\mathbb{Z}_2^4 \times \mathbb{Z}_4$ | 256 | **48** | 0.7500 | Lean exact (`exact_Z2_4xZ4`) + RUP($\mathbb{Z}_4 \le 3$) |
| $3+1+1+1$ | $\mathbb{Z}_2^3 \times \mathbb{Z}_8$ | 1,152 | **40** | 0.6250 | Lean exact (`exact_Z2_3xZ8`) + RUP($\mathbb{Z}_8 \le 5$) |
| $2+2+1+1$ | $\mathbb{Z}_2^2 \times \mathbb{Z}_4^2$ | 384 | **40** | 0.6250 | Lean exact (`exact_Z2_2xZ4_2`) + RUP($\mathbb{Z}_4^2 \le 10$) |
| $2+2+2$ | $\mathbb{Z}_4^3$ | 448 | **36** | 0.5625 | Lean witness + CaDiCaL SAT + Grok HiGHS |
| $4+1+1$ | $\mathbb{Z}_2^2 \times \mathbb{Z}_{16}$ | 1,600 | **32** | 0.5000 | Lean exact (`exact_Z2_2xZ16`) + RUP($\mathbb{Z}_{16} \le 8$) |
| $3+2+1$ | $\mathbb{Z}_2 \times \mathbb{Z}_4 \times \mathbb{Z}_8$ | 1,216 | **32** | 0.5000 | Lean `z2_doubling` + RUP($\mathbb{Z}_4\times\mathbb{Z}_8 \le 16$) + HiGHS |
| $3+3$ | $\mathbb{Z}_8^2$ | 1,632 | **28** | 0.4375 | Lean witness + Astra C++20 + independent C++20 + HiGHS |
| $5+1$ | $\mathbb{Z}_2 \times \mathbb{Z}_{32}$ | 1,824 | **26** | 0.40625 | Lean `z2_doubling` + RUP($\mathbb{Z}_{32} \le 13$) |
| $4+2$ | $\mathbb{Z}_4 \times \mathbb{Z}_{16}$ | 1,632 | **26** | 0.40625 | Lean witness + C++20 $y$-parity split + orthogonal $x$-parity split |
| $6$ | **$\mathbb{Z}_{64}$** | 1,936 | **24** | 0.3750 | Lean witness + C++20 parity split + 78 $\mathrm{AGL}(1,\mathbb{Z}_{32})$ RUP proofs + RUP($\mathbb{Z}_{32}\le 13$) |
| (non-abelian) | **$H_4$** | 832 | **32** | 0.5000 | Lean witness + MCode + Astra C++20 + Grok HiGHS |

Two notable structural findings emerge:
1. **$\mathbb{Z}_{64}$ attains the unique minimum $24/64 = 3/8$** across all eleven abelian groups of order $64$, while $H_4$ ($32/64 = 1/2$) sits squarely in the middle of the abelian range $[24, 64]$.
2. **Equal hypergraph size does not determine the optimum:** $\mathbb{Z}_8^2$ and $\mathbb{Z}_4 \times \mathbb{Z}_{16}$ both have **1,632** distinct 4-APs and the same $y$-parity profile ($304$ internal per half, $1{,}024$ crossing), yet $\alpha_4(\mathbb{Z}_8^2) = 28 > 26 = \alpha_4(\mathbb{Z}_4 \times \mathbb{Z}_{16})$.

## Double-independent proof of $\alpha_4(\mathbb{Z}_{64}) = 24$

1. **Route 1 (Standalone C++20 bitmask parity-split enumeration, `order64_parity_solver.cpp`):** Splits $\mathbb{Z}_{64}$ into even and odd cosets ($2\mathbb{Z}_{64} \cong \mathbb{Z}_{32}$, $456$ internal 4-APs each, $1{,}024$ crossing 2+2 4-APs). Exhaustively enumerates all $14{,}768$ legal size-$13$ subsets of $\mathbb{Z}_{32}$ containing $0$ (`max_half = 13`), excludes $T=26$ ($10{,}468{,}358$ nodes, 0.36 s) and $T=25$ ($18{,}310{,}554$ nodes, 0.81 s), and exhibits a verified 24-point witness.
2. **Route 2 (Independent Python + CaDiCaL SAT + stdlib RUP checker `lab/sat/verify_rup.py`, `verify_order64_census.py`):**
   - Certifies $\alpha_4(\mathbb{Z}_{32}) \le 13$ with a CaDiCaL DRAT/RUP proof verified by `lab/sat/verify_rup.py` (combined with Lean's `cyclic_index2_upper`, this immediately proves $\alpha_4(\mathbb{Z}_{64}) \le 26$ and any set of size $\ge 25$ has one parity coset of size $13$ and the other of size $\ge 12$).
   - Exhaustively enumerates all **78** $\mathrm{AGL}(1, \mathbb{Z}_{32})$ orbits of size-$13$ 4-AP-free subsets of $\mathbb{Z}_{32}$ ($14{,}768$ sets containing $0$, $36{,}352$ total — matching Route 1 to the exact integer). Every affine map $x \mapsto ux + 2a \pmod{64}$ ($u$ odd) is an automorphism of $\mathbb{Z}_{64}$ preserving both parity cosets.
   - For each of the 78 orbit representatives, CaDiCaL proves that no legal odd-half completion of size $\ge 12$ exists, emitting 78 DRAT/RUP proofs (**73,067 total RUP lines**), all 78 independently verified by `lab/sat/verify_rup.py`.

## Replay

```bash
# Python witnesses + saved census + all 6 base RUP proofs + 78 Z_64 orbit RUP proofs (~19s with PySAT):
python -B lab/z64_control/verify_order64_census.py --verify

# Pure-stdlib witness & JSON consistency replay (<1s, no PySAT needed):
python -B lab/z64_control/verify_order64_census.py --verify --witnesses-only

# Independent C++20 exhaustive parity-split replay (Z_64, Z_4xZ_16 both y- and x-splits, Z_8^2):
c++ -std=c++20 -O3 lab/z64_control/order64_parity_solver.cpp -o /tmp/order64_parity_solver
/tmp/order64_parity_solver --with-xsplit --with-z8sq

# Lean 4.35.0 kernel check (zero Mathlib, zero sorry, zero Classical.choice):
cd lean && lake env lean Order64Abelian.lean
```
