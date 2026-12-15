# Unconditional All-Order Lasserre Barrier for 3-AP, Cap-Set, and Szemerédi Relaxations

**Author:** Alexander Stephen Donahue — Independent Researcher, Spokane, WA, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **GitHub:** [https://github.com/0thernes](https://github.com/0thernes) · **Email:** `0_0@0thernes.art`  
**Version:** `1.0.0` · **License:** Apache-2.0

## Overview

This repository contains a completely self-contained, unconditional Lean 4 formalization (`UnconditionalLasserre`), an independent Python oracle (`verify_lasserre_small.py`), and an AMS-LaTeX white paper (`paper/main.pdf`) proving an all-order Lasserre / Sum-of-Squares (SoS) integrality gap for the 3-term arithmetic progression (3-AP) independent-set relaxation across every odd-prime finite-field vector space $\mathbb{F}_q^n$, every finite subset $V \subseteq \mathbb{F}_q^n$, and every integer interval $\{0, \dots, N-1\}$.

## Headline Machine-Checked Theorems

All four main theorems and all supporting analytical lemmas are proved unconditionally in Lean `v4.34.1` (Mathlib `d13f23b7`, `autoImplicit = false`) with zero `sorry`, zero custom axioms, and zero `native_decide`:

1. **`UnconditionalLasserre.unconditional_lasserre_finite_field`** — For every odd prime $q$, $n \ge 0$, Lasserre level $r \ge 1$, and finite $V \subseteq \mathbb{F}_q^n$, produces explicit rational pseudo-moments $y_* : \mathcal{P}(\mathbb{F}_q^n) \to \mathbb{Q}$ with $y_*(\emptyset)=1$, $y_*(S) \ge 0$, $y_*(S)=0$ on every 3-AP-containing set, order-$r$ moment PSD (strictly positive on active 3-AP-free test vectors), and total pseudo-cardinality $\sum_{v \in V} y_*(\{v\}) = c_r |V|$ with explicit rational $c_r > 0$ depending only on $r$ and obeying $\log(1/c_r) \le 84 r \log(2r)$.
2. **`UnconditionalLasserre.unconditional_lasserre_interval`** — Transfers the barrier to $\{0, \dots, N-1\} \subset \mathbb{N}$ for all $k \ge 3$ and $N \ge 0$, yielding $\sum_{v=0}^{N-1} y(\{v\}) = c_r N$ while zeroing every $k$-AP-containing set.
3. **`UnconditionalLasserre.unconditional_lasserre_capset_degree`** — Proves that certifying any exponential cap-set bound $r_3(\mathbb{F}_3^n) \le \rho^n$ ($0 < \rho < 3$) via order-$r$ Lasserre requires $n \log(3/\rho) \le 84 r \log(2r)$, hence $r = \Omega_\rho(n / \log(2n))$.
4. **`UnconditionalLasserre.unconditional_lasserre_localizing`** — Instantiates level $r+2$ to certify all order-$r$ singleton ($X_v$ and $1 - X_v$) and 3-AP edge ($2 y(I \cup J) - \sum_{v \in e} y(I \cup J \cup \{v\}) \ge 0$) localizing PSD inequalities.

## Repository Structure

```text
UnconditionalLasserre.lean                 # Root library import
UnconditionalLasserre/
  Constants.lean                           # Explicit constants B_r..c_r, C_r*sqrt(p_r)=1/2, log(1/c_r)<=84*r*log(2r)
  DominatingLaw.lean                       # Allowed kernels & dominating probability law domLaw_r
  CharacterAndOverlap.lean                 # Rational moments, Gram-overlap identity, tuple panels, single-slot Parseval
  LinearIndepToggle.lean                   # Earliest-dependent-index short IE toggle over any field K
  FourierExtraction.lean                   # Lagrange coefficient bound, phase extraction, single-slot Parseval gain
  MainBarrier.lean                         # Panel assembly & all 4 headline theorems
  VerifyAxioms.lean                        # #print axioms audit on all 16 exported declarations
verify_lasserre_small.py                   # Independent exact-rational & exhaustive F_3^4 Python oracle
paper/main.tex, paper/main.pdf             # 6-page publication-ready AMS-LaTeX white paper
```

## Quick Verification

```bash
lake build UnconditionalLasserre UnconditionalLasserre.VerifyAxioms
python3 verify_lasserre_small.py
sha256sum -c CHECKSUMS.sha256
```
