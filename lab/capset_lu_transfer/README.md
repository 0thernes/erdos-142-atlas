# Synchronized cap sets and the conditional Perron transfer

**Scope of the proof.** The theorem `perron_to_cap3_exponential_growth` requires two sequences, cap bounds and a step inequality for every index. The numerical dominance check orders rational rates. It does not construct the sequences for a particular walk matrix. See the [packing hypotheses and exact grid calculation](../capset_packing/README.md) for the remaining comparison.

**Author:** Alexander Stephen Donahue (`0009-0006-8168-9648`, Independent Researcher, Spokane, Washington, USA)
**Status:** Machine-checked in standalone zero-Mathlib Lean 4.36.0 (`-DwarningAsError=true`, zero `sorry`, zero `native_decide`, strictly standard axioms) + independent Python verification + Tectonic AMS-LaTeX preprint.

## Overview

This package formalizes structural implications from synchronized zero-block skeletons, 3-colored sum-free matchings, and 2×2 Perron–Collatz–Wielandt transfer matrices directly into genuine ternary cap sets `IsCapSet n S` (`S ⊆ F_3^n`) and the extremal function `cap3 n`:

1. **Synchronized Zero-Block Filling (`sync_block_filling_capset`, `cap3_sync_block_filling`):**
   Proves that any zero-sum triple in $(\mathbb{F}_3^d)^L$ induces zero-block masks satisfying `NoDoubleOne` (matching `lab/capset_world_record/Sync27.lean`'s bitmask condition `conflicts t = 0`), lifting any synchronized skeleton $W \subseteq \{0,1\}^L$ and nonzero cap sets $C_j \subseteq \mathbb{F}_3^d \setminus \{\mathbf{0}\}$ into an unconditional cap set in $\mathbb{F}_3^{Ld}$ with
   $$\sum_{u \in W} \prod_{j : u_j = 0} |C_j| \le \mathrm{cap}_3(Ld).$$
2. **Supermultiplicativity & Kernel-Verified Elliptic Quadric 20-Cap (`cap3_supermultiplicative`, `cap3_pow_le`, `pellegrinoCap4_isCapSet`, `cap3_exponential_20_pow`):**
   Proves $\mathrm{cap}_3(m)\cdot\mathrm{cap}_3(n) \le \mathrm{cap}_3(m+n)$ and $(\mathrm{cap}_3(m))^k \le \mathrm{cap}_3(km)$ for all $m,n,k$, and verifies inside the Lean 4 kernel that the 20 nonzero vectors of $Q^-(3,3) : x_0^2 + x_1^2 + x_2^2 + 2x_3^2 \equiv 0 \pmod 3$ form a cap set in $\mathbb{F}_3^4 \setminus \{\mathbf{0}\}$, yielding $20^k \le \mathrm{cap}_3(4k)$ for every $k \in \mathbb{N}$.
3. **3-Colored Tensor Composition & Zero-Loss Nonzero Extraction (`tricolored_tensor_product`, `capset_remove_zero`):**
   Proves multiplicative composition $|T_1 \otimes T_2| = |T_1|\cdot|T_2|$ of 3-colored sum-free matchings and zero-dimension-loss extraction of nonzero cap sets in $\mathbb{F}_3^d \setminus \{\mathbf{0}\}$ of size at least $|C|-1$.
4. **Perron-to-`cap3` Exponential Growth Bridge (`perron_to_cap3_exponential_growth`, `capset_world_record_dominance`):**
   Lifts any 2×2 transfer-matrix recurrence meeting the Perron–Collatz–Wielandt dominance certificate (`BootstrapRecord.lean`) to exponential lower bounds conditional on the stated input sequences and inequalities $J^k \cdot c_0 \le Q^k \cdot V_0 \cdot \mathrm{cap}_3(Dk + C_0)$ for all $k \in \mathbb{N}$, and certifies with zero axioms the strict rate hierarchy $20^{1/4} < 2.2180 < 2.2202 < 2.2297157343 < 2.2297163214 < 2.2297163382$.

## Files

- `CapSetLuTransfer.lean` — Standalone zero-Mathlib Lean 4.36.0 formalization (1,075 lines).
- `axioms.txt` — Kernel `#print axioms` audit output (LF line endings).
- `verify.py` — Independent Python verification suite checking concrete instances of all four theorems.
- `paper.tex` / `paper.pdf` — Publication-ready AMS-LaTeX preprint compiled via Tectonic.
- `SHA256SUMS.txt` — Cryptographic SHA-256 manifest of package files (LF line endings).

## Reproduction

```bash
lean -DwarningAsError=true CapSetLuTransfer.lean
python3 verify.py
tectonic paper.tex
```

## Honest Verification Boundaries

This preprint has not undergone external peer review; AI tooling assisted with formalization and verification under human mathematical oversight. All eleven audited Lean 4 theorems depend strictly on standard Lean 4 axioms (zero axioms or `[propext, Classical.choice, Quot.sound]`). The exact cap-set capacity and the unrestricted asymptotic formula sought in Erdős Problem #142 remain open.
