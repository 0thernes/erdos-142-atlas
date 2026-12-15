# Universal All-k ≥ 4 One-Third Uniform Prefix Theorem (`lab/uniform_prefix_k4/`)

- **Author:** Alexander Stephen Donahue ([ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648))
- **Affiliation:** Independent Researcher, Spokane, Washington, USA
- **License:** Apache-2.0
- **Playbook / Atlas Track:** SP-46 / Atlas Issue #8 / Playbook #40

## Main Results (Machine-Checked in Zero-Mathlib Lean 4.36.0)

For **every** arithmetic progression length $k \ge 4$, [`UniformPrefixK4.lean`](UniformPrefixK4.lean) constructs a single unbounded $k$-AP-free set $A_k \subseteq \mathbb{N}$ via recursive base-$4$ block gluing and proves unconditionally:

1. **General Base-$k$ Crossing-Free Gluing (`glue_general_k` & `glue_base4`):** For every $k \ge 4$ and $M \ge 1$, gluing any $k$-AP-free $S \subseteq [0, M)$ and $T \subseteq [0, (k-2)M)$ shifted by $2M$ yields a $k$-AP-free subset of $[0, kM)$. In particular, base-$4$ gluing on $[0, M) \cup [2M, 4M)$ is valid for every $k \ge 4$ (and sharp, failing at $k = 3$ via $\{1, 4, 7\}$).
2. **Four-Line Split-Cost Induction (`split_cost_k4`):** For every $k \ge 4$, $j \ge 0$, and $0 \le x \le 2 \cdot 4^j$,
   $$r_k(x) + r_k(2 \cdot 4^j - x) \le 3 \cdot |\mathrm{stage}_4(k, j)|.$$
3. **Universal All-$N$ One-Third Uniform Prefix Bound (`all_n_three`, `uniform_one_third_all_k_ge_4`):** For every $k \ge 4$ and every prefix length $N \ge 0$,
   $$r_k(N) \le 3 \cdot |A_k \cap [0, N)| \qquad (\text{prefix ratio } \ge 1/3).$$
4. **Power-of-$4$ Breakpoint Two-Thirds Bound (`breakpoint_two_thirds`):** For every $k \ge 4$ and every $j \ge 0$,
   $$2 \cdot r_k(4^j) \le 3 \cdot |A_k \cap [0, 4^j)| \qquad (\text{breakpoint ratio } \ge 2/3).$$

### Exact Dominance Over Prior Bounds

- Strictly beats `lab/prefix_profiles/Uniform.lean` ($1/4$ all-$N$, $1/2$ power breakpoints) by $+33.3\%$ for **every** $k \ge 4$.
- Strictly beats `lab/uniform_prefix/UniformPrefix.lean` (`UP1`, requiring prime $5 \le p < k$ with density $1 - 4/(p-1) - 8/(p-1)^2$) across the entire small-$k$ regime $k \in \{4, 5, 6, 7, 8, 9, 10, 11\}$: `UP1` does not apply for $k \in \{4, 5\}$, is vacuous ($-1/2$) for $k \in \{6, 7\}$, and yields only $1/9$ for $k \in \{8, 9, 10, 11\}$ (tripled by our unconditional $1/3$ bound).

## Reproducible Verification

- **Lean 4.36.0 (`-DwarningAsError=true`):**
  ```powershell
  lean -DwarningAsError=true UniformPrefixK4.lean
  ```
  Exits `0` with zero `sorry`, zero `native_decide`, zero Mathlib imports, and all axioms strictly within `[propext, Classical.choice, Quot.sound]` (recorded in [`axioms.txt`](axioms.txt)).
- **Independent Python Verifier:**
  ```powershell
  python verify.py
  ```
  Passes 4/4 verification suites (exact finite $r_k(1..16)$ and `stage4` for $k \in \{4, 5, 6\}$, 600 random gluing trials across $k \in \{4,\dots,8\}$ plus the $k = 3$ crossing witness $\{1, 4, 7\}$, exact `Fraction` comparison across $k \in \{4,\dots,15\}$, and concave subadditive profile checks up to $N = 16{,}384$).
- **Publication PDF:** [`paper.pdf`](paper.pdf) compiled cleanly from [`paper.tex`](paper.tex) with Tectonic (zero overfull hboxes). Checksums recorded in [`SHA256SUMS.txt`](SHA256SUMS.txt).

## Honest Verification Boundaries

This artifact is an unrefereed independent preprint with machine-checked Lean 4 proofs and independent Python verification; AI assistance is transparently disclosed, and the unrestricted asymptotic formula sought in Erdős Problem #142 remains open.
