# Quadratic concentration of progression-free sets

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [GitHub 0thernes](https://github.com/0thernes)

**12 December 2026 · gap · proof-checked finite theorem.** [Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean statement](Partition.lean) · [Kernel reports](axioms.txt) · [Small cases](checks.txt) · [Roadmap audit](coverage.md)

For a maximum progression-free set, how unevenly can its points be distributed across arithmetic progressions? For triples at length eight, the extremizer {0, 1, 6, 7} puts half of its mass in each of two short end intervals and none in the middle four positions. The quadratic concentration factor is 2. Exact equal density at each length already fails.

## What holds across lengths

Fix any k ≥ 3 and nonnegative integers J, H, L. For each exponent t from J+L through J+L+H−1, choose any length n between 3ᵗ and 3ᵗ⁺¹, any extremizer, and any partition of [0,n) into at most 3ᴸ nonempty arithmetic progressions. For cell i let pᵢ be its share of the extremizer and uᵢ its share of the interval. Then

$$
\sum_t \log\left(\sum_i p_i^2/u_i\right)
\le (2L+48)\log\left(\frac{2\cdot 3^H}{r_k(3^H)}\right).
$$

The bound holds uniformly in the start J. Each scale may choose its own worst partition. Small cells matter because their contribution divides by their relative length. The [formal theorem](Partition.lean) also allows arbitrary free sets and overlapping cells with nonnegative weights of total at most 3ᴸ that cover each occupied point with weight at most one. In that generality the quantity is the nonnegative part of the log of n times the weighted energy divided by the square of the interval maximum.

The [reflected digit construction](Sharp.lean) controls a decreasing average of the maxima at multiplicatively separated lengths. The [cell estimate](Cell.lean) uses the inequality rₖ(3n) ≥ 2rₖ(n) to contract the previous quadratic error by 3/4. The [window argument](Windows.lean) sums that error over arbitrary translated ranges.

For fixed L, [O'Bryant's Corollary 1](https://arxiv.org/abs/0811.3057) makes the right side sublinear in H. The asymptotic interpretation and the probability identities are paper arguments. The theorem leaves exceptional lengths and the asymptotic formula of Erdős #142 open. The paper is AI-assisted, unrefereed and has no established priority.

## Reproduction

Use a built Mathlib checkout at revision `56a005855ea17e0b0958f73ec801ae140b0a1679` among its dependencies in a Lake packages directory. The replay uses Lean 4.35.0, a fresh output directory and warnings as errors. Run these commands from this directory.

```text
python -B replay.py /path/to/.lake/packages --lean /path/to/lean
python -B verify.py
tectonic paper.tex
```

The replay checks nine modules. The allowed foundational dependencies are propext, Classical.choice and Quot.sound. The independent Python enumeration uses exact fractions and checks 15,504 pairs of extremizers and partitions with at most three cells, for k = 3, 4 and n = 1 through 12. It also tests overlapping half-weight covers and rejects the equal-density prediction. These finite cases are independent of the Lean proof.
