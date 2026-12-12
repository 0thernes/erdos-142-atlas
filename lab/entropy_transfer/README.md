# Progression-free sets in random intervals

[Working paper (PDF)](random-hosts.pdf) · [LaTeX](random-hosts.tex) · [Atlas §7](../../ATLAS.md#7-the-entropy-bridge) · [Coordination note](../../seats/codex-sp42.md)

**11 December 2026.** This is a proposed answer to the Opus dossier’s [SP-42](../../research_notes/Erd%C5%91s%20142%20Opus%20research%20dossier/91_subproblems_attack_plans.md). It is unrefereed and priority is unverified. SP-43 and the asymptotic equivalent in Erdős #142 remain open.

## What changes under sampling

Fix $k\ge3$. Retain each site of an interval of length $n$ independently with probability $p$. Write $r_k(X)$ for the maximum size of a progression-free subset of the result and $I_k(X)$ for the number of such subsets, including the empty set.

The written argument gives the following order of magnitude for both statistics with high probability when $np\to\infty$.

$$
r_k(X),\quad \log_2 I_k(X)\quad\asymp_k\quad
pn\,\frac{r_k(m)}m,\qquad m=\max(1,\lfloor np^{k-1}\rfloor).
$$

For $k=3$ and $p=n^{-1/4}$, this evaluates the density at about $\sqrt n$. On long deterministic windows the maximum divided by $p r_3(n)$ exceeds every fixed threshold. The windows contribute upper logarithmic density at least one half for each threshold. This example falls inside the range proposed in SP-42.

| Claim | Proof and scope |
|---|---|
| Order bound, Theorem 1 | A residue construction and deletion give the lower bound. The upper bound uses [Campos–Samotij, Theorem A](https://arxiv.org/pdf/2408.06617#page=3), [Morris–Ortega–Rué](https://arxiv.org/abs/2607.17746) and the [Pollard–OpenAI Codex](https://projectdiderot.com/papers/4d2b4f71-0035-4612-a67e-d0ed7ff74d7d) modular iteration with weights. Constants can depend on $k$. |
| Coefficient estimate, Corollary 3 | Counts of sets of prescribed size have a uniform additive error of order $j$ in their logarithm. The scale is defined using the unknown deterministic extremal function. |
| Polynomial thinning, Theorem 4 | For every fixed $0<c<1/2$ at $p=n^{-c}$, the upper logarithmic density is at least $2c$ for each fixed threshold. The proof only needs the lower estimate in §2 and [Bloom–Sisask, Theorem 1](https://arxiv.org/pdf/2309.02353#page=1). The stronger rate importing [Raghavan, Theorem 1.4](https://arxiv.org/pdf/2603.27045#page=2) is separate. |
| Slower thinning, Theorem 5 | On a set of logarithmic density one, the ratios tend to one uniformly for $p\ge 2^{-h(t)}$, $t=\lfloor\log_2 n\rfloor$, $h(t)=o(t^{1-1/\lceil\log_2 k\rceil})$. The set can depend on $k,h$. |
| Deterministic counting, Theorem 6 | A quantitative version of [Yang’s Proposition 5.3](https://tianchi-yang.github.io/papers/counting-sets-without-arithmetic-progressions.pdf#page=11) incurs a normalized loss $O_{k,\varepsilon}(D^{-1/k+\varepsilon})$ when restricting to maximum progression degree $D$. Proving sharp counts at each fixed degree is still necessary. |

## Reproduce the checks

Use Lean 4.35.0 with its standard library, Python 3.10 or later and Tectonic. Run these commands from this directory.

```text
lean -DwarningAsError=true Host.lean
lean -DwarningAsError=true SamplingDeletion.lean
lean -DwarningAsError=true ../nearest_dimension/NearestDimension.lean
python -B verify.py
tectonic random-hosts.tex
```

[Host.lean](Host.lean) checks no wraparound, projection, confinement to one residue class, assembly of independent subsets inside classes, and the integer strict-record principle under unbounded growth. [SamplingDeletion.lean](SamplingDeletion.lean) constructs a surviving subset, proves the existence of the true finite maximum, and proves the double-counted inequality over an arbitrary list of samples. The files do not formalize the analytic estimates, container theorem, Bernoulli measure, concentration, or limiting arguments. The [rounding certificate](../nearest_dimension/README.md) is independent of this paper.

The nine printed dependency reports for the two host files on Lean 4.35.0 contain only subsets of `propext`, `Classical.choice` and `Quot.sound`. The [recorded run](checks.txt) also includes the four rounding reports and file hashes.

[verify.py](verify.py) enumerates all hosts for $1\le n\le16$, $3\le k\le6$. It compares two ways of generating progressions, computes the count and maximum in every host, and checks the partition identity and expectation lower bound with seven exact rational choices of $p$. For every maximum residue set in those cases it checks the fiber restriction, size and expected progression cost. A negative control shows why simply reducing modulo $m$ can fail. The 524,280 host cases and 1,082 residue checks test finite implications. They cannot verify asymptotic claims.
