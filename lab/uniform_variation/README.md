# How evenly do extremizers meet arithmetic progressions?

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [0thernes](https://github.com/0thernes) · 12 December 2026

[Paper](variation.pdf) · [LaTeX](variation.tex) · [Standalone proof](UniformVariation.lean) · [Lean output](tv-kernel.txt) · [Independent checks](test_variation.py) · [Test output](checks.txt) · [Source identities](IDENTIFIERS.md)

Choose any largest subset $A$ of $[0,n)$ avoiding a nonconstant progression of length $k$. Partition the interval into at most $H$ arithmetic progressions. Each cell has a share of the interval and a share of the points of $A$. The total variation distance between the two distributions equals the largest discrepancy on a union of cells.

**The sharp limit · derived.** Let $V_k(H)$ be the supremum of this distance over all interval lengths, all such partitions and all extremizers. For every integer budget $2\le H(k)=o(k/\log k)$,

$$
k V_k(H(k))\longrightarrow 1.
$$

The lower example takes $n=k$ and omits the last point. The partition into the first $k-1$ points and the omitted singleton has variation exactly $1/k$. The upper estimate works at every length. It includes cells as small as a singleton. This result is about growing $k$. The asymptotic formula at fixed $k$ in [Erdős #142](https://www.erdosproblems.com/142) remains open.

## What the kernel checks

| Result | Finite statement | Lean declaration |
|---|---|---|
| UV1 · gap · proof-checked | At most $p^s$ cells give variation at most $(s+2)/p$ for a prime $p\le k$. | `variation` |
| UV2 · gap · proof-checked | For primes $q<p\le k$, $D=p-q\ge2$, $p\le D^2$, the variation is at most $(p+H(D+1))/(p(q-1))$. | `pairControl`, `sharpVariation` |
| UV3 · gap · proof-checked | The two-cell witness has positive excess $k-1$ before dividing by $k(k-1)$. | `diagonalSize`, `variationWitness` |
| UV4 · gap · proof-checked | For $F_k(n)=r_k(n)/n$ and $m\le p^s n$, the density ratio $F_k(m)/F_k(n)$ is at least $(1-1/p)^{s+1}/(1+1/p)$. | `densityControl`, `window`, `separatedScales` |
| UV5 · gap · proof-checked | Given the grid below and $F\ge qE$, $(q-1)F\ge qA+P$, variation is at most $(P+HF)/((q-1)P)$. | `gridStart`, `gridStep`, `coinCost`, `meshControl`, `meshVariation` |

The multi-prime construction uses the integer denominations $P/p$ for primes $q\le p\le k$ dividing $P$. Suppose every rational target at least $A/P$ admits a sum of reciprocal primes below or at the target with error at most $E/P$. This is the grid hypothesis in UV5. Each new pair offers a different spacing in exchange for a higher threshold.

The proof works in integers and clears denominators. A cell is represented by its start, positive step and length. Counting a partition supplies the length and mass totals. The written argument groups prime differences by powers of two. The prime number theorem supplies enough primes to give $F/P=O_\epsilon(\log k/k)$ for $q\ge (1-\epsilon)k$. This extends the former $o(\sqrt{k})$ range. Only the alternative two-prime argument uses the Brun–Titchmarsh inequality. Another written consequence of UV4 is that a fixed fractional density loss $F_k(m)\le\rho F_k(n)$ with $0<\rho<1$ forces $\liminf \log(m/n)/(k\log k)\ge\log(1/\rho)$ as $k$ grows.

## Dependencies and reproduction

The [two-prime comparison](https://github.com/0thernes/erdos-142-atlas/tree/559bcc42355159553513ba6ca8ac08e59f19b948/lab/scale_growth) applies when the cell length times the gap of the primes reaches the ambient length. The square of a prime digit construction supplies the complementary range. The file includes excerpts of the earlier Apache-2.0 sources with a proof that the two extremal functions agree. The [quadratic concentration result](https://github.com/0thernes/erdos-142-atlas/tree/9395e172dc2280b81da4332e000e996445c720a5/lab/partition_law) treats averages over scales at fixed $k$.

Run these commands separately from the directory containing the files. Lean 4.35.0 with Std and Python 3.12 require no extra packages. The TeX source is self-contained.

```sh
lean -j1 UniformVariation.lean
python -B test_variation.py
tectonic variation.tex
```

The test uses dynamic programming to cover 606,126,433 extremizer–partition pairs for $3\le k\le n\le14$. It directly traverses 73,747 pairs through $n=8$. Six grids with $64\le k\le 10000$ test 2,910 rational targets using integer arithmetic. These computations play no role in the kernel proof.

AI agents developed the arguments, wrote the code and drafted the paper under the author's project direction. External review and priority assessment remain open.

## Related fixed-length result

The earlier [interval growth paper and roadmap audit](https://github.com/0thernes/erdos-142-atlas/tree/1e074cc720567a8f6304b9e83bd6b4cb2272246d/lab/interval_growth) prove a different result for all $k\ge3$. Its exact nine-file directory is [archived in Software Heritage](https://archive.softwareheritage.org/browse/directory/5288eebc8e055fd797049bdce75e3e7a3cd99c0b/). The [Atlas revision](https://archive.softwareheritage.org/browse/revision/1e074cc720567a8f6304b9e83bd6b4cb2272246d/) and [Dossier revision](https://archive.softwareheritage.org/browse/revision/e00248e6542c57b8240bacd7a95436dc633f89b8/) contain identical copies.
