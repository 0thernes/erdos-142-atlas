# Exact bounded-difference densities and the cutoff-39 extension

**Latest result.** The upper and lower certificates now meet at $3/13$ for every cutoff from 39 through 51. The first-stage bounds below document the earlier replay. [Theorem and exact receipt](../astra_prefix_crosscheck/cutoff39.md)


**APFX1 · problem · computer-assisted · accepted.** For an integer step cutoff $D$, let $f_D(n)$ be the maximum size of a subset of an $n$-site interval avoiding triples with step $1,\ldots,D$, and $\beta_3(D)=\lim_{n\to\infty} f_D(n)/n$. Subadditivity gives this limit. The plateau at $D=19,\ldots,26$ had density $8/27$. The [cutoff-27 certificate](../astra_cyclic27/README.md) gives $2/7$. The following are the next values. Each entry has a finite rational upper certificate and an explicit periodic lower certificate. Historical priority beyond the checked literature remains unverified. The authors’ 2024 supplementary output covers three-term periods through cutoff 13, skipping 12. [Supplement and Maple code](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/szemeredi.html)

The bounded-difference model and earlier tables are due to [Raff and Zeilberger](https://arxiv.org/html/0907.2831).

| $D$ | $\beta_3(D)$ | Upper-graph histories at first cutoff | Maximum positive surplus | Lower period |
|---|---:|---:|---:|---:|
| 28 | $8/29$ | 285,000 | 136 | 29 |
| 29–36 | $10/37$ | 549,103 | 182 | 37 |
| 37–38 | $10/39$ | 2,978,184 | 214 | 39 |
| 39 | $3/13\le\beta_3(39)\le61/250$ | 4,350,322 (first upper at $1/4$) | 23 (first upper) | 52 |

The Python closure gives the initial upper bound $1/4$ at 39. The independent C++ verifier improves this to $61/250$ with 1,813,461 stored states. A target of $17/70$ reached its configured state limit. The certified width is $43/3250$. The lower and upper endpoints have different certificates and do not establish equality. [Witness residues and invariant statistics](result.json)

### Why a smaller graph suffices

For an upper target $p/q$, charge an appended bit $b$ the integer score $qb-p$. Suppose a bound $H$ holds for every legal word whose score is strictly positive after every nonempty prefix. From any finite legal word, remove a nonempty prefix of nonpositive total score whenever one exists. Its suffix is legal and has total score at least that of the original. Eventually either the empty word or a word with strictly positive prefixes remains. Thus $qf_D(n)\le pn+H$ for every interval. Dividing by $n$ gives the upper bound. This argument needs no cyclicity assumption on the input word.

Keep the last $2D$ bits of the positive-prefix word, initially all zero. A proposed 1 at the next site is legal exactly when no pair at backwards distances $d,2d$ is already occupied for $1\le d\le D$. A zero is always legal. The queue stores for each reachable history an upper label for the total score; whenever a positive successor score exceeds its current label, it raises that label and revisits the history. Extending a higher score along the same continuation always dominates extending a lower score. The calculation terminated in every recorded case. The checker then walks every stored history and verifies independently of queue order that every transition with positive proposed score stays in the table with a sufficiently high label. The root has label at least zero. Induction along any strictly positive-prefix word bounds its total by the maximum table label $H$. The proof needs only this final invariant and direct legality checks.

For the lower bound the checker tests every cyclic start and every requested step on an explicit binary word, including wraparound and repeated residues. It tests up to the **last** cutoff in each row. Removing forbidden differences enlarges the admissible family, so an upper proof at the first cutoff and a lower word at the last certify the entire range. In particular a period-52 word of weight 12 supplies the lower bound at 39.

### Replay

Run `python -B lab/astra_prefix_density/check.py --verify`. No solver or third-party package is needed. [Python verifier](check.py) · [Independent verifier](../astra_prefix_crosscheck/README.md)

The strict-prefix trees at 27 and the finite upper-label closures here are two ways to avoid storing every legal binary window. A positive-density cycle could be rotated to start just after its last minimum accumulated score and would then grow without bound on repetition. The finite label certificate excludes that possibility. These exact rational densities concern bounded differences. They give no exponent or relative asymptotic for the unrestricted function.


LF SHA-256 of the verifier with its inputs is `c4e98fd283c5a379e3bac12e7078cac7e6746f3e3a86eb71eb6209d8fefc9c57`. The expected result hashes to `9b60506deaa019dd7f9b90661f7a59d8c2e50a9ef9b69bebb6bc87f21e0ed61d`.
