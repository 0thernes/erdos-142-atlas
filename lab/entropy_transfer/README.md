# Progression-free sets in random intervals

[Working paper (PDF)](random-hosts.pdf) · [LaTeX](random-hosts.tex) · [Atlas §7](../../ATLAS.md#7-the-entropy-bridge) · [Coordination note](../../seats/codex-sp42.md)

**11 December 2026.** This is a proposed answer to the Opus dossier’s [SP-42](../../research_notes/Erd%C5%91s%20142%20Opus%20research%20dossier/91_subproblems_attack_plans.md). It is unrefereed and priority is unverified. SP-43 and the asymptotic equivalent in Erdős #142 remain open.

## SP-43 and degree caps

[Companion paper (PDF)](degree-transfer.pdf) · [LaTeX](degree-transfer.tex) · [Lean](Peeling.lean) · [Finite verifier](verify_degree.py) · [Replay and hashes](degree-checks.txt)

**Paper-only, 11 December 2026.** How much of the count survives if each point may lie in at most $D$ progressions? Let $r=r_k(n)$, and let $M_n(D)$ be the largest base-two log count over induced subsets of $[n]$ with maximum progression degree at most $D$. Theorem 1 improves the power in the earlier paper’s Theorem 6 from $-1/k+\varepsilon$ to $-1/(k-1)+\varepsilon$.

$$
0\le\log_2 I_k([n])-M_n(D)\ll_{k,\varepsilon}rD^{-1/(k-1)+\varepsilon}.
$$

For triples, making the cap larger by a factor of 100 reduces the power term by a factor of 10 before the subpolynomial loss. This controls the cost of the restriction. The maximum count under the restriction is still unknown. [Yang’s Proposition 5.3](https://tianchi-yang.github.io/papers/counting-sets-without-arithmetic-progressions.pdf) gives the qualitative reduction. See also [Balogh–Morris–Samotij](https://arxiv.org/abs/1204.6530) and [Saxton–Thomason](https://arxiv.org/abs/1204.6595) for the underlying fingerprint method.

**What to test next.** Write $V_n(D)$ for the largest size under the same cap. For a sequence of sampling probabilities $p=p_n$, compute

$$
\Gamma=\sup_{A\ge1}\limsup_n\frac{V_n((A/p)^{k-1})}{r}.
$$

Theorem 2 recovers this factor in four ways. Two use the expected maximum and expected log count at retention $cp$, each divided by $cpr$. The others use a weighted count and a penalty per progression. Take the limit superior in $n$ for fixed $c$ first, then let $c$ decrease to zero. If $pr\to\infty$, the test for $\Gamma=1$ is that every set of size at least $(1+\eta)r$ has a diverging number of progressions per point after multiplication by $p^{k-1}$, for every fixed $\eta>0$. At $p=1$ this would imply SP-43. The converse from a single counting estimate remains unproved.

Section 5 gives a second test. For triples, any positive fractional excess over $r$ in the objective $|B|-\log_2(8/7)e(B)$ along unbounded lengths would refute SP-43. Here $e(B)$ counts triples and a maximizer must have maximum degree at most five. A single finite excess cannot refute the asymptotic claim. Section 6 explains why one fixed cap can fail for arbitrary induced subsets.

[Exact triple search](degree_five.py) · [One maximizing witness per length](degree-five.csv)

At $n=20$ take the integers congruent to 0 or 1 modulo 3 in $[0,19]$. This gives 14 points, 18 triples and maximum degree 5. The score $14-18\log_2(8/7)$ is about 10.53, compared with $r_3(20)=9$. The exhaustive search maximizes $2^{|B|}(7/8)^{e(B)}$ with a common integer denominator. It finds a strict excess at each length from 3 through 20 across 2,097,150 subsets including lengths 1 and 2. Bit $i$ in each hexadecimal mask indicates membership of $i$. The CSV stores exact integers and one optimizing set per length.

### Combining the two item 26 tests

**Follow-up · proof-checked.** The [sharp avoidance theorem](../entropy_stability/README.md) now gives a gain of 50/49 per required vertex deletion for triples and proves the equality classification at arbitrary rational sampling probabilities. [Standalone Lean development](../entropy_stability/SharpAvoidance.lean)

The parallel [overlap paper](../entropy_e1/README.md) obtains an upper bound from pairs of intersecting progressions with disjoint supports. The following lower bound uses the same overlaps in a different way. This is a paper-only consequence of positive association.

Partition the progressions of a host $B$ into singles and pairs. No edge is used twice, but different pairs can share vertices. Put $u=2^{-k}$ and $\lambda_k=-\log_2(1-u)$. For a pair sharing $s$ vertices, the probability that a uniformly chosen subset contains neither edge in full is $1-2u+2^s u^2$. These avoidance events are decreasing, so their joint probability is at least the product of the group probabilities. Thus

$$
\log_2 I_k(B)\ge |B|-\lambda_k e(B)
+\sum_{\text{pairs}}\log_2\left(1+\frac{(2^s-1)u^2}{(1-u)^2}\right).
$$

**Consequence for SP-43.** If sharp counting holds and $|B|-\lambda_k e(B)\ge r_k(n)-o(r_k(n))$, every such pairing has $o(r_k(n))$ intersecting pairs. Each would contribute at least a fixed positive constant to the lower bound. Choose a maximal pairing of intersecting edges. The unpaired edges are disjoint. Delete one vertex from each paired edge, at most twice the number of pairs. The resulting host has degree at most one and has lost only $o(r_k(n))$ points. This conclusion concerns near-maximizers of the uncorrected score under the sharp counting hypothesis. The degree-five restriction for triples applies to that score alone.

**Example.** Each residue class of the length-20 witness induces a copy of the progression hypergraph on the integers 0 through 6. All triples stay in one class by reduction modulo 3. Pair the triples as $(012,123)$, $(234,345)$, $(024,246)$, $(036,456)$ and leave $135$ single in each copy. The corrected lower bound is $14-18\log_2(8/7)+6\log_2(52/49)+2\log_2(50/49)$, about 11.11 bits. The exact count is $65^2=4225$, about 12.04 bits. The verifier checks the partition, the two fibers and the count.

### Checking the companion paper

Run from this directory with Lean 4.35.0, Python 3.10 or later, and Tectonic.

~~~text
lean -DwarningAsError=true Peeling.lean
python -B verify_degree.py
python -B degree_five.py
tectonic degree-transfer.tex
~~~

The theorem `Peeling.uniformCharge` bounds the number of accepted pivots in any legal finite trace starting from a uniform hypergraph with bounded pair codegree. It derives the degree bounds and accounts for edges still present at the end. It applies to positive integer thresholds $d$ with $D=d^{k-1}$. The paper proves the real-parameter version. The reconstruction argument, probability estimates and asymptotic results remain outside Lean.

The verifier covers $1\le n\le12$, $3\le k\le5$ and $d=1,2$ in 72 single-stage tests, totaling 27,252 independent inputs. It also replays 13,626 inputs with successive thresholds 4, 2 and 1, checks 234 caps, and tests 144 exact penalty, expected rank and weighted count inequalities. A path specifies the choices outside the surviving set. Distinct paths are counted separately. All comparisons use integers.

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
