# A contextual density bound at cutoff 27 and the exact limit of scalar markers

Counting run starts conditional on an adjacent occupied site gives the computer-assisted upper bound

$$
\beta_3([27])\le\beta_3([19]\cup\{21,27\})\le\frac{384}{1321}
=\frac{25}{86}-\frac1{113606}.
$$

The period-28 lower bound $2/7$ leaves an interval of width $46/9247$. Starting from the shift that forbids three-term progressions with steps $1,\ldots,19$, there are only **three distinct density optima** when one adds subsets of the 27 uniform scalar run-count inequalities. All 27 give $25/86$. This proves why the adjacent-site information adds strength. [Original marker bounds](../astra_phase_breaks/README.md) · [Lower construction](../astra_step27_lower/README.md)

## Relaxation and exact optima

For a binary sequence $b$, put $m_d(i)=b_i(1-b_{i-d})$. In a word of period $P$, let $O=\sum_i b_i$, $M_d=\sum_i m_d(i)$ and $S_d=2M_d-O$. A word that avoids step-$d$ three-term progressions has $S_d\ge0$ because runs of ones along that step have length at most two.

For $T\subseteq[27]$, maximize average occupancy on stationary distributions supported on the cutoff-19 shift, subject to mean $S_d\ge0$ for $d\in T$. Equivalently, maximize on nonnegative normalized flows on its 38-bit state graph with equal incoming and outgoing flow at every vertex. Both occupancy and lag markers depend only on a transition of this graph.

| Active marker constraints | Exact optimum | Period counts $(27,21,28)$ | Total ones / total length |
|---|---:|---:|---:|
| $27\notin T$ | $8/27$ | $(1,0,0)$ | $8/27$ |
| $27\in T,\ 21\notin T$ | $16/55$ | $(3,4,0)$ | $48/165$ |
| $21,27\in T$ | $25/86$ | $(3,3,1)$ | $50/172$ |

These cases cover all $2^{27}$ choices of $T$. The construction of the three flows and uniqueness of the sharp multipliers below are the new contributions of this replay. The upper bounds use the earlier cutoff-19 and marker potentials. [Cutoff-19 graph](../neon_plateau_replay/README.md) · [One- and two-lag potentials](../astra_phase_breaks/README.md)

## Three short orbits prove the lower side

| Period | Repeated word | $O$ | $M_{21}$ | $M_{27}$ | $S_{21}$ | $S_{27}$ |
|---:|---|---:|---:|---:|---:|---:|
| 27 | `000000000000011011000011011` | 8 | 6 | 0 | 4 | −8 |
| 21 | `100110000001010000001` | 6 | 0 | 6 | −6 | 6 |
| 28 | `0100101000001000110001000001` | 8 | 7 | 7 | 6 | 6 |

The period-27 orbit occurs among the 81 previously classified maximizers. The period-21 and period-28 words are the earlier coefficient witnesses. Direct cyclic enumeration verifies every start and forbidden step for each word. For each lag in $[27]\setminus\{21,27\}$, every word above avoids a triple at that lag. Indeed each such lag is congruent to a nonzero step with absolute value at most 19 modulo each period. The only exceptions to the scalar inequalities are the period-27 word at lag 27 and the period-21 word at lag 21. [Period-27 source](../astra_step27/result.json) · [Other two source words](../astra_phase_breaks/result.json)

Summing complete periods with the listed multiplicities gives a stationary flow after division by the total length. In the last case the stationarity weights assigned to the three orbit measures are $81/172,63/172,28/172$, respectively. The two active surpluses cancel exactly. Every other surplus is strictly positive. The full unnormalized surplus vector in increasing lag order is

```text
12 28 18 22 30 34 30 22 12 22 24 22 24 32 30 34 18 16 30 28 0 28 24 16 24 16 0
```

The earlier edge certificates bound average occupancy by $8/27$ on the underlying graph, $16/55$ when the lag-27 inequality holds, and $25/86$ when the lag-21 and lag-27 inequalities both hold. Integrating their telescoping potentials over a stationary flow proves the three matching upper bounds.

The same values are suprema over **individual periodic cutoff-19 words** obeying the selected scalar inequalities. For each active orbit, take its entire block of repeated periods with all multiplicities scaled by $k$. Separate blocks cyclically by 38 zeros. A forbidden cutoff-19 triple spans at most 38 positions, so the buffers prevent crossing triples. At each boundary the buffer can only increase the marker count at lags through 27 compared with cyclic continuation of the block. The final case therefore has $50k$ ones in $172k+114$ positions and satisfies every scalar inequality. Let $k\to\infty$. This construction can still contain step-27 or step-21 triples inside its long blocks.

## Uniqueness and a way past the obstruction

Consider any upper certificate for all cutoff-19 cycles of the form

$$
O-\mu P+\sum_{d=1}^{27}\lambda_d S_d\le0,\qquad \lambda_d\ge0.
$$

An arbitrary graph potential telescopes in this inequality. At $\mu=25/86$, the three-orbit circulation has $O-\mu P=0$ and all 25 surpluses outside lags 21 and 27 are positive. Thus their 25 multipliers vanish. Each of the three orbit inequalities must be an equality, since the weights in their cancelling sum are positive. The first two rows have multiplier coefficient vectors $(4,-8)$ and $(-6,6)$, with determinant $-24$. Solving, and checking the third row, gives the unique normalized prices $\lambda_{21}=1/344$ and $\lambda_{27}=7/344$.

The obstruction applies to uniform scalar marker counts. A genuine cutoff-27 sequence obeys the stronger pointwise inequality

$$
b_{i-1} b_i(1-b_{i-27}-b_{i+27})\ge0.
$$

The three words have cyclic sums $-4,2,0$, respectively, for this adjacent-site statistic. The $3{:}3{:}1$ circulation has sum $-6$, so the statistic separates this particular maximizer from all cutoff-27 distributions. A second circulation replaces the period-27 orbit with `000000000000101101000101101`. Its three sums are $-2,2,0$, giving aggregate zero while preserving density $25/86$ and every scalar constraint. This explains why imposing just this extra lag-27 statistic still leaves the relaxed optimum unchanged.

## Integer certificate with adjacent-site information at both lags

For $d=21,27$ put $L_d=\sum_i b_{i-1}b_i(1-b_{i-d}-b_{i+d})$. If step $d$ is forbidden, every summand is nonnegative. On a periodic word, reindex the forward term to express the same sum using only the current bit and its 38-bit history. The per-edge contribution becomes

$$
\ell_d(i)=b_i\big[b_{i-1}(1-b_{i-d})-b_{i-d}b_{i-d-1}\big].
$$

For every edge in the cutoff-19 graph, the verifier constructs a nonnegative integer height $H$ satisfying $w(u,v)\le H(u)-H(v)$, where

$$
w=3873b-1152+19m_{21}+161m_{27}+12\ell_{21}+6\ell_{27}.
$$

Starting from zero, the heights stabilized in 217 in-place sweeps including the last unchanged sweep. The direct check of all 19,925,242 original edges had minimum residual zero and maximum height 16,368. Summing twice the edge score over a period gives

$$
7926O-2304P+19S_{21}+161S_{27}+24L_{21}+12L_{27}\le0.
$$

All four extra terms are nonnegative when steps 21 and 27 are forbidden. Hence $O/P\le2304/7926=384/1321$. On any consecutive interval, heights telescope to a bounded boundary term, and shifting the forward product in $L_d$ changes the sum by at most $2d$ end terms. Also $S_d\ge-2d$ uniformly on such intervals. The same bound follows for upper density without assuming periodicity. [All-edge verifier](local_test.cpp) · [Exact replay record](local_result.json)

The search started from $B=168O-50P+7M_{27}+M_{21}$. In the direction $T B+C$ with $C=12P-695S_{21}-49S_{27}+2064(L_{27}+2L_{21})$, the recorded 97-cycle is legal through step 19 and has $B=-2$, $C=15{,}852$. It excludes every $T<7926$. At $T=7926$ this score is $344\sum_i w_i$, so the all-edge certificate proves the exact threshold for this direction. Other context weights and the exact cutoff-27 density remain open. [97-cycle and counts](local_result.json)

## Replay

```text
python -B lab/astra_multilag/replay.py
python -B lab/astra_multilag/replay_local.py
```

The first command uses Python's standard library. It recomputes the cyclic triples and markers at all 27 lags, the circulation densities and slack vectors, the exact multipliers, the localized separation and nine finite buffered examples. It checks the recorded upper-certificate metadata. To reconstruct the earlier two all-edge certificates, run `python -B lab/astra_phase_breaks/replay.py`. The LF-normalized SHA-256 of the scalar result is `07e74d77ae565d72e8f94e825b96dcd1971463787851930971d5ec02088d8edd`. [Scalar verifier](replay.py) · [Scalar integer record](result.json)

The second command checks the hash of the earlier graph implementation, extracts its graph definitions into a temporary build directory, compiles the contextual C++17 verifier with `g++`, and checks the 97-cycle independently in Python. The LF-normalized SHA-256 of its result is `ef1068cf8a80c8cea089da5b35657b77b75464b19ffa61b6dbf7096ab7f600b0`. [Contextual replay](replay_local.py) · [Contextual integer record](local_result.json)
