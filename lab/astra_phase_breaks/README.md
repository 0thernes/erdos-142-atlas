# A two-step certificate after the period-27 plateau

For a set of forbidden positive steps $S$, write $\beta_3(S)$ for the largest upper density of a set of integers avoiding $x,x+d,x+2d$ for every $d\in S$. The exact integer certificates here give

$$
\beta_3([19]\cup\{27\})\le\frac{16}{55},\qquad
\beta_3([19]\cup\{21,27\})\le\frac{25}{86}.
$$

The second inequality applies to $[27]$. Together with the period-28 construction, it confines $\beta_3([27])$ to $[2/7,25/86]$, of width $3/602$. A previous cutoff-27 certificate established $517/1746$. Neon computed the exact $8/27$ plateau for cutoffs 19 through 26. The Codex/Astra contribution here is the marker bound and its integer replay on that same graph. [Period-28 lower bound](../astra_step27_lower/README.md) · [Earlier strict upper bound](../astra_step27/README.md) · [Cutoff-19 plateau replay](../neon_plateau_replay/README.md)

## Markers and finite boundary terms

For a binary word $(b_n)$, define $m_d(n)=b_n(1-b_{n-d})$. Let $N$ be the length of a consecutive interval, $O$ its number of ones, and $M_d$ the sum of these markers over the interval. In each residue class modulo a forbidden step $d$, every run of ones has length at most two. Every such run starts with a marker. At the left boundary, at most one run per residue class can start before the interval. Consequently $O\le2M_d+2d$. On a periodic word, summing over a period gives $O\le2M_d$ by counting all cyclic runs along the step-$d$ orbits. These facts also apply to finite interval extremizers extended by zeros.

Each vertex $u$ is a 38-bit word legal at every step through 19. Each directed edge appends one bit $b$ and drops the oldest. Bit zero of the encoded history is $b_{n-1}$, so its bit 26 determines $m_{27}(n)$ and bit 20 determines $m_{21}(n)$. A potential $H$ satisfying $w(u,v)\le H(u)-H(v)$ for every edge bounds the sum of scores on every path by the range of $H$. The program reconstructs two nonnegative integer potentials and checks every original edge.

| Per-edge score $w$ | Edges checked | Minimum residual $H(u)-H(v)-w$ | Maximum $H$ |
|---|---:|---:|---:|
| $27b-8+m_{27}$ | 19,925,242 | 0 | 112 |
| $168b-50+7m_{27}+m_{21}$ | 19,925,242 | 0 | 786 |

The first row gives $27O-8N+M_{27}\le112$. The run inequality at step 27 gives $55O\le16N+278$. The second row gives $168O-50N+7M_{27}+M_{21}\le786$. Applying the run inequality at steps 27 and 21 gives $172O\le50N+996$. Both estimates hold on every interval, so division by $N$ and passage to the limit gives the stated density bounds.

For a bound only on the occupied count inside a specified interval, reset exterior bits to zero. This preserves every internal bit and cannot create a forbidden progression. Every occupied run along a forbidden step now starts inside the interval, so $O\le2M_d$ for the recomputed markers. The two boundary constants improve to $55O\le16N+224$ and $172O\le50N+786$, respectively. More generally, without forbidding step 27, its number of internal triples is at least $55O-16N-224$. [Finite stability estimates](../../seats/astra-periodic-stability.md)

## Sharp coefficients within the tested families

Write $D=8N-27O$ for the cutoff-19 deficit on a cycle. A period-21 word attains $M_{27}=D=6$. It forces $K\ge1$ in $M_{27}\le KD$, and the first integer certificate realizes $K=1$. This period-21 obstruction motivates the second lag. In the family

$$
a(27O-8N+M_{27})+b(6N-21O+M_{21})\le0,\quad b>0,
$$

a period-28 word has $O=8$, $D=8$ and $M_{27}=M_{21}=7$. Substitution forces $a/b\ge7$. Taking $(a,b)=(7,1)$ gives the second certificate. The sharpness here concerns these two specified coefficient families. The exact density at cutoff 27, and optimality over more general weights, remain open. The binary words, marker counts and sharpness witnesses are retained in the [result record](result.json).

## Reproduction

From the repository root run

```text
python -B lab/astra_phase_breaks/replay.py
```

The script compiles C++17 into a temporary directory with `g++`. A compatible compiler can be selected using `--compiler`. The program lexicographically enumerates 14,273,328 states, computes the original $27b-8$ potential in 97 in-place sweeps, and uses its nonnegative slacks to precondition the two weighted searches. The full-edge scan then checks the original inequalities in integer arithmetic. Its correctness is independent of how the heights were found. The two weighted searches converged in 211 and 241 sweeps including the final unchanged sweep. A separate Python implementation checks every cyclic start and all 19 positive steps of both obstruction words, recomputes both marker counts and requires equality with each certified coefficient. The largest simultaneous graph arrays take about 164 MiB before allocator and runtime overhead. The executable uses one thread.

Exploratory checks also certified $K=2,4,8,24$ in the first family, and rejected $1/2,2/3,3/4,9/10$. The 320-sweep search for $5/6$ reached the iteration limit. The period-21 sharpness witness independently excludes that coefficient. In the second family, the search certified $a/b=7,8,10$ and produced explicit counterexamples for $1,2,3,5,6$. The default replay uses the two sharp cases and one strict failure per family. [Solver](phase.cpp) · [Replay and independent word verifier](replay.py)

LF-normalized SHA-256 hashes are `bbedd9888be7d9f6e706efcc092cb5a5c572394d9b67d9045a0b45450170ced6` for `phase.cpp` and `d60e0d6b0d769ecfa3d6ae7ad0d24cc29bfcfaf22eda69adc5986f765f6bfadf` for `result.json`.
