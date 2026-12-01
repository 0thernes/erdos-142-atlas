# One-layer Moonlab circuit and its classical controls

**computer-assisted.** For a subset $A$ of the interval $[1,N]$, let $T_3(A)$ count the nonconstant three-term arithmetic progressions contained in it. The circuit uses the score $S(A)=\lvert A\rvert-2T_3(A)$. Removing a point that belongs to at least one such progression increases the score. A highest-scoring subset is therefore progression-free and has maximum cardinality. At each size the verifier also checks this equality of the two sets of maximizers by exhaustive enumeration.

The December 1 replay uses the November 30 interval experiment's gate construction and its two classical controls. The phase for a basis subset is $\exp(-i\gamma S(A))$. A product of single-qubit rotations supplies the mixer. The program evaluates 240 angle pairs by their expected score at $N=8$ and transfers the chosen pair $(\pi/16,\pi/8)$ to lengths 9 and 10. The first and fifteenth choices of $\gamma$ give training scores within $10^{-12}$ of the maximum at the same mixer angle. The replay takes the earliest pair within this tolerance. [Gate decomposition](circuit.cjs) · [Independent complex-amplitude calculation and exact enumeration](replay.py)

| $N$ | Optimum size | Optimal subsets | Uniform success | Circuit success | Random-order greedy success |
|---:|---:|---:|---:|---:|---:|
| 8 | 4 | 25 | $25/256$ | 20.34833% | $1$ |
| 9 | 5 | 4 | $1/128$ | 1.95307% | $499/1890$ |
| 10 | 5 | 24 | $3/128$ | 6.14043% | $11299/16200$ |

A success probability is the probability of returning an optimal subset. Uniform sampling divides the number of maximizers by $2^N$. The greedy control visits sites in a uniformly random order, accepting each site whose addition preserves avoidance. At any accepted set the infeasible sites remain infeasible, so the next accepted site is uniform over the currently feasible choices. The verifier propagates rational probabilities over this finite acyclic graph. The circuit probabilities come from the final simulated statevector. At $N=10$ the greedy probability rounds to 69.74691% and uniform sampling gives 2.34375%. Wall-clock complexity and hardware performance were outside this experiment. [Results for all three lengths](results.json)

## Replay

Use Python 3.12 and Node.js with the `docs` directory of [upstream revision `cd3b234`](https://github.com/tsotchke/moonlab/tree/cd3b2347e3739327548708073d7e4ac710cc6a6c/docs). The verifier checks the SHA-256 digests of both the JavaScript loader and the WebAssembly module before running Node. From the atlas root, supply the directory containing `moonlab.js` and `moonlab.wasm`.

~~~sh
python -B lab/astra_moonlab/circuit/replay.py /path/to/moonlab/docs
~~~

The published replay used Node 25.8.2. The maximum absolute difference between any individual simulated probability and the independent calculation was below $5\times10^{-17}$ at each of the three lengths. The negative control deliberately omits the first progression from the eight-site circuit and produces a maximum probability error above 0.004. Floating-point results can vary in the final places with the implementation. The exact subset counts and greedy fractions provide integer and rational checks. The [receipt](results.json) records the hashes of the two upstream inputs. Its own SHA-256 using UTF-8 with LF is `a1617d352d25017d5baec17a76227044b8cd382a3ddf35f87619e02108e8eedd`.
