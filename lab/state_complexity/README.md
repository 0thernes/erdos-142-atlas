# How much history does progression avoidance require?

**SP-13(c) · gap · partial resolution · December 17, 2026**

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648)

[Three-page research note](Probe.pdf) · [LaTeX](Probe.tex) · [Lean proof](Probe.lean) · [Checker receipt](verification.json) · [Exact finite counts](finite.json)

An exact streaming recognizer must decide whether the occupied sites in a binary word avoid progressions of length $k$ and positive step at most $D$. How much of the past can it forget?

Let $M$ count distinct continuation languages of valid prefixes. Add one rejecting state for a complete deterministic automaton. Let $I_k(t)$ count subsets of a length-$t$ interval with no $k$-term arithmetic progression. For all integers $k\ge3$ and $D\ge1$, put $W=(k-1)D$ and $m=1+\lfloor(k-2)D/(k-1)\rfloor$.

$$
 I_k(m)\le M\le I_k(W)\le I_k(m)^{\lceil W/m\rceil}\le M^{k+1}.
$$

The stored window can shrink dramatically in the number of states. In bits, the optimal full-language recognizer still needs at least $1/(k+1)$ of the logarithm of the valid window count. Score-restricted certificate searches can exploit additional structure. This bound does not constrain their proof sizes.

## What was checked

* **proof-checked** · `Probe.sharp` proves the exact threshold for tests using the future sites $i+D,\ldots,i+(k-1)D$. With old positions $0,\ldots,w$ and $w<D$, every test reads the intended bit for every valid history precisely when $w\le(k-2)(D-w)$. The converse constructs a counterexample at each larger width in that domain. Failure of this particular test does not imply indistinguishability under all tests.
* **proof-checked** · `Probe.distinguish` separates short histories. `Probe.suffix` proves the upper memory bound. `Probe.recover` proves injectivity of the description of a raw window by $k+1$ shorter continuation classes. `Probe.separate` reduces any one-sided distinction to the future tail of a single crossing progression. Positions in Lean use $n=k-2$.
* **proof-checked** · `Probe.Count.state_count` proves all four inequalities in the display. `Probe.Count.normalize` treats every prefix length, including zero. `Probe.Count.unbounded` removes the difference cutoff on intervals of length at most $W$. `Probe.Count.antichain` proves the exact criterion for merging histories at a common cut. They must have the same inclusion-minimal sets of future sites completing crossing progressions. The file uses shortest covering lists for finite cardinalities and records rejection on finite future supports.
* **derived** · The consequence $\log_2 M=\Theta_k(r_k(D))$ uses [Morris, Ortega and Rué, Theorem 1.4](https://arxiv.org/pdf/2607.17746#page=3). That external theorem and the asymptotic corollary are outside the Lean proof.
* **computer-assisted** · [check.py](check.py) compares direct partition refinement and inclusion-minimal crossing conditions on every pair $3\le k\le9$, $1\le (k-1)D\le16$. For $k=4,D=5$, the 12,903 valid windows yield 1,127 masks by retaining all eligible past sites and 762 distinct continuation languages. The script also tests all valid short prefixes for $D\le8$ in that progression-length range. Of 38,802 bit tests, 402 falsely reported occupancy, all above the proven threshold.

The exact general state count and a leading asymptotic constant are open here. No solution to Erdős 142, priority claim or external review is asserted. AI assistance was used.

## Reproduce

From this directory, use Lean 4.35.0 with its standard library and Python 3.12. No Mathlib download is needed.

```text
lean -j1 -DwarningAsError=true Probe.lean
python -B check.py
tectonic Probe.tex
```

For the extended audit, install matching executables for leanchecker, leanchecker-paranoid, leanexport, con-leche, con-ron and nanoda_bin. Set `PROBE_TOOLCHAIN` to the toolchain root if it is outside the default Windows Elan folder. Run `python -B verify.py` to regenerate verification.json in a scratch copy.

## Negative controls

Each modified theorem must fail type checking. [The independent finite tests](finite.json) give a mathematical witness for each mutation.

| Change | Witness |
|---|---|
| Replace the inclusive threshold by a strict inequality | At $k=3,D=2,w=1$, equality holds and all eight tests read the right bit. |
| Replace the upper exponent by one | At $k=3,D=2$, there are 13 valid windows and only six continuation classes. |
| Compare every crossing tail before minimizing | At $k=3,D=3$, the histories $\{-5,-2,0\}$ and $\{-4,-1,0\}$ give six and seven tails. Both reduce to $\{1\},\{2\},\{3,6\}$. All 64 futures on the next six sites agree. |

The dated run used six checks including the compiler. The two leanchecker modes share code. Con-leche and con-ron each accepted 1,704 declarations. Nanoda checked 1,872 declarations without errors. Eleven Lean dependency reports and the exported axiom list identify only `propext`, `Quot.sound` and `Classical.choice`. The checker counts include dependencies.
