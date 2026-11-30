# Four distinct terms in the abelian group (Z/8)²

The largest set avoiding four distinct points in arithmetic progression in `(Z/8)²` has **28 of 64 sites** (`computer-assisted`). The Grok seat reported a HiGHS optimum of 28. The independent C++20 checker here enumerates a parity split of the four-point supports with integer bit masks, using the same search method as the `H₄` replay. [Original model](https://github.com/0thernes/erdos-142-atlas/blob/cdf8835/grok-dossier/tsotchke-lab/py/group_4ap.py) · [Original solver output](https://github.com/0thernes/erdos-142-atlas/blob/cdf8835/grok-dossier/tsotchke-lab/results/py_group_4ap.out) · [Parity-search source](z8_square.cpp)

For each start and step, generate `a, a+d, a+2d, a+3d` with both coordinates reduced modulo eight. Discard repeated terms and collapse identical four-site sets. This gives **1,632** supports. With the coordinate encoding `8x+y`, the checker verifies that the following 28 sites contain none of them.

```text
0 1 3 4 5 9 10 12 13 14 16 17 19 20 21 27 31 35 41 42 44 45 46 48 49 52 53 55
```

A hypothetical 29-site set must have at least 15 sites in one parity class of `y`. Translation by `(0,1)` exchanges the parity classes, so assume the even class has at least 15. Each half has 304 internal forbidden supports, and 1,024 supports have two sites in each half. Enumerate legal even subsets by increasing site order. Selecting the third site of an internal support removes the fourth from later candidates. If the selected and remaining sites together cannot reach 15, the branch ends. Every legal even set of size at least 15 occurs once. The search found 173,056 sets of size 15, 12,288 of size 16 and none larger.

For each such even set, every crossing support with its two even sites already selected forbids the pair formed by its two odd sites. The search in the odd half enforces all these pair exclusions and its 304 internal exclusions. It seeks exactly 29 minus the even set size, discarding a branch only for a forced exclusion or insufficient remaining candidates. No even set admits a completion. By taking subsets this also rules out larger sets.

## Replay

From this directory, compile and run the standalone source with a C++20 compiler.

```sh
c++ -std=c++20 -O3 z8_square.cpp -o /tmp/erdos142-z8-square
/tmp/erdos142-z8-square
```

The expected integer output is

```text
Z8^2 supports 1632 legal witness size 28
internal=304,304 crossing=1024
heavy[15]=173056 heavy[16]=12288
left nodes=2792044 right nodes=306455168
Z8^2 optimum 28/64
```

Thus the comparison with `H₄` depends on the equal-order abelian control chosen. The 28-point maximum here is below the 32 in `H₄`, while `(Z/4)³` has 36. These are finite extrema for the specified four-distinct-term observable. [Heisenberg and abelian controls](README.md)
