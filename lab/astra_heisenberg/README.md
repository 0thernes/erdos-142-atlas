# Four-term right progressions in the finite Heisenberg group

**Result.** The maximum size of a subset of `H₄` avoiding four distinct terms `a, ag, ag², ag³` is **32 of 64** (`computer-assisted`). The equal-order abelian control `(Z/4)³` has maximum **36 of 64** (`derived` below and previously published). For every odd modulus, a change of coordinates carries all right-power progressions to ordinary affine progressions. The resulting hypergraph alone cannot distinguish the two structures at odd moduli.

## Definition and original calculation

Write each element of `Hₘ` as `(x,y,z)` with coordinates modulo `m` and product `(x,y,z)(u,v,w) = (x+u,y+v,z+w+xv)`. Form all ordered progressions by fixing a start and repeatedly multiplying on the right by a fixed step. Discard any tuple with a repeated site. A forbidden support is the unordered set of sites in a remaining tuple.

| Group | Ordered tuples | Canonical tuple up to rotation | Up to reversal | Unordered four-site supports |
|---|---:|---:|---:|---:|
| `H₃` | 0 | 0 | 0 | 0 |
| `H₄` | 3,584 | 1,664 | 1,792 | 832 |
| `H₅` | 15,500 | 15,500 | 7,750 | 3,875 |

The rotation column puts two generated tuples in the same class when one is a cyclic permutation of the other. At modulus five, rotating a tuple of four consecutive terms on a five-cycle usually breaks its progression order. The original model uses minimum rotation as its canonical key. Duplicates differing only in order may generate identical linear constraints. They leave the feasible sets unchanged. The original HiGHS output reported an optimum of 32 at modulus four and a time limit at modulus five. The comparison below uses a new integer-only search together with the original 32-site witness. [Original source](https://github.com/0thernes/unsolved-problems-mega-atlas/blob/bbf1178034658a79de2584756a5be4cbd0bf75c9/research/runs/COMB-041_tsotchke_attacks/comb041_heisenberg_torus.py) · [Original results](https://github.com/0thernes/unsolved-problems-mega-atlas/blob/bbf1178034658a79de2584756a5be4cbd0bf75c9/research/runs/COMB-041_tsotchke_attacks/results/comb041.json)

## Exhaustive certificate for 32

Encode a vertex as `16x+4y+z`. The original witness consists of

```text
0 4 5 6 9 11 12 13 14 16 18 20 21 22 24 26
33 35 36 37 38 40 44 45 46 48 50 56 58 60 61 62
```

The checker constructs all supports from the group operation and verifies that none lies in this witness. For the upper bound it suffices to rule out an independent set of size 33, since independence is inherited by subsets.

1. Divide the sites by the parity of `y`. One half of any putative 33-site set has at least 17 sites. Left multiplication by `(0,1,0)` swaps the halves and preserves all right progressions, so we may require at least 17 sites in the even half.
2. Counting the four-site supports gives 96 internal to each half and 640 crossing the split. Each crossing support has exactly two sites in each half because the parity of `y` alternates when the step has odd second coordinate.
3. Enumerate internally legal even-half sets of size at least 17 in increasing site order. Whenever a newly selected site completes a triple of a forbidden support, remove its fourth site from the remaining candidates. Each deletion is forced. Every legal set can be generated in its unique increasing order. A cardinality test discards a branch only when all remaining candidates together cannot reach 17.
4. For each resulting set `L`, a crossing support whose even pair lies in `L` forbids its odd pair. Form the graph of these forbidden odd pairs. Run the same increasing-order search on the odd half, excluding graph neighbors as sites are selected and enforcing its 96 internal supports. The target is `33−|L|`.

The checker found **212,992** even sets of size 17 and **8,192** of size 18. No larger even set passed. The odd-side search exhausted all **221,184** cases without a completion. The reproducibility receipt records 5,749,403 left search calls and 1,022,636,032 right search calls. The proof relies on replaying this finite enumeration.

## Matched abelian control

Use the same four-distinct-terms convention in `(Z/4)³`. Write each site uniquely as `p+2h` with low and high bit vectors `p,h∈F₂³`. Two opposite sites in the same parity fiber differ by `2v` for some nonzero bit vector `v`. A full such pair in fiber `p` and a full such pair in fiber `q=p+v` give a four-term progression: join sites `a` and `b` from those respective pairs; `d=b−a` has parity `v`, hence `a+2d` and `b+2d` are exactly their partners. Conversely every four-distinct-term progression gives such a pair of pairs.

For fixed nonzero `v` the eight high vectors split into four pairs. A fiber containing more than four high vectors must contain a full pair for every `v`. Two such fibers would yield a forbidden progression by taking `v=p+q`. Hence there is at most one large fiber, and `8+7·4=36` is an upper bound.

For equality identify the bit vectors with `F₈=F₂[α]/(α³+α+1)`. Take the entire fiber `p=0` and, for each `p≠0`, the four vectors `h∈pH` with `H={0,α,α²,α⁴}`, the trace-zero plane. A nonzero fiber cannot conflict with the zero fiber because `1∉H`. Two distinct nonzero fibers `p,q` can conflict only if `p+q∈pH∩qH`. This would put both `q/p` and `p/q` in `{1+h:h∈H, h≠0}={α³,α⁵,α⁶}`. Its inverse set is `{α⁴,α²,α}`. They are disjoint. This produces 36 sites. The Python checker found the same set explicitly from seven independently chosen linear functionals and checked every one of the 448 abelian forbidden supports. Its full list of indices appears in the receipt.

The value 36 was previously proved by Elsholtz and Pach. The densities in this matched comparison are `9/16` and `1/2`, a difference of `1/16`. This is a finite comparison for the specified progression observable. It supplies no quantitative estimate for the interval asymptotic in Erdős #142. [Elsholtz and Pach, *Caps and progression-free sets in* `Zₘⁿ`](https://doi.org/10.1007/s10623-020-00769-0)

## Odd-modulus identity

Suppose `m` is odd. Write `1/2` for the inverse of 2 in `Z/m`, and define `T(x,y,z)=(x,y,z−xy/2)`. Its inverse adds `xy/2`. For `a=(x,y,z)` and `g=(u,v,w)`, repeated right multiplication gives

```text
agʲ = (x+ju, y+jv, z+j(w+xv)+j(j−1)uv/2).
T(agʲ) = T(a) + j·(u, v, w−uv/2+(xv−yu)/2).
```

For every fixed start, every affine step has exactly one preimage: its first two coordinates determine `u,v` and its third determines `w` by translation. Thus `T` sends ordered right progressions of every length bijectively to ordinary affine progressions. As `T` is a bijection on sites, it preserves repeated or distinct terms. This explains why odd-modulus extremal densities agree identically for these two models, even though their group products differ.

At `m=5` there are 31 affine directions and 25 parallel lines per direction. Each line contributes its five four-site subsets, so there are `31·25·5=3,875` forbidden supports. The checker compared every one of the 15,625 start/step choices with its affine image and separately regenerated the support family in abelian coordinates. As elementary bounds, the inverse image of `{0,1,2}³` gives at least 27 sites, and 25 parallel lines holding at most three sites each give at most 75. These bounds leave the maximum undetermined by this experiment.

## Replay

Use a C++20 compiler and Python 3.10 or later, with assertions enabled. From this directory on Linux or macOS,

```sh
c++ -O3 -std=c++20 check.cpp -o /tmp/erdos142-h4
/tmp/erdos142-h4
python3 -B controls.py
```

The two programs consume no external data. Their mathematical inputs are the models and the 32-site witness in the sources. [C++ search](check.cpp) · [Direct coordinate checks](controls.py) · [Recorded output](receipt.txt)

## Lean verification of the coordinate argument

The proof is over an arbitrary commutative ring with an element h satisfying 2h = 1. The theorem `AtlasHeisenberg.right_progression_is_line` covers every natural iterate of right multiplication. Separate lemmas give the initial point, advancement, inverse coordinate map and arbitrary target vertical slope. For ℤ/mℤ with m odd one may take h to be the inverse of 2. The finite 32/64 exhaustion above is checked in C++. [Lean source](OddCoordinates.lean) · [Seven axiom outputs](odd-axioms.txt)

The check used Lean 4.33.1 with Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From a Mathlib project at that revision run `lake env lean -j1 /absolute/path/to/OddCoordinates.lean`. Across all seven declarations the only axioms printed were `propext` and `Quot.sound`. Their source SHA-256 (LF) is `fd14e8fb65d0628366cab78d5b631cfa7200ce05a894fbd313204524daa408fe`.
