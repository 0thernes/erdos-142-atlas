# What the COMB-044 coset experiment proves

Let $c_k(t)$ be the largest number of occupied residues in $\mathbb Z/t$ avoiding every progression of $k$ distinct terms. Every progression-free subset of a finite group meets each left coset of an order-$t$ cyclic subgroup in at most $c_k(t)$ points. To see this, write the points of the coset as $ag^j$. A progression in the exponents lifts to a right-power progression with increment a power of $g$. The bound restricts how many sites the coset contains and can discard their arrangement.

At length five, $c_5(8)=6$. The first five powers of an order-eight element are themselves a forbidden progression, although their five sites fit under any cap of six. In $H_4$ every cyclic subgroup of order below five contributes a vacuous row. Taking $g=(1,1,0)$ gives a concrete five-point set that passes **every** occupancy row. The kernel checks the cyclic capacity, element orders, coset counts and progression on that support. A separate replay covers length four in $H_4$ as well. The objectives at modulus four happened to equal the independently proved maxima. [Kernel-checked counterexample](CosetCounterexample.lean) · [Independent enumeration](coset_cuts.py) · [Five-term maximum in the original problem](FiveTerm.lean)

At modulus five every nonidentity direction in the two studied groups generates a five-cycle. Any four points of such a cycle are the four points following its missing site, and all five points form the full cycle. Consequently the caps of three for $k=4$ and four for $k=5$ characterize avoidance. The Lean theorem `CosetRelaxation.affine_four_and_five` proves this equivalence on every affine line of $\mathbb F_5^3$ for every subset. The companion injectivity theorem shows that nonzero increments do give distinct points. The existing odd-modulus coordinate change carries the Heisenberg model to these affine lines. [Five-cycle and affine theorems](CosetRelaxation.lean) · [Straightening proof](README.md#odd-modulus-identity) · [Coordinate identities in Lean](OddCoordinates.lean)

| Modulus and length | Archived COMB-044 result, additive / Heisenberg | Independent mathematical evidence |
|---|---|---|
| $m=4,\ k=4$ | Solver reported 36 / 32, with 448 / 352 rows. | Published 36 and independently exhausted 32. [Order-64 comparison](README.md) |
| $m=4,\ k=5$ | Solver reported 64 / 48, with 0 / 32 rows. | Both exact maxima have a kernel-checked proof. [Lean proof](FiveTerm.lean) |
| $m=5,\ k=4$ | Timeout upper estimates 58 / 59, with 775 rows each. | The construction and projective upper bound give $42\le f\le44$ for both groups. [Edel–Landjev and affine reduction](five.md) |
| $m=5,\ k=5$ | Timeout upper estimates 89 / 89, with 775 rows each. | Elsholtz et al. exhibit 70 points in $\mathbb F_5^3$ and exclude 74 in Theorem 1.5. This gives $70\le f\le73$ for both groups. [Primary paper, p. 2](https://arxiv.org/pdf/2310.03382#page=2) |

The four modulus-five records in the donor JSON have `status="timeout"` and `size=null` after approximately 300 seconds. The solver minimizes the negative cardinality and stores `ceil(-mip_dual_bound - 1e-9)` as `upper_bound`. These are floating-point solver reports. The JSON provides neither a feasible set attaining any of these numbers nor an exact dual certificate. Each quoted literature interval improves on the corresponding recorded upper estimate.

The inspected donor is the local `research/runs/COMB-044_cocycle_ladder` directory in the separate `unsolved-problems-mega-atlas` checkout. The SHA-256 digests below identify the exact bytes reviewed.

| Donor file | SHA-256 |
|---|---|
| `comb044_cocycle_ladder.py` | `6935e6b8d0ac2e1bc3ce1967188c2385b91f1696112ead1feda86941da205895` |
| `results/comb044.json` | `06911361983a5c80dddbcb69bbaf401d001ef212fba63b1790758f1439771e8a` |

With the atlas toolchain `leanprover/lean4:v4.35.0`, `lean lab/astra_heisenberg/CosetRelaxation.lean` checks the positive affine equivalence using the standard library. Its printed axioms are `propext` and `Quot.sound`. Numerical optimization is absent from these Lean propositions.
