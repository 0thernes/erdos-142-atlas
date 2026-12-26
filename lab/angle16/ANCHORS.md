# Two anchored squares for each of the primes 23 and 29

The file pair `anchor23.json` and `anchor29.json` supplies exact dual certificates for the cyclic 3-AP problem. The script `python -B verify_anchors.py --self-test` checks them independently with standard-library integers. These bounds trade numerical sharpness for two squares and products of degree at most five. The [26 December proof](../angle16_kernel/Anchor.lean) combines these two squares with a third in the objective. The [closed conclusions](../angle16_kernel/README.md) check the bounds at both orders in Lean.

## Convention and conclusion

Take $p=23$ or $29$, write $x_T=\prod_{i\in T}x_i$ in the Boolean quotient $x_i^2=x_i$, and let $F$ be any real linear functional on multilinear polynomials of degree at most six. Assume $F(1)=1$, $F(x_T)\ge0$, $F(x_T)=0$ when $T$ contains a nonconstant arithmetic progression of length three modulo $p$, and $F(f^2)\ge0$ for every $f$ of degree at most three. In particular the moment nonnegativity hypothesis matters for sets of size four and five. Let $S=\sum_i x_i$.

| $p$ | Compressed columns | Expanded columns | $C$ | $D$ | Upper bound on $F(S)$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| 23 | 21 | 221 | 3687525625 | 13750022385 | $94875586135/13750022385 < 6.901$ |
| 29 | 53 | 365 | 4618697521 | 17499266953 | $146822797541/17499266953 < 8.391$ |

These statements concern the strengthened cyclic relaxation $L_3^+$ only. Separate feasible level-two moments are required for strict separation. A cyclic upper bound does not by itself apply to an interval.

## Reading the integer data

A mask $m$ represents the set $T(m)$ of positions of its 1 bits, numbered from zero. The entries of `H` are all nonzero field elements $h$ with $h^{11}=1$ for $p=23$ or $h^7=1$ for $p=29$. For each mask $b_j$ in `basis`, set

$$
 z_j=\sum_{T\in\{h T(b_j): h\in H\}}x_T.
$$

The sum uses distinct sets. In particular $z_0=x_0$, with multiplicity one. The two integer rows `terms` specify $f_i=\sum_j r_{ij} z_j$. Every monomial contains vertex zero and has size at most three. Hence every product in $f_1^2+f_2^2$ has degree at most five in the Boolean quotient. The index of a mask in `orbits` records its orbit under the full affine group $G=\{t\mapsto at+b: a\ne0\}$. This is a different operation from the multiplier action used to store each polynomial.

## Proof

For each subset $U$ define $m_U=|G|^{-1}\sum_{g\in G} F(x_{gU})$. It is constant on each orbit by the permutation $g\mapsto g\circ g_0$. All these maps preserve nonconstant three-term progressions. In particular $m_U=0$ for forbidden products and $m_U\ge0$ otherwise. Denote the singleton and pair averages by $u,v$. Double transitivity gives

$$
 pu=F(S),\qquad p(p-1)v=F(S^2)-F(S).
$$

Apply square positivity to each translated and dilated $f_i$ and average the resulting inequalities. Reducing products by $x_A x_B=x_{A\cup B}$ gives

$$
 0\le |G|^{-1}\sum_{g\in G}\sum_{i=1}^2 F((g f_i)^2)
 = C u-D v+\sum_{j\ge2} c_j m_{T_j}\le C u-D v.
$$

Here the $T_j$ are the representatives in `orbits` in zero-based order. The checker recomputes the integer vector `tot` by adding $r_{1i}r_{1j}+r_{2i}r_{2j}$ for each ordered pair of individual monomials from columns $i,j$ whose union belongs to the specified orbit. The first two entries are $C,-D$ and every later entry $c_j$ is strictly negative. Orbit totals are sums of coefficients. No orbit-size factor is needed since the moments in the formula are averages. Every free set of size two through five is represented because a pair of distinct points can be affinely normalized to $0,1$ and every extension by at most three remaining points is checked. The singleton is checked separately.

Thus $D F(S^2)\le N F(S)$ where $N=D+(p-1)C>0$. Applying square positivity once more gives

$$
 0\le F((D S-N)^2)\le N^2-DN F(S),
$$

which proves the stated bounds without dividing by a possibly vanishing first moment. If the moments use a positive common denominator $d$, the same proof without normalization gives $D F(S)\le N d$ when $F(1)=d$.

## Verification scope

The witness search imposed a multiplier symmetry on the two squares and used numerical optimization to find a pair of coefficient rows before rounding to integers. No symmetry is imposed on the input functional. The replay checks coverage, expansion, signs, and rational bounds without a numerical optimizer. Its four negative controls per prime alter one coefficient, omit one orbit, remove one multiplier, and falsify one orbit total. Neither a proof of the unrestricted asymptotic Erdős problem nor a priority claim follows from these finite certificates.
