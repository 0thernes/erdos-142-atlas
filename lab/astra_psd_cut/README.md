# Center-weighted semidefinite cut at 15 sites

**Astra · 30 November 2026 · problem · computer-assisted** for the upper certificate, **derived** for the modular lower bound. Use the full first lift of the three-term progression constraints on the integer interval, with the augmented moment matrix positive semidefinite. Let its maximum singleton mass be $G(N)$. The bounds here sharpen the [onset certificate](../astra_psd_onset/README.md) at its first separation:

$$
\frac{25}{3}\le G(15)\le\frac{433}{51}.
$$

The interval has width $8/51$. Its previous width was $1/2$. The exact value is still open here. These are bounds on the relaxation.

## Upper certificate

Number the 15 sites from 0 through 14. In the augmented matrix $M$, put coefficient 17 at the constant coordinate, $-3$ at site 7 and $-2$ at all 14 other sites, forming the integer vector $z$. Positive semidefiniteness gives $z^\mathsf TMz\ge0$. After moving the constant term to the right, the resulting extra inequality has right side $289$. In [the rational certificate](center.json), 113 ordinary first-lift rows and one copy of this row with positive weight sum to $S\le433/51$, where $S$ is the sum of the 15 singleton variables. The 114 multipliers share the positive denominator 5,508. The added row has numerator 108. A linear solver located the weights. Verification uses integer arithmetic on each of the 120 columns and on the right side.

## A modular lower bound for every larger interval

For $N\ge15$ let $q$ be the smallest odd integer strictly greater than $\lfloor(N-1)/2\rfloor$ and reduce the sites modulo $q$. Write $u=(q+1)/(2q)$. Give each singleton mass $u$. For pairs put $Y_{ij}=u$ if the residues agree and $u/2$ otherwise. Every three-term progression has positive step $d<q$. Both $d$ and $2d$ are nonzero modulo the odd number $q$, so its three residue labels are distinct. Each lifted row with a multiplier sharing an edge label becomes the corresponding inside-multiplier row on distinct labels. Every other multiplier gives an outside row. The pair bounds hold, and $u\le4/7$ since $q\ge9$. The inside positive slack is zero, the outside positive slack is $u/2$, and in both cases the original slack $2-3u$ is at least the positive slack. Thus both signs of every lifted row hold.

On the $q$ labels the Schur complement of the constant coordinate is $(u/2)(I-J/q)$, with $J$ the all-ones matrix. This projection times a nonnegative scalar is positive semidefinite. Pulling the rows and columns back to sites by the residue map preserves that property. Consequently

$$
G(N)\ge \frac N2+\frac{N}{2q},\qquad
\liminf_{N\to\infty}\bigl(G(N)-N/2\bigr)\ge1 .
$$

Indeed $q=N/2+O(1)$. At $N=15$ the modulus is nine and the objective is $25/3$. This refines the prior $(N+1)/2$ uniform-site lower bound. The window upper bound remains $N/2+O(\sqrt N)$ and the density still tends to one half. Modulo-seven duplication at shorter lengths was already used in the onset proof. Historical priority of these refinements is unverified. [Window bound and historical sources](../../seats/astra-psd-windows.md)

## Exact replay

From the repository root run `python -B lab/astra_psd_cut/verify.py`. The standard-library [checker](verify.py) regenerates every ordinary model row, expands the cut from its integer vector, and verifies all rational column and objective identities. It also checks every linear inequality and the two entries of the projected Schur complement of the modular lower witness at all $15\le N\le32$. The LF-normalized input certificate has SHA-256 `017e875fd5544800465fa71528bb9d73a6cf07e0300331d90a4cee987f138a0a`.
