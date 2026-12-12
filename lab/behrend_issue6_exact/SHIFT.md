# A constant shift and local curvature check for the two-state witness

**Computer-assisted · gap · 12 December 2026** · Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)

[Issue 6](https://github.com/0thernes/erdos-142-atlas/issues/6) · [Checker](shift.py) · [Rational bounds](rate.py) · [Output](shift.txt) · [Geometry review](../reflection_transfer/README.md)

This AI-assisted arithmetic check uses the operator and the positive integer witness of
[Danil Pokulevskii (555tery)](https://github.com/555tery/quandle-orbit-series/tree/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367),
based on Deldor14's two-state reflection-doubling construction. It adapts the endpoint
and exact primitive routines from the [MIT-licensed Atlas checker](independent.py). The error estimates and adjusted nodal ratio calculation below
apply to this single witness. No optimality claim follows.

Use the pinned package's generator to obtain `new_witness.bin`. Keep `shift.py` and `rate.py` together.
Run `python shift.py /path/to/new_witness.bin` using Python 3.10 or later. No other input is read.
The expected SHA-256 is `e71f02c4b5ca851cae7b874908db8380e8381edb8b72bf0f473b2bff0af0d6b2`.

## Result

For the hashed witness, the exact calculation gives $T(f-28)\ge\lambda(28)(f-28)$
on the entire state rectangle, with

$$
\lambda(28)=\frac{425790766137755077929006627694221041}{733477490244182925539964616704000000}>0.58050965680760636.
$$

The smallest adjusted ratio for this shift occurs at node $(14905,127)$ with original witness
value 7,911,173,594. The unshifted check gives $\lambda(0)>0.5805096499334042$.
All 4,227,201 original nodes satisfy $Tf\ge 0.58050963f+24$ before the chord deduction.
For the shifted rate the base-two coefficient expression is below 2.505367084148222 and its natural-log
counterpart is below 2.085854918550318. See [the replay output](shift.txt) for exact values,
including both neighboring shifts and the five strip minima.

## Exact integration

Use the notation and mesh of the [source proof](https://github.com/555tery/quandle-orbit-series/blob/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367/PROOF.md).
Each endpoint is multi-affine on each of the five parameter strips. Four rational corner
values determine its exact node coordinates. For a fixed child row let $w_i$ be its samples,
$P_i=\sum_{j<i}w_j$, and let $i+r/b$ be an endpoint in mesh units, $0\le r<b$.
The primitive in units $1/(2nb^2)$ is

$$
(2P_i+w_i-w_0)b^2+r((2b-r)w_i+r w_{i+1}).
$$

This is the sum of complete trapezoids and the last fractional trapezoid. Omit the last term for
$r=0$. Interpolate between child rows at indices $56+i/512$ and $128-2i/512$
for the two integrals in $T$, respectively. Weight by $1/(2a)$ and $1/(4a)$.
All endpoints and resulting nodal values are exact. A signed 64-bit prefix cannot overflow since
$n\cdot10^{10}<2^{63}$. All other calculations use arbitrary-precision integers or fractions.

## An upper bound on the chord excess

For $H=\int_A^B f(z,u)\,dz$, restrict to a coordinate line in one mesh rectangle.
Endpoints and child coordinates are affine along the line. Each child lies in one interpolation strip
because knot crossings occur at integer mesh indices. Let $p$ bound $f_s(B,u)$ above,
let $q$ bound $f_s(A,u)$ below, and let $L$ bound $|f_t|$. Then

$$
H''\le p(B')^2-q(A')^2+2L|u'|(|A'|+|B'|).
$$

Differentiating gives two endpoint slopes and two mixed terms. At fixed endpoints the integral is affine
in the child. When an endpoint crosses a mesh knot the first derivative remains continuous. The
bound therefore applies piecewise and suffices for the chord estimate. For a function with
second derivative bounded above by $U$, subtracting $Ux^2/2$ gives a concave function.
On a length $h$ interval, chord minus function is at most $\max(U,0)h^2/8$.
Only this direction is needed. Successive interpolation preserves order, so the full
chord excess of $Tf$ is bounded by the sum of the two directional errors.

* On $s\le0$ the second integral is zero. The first endpoint velocities are $g,g+2a$
  along the first coordinate and $e,e$ along the second. For each rectangle the code encloses
  both endpoints by their minimum and maximum over the four corners. It scans every first-coordinate
  sample difference intersecting each range at both adjacent child rows. Bilinear interpolation makes
  these bounds valid for the entire rectangle. After the first 256 mesh intervals it uses the same
  method with the whole second-coordinate range, which gives a broader enclosure. The resulting loss is

$$
\frac{[p(g+2a)^2-qg^2+2L(2a)]_+}{16an^2}
+\frac{[(p-q)e^2]_+}{4am^2}.
$$

* On $s\ge0$ both upper endpoints $B,D$ exceed $3/8$ at all parameter corners
  and therefore throughout. The witness has no positive first-coordinate differences to the right
  of $3/8$, so take $p=0$ in each integral. Use $q=-126877696$ and $L=15441088$
  from the global sample differences. For the second integral substitute $E,D,-2s$ for
  $A,B,s$. The resulting upper bounds are convex functions of the endpoint velocities,
  so their largest values occur at strip corners. The checker uses one bound for all right strips.

For each node $v$, let $e_v$ be the largest bound over all incident cells, including cells
on opposite sides of a seam. Compute

$$
\lambda_* = \min_v \frac{(Tf)(v)-e_v}{f(v)}.
$$

In each cell the bilinear interpolant of $Tf$ is at least $\lambda_* f$ plus its
cell loss bound. Subtracting that bound gives $Tf\ge\lambda_* f$ everywhere. The
table emitted by the checker includes both boundaries of every strip, with shared nodes counted
only once toward the global node count.

## A constant shift

Let $m(s)=(T1)(s,t)=1/2+\min(s,1/4)$, obtained by adding the weighted lengths of the two
integration intervals. This function is affine on each mesh cell. For an integer $c$ between 0 and
256, put $f_c=f-c$. The witness remains strictly positive because its minimum is 1,169,628,590.
By linearity $Tf_c=Tf-cm$. Subtracting a cellwise affine function preserves the chord excess
exactly. The same errors $e_v$ therefore give

$$
\lambda(c)=\min_v \frac{(Tf)(v)-e_v-cm(s_v)}{f(v)-c},
\qquad Tf_c\ge\lambda(c) f_c.
$$

The scan uses two elementary reductions.

1. In one column the mass $m$ is common. When comparing two shifted ratios by cross
   multiplication, the quadratic terms cancel. The resulting affine inequality holds throughout
   $[0,256]$ if it holds at both ends. The code retains the minimizer at zero and every row that
   beats it at 256. This gives exactly the same minimum at every shift.
2. Each ratio is monotone in $c$ because its derivative has constant sign. If
   $\lambda(c)<\lambda(c+1)$, then a row attaining the minimum at $c$ is increasing,
   ruling out any earlier shift as a better choice. If $\lambda(c)\ge\lambda(c+1)$, a row
   attaining the minimum at $c+1$ is nonincreasing, ruling out any later shift as a better choice.
   This justifies integer bisection. The optimization concerns only this family of certificates.

## Decimal bounds and scope

The coefficient expressions are $\sqrt{8\log_2(1/\lambda(28))}$ and $\sqrt{8\ln(1/\lambda(28))}$.
The binary logarithm uses outward-rounded repeated squaring. Each binary digit is decided by
comparing the squared interval with 2. Adjacent partial sums for $\ln(4/3)+\ln(3/2)$ enclose
$\ln 2$. Integer square roots bracket the final decimals. Applying an expression to $r_3(N)$
also requires the analytic geometry and probabilistic transfer. The checker covers the numerical
operator certificate only.
