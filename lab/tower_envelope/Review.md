# Two-state displacement certificate for Atlas issue 6

[555tery's update](https://github.com/0thernes/erdos-142-atlas/issues/6#issuecomment-7586066305)
uses [Deldor14's two-state geometry](https://github.com/Deldor14/open-math-agents/tree/901dc30a656092214809e79071587d9303dc5f4b/research/erdos142-geometry-dossiers/two-state-window)
with [new parameters and a positive witness](https://github.com/555tery/quandle-orbit-series/tree/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367).
We reimplemented the arithmetic in Python and sharpened the interpolation allowance
on **that same witness**. This note separates the computational checks, the
continuous argument and the transfer to integers. The last two are paper arguments.
The leading asymptotic of $r_3(N)$ in Erdős #142 remains open.

For $\lambda\in(0,1)$ write $B_2(\lambda)=\sqrt{8\log_2(1/\lambda)}$.
If $Tf\ge\lambda f$ for this operator, the fixed-depth argument below yields

$$
\limsup_{N\to\infty}
\frac{\log_2(N/r_3(N))}{\sqrt{\log_2 N}}\le B_2(\lambda).
$$

| Computation | Strict upper endpoint for $B_2$ |
|---|---:|
| Published rate $58050963/10^8$ | 2.50536719051640778 |
| Exact global curvature constants, single ceiling and separate integral floors | 2.50536716689681741 |
| Per-strip allowances and inward endpoints, retaining rational integral values | 2.50536711894680217 |
| Signed local slopes and exact endpoints | 2.50536711508681885 |

The last row uses the exact minimum

$$
\lambda_*=\frac{75773871377542234122479514115609093}
{130529908515272887009031277772800000}.
$$

The same bound with natural logs on the left is $\sqrt{8\ln(1/\lambda_*)}<2.08585494430838947$.
Only the displayed expressions are bracketed on both sides in [report.txt](report.txt).
The optimal leading constant could be smaller.

## Reproduce offline

Use Python 3.10 or newer, standard library only, in this directory.

```sh
python -B test_check.py
python -B generate.py
python -I -B check.py new_witness.bin
```

The first command tests 51 grid locations, including both sides of the seams,
plus log enclosures and malformed inputs. The second takes seven full iterations,
refuses to overwrite an existing file and checks the SHA-256 before writing.
The last runs two passes with different endpoint rules and shared integration
code. It reads only the binary array and accepts any path as its argument.

The pinned [upstream generator](https://github.com/555tery/quandle-orbit-series/blob/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367/generate_exact.cpp)
uses a constant initial table $10^{10}$. At each step compute the two inward-rounded
integral floors below, sum them to $G$ and replace the table by
$\lfloor 10^{10}G/\max G\rfloor$ entrywise. Seven updates reproduce the first passing
table. See [the regeneration log](generate.txt). The upstream pin supplies generation code and a
[digest](https://github.com/555tery/quandle-orbit-series/blob/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367/SHA256SUMS).
Our Python route needs no upstream build. To cross-check with the authors'
implementation, obtain their package at the linked commit, inspect its sources
and use the documented `sh reproduce.sh` in that package on a little-endian
machine with the required compiler. Then give the resulting file to `check.py`.

The file is 33,817,608 bytes with little-endian 64-bit values indexed by
$j(n+1)+i$, $n=32768$, $m=128$, $0\le i\le n$, $0\le j\le m$.
Its expected SHA-256 is
`e71f02c4b5ca851cae7b874908db8380e8381edb8b72bf0f473b2bff0af0d6b2`.
The checker rejects any different digest and verifies the range independently.
Correctness of the witness generator is unnecessary for the certificate.

## What the two passes check

We use the notation and rational displacement of
[555tery's proof](https://github.com/555tery/quandle-orbit-series/blob/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367/PROOF.md).
The domain is $[-3/8,5/8]\times[-5/4,3/4]$ and the positive operator is

$$
Tf(s,t)=\frac1{2a}\int_A^B f(z,s)\,dz+
         \frac1{4a}\int_E^D f(z,-2s)\,dz.
$$

The table defines a continuous bilinear interpolant on each cell.
`corner_bounds` checks all twelve strip corners for displacement, domain,
ordering and grid alignment. Separate affinity on each strip extends the
inequalities to the whole domain. The child row indices $56+i/512$ and
$128-i/256$ cross knots only at integer $i$.

For a row $w$ and integral position $i+r/q$ measured in grid steps, the
primitive times $2nq^2$ is

$$
q^2\left(2\sum_{\ell=1}^i w_\ell+w_0-w_i\right)
+2qr w_i+r^2(w_{i+1}-w_i).
$$

The last term is skipped at $r=0$. Our inclusive prefix accumulation is
bounded by $4{,}227{,}201\cdot10^{10}<2^{64}$. Intermediates after lookup
use arbitrary-precision integers.

1. For the published comparison take $q=2^{22}$, round both intervals
   inward, return zero on an empty interval and floor the two weighted
   integrals separately. Subtract the allowance 20 and
   $\lceil58050963\,f/10^8\rceil$. Among 4,227,201 nodes the minimum
   is 4, attained six times. The first is $(0,128)$.
2. For each fixed $i$, use the common denominator of the exact endpoint
   offsets and increments in $j$. Both integrals and the signed allowance
   are combined before division. The exact minimum of $(Tf-e_i)/f$ occurs
   at $(5,107)$. For comparison, flooring the two exact integrals separately
   and applying the old test gives five ties at margin 4.

For a rational $x>1$, put $z=(x-1)/(x+1)$. The first 40 odd terms of
$2\operatorname{atanh}(z)$ underestimate $\ln x$ with remainder less than
$2z^{81}/(81(1-z^2))$. Apply this at $1/\lambda$ and 2. Integer square
roots after scaling the squared rational bounds give the strict endpoints
in the report.

## Why the signed allowance works

A positive second derivative can put a chord above its function. An upper
bound on that derivative suffices. On each band of at most 256 whole
$s$-cells inside a single parameter strip, bound each endpoint's range
using its four corner values. For an upper endpoint $X$ take $P_X$ to be
the maximum of zero and all slopes $f_z$ from grid intervals meeting this
range, including both neighbors of a knot. For a lower endpoint use $-f_z$
instead. Taking all child row nodes suffices because each interval slope
is piecewise affine in that coordinate. The full-grid positive and negative
slope magnitudes are 15,832,645,632 and 126,877,696.

Let $w_X=1/(2a)$ for $A,B$ and $1/(4a)$ for $E,D$. Drop both $E,D$
on the first strip because that integral is identically zero there.
Write $L_t=15{,}441{,}088$ for the global second-coordinate Lipschitz bound.
Valid upper bounds for the pure second derivatives of $Tf$ on each cell
are the band maxima of

$$
M_s=\sum_X w_X P_X X_s^2 + (L_t/a)\sum_X |X_s|,\qquad
M_t=\sum_X w_X P_X X_t^2.
$$

Indeed, differentiating twice gives the upper endpoint slope with a plus
sign and the lower with a minus sign. The child-coordinate cross term has
coefficient $2w_X|u_s|=1/a$ for both $u=s$ and $u=-2s$. Its pure second
derivative term vanishes because each child stays in one row interval on
each open cell. The derivatives in the two displays are affine in the
other variable. Convexity of squares and absolute values reduces both
maxima to band ends. Crossing a knot of $f$ in the integration variable
leaves the primitive continuously differentiable. The bounds therefore
apply by splitting into finitely many pieces within the cell.

Subtracting $Mx^2/2$ yields a concave function when $g''\le M$. Thus the
chord over an interval of length $h$ exceeds $g$ by at most $Mh^2/8$.
Successive interpolation in both coordinates costs at most

$$
e=M_s/(8n^2)+M_t/(2m^2).
$$

Assign each node the maximum $e_i$ over its incident bands. The checker
compares $Tf\ge\lambda_* f+e_i$ at every node. Bilinear interpolation
preserves inequalities and reproduces $f$ exactly, so $Tf\ge\lambda_* f$
throughout. The global maximum of the signed allowances is less than 3.

## Review of the geometric and integer implications

The following checks concern the analytic steps of the linked manuscript.
They require reasoning beyond the integer replay.

* **Volume.** The displacement inequalities imply $p=0$ for $s\le1/4$
  and $3/4+p\le1/2+s$ above that breakpoint. Consequently the lower and
  upper branch lengths are $1/2+\min(s,0)$ and $\min(1/4,\max(s,0))$.
  The first-coordinate Jacobians have magnitudes $2a,4a$. Both maps on
  the remaining torus preserve Haar measure, including the many-to-one
  reflection and doubling. This yields exactly $T$. From the constant
  seed $1/3$, positivity gives root volume
  $V_d(0)\ge [f(0)/(3\max f)]\lambda_*^{d-1}$.
* **Carries.** For three zero-sum states, a torus sum equal to the
  half-vector would force the first three rows to sum to $1/2$ by the
  affine cap. All would follow the lower branch and pass the same
  obstruction down one dimension. Three terminal rows sum strictly
  between $1/2$ and $3/2$. This excludes the negative carry with
  lower–upper–lower roles because the transformed states sum to zero.
  Other negative carries under trimming by $\epsilon$ require
  $2p_Y-p_X-p_Z\ge4\epsilon$. At a midpoint this forces prior endpoint
  separation by Lipschitz continuity of $p$ and the common affine
  prefix. An ordinary midpoint crossing a seam also forces separation
  since the adjusted rows $y-p$ differ by at least $2\epsilon$.
  A positive carry already gives squared-height gain at least $1/2$.
* **Height.** At fixed depth the common-prefix state difference is bounded
  by a finite multiple of the largest earlier endpoint separation. The
  preceding cases therefore yield a positive gain at some coordinate
  with all earlier gains nonnegative. Geometrically decreasing weights
  can make the entire remaining tail smaller than this gain. For an
  entirely ordinary trajectory the weighted gain is half the weighted
  squared separations. The common branch multiplier is a signed power of
  two dividing $K=2^d$. After scaling, the height defect dominates the
  sum of squared physical torus distances at modulus $K$.
* **Integer transfer.** Fix the trimmed block of positive measure $\mu$
  and a bounded height with maximum $H$. In $D=kd$ dimensions an affine
  random torus map gives independent uniform images for any two distinct
  integers by surjectivity of the integer linear map. Independence of
  triples is unnecessary. A progression in one height bin of width
  $\eta=N^{-2/D}/32$ forces all $D$ endpoint distances at modulus $K$
  to be at most $\sqrt{2\eta}$. Conditional on the first image, the
  second is uniform and multiplication by $K$ preserves Haar measure.
  Thus the probability is bounded by $\mu^k 2^{-D}/N$. At most $N^2$
  progressions compete with $N\mu^k$ expected selected points. Deleting
  one point per surviving progression and taking the best of at most
  $2+kH/\eta$ bins gives
  $r_3(N)\ge N\mu^k/[2(2+kH/\eta)]$.
* **Order of limits.** Choose
  $k\sim\sqrt{2\log_2 N/(d\log_2(1/\mu))}$. At fixed depth and trim,
  $\log_2 k$ and the fixed height cost are lower order. First send
  $N\to\infty$, then let the trim decrease to zero and finally increase
  $d$. The root volume bound gives the claimed leading coefficient.
  This argument gives no uniform finite threshold or logarithmic prefactor.
