# A sharp check for nearest-integer rounding

The audit gives a counterexample at 69. The certificate proves that it is
the unique worst integer input for the scaled loss, conditional on the
logarithm comparisons below.

For an integer $N\ge 2$, write $x=\sqrt{2\log_2 N}$ and let $d$ be a
nearest positive integer. For $F_N(d)=d\ln 2+2\ln(N)/d$ the identity

$$
\sqrt{\ln N}\,[F_N(d)-F_N(x)]
=\frac{(\ln 2)^{3/2}}{\sqrt{2}}\,g(x,d),
\qquad g(x,d)=\frac{x(x-d)^2}{d}
$$

follows by substituting $x^2=2\ln(N)/\ln 2$. The positive prefactor
is independent of $N$.

## What Lean checks

[NearestDimension.lean](NearestDimension.lean) uses only Lean 4.35.0 and
`Std`. In any linearly ordered commutative ring, with `SquareLog N x` as
input, it proves the following facts.

- `peak` and `uniqueDimension` give $d=3$ uniquely at $N=69$ and
  $g(x,3)>9/32$.
- `offPeak` gives $g(x,d)\le 9/32$ for every other $N$ and every nearest
  positive integer $d$. The proof covers $d\ge4$ at once using
  $4(x-d)^2\le1$. For the three smaller dimensions it checks exact
  integer powers, including $68^{11}<2^{67}$, $69^{37}>2^{226}$ and
  $69^8<2^{49}<70^8$.
- `nearestMax` compares the two values strictly after clearing the
  positive denominators. Either tie choice is allowed.

## What remains in ordinary mathematics

`SquareLog N x` requires $x\ge0$ and that each comparison of $N^b$
with $2^a$ for natural $a,b$ and $b>0$ implies the corresponding
comparison of $b x^2$ with $2a$. For the real $x$ above, apply the
strictly increasing function $2\log_2$ to both positive powers.
This step, the displayed identity and the decimal approximation
$0.11662815196\ldots$ of the sharp scaled loss are outside the Lean
proof. Minimizing over integers is a different rounding rule. This
calculation concerns a finite rounding loss and leaves the leading
asymptotic constant unchanged.

## Replay

Run `lean -DwarningAsError=true NearestDimension.lean` from this folder.
The final four `#print axioms` commands report only `propext`,
`Classical.choice` and `Quot.sound`.
