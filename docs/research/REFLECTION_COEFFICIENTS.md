# Reflection-doubling bounds for three-term progressions

This comparison answers [Atlas issue 6](https://github.com/0thernes/erdos-142-atlas/issues/6) and its [10 December update](https://github.com/0thernes/erdos-142-atlas/issues/6#issuecomment-7586066305). A smaller leading coefficient gives a stronger lower estimate. These entries concern the lower bound for $r_3(N)$. They leave its asymptotic equivalent open.

## Sources and scope

| Register | Source | What is reported |
|---|---|---|
| CONE6A | [Dylan Strijker, Lean statements](https://github.com/dhrstrijker/roth-cone-tower-diamond/blob/3eafa7520bcba2c56e42603ef81edb311c1f1283/lean/Statements.lean#L74-L91) | An eventual bound with base-two coefficient 2.50735. The existence of the formal statement and a local kernel replay are different checks. |
| CONE6B | [Strijker, manuscript](https://github.com/dhrstrijker/roth-cone-tower-diamond/blob/3eafa7520bcba2c56e42603ef81edb311c1f1283/paper/main.tex) | The numerical refinement below 2.50725 uses a separate certificate. The preceding Lean statement covers the weaker constant. |
| DELD6 | [Deldor14, two-state window](https://github.com/Deldor14/open-math-agents/blob/901dc30a656092214809e79071587d9303dc5f4b/research/erdos142-geometry-dossiers/two-state-window/Displacement.md) | The lower endpoint is 0.580509532383. The logarithm check rounds the rate down to 0.580509532000. Credit for the two-state geometry, reflected successor and height argument belongs to Deldor14. |
| POK61 | [Danil Pokulevskii (555tery), public package](https://github.com/555tery/quandle-orbit-series/tree/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367) | The rate 0.58050963 supersedes the [earlier 0.58050957](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7558369402). The package supplies an integer checker, a fixed-depth height argument and a probabilistic passage to integers. |

### Constants and independent check

Write the estimate as $r_3(N)\ge N2^{-(C+o(1))\sqrt{\log_2N}}$. A volume growth parameter $\lambda$ in this construction leads to
$C(\lambda)^2=8\ln(1/\lambda)/\ln 2$. The natural-log coefficient is $C\sqrt{\ln 2}$.
For $x>1$, use $z=(x-1)/(x+1)$. The first 48 terms of the odd power series for $2\operatorname{arctanh}z$ underestimate $\ln x$ by less than $2z^{97}/(97(1-z^2))$. Applying both bounds to numerator and denominator proves

$$2.5053671905<C(0.58050963)<2.5053671906.$$

[Run the rational comparison](check_reflection_coefficients.py) with Python 3.10 or later. It checks both Deldor14 rates and both 555tery refinements. Its input is a proposed rate. The inequalities alone cannot establish that the geometric construction attains it.

### What must be checked beyond the coefficient

The [six-stage study](../../lab/behrend_4c/README.md) compares two specific volume schedules. A two-state operator instead tracks a state along each branch. The 555tery certificate needs a positive subeigenfunction with interpolation errors included between nodes. Its reported grid has $(32768+1)(128+1)=4\,227\,201$ nodes. The fixed-depth argument must exclude the exceptional carries and convert the remaining coordinate separation to a positive height defect.

The team’s [independent exact-endpoint check](../../lab/behrend_issue6_exact/README.md) covers all 4,227,201 nodes. The [review of the geometry and transfer](../../lab/reflection_transfer/README.md) explains the height estimate and why counting close endpoint pairs before binning avoids a measurability assumption. The [one-sided interpolation study](../../lab/one_sided/README.md) addresses the remaining interpolation estimate with an independent allowance. The external coefficient retains reported status.

The operator depends on two continuous state variables. The [signed affine radius](../../lab/behrend_signed_radius/README.md) concerns a different class and does not impose a ceiling on the two-state proposal.
