# Analytic review of the reflection-doubling candidate in Atlas issue 6

Reviewed [the pinned proof](https://github.com/555tery/quandle-orbit-series/blob/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367/PROOF.md) by 555tery, building on Deldor14. SHA-256 of the reviewed file is `134e607c8c79fb2a4bfcc6e47b32b25ecefc350ef098f3b4c4107ad6816c3f8b`.

**Assessment.** I found no obstruction in the fixed-depth analytic implication from the stated positive subeigenfunction to the leading coefficient. This is an AI-assisted paper review. The finite witness and its replay are separate evidence. No end-to-end Lean check or independent peer review is implied.

## Operator and domain

The low and high row lengths are respectively $1/2+\min(0,s)$ and $\max(0,\min(1/4,s))$. This follows by considering $s<0$, $0\le s\le1/4$ and $s>1/4$, using $0\le p\le(s-1/4)_+$. Substituting the lower edge and the seam gives $A$ and $D=-2A$. The low branch has slope $2a$ and the high branch slope $-4a$, yielding the two weights of $T$. The reflected child map is surjective and Haar preserving. Its multiplicity introduces no further factor.

As a separate check I evaluated each one-sided strip formula at its corners by exact rational arithmetic. The maximum displacement is $1996541355/25196003248<1/4$. All four endpoints lie between $-15024606317/56148000000$ and $15024606317/28074000000$, strictly inside $I$. The maxima of the coefficients of $L_s,L_t$ for pure $s$ curvature and $L_s$ for pure $t$ curvature are respectively
$$
2117433556992/342078765625,\quad49152/4679,\quad8782563/673114000000.
$$
They satisfy the stated bounds $7,11,14/10^6$. Here, writing $u=v_s$, the four $s$ slopes are $u$, $u+2a\,1_{s<0}$, $-2u$ and $-2u-4a\,1_{0<s<1/4}$. The pure $t$ coefficient is $3v_t^2/a$. Use the one-sided slopes of the chosen strip at knots. The child interpolation indices have slopes $1/512$ and $-2/512$ in grid-index units with integer offsets, so the knots coincide with grid lines. Separate chord errors suffice because the second interpolation is a convex average.

For the carry cases, height and integer transfer see the [parallel fixed-depth review](../reflection_transfer/README.md). The [replay](README.md) evaluates the finite operator inequalities.
