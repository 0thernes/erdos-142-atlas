# Uniform global curvature and jump certificate for the actual ordinary zero-memory row

Source-bound mathematical proof/exposition; independently reviewed, not a completed fresh kernel-checked theorem. Source provenance: actual chart closure local Lean seal bb9d33bdc38bb96faa5953052210a268c949f7760c113ee0d60e228f5a424993; exact integer semantics seal 084fdfef022317e8b06b9eea1aa0204d3837245835e1f6d59f5d3d3ffd696719; original actual hBase direct analytic certificate, all 89,617 exact nodes and 89,616 fine cells, source node digest 3751a19571893675ec04bf20ba3e627a27596084d57d3019c2e47d243d1485e0. The new argument gives a simpler uniform continuous certificate from the same literal source. It does not prove a new global 4c coefficient, hPre, hMark or any changed source theorem. The separate local Lean node sweep has its own dated receipts; this packet does not promote its status.

## 1. Literal source and exact chart formula

Let N=98304, U=37000000000000000, epsilon=82/10^12, lambda=580518527690/10^12. The actual child profile V is affine on each of its 89,616 ordinary source cells, 94 pre half-tier cells, 24 marked cells, then constant on the remaining plateau. Its primitive is P(y)=integral from -1/2 to y of V. The literal ordinary parent clipped kernel K on I=[-1/2,40464/N] has the eight actual chart expressions

K(x)=S(x)+sum_{base t} w_t P(a_t x+b_t)+H x sum_{mem t} w_t P(a_t x+b_t), H=kappa/(4 lambda g).

The chart equality is not a numerical fit. Actual real correction clipping and chart identities were derived from the literal source and locally checked. All source argument images lie strictly inside [-1/2,5/6]. The seven chart seams join continuously: at zero the extra equal P(2/3) terms cancel, both constant polynomial coefficients vanish, and the memory factors are zero. Other seams are common actual closed-chart values. Hence K is continuous on I.

## 2. Uniform derivative slope bound off actual events

At points mapping into open source affine cells,

D(x)=S'(x)+sum_base w a V(a x+b)+H sum_mem w [P(a x+b)+x a V(a x+b)].

Fix x<y in the same chart with no pulled source value jump strictly between them and neither endpoint mapping to a source knot. For a nonzero affine coefficient a, put u=a x+b, v=a y+b. The full source range between u and v has endpoints and secant slopes bounded by [L,Uv] and [m,Mv] from the actual source cell extrema. This secant assertion follows by telescoping complete affine cells and the partial first/last cells; their adjoining one-sided values agree because no source value jump is crossed. Ordinary source knots do not need to be differentiable. Thus

V(v)-V(u)=a(y-x)s, s in [m,Mv].

The primitive identity and integral comparison give

P(v)-P(u)=a(y-x)p, p in [L,Uv].

This formula is oriented and valid even if a<0, by reversing both numerator and denominator. Constant affine terms cause no derivative increment. For a base term, the derivative increment per y-x is w a² s. For a memory term, it is

H w [a p+a V(v)+x a² s].

Since p and V(v) lie in the same interval, their average lies there; an interval upper bound uses H w [2a*[L,Uv]+[chartLo,chartHi]*a²*[m,Mv]]. All signed products use the min/max of the four endpoint products, not an assumed positive coefficient. The static S' increment is bounded by a Horner interval enclosure of S'' on the entire chart, via the mean value theorem.

Exact source arithmetic: using complete 1024-cell ordinary W address blocks and complete actual pre/marked cells (the latter do not need further fine subdivision), the eight total outward upper bounds in units 10^-6 are

740238, 547140, 337504, -13784, -672177, -257821, -1525417, -2116748.

Every value is ≤750000 in this exact scale. Thus for the actual derivative D, in every event-free chart segment D(y)-D(x)≤ (3/4)(y-x). Source range tables, Horner recurrences and outward caps are in the exact arithmetic diagnostics. This proves the local analytic inequality across arbitrary ordinary source knots, not just sample endpoints.

## 3. Exact derivative jump structure and a global positive hinge budget

The source V has exactly 48 positive value jumps, at original fine indices 89616+20q, q=0,...,47 (including the two endpoints connecting ordinary/pre and pre/marked regions). All internal ordinary W joins coincide, the odd pre joins coincide, all marked joins coincide, and the plateau join coincides. The exact source jump mass is

sum_q Delta V_q = 19549406521/U.

Under x → a x+b with a!=0, the positive orientation factor in the derivative jump is w|a| for a base term, and H x w|a| for a memory term. This follows by reversing left and right source values for a<0. The P part is continuous and contributes no jump. Among all 42 actual affine terms, exact rational argument and sign guards show one special term, 23 terms with nonpositive maximum coefficient, and 18 remaining terms whose open chart argument image misses all source jump locations. The unique positive source-pulled term is chart 2's first base term, with w=1/2,a=12288/10351,b=2/3. It pulls the 48 source jumps with positive coefficient 6144/10351. All other pulled jumps are nonpositive (coincident events may be summed and bounded by the sum of positive parts).

There are seven actual chart seams; exact source-symbolic rational calculation cancels all P terms in their derivative differences. Seams 1,3,5 are zero, seam 2 negative, seam 0 negative and seam 4 its opposite positive. These two use only V at the same literal W-cell argument; the exact source-value evaluation was independently checked and is retained as a fingerprinted archive receipt, not redistributed raw data. Seam 6 is negative; its two plateau value terms cancel and the remaining negative source-value coefficients dominate its small static contribution. No affine argument at a seam equals a source jump. The unique positive seam difference is approximately 2.4183088177101186e-8, bounded by 25/10^9. All sign computations were exact rational comparisons in the archived source-bound checker and the independent reconstruction, not floating-point evidence. The portable checker here checks the aggregate arithmetic only.

Define w_s≥0 on the actual finite event set E as the sum of (6144/10351) Delta V_q at every special pulled source event s plus a 25/10^9 weight at seam 4. Set all other weights zero. Every actual derivative jump satisfies D(s+)-D(s-)≤w_s. A convenient total bound (the direct exact sum also independently passes) is

sum_{s in E} w_s ≤ (6144/10351)*(19549406521/U)+25/10^9 < 4/10^7.

This global bound avoids any allocation of events to fine cells. The total actual positive jump mass is approximately 3.3780092289479134e-7; exact outward ceilings per event also give 337827 in units 10^-12 ≤400000. Only the global bound 4/10^7 is needed below.

## 4. Global corrected concavity and lower chord

Define

F(x)=K(x)-(3/4)x²/2-sum_{s in E} w_s max(0,x-s).

F is continuous. At every point outside the finite set consisting of chart seams and all pulled source knots, its derivative is

D_F(x)=D(x)-(3/4)x-sum_{s in E} w_s 1_{s<x}.

Between actual jump events, D_F is nonincreasing by Section 2, because the indicator sum is constant. At an event its right derivative limit minus left derivative limit is at most zero by Section 3. Nonincreasingness of D_F on all nonexceptional points follows from induction splitting at the finitely many events: compare within each segment, then pass to the one-sided endpoint limits and use the nonpositive jump. No derivative is asserted at exceptional points. By the finite-exception mean value argument for continuous functions, a derivative antitone on all nonexceptional points implies concavity: compare adjacent secant slopes using the elementary mean-value theorem on pieces split at the finite exceptional set. Thus F is concave on I.

For a≤b in I, 0≤t≤1, x=(1-t)a+t b, the quadratic Jensen gap is at most (3/4)(b-a)^2/8. A hinge at s outside [a,b] is affine or constant there and has Jensen gap zero. An inside hinge has Jensen gap at most (b-a)/4, since it is bounded by t(1-t)(b-a). Because all weights are nonnegative, concavity of F implies

K(x) ≥ (1-t)K(a)+tK(b) - (3/4)(b-a)^2/8 - (4/10^7)(b-a)/4.

In particular on every original fine cell width 1/N, the one uniform loss is

L* = (3/4)/(8 N²) + (4/10^7)/(4N).

This is strictly smaller than BOTH official chart-independent cell allowances (.995 or 1.217)/(8N²) + (25/10^9)/(4N). The exact smaller-cap slack is about 2.2154094444380867e-12, with rational value in the sealed arithmetic JSON.

## 5. Actual scalar absorption, including zero cut

For every literal ordinary node x_i, the source exact node residual certificate gives

K(x_i)-lambda W_i ≥ epsilon W_i + (lambda+epsilon)*(1430/U).

This is the established exact finite arithmetic certificate (all nodes), independently replayed in exact integer arithmetic across all 89,617 nodes; the 71-batch Lean sweep is a separate status, not claimed completed by this packet. W is the actual affine profile on every lawful half-open W fine cell; at x between adjacent nodes it is their linear interpolation. For the actual coarse-bin minimum w_min (nine source nodes), both fine-cell endpoints dominate w_min. The actual coarse bin is precisely floor(fine-index/8), verified by the integer floor identity and no saturation in the ordinary domain.

Combining the node inequality and uniform chord yields residual ≥ epsilon W(x)+(lambda+epsilon)*(1430/U)-L*. The global literal W lower bound W(x)≥79/500 suffices for the exact reserve

12843502516351736131/5683200000000000000000000000000 >0.

Also W(x)≥w_min, and L* is no larger than either official loss allowance. Thus the residual dominates both zero and epsilon*w_min−official_loss, hence their maximum, which is the literal baseGain when enabled and also dominates cutReal when disabled. The already checked actual signed primitive reduction hBase_from_scalar converts this exact scalar inequality to the corresponding ordinary zero-memory row gate for each lawful reachable state.

This is a source-bound mathematical reduction from exact source chart and finite-node certificates. The new global uniform interpolation step avoids assumptions about per-cell curvature or jump samples. At this proof seal, the Lean implementation of the new step was separately drafted but not yet fully compiled. No end-to-end hBase or global 4c formal claim is made.
