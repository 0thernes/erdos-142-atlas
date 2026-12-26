# Rectangular finite-state transition ceiling for fixed-seam weak torus geometry

Analytic finite graph theorem and exhaustive exact integer envelope certificate. Scope: fixed seam 1/2, width at most 3/4, branch transition weights bounded by the widths, rectangular closure of propagated forbidden triples. Not the continuous state-dependent geometry of Gu, not arbitrary finite approximations or arbitrary correlated transitions, and not a global lower bound on C4c.

## 1. Model and valid geometry

Let S finite, with widths w_s in [0,3/4], deterministic maps L,H on S, and nonnegative volume transfer matrix T having only low weight ≤ell(w_s)=min(w_s,1/2) to L(s) and high weight ≤h(w_s)=max(0,w_s-1/2) to H(s). If both destinations coincide, weights are added. For every s with positive high weight require the entire orbit budget
  2w_{L^t(L(s))}+w_{L^t(H(s))} ≤ 3/2 for all integers t≥0.
Call this the rectangular propagated cap.

For a concrete torus realization take representatives in (0,w_s), low if <1/2, high if >1/2 (remove the seam), low child L(s) and unchanged tail X, high child H(s) and transformed tail (1/2)_vec-2X. Terminal interval (1/6,1/2). For every forbidden state triple (a,a,b) seeded with a=L(s), b=H(s), and propagated by any number of common low steps, its first representative sum is positive and strictly below 3/2. Congruence to 1/2 forces exactly 1/2; a high choice is impossible, hence all low and the propagated forbidden triple is again admissible. Terminal sums cannot equal 1/2 modulo 1. Induction gives the forbidden-sum invariant. The same argument works if all rows are subintervals with nonnegative lower endpoints, fixed seam lower+1/2, and the corresponding stronger cap on upper endpoints holds.

In a torus midpoint progression in one state, root carry -1 forces both endpoints low and midpoint high, because w_s≤3/4. Transformed tails then sum to (1/2)_vec in seeded forbidden triple, impossible. A same-branch real midpoint row preserves the torus progression under the common affine tail map. On compact trimmed charts, any first exceptional row after prior equal representatives has positive square defect; finite chart compactness gives positive gap whenever such an exception occurs. Geometric weights give a weak nonnegative global midpoint height. As in sibling Dot-4c-NonlinearCapCertified-2026-12-25/README.md sections3-4, a sufficiently small defect forces all rows ordinary; endpoint representative differences satisfy O(sqrt(v)), each congruent to a nonzero integer multiple of physical step coordinate. Haar preservation gives uniform O(v^(d/2)) step tube. The ordinary volume transfer is exactly T since the nonzero integer tail maps preserve Haar measure. Its rate is at most rho(T), and this model's volume-based all-N optimization cannot improve a coefficient sqrt(8 log2(1/rho(T))). The theorem below concerns this rate, not all possible uses of the geometry.

## 2. Theorem

Every finite matrix T satisfying the model above has spectral radius strictly smaller than 271/500=0.542. A smaller readily replayed certificate proves rho(T)<11/20=0.55.

Suppose rho(T)≥lambda, with lambda one of these rational targets. Perron-Frobenius gives a nonnegative eigenvector f normalized to max_s f_s=1, valid also when reducible. The proof only needs the weaker componentwise inequalities
  lambda f_s ≤ ell(w_s) f_{L(s)} + h(w_s) f_{H(s)}.
For any pair (a,b) satisfying the propagated cap at every time t, set x_t=f_{L^t(a)}, y_t=f_{L^t(b)}. Then 0≤x_t,y_t≤1 and, writing A=w_{L^t(a)}, B=w_{L^t(b)},
  x_t ≤ min(1,(ell(A)x_{t+1}+h(A))/lambda),
  y_t ≤ min(1,(ell(B)y_{t+1}+h(B))/lambda),
  0≤A,B≤3/4, 2A+B≤3/2.
The high successor values were simply bounded by 1. Relaxing them independently only enlarges the feasible pair set.

## 3. Exact finite outward envelope

Let M be the potential grid size, Q the width grid size, Q divisible by 4. A downward-closed grid set with frontier F[i] contains every real pair (x,y) which is componentwise ≤ some (i/M,F[i]/M). Start F[i]=M, the whole unit square. Suppose an envelope contains every feasible future pair. For each i=0..M and each A width box [(a-1)/Q,a/Q], a=1..3Q/4, take enlarged A'=a/Q, B'=min(3/4,3/2-2(a-1)/Q). This covers every width pair satisfying 2A+B≤3/2, including all boundary cases and A=0.

Map (i/M,F[i]/M) through enlarged widths in the recurrence, clipping at 1 and rounding both resulting coordinates UP to the M grid. Both recurrence coordinates are monotone in potential and width; thus every actual predecessor pair is covered by at least one such rectangle. Take their rectangle union (downward closure), intersect with the previous envelope. This cannot discard any admissible pair, because the pair satisfies the same infinite-tail hypotheses after every low step. This induction proves the final envelope is valid. No assumption of convergence, optimality, or completeness in the opposite direction is used.

The exact integer implementation in verify.py computes every rectangle by integer arithmetic:
  u=min(M,ceil(den*(min(a,Q/2)*i+max(a-Q/2,0)*M)/(Q*num)))
and similarly for v using B' and F[i], where lambda=num/den. It takes maximum v at each u, descending cumulative max and pointwise min with the old frontier. The final pair certificate max_i(2i+F[i])/M bounds 2x+y for all real admissible pairs.

Results:
- lambda=11/20, M=64, Q=128, 22 iterations, 137280 rectangle checks: 2x+y≤35/16<4lambda=11/5.
- lambda=271/500, M=512, Q=1024, 26 iterations, 10243584 rectangle checks: 2x+y≤1109/512<4lambda=271/125.
All computed using pure Python integer arithmetic, independently of the NumPy discovery implementation envelope.py. Full frontiers and iteration maxima in result.json.

At a state s with f_s=1, a low-only row gives lambda≤1/2, contradiction. Thus genuinely positive high branch. Its pair (L(s),H(s)) satisfies the propagated cap, and its maximum PF equation implies
  lambda ≤ (1/2) f_{L(s)}+(1/4) f_{H(s)}
          = (2f_{L(s)}+f_{H(s)})/4 < lambda.
Contradiction. This is a universal proof over every finite state graph, not a finite n sweep.

## 4. Nondeterministic/weighted extension

Allow finite lists of low/high destinations with arbitrary nonnegative edge weights, whose branch totals are bounded by ell(w_s),h(w_s). Assume rectangular closure: for any positive high branch source, every selected low/high destination pair, and every independently selected sequence of future low destinations, has the propagated width cap. Empty low lists may be replaced by a dummy width-zero absorbing child with potential 0; assume cap for this convention wherever needed. Normalize a PF vector of the full matrix, choose independently a child maximizing f in each branch; then the resulting deterministic selector obeys the same subeigen inequalities and propagated cap. The proof uses no equality at intermediate steps, and therefore applies unchanged. More states or graph-directed non-product transitions satisfying rectangular closure cannot break this ceiling. To escape this model, exploit correlated reachable state triples or true representative-dependent coupling, so that the independent rectangular cap is no longer imposed.

## 5. Controls and further scope

One-step cap alone is not sufficient. Two states A width3/4 and B width1/2 with L(A)=H(A)=B, L(B)=A have transition matrix [[0,3/4],[1/2,0]], spectral radius sqrt(3/8)>0.612. The first pair (B,B) satisfies exactly 3/2, but its immediate low successor (A,A) violates the cap: 9/4>3/2. This is a falsifiable example excluding the naive local condition.

If L is idempotent the stronger bound rho(T)≤1/2 follows directly: fixed low states absorb; any fixed mixed state s has an H child of width<1/2 whose fixed low successor also has width<1/2 (by the first and next propagated caps), so its high branch cannot return. Every SCC containing an L-fixed state is a singleton; SCCs of non-fixed vertices have only high internal edges and row sums ≤1/4. The spectral radius of the block triangular matrix is the largest SCC radius.

The .542 ceiling implies only that this architecture cannot achieve the modern benchmark volume rate about .580518; its volume-rate expression sqrt(8 log2(500/271)) is about 2.65877452, worse than the current 2.50533 benchmark. This is a model-specific limitation, neither a universal 4c bound nor a proof of optimality of any finite graph. In particular the continuous Gu-like state update depending on the row representative can preserve zero-sum state relations without rectangular independence, and is not ruled out.

search.py/best.json are an optional finite exploratory sweep and have no role in the theorem. The exact universal certificate is verify.py/result.json; no Lean claim.
