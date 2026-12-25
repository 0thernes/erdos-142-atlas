# Matrix half-fiber observability and rank-one-even spectral gate

Analytic theorem with exact finite grid/linear algebra controls. No global 4c bound, no Lean, no sufficient construction claimed.

Generalize the scalar recursive half-fiber mechanism (Dot-4c-RecursiveHalfFiberBudget manifest 6da843b33c23a327030f07119e65680a2d9c43a4b2c9bbda66d0984d9a2cd61d). For each state and dimension, admitted first-coordinate representatives lie in disjoint open branch intervals within a unit interval. Fix a branch and current coordinate: the remaining torus vector is transformed by a nonsingular square integer matrix M (dimension one less), plus a translation; the chosen matrix, translation and child state may depend on the current coordinate/state, with stable branch charts locally and locally continuous translations. Require the recursive admitted sets K_d(s) to be open, and in EVERY admissible state and dimension no proper torus AP has negative real first-coordinate carry −1. These are mechanism-specific hypotheses, not consequences of arbitrary nonnegative height.

## 1. Binary observability kernel equals exact retained half-fiber

Fix retained X in K_d(s), and its recursive branch path. An initial half-deck difference is e/2 with e in F_2^d. Track the e bits through linear maps modulo2 along this fixed path. At each row first observe its current first-coordinate bit, then truncate that coordinate and apply the tail matrix M mod2. Each observed bit is a linear functional r_i e of initial bits. Let R_X be the binary matrix with these d row functionals, r_i, and r(X)=rank_F2(R_X).

Suppose Y=X+e/2 is also retained. If some observation is nonzero, take its earliest row j. All preceding observations zero mean those current coordinates agree modulo1, their representatives within a shared unit interval agree exactly, and their branch states, matrices and translations agree. At row j the current reps differ by half a period. At this row the lower point can supply both endpoints of a negative carry, and higher point supplies midpoint.

To make the AP proper while preserving preceding rows, perturb the lower original point by opposite small nonzero vectors in its fixed local chart, changing the j-th transformed coordinate and keeping all earlier transformed coordinates fixed. Such perturbations exist: each preceding step splits off the first coordinate and applies an invertible real linear map to the remaining coordinates (nonsingular M), with affine translation dependent only on the fixed earlier coordinates. Recursively one can prescribe small changes of the current-coordinate and remaining tail coordinates and invert the preceding integer matrices over R, while holding preceding coordinates fixed. Use local torus charts and small enough perturbations to keep both endpoints in the open K_d, earlier same branches, and current representatives within the same open branch interval away from its cut. Transformed tails preserve the AP because all earlier branch maps agree. The resulting row j AP is proper (current endpoints distinct) with real defect -1. Contradiction.

Therefore any retained lift has R_X e=0. Conversely if R_X e=0, every observed row agrees, so along the entire recursion branches, coordinates, child states and terminal membership agree; Y belongs to K_d. This uses that the state update depends on current coordinate and prior state, not on unobserved tail coordinates. Thus the retained doubling fiber is exactly the binary kernel coset, of size 2^(d-r(X)); the rank is constant along the retained fiber.

## 2. Coarea and necessary rank-loss budget

By degree-2^d Haar covering coarea (split into half-fundamental boxes),
 |2K_d| = integral_{K_d} 2^r(X) dX ≤1.
For mu_d=|K_d|>0, Jensen gives E_{X uniform in K_d} r(X) ≤ log2(1/mu_d). Also P(r(X)≥R) ≤ 2^(-R)/mu_d.

Let k_i(X) be the binary nullity of the tail matrix at row i. At each row restrict to the still-unobserved binary kernel; imposing the current observed bit lowers its dimension by the rank increment (0 or1). After truncation that coordinate is already zero, so no further dimension is lost by truncation. The next matrix can lose at most k_i dimensions on the remaining image subspace. At terminal row observe the last coordinate, leaving dimension zero. Starting dimension d, total observed rank plus lost matrix kernel dimensions account for d. Therefore
 d-r(X) ≤ sum_{i<d} k_i(X).
Combined with Jensen,
 E sum k_i ≥ d-log2(1/mu_d).
For putative volume rate lambda, this forces asymptotic mean independent half-bit killing ≥1+log2 lambda per ambient coordinate. In particular sub2 via the standard fixed-block volume transfer demands lambda>1/sqrt(2) and therefore more than half independent half bits annihilated on average as dimension grows. The condition is necessary, not sufficient.

The odd scalar mechanism is recovered by k_i=0, rank=d and density≤2^-d; first even scalar kills all remaining half bits, producing the previous exact fiber multiplicity. Partial-rank even matrices offer a distinct design lever.

## 3. Rank-one-even spectral obstruction with sign-pure row width caps

Additional assumptions: fixed finite state branches, transition lengths w_b>0, one child state per branch, all tail matrices nonsingular, and classification into low (k_i=0) and high (k_i≤1) branches. Per state total low length W_L≤1/2 and high length W_H≤1/4 (as in sign-pure root architectures). The matrices may depend on tail dimension but the nullity condition holds uniformly. Terminal state volume t_s>0. Every state admissible in every dimension. Let M be transition matrix counting branch interval lengths; volume = e_s^T M^(d-1)t because nonsingular integer matrices preserve Haar in the preimage sense.

First consider irreducible M with Perron lambda>0 and positive right vector v*. Define branch probabilities from state s to child s' by p_b=w_b v*_(s')/(lambda v*_s). They sum to1 by the Perron equation. The finite irreducible Markov chain has stationary distribution pi (periodicity does not affect time averages). Its long-run high-branch frequency is p_H=sum_s pi_s sum_high p_b. Under actual normalized volume paths of d rows, path weights are product w_b times terminal t; relative to the Markov path law, the density is proportional to t_end/v*_end, bounded above and below independently of d because finite and positive. Thus the Markov ergodic theorem gives E_volume(#high)/(d-1)→p_H also for the normalized volume paths. Likewise mu_d is comparable to lambda^(d-1) by PF vector and positive t. The rank budget above with k_i≤1 on high and zero on low yields
 p_H ≥ 1+log2(lambda).

Telescoping log v* under stationary branch transitions gives exact entropy identity
 log2(lambda)=sum_s pi_s sum_b p_b log2(w_b/p_b).
Within each state, log-sum inequality on low/high branch classes gives upper bound
 H_2(p_H(s)) - 1 - p_H(s),
because W_L≤1/2, W_H≤1/4, with zero-probability terms interpreted by continuity. Jensen over states yields
 log2(lambda)≤H_2(p_H)-1-p_H.

If lambda>1/sqrt(2), rank requires p_H>1/2. But H_2(p_H)≤1, so log2(lambda)≤-p_H< -1/2, contradiction. Therefore lambda≤1/sqrt(2), and in fact strict inequality for any finite irreducible architecture: equality would force p_H=1/2, binary entropy equality, every state high probability=1/2 (strict Jensen), and both row width caps saturated in every state (log-sum equality including bounds). Then every row total is3/4, giving lambda=3/4, contradiction. No uniform gap over arbitrarily many states is claimed.

For reducible finite M, restrict to any strongly connected component with positive spectral radius; discard outgoing branches. Such restriction is a subset of the admissible recursion with the same local negative carry safety and terminal intervals, so the irreducible argument applies to each positive-radius block. Thus same strict ceiling for finite-state growth rate under the stated assumptions. This rules out sub2 via rank-one-even matrices and these .5/.25 row caps, even allowing arbitrary finite-state transition bias. Higher nullity even branches (including scalar −2 across an entire tail), other row caps, compensated carries, nonstationary/unbounded-state and non-product transfer methods are outside this result.

## 4. Scope and controls

Exact verifier tests binary rank kernel sizes and dimension loss for random invertible-over-R integer matrix sequences, and finite recursive open half-width row templates with x-dependent translations, odd/even partial-rank matrices and state branches. Every grid retained doubling fiber matches the predicted rank and coarea identity. These are finite algebraic controls; the analytic openness/perturbation proof handles actual continuous domains. No claimed new positive density or global volume bound.
