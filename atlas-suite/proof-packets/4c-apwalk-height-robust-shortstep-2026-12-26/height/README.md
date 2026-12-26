# Adaptive AP-walk equivalence and sharp thick-row height obstruction

Scope: finite actual-value subsets of integer intervals, no assumption of
full parity-profile or full score-level selection. This gives an exact
height-design criterion and a sharp obstruction for sets containing a
specified thick rectangular two-digit subalphabet. It does not rule out
arbitrary fragmented proper subfibers or establish an improved 4c constant.

## 1. Exact constructive criterion

Let A be a nonempty finite subset of Z. Starting at x in A, an adaptive
policy chooses any d≥1 with x-d,x+d in A and moves with equal probability
to either endpoint. If no such d exists it stops. For a policy write tau
for stopping time, and U(x) for the supremum of E_x tau over all policies.
Every choice yields the integer martingale with one-step conditional
quadratic variance d²≥1. Stop at tau∧T. Conditional telescoping gives
E(tau∧T)≤E(X_(tau∧T)-x)^2≤diam(A)^2. Monotone convergence gives
E tau≤diam(A)^2 uniformly. In particular tau is a.s. finite.

Finite-horizon Bellman maxima recursively give U_T(y) increasing to U(y).
Because the available choice set is finite, the limit commutes with max;
at each nonterminal y, U(y)=1+max_d[U(y-d)+U(y+d)]/2. Terminal U=0.
Equivalently, every proper AP in A obeys 2U(y)-U(x)-U(z)≥2.
Define f(y)=round(-2U(y)) (ties arbitrary), and shift by its minimum.
Then f is integer-valued, 0≤f≤H≤2 max U+1, and
f(x)+f(z)-2f(y)≥4-2=2>0 for every proper AP.

Conversely any integer height f with strict positive AP midpoint defect
has drift at least 1/2 at every nonterminal step, so
E(tau∧T)/2≤E f(X_(tau∧T))-f(x)≤osc(f).
Thus max U≤2 osc(f). For a singleton or any AP-free A take U=f=0.
The least possible strict integer height range is equivalent to maximal
adaptive fair AP lifetime up to absolute factors and additive one.
This identifies a constructive finite optimization criterion, not an
asymptotic density guarantee by itself.

If A lies in [0,L-1] and R>2(L-1) is a radix, every proper integer AP on
radix-R words with digit alphabet A is coordinatewise: reducing the AP
second difference mod R forces its lowest digit second difference zero
because its absolute value<R, then induction. Equal global sum of f on
all three words makes the sum of strictly positive defects impossible.
The largest f-sum level in d blocks has |A|^d/(dH+1) or more words,
AP-free in [0,R^d-1]. This uses only one score budget, not one per block.

For example, suppose A_B subset [0,B^K-1] has |A_B|≥delta B^K, with
fixed K, fixed 0<delta≤1, and max U_B≤B^{s+o(1)} uniformly over all
sufficiently large B divisible by a fixed integer. Take R=2B^K,
a=log2(2/delta), b=s/K. Then count gives binary density log loss
≤a d + (b+o(1))log2 R + O(log d). For s>0, choose
d~sqrt(b log2 N/a), B=least allowed integer ≥(N^(1/d)/2)^(1/K).
Thus log2(R^d/N)=o(1) and |A|^d/(dH+1) is an AP-free set in [0,R^d-1].
A translate-averaged interval of N consecutive positions keeps at least
N/(2R^d) of its elements (partition into ≤ceil(R^d/N) equal blocks,
or use shifts), so loss O(1) beyond the count. All-N coefficient
≤2sqrt(ab). If s=0, one may use d~epsilon sqrt(log2N), giving limiting
coefficient 0 under uniform subpower range. The actual missing task is
finding dense alphabets with small U_B; no such new record is asserted.

## 2. Thick-row obstruction (proper actual-value subset)

Assume B≥32 divisible by 8. Let H=3B/4-2 and J=3B/4-1. The exact
integer alphabet D={By+x : 0≤y≤J, x even, 0≤x≤H} is a subset of
the parity-state 3/4 parent on two digits: the initial low digit is even
and bottom-interval, so the second digit may use the same bottom interval.
Any larger alphabet containing D inherits the strict-height restriction.

Start at y0=floor(J/2) and any low even x, stop when y reaches 0 or J.
At all nonterminal rows choose d=2 for 0<x<H. At x=0 or H choose
d=B/2. The latter transition's endpoints have the same new low digit
(B/2 at x=0, H-B/2 at x=H), and high digits y,y-1 or y,y+1
respectively; all remain in D. The policy until the specified row-stop
is allowed; stopping there may be earlier than natural terminal time,
so its expected duration is a lower bound for U of the full alphabet.

Let I,Jp count small and boundary moves before stopping, tau=I+Jp.
F(x)=(x-H/2)^2. Each small move has conditional mean increment exactly 4.
At either boundary the mean increment is exactly -D0 where
D0=(H/2)^2-(B/2-H/2)^2=B²/8-B ≥B²/16. Also 0≤F≤9B²/64.
By conditional telescoping stopped at tau and then bounded convergence,
D0 E Jp ≤ 4 E tau + 9B²/64, so
E Jp ≤64 E tau/B²+9/4.
For actual integer value V=By+x the martingale conditional variance is
4 per small move, B²/4 per boundary move. Hence
E(V_tau-V_0)^2 ≤20 E tau+9B²/16.
Since min(y0,J-y0)≥3B/8-1 and low digit changes by at most H,
|V_tau-V_0|≥B(3B/8-1)-H≥B²/4 for B≥32.
Therefore E tau ≥ (B⁴-9B²)/320 ≥ B⁴/640.
All steps have bounded variance and duration has finite expectation by
the martingale argument in section 1; passing from truncated times is
justified by monotone convergence of counts, bounded state potentials.

In particular every strict integer midpoint height on D (or any
superset of D) has oscillation ≥B⁴/1280. Conversely ordinary height
v² restricted to D has range <B⁴ and strictly positive AP defect.
Thus the required score range is Theta(B⁴) for this actual two-digit
alphabet: even though low digits have thickness 3/4 and high digits
form a contiguous bottom interval, no compact B² score works.

## 3. Generalization
For any translated low interval of even digits of span H_even between
(1/2+epsilon)B and B-2, and ≥cB consecutive high rows, the same policy
works after translating: interior step2; boundary step B/2; potential
drop B(H_even-B/2)/2 ≥epsilon B²/2. If translated low interval lies
within one radix digit, modular boundary arithmetic is the same.
Stop at the high row boundaries. The distance is Omega_c(B²),
expected jump count O_epsilon(E tau/B²+1), and hence
U=Omega_{c,epsilon}(B⁴). A proper value subset containing this rectangle
cannot have compact strict height, irrespective of how other elements
were selected. A sparse, curved, or fragmented value subset may escape
it. This does not imply a universal density loss or a global 4c lower
bound.

Exact finite checks cover local transitions, auxiliary drift, variance,
and every boundary displacement in representative B values. No random
simulation or Lean formalization is claimed.
