# Weighted transfer for growing windows

The [standalone Lean file](../LogTransfer.lean) uses the second edition's argument through the lemma `finite_joint` in a separate namespace. The three new dependency reports concern `wide_at`, `mass_bound` and `weighted_windows` in `JointFrontier.LogTransfer.Interval`.

## Statement and proof

Write $J_k(t,h)$ for all three inequalities of the second edition. They compare the sizes $r_k(t)$, counts $I_k(t)$ and periodic cutoff densities at progression lengths $k,k+1$. The density assertion in Lean gives one explicit period-$2t$ witness with $r_{k+1}(t)$ occupied sites that has density at least $h$ times that of every periodic cutoff-$k$ word. Taking suprema yields the comparison of densities.

Let $d\ge1$ be an integer. Suppose every $n\ge n_0\ge1$ has integer budgets $L=L(n)\ge1$, $H=H(n)\ge1$ and $m=m(n)\ge2$ satisfying
\[
 Ln+1\le2^m,\qquad (LmH)^d r_3(n)\le r_{3+d}(n).
\]
Call $n$ good for $j$ if $J_{j+3}(t,h)$ holds whenever $n\le Lt$, $t\le Ln$ and $1\le h\le H$.

For each $n$, some $0\le j<d$ satisfies $LmH r_{j+3}(n)\le r_{j+4}(n)$, by multiplying adjacent ratios. On the right half of the window the numerator grows by at most $L$ by monotonicity and subadditivity. On the left half the denominator falls by at most that factor. Thus $mh r_{j+3}(t)\le r_{j+4}(t)$. The count comparison follows from $2^{r_k(t)}\le I_k(t)\le(t+1)^{r_k(t)}$ and $t+1\le2^m$. For the density comparison, each periodic cutoff-$k$ word has density at most $r_k(t)/t$ by averaging $t$-site blocks. Padding a maximizing cutoff-$(k+1)$ interval support with $t$ zeros gives density $r_{k+1}(t)/(2t)$ with no step at most $t$ crossing the gap. The condition $m\ge2$ pays for this factor. Thus the $d$ sets of good centres cover the entire tail.

For any prescribed sequence of finite nonzero integer masses supported on the tail, some **fixed** $j<d$ captures at least $1/d$ of the mass on its good centres for arbitrarily large sequence indices. Indeed the sum of the $d$ masses of the good-centre sets is at least the total mass for each sample. Maximize over the $d$ indices and apply the finite pigeonhole principle along the sequence. The index can depend on the sequence. Lean allows repeated centres, with zero weights ignored.

## Consequences of the integer theorem

Choose the weights $N!/n$ on $n_0\le n\le N$ for each $N\ge n_0$. Division by $N!$ gives harmonic weights exactly. The harmonic series diverges and deleting the fixed initial segment changes the mass by a bounded amount, so the selected index has upper logarithmic density of good centres at least $1/d$. If $L,H\to\infty$, for each fixed positive integer $h$ the same index satisfies $J_{j+3}(t,h)$ on a set of upper natural density one. Indeed for arbitrarily large such centres the backward window omits fewer than $n/L$ positive integers through $n$. The harmonic weights and the real density limits are paper deductions. A concentrated sequence of masses can revisit the same finite set forever, so the general weighted result only guarantees unbounded sample indices.

More quantitatively, suppose $r_{3+d}(n)/r_3(n)\ge \exp((a-o(1))f(n))$ with $a>0$, $f(n)=o(\log n)$ and $\log\log n=o(f(n))$. Choose any $c_1,c_2>0$ with $d(c_1+c_2)<a$. The ceilings of $\exp(c_1 f(n))$ and $\exp(c_2 f(n))$ work as $L,H$ with $m=\lceil\log_2(Ln+1)\rceil$ for large $n$. Indeed $\log m=O(\log\log n)$ and the strict slack absorbs rounding. When $f$ is eventually nondecreasing the backward window also allows every factor up to $\lceil\exp(c_2 f(t))\rceil$ at sufficiently large $t$. The endpoint estimates and asymptotic comparisons are external inputs.
