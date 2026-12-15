# Sharp All-$k$ Uniform Interval Doubling and Binary-Tree Cantor Packing for $r_k(N)$

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`, Independent Researcher, Spokane, Washington)
- **Status:** Machine-checked in zero-Mathlib Lean `4.35.0` (`autoImplicit = false`, `relaxedAutoImplicit = false`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms); **not externally peer reviewed**. Does **not** resolve Erdős Problem #142, which remains open.
- **License:** Code & Lean proofs under `Apache-2.0`; white paper & documentation under `CC-BY-4.0`.

## Main Results (All Machine-Checked in `PalomarSolution.lean`)

Let $r_k(N)$ denote the maximum size of a $k$-term arithmetic-progression-free subset of $\{0, 1, \dots, N-1\}$. Previous uniform doubling bounds were isolated at fixed $k$ (e.g., $k=3, 4, 5$). Here we resolve the global uniform interval doubling ratio $\inf_{N \ge 1} r_k(2N)/r_k(N)$ across **all $k \ge 4$** and **every integer $N \ge 1$** simultaneously:

1. **Theorem 1 (`all_k_cantor_doubling`) & Theorem 2 (`all_k_general_multiplier_cantor`) — Exact Integer Binary-Tree Cantor Packing:**
   Using the exact integer gap operator `treeGap k s := if s ≤ k - 1 then 0 else (s - 2) / (k - 2)` (zero rounding loss relative to continuous Cantor scaling!), for every multiplier $M \ge 2$, $k \ge M + 2$, depth $d$, leaf count $1 \le m \le 2^d$ with $M m (k-1)^d \le (k - 1 - M)(k-2)^d$, and **every integer $N \ge 1$**:
   $$(mM + 1)\, r_k(N) \le (m + 1)\, r_k(MN).$$
2. **Theorem 3 (`universal_ceiling_all_M`) — Exact Universal Upper Ceiling:**
   For every $M \ge 2$ and $k \ge M + 1$, putting $N_0 = \lceil k/M \rceil$, we have $N_0\, r_k(MN_0) \le (MN_0 - 1)\, r_k(N_0)$, hence
   $$\inf_{N \ge 1} \frac{r_k(MN)}{r_k(N)} \le M - \frac{1}{\lceil k/M \rceil} \qquad \Bigl(\text{in particular } 2 - \frac{1}{\lceil k/2 \rceil} \text{ for } M = 2\Bigr).$$
3. **Theorem 4 (`all_k_exact_first_order_rate`) & Theorem 5 (`inf_doubling_tends_to_two`) — Exact First-Order Rate Matching the Ceiling:**
   Via integer Bernoulli's inequality with $d = \lceil \log_2(k+1) \rceil$, for every $k \ge 10$ and every $N \ge 1$,
   $$\inf_{N \ge 1} \frac{r_k(2N)}{r_k(N)} \ge 2 - \frac{2}{k} - O\!\left(\frac{\log k}{k^2}\right),$$
   matching the universal ceiling $2 - 2/k + O(1/k^2)$ to the exact leading constant $2/k$, and proving $\lim_{k\to\infty} \inf_{N \ge 1} \frac{r_k(2N)}{r_k(N)} = 2$.
4. **Theorem 6 (`small_k_sharp_all_N_bounds`) & Corollaries — Sharp All-$N$ Mixed Floor/Ceiling Dual Certificates:**
   Unconditional bounds valid for **every $N \ge 1$**:
   - $k \ge 6 \implies 17/11 \approx 1.5455$ (12 inequalities)
   - $k \ge 7 \implies 21/13 \approx 1.6154$ (13 inequalities)
   - $k \ge 8 \implies 5/3 \approx 1.6667$ (Cantor $d=1, m=2$)
   - $k \ge 9 \implies 32/19 \approx 1.6842$ (25 inequalities)
   - $k \ge 10 \implies 19/11 \approx 1.7273$ (11 inequalities)
   - $k \ge 12 \implies 16/9 \approx 1.7778$ (13 inequalities)
   - $k \ge 16 \implies 11/6 \approx 1.8333$ (Cantor $d=3, m=5$)
   - Plus higher Cantor corollaries: $k \ge 20 \implies 15/8$, $k \ge 32 \implies 25/13$, $k \ge 64 \implies 57/29$, $k \ge 128 \implies 119/60$.

## Reproduction

```powershell
lake build
lake env lean VerifyAxioms.lean
lean PalomarChallenge.lean
lake env leanchecker PalomarSolution
lake env leanchecker NonVacuity
python scripts/verify_suite1.py --check-lean
```
