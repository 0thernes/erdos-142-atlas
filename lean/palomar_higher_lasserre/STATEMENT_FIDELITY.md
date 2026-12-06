# Statement Fidelity & Non-Vacuity Audit (`palomar_higher_lasserre`)

## Literal-Statement Fidelity Matrix

| Mathematical Statement | Lean Declaration | Fidelity Verification |
|---|---|---|
| Literal level-$r$ Boolean Lasserre moment matrix $M_r(\mu)_{I,J} = \mu(I \cup J)$ indexed by all subsets of $[0, N)$ of size $\le r$, normalized by $\mu(\emptyset) = D > 0$, vanishing on every $k$-AP-containing subset $S$, and PSD over all $\mathbb{Z}$-vectors $v$ | `FeasibleLasserre bad N r D μ` | Direct finite-list representation over canonically sorted subsets `allSubsetsUpTo N r`; zero quotienting, zero symmetry collapsing. |
| Relaxation soundness: every $k$-AP-free subset $A \subseteq [0, N)$ yields a feasible rank-1 Lasserre solution of exact objective $|A|$ | `indicator_feasible` | Proved unconditionally (`[propext, Quot.sound]`, zero `Classical.choice`), certifying $r_k(N) \le L_r^+(H_k(N)) \le L_r(H_k(N))$. |
| Universal critical-threshold blindness: $L_r^+(H_k(N)) \ge \frac{2}{7} N$ for all $r \ge 2$, $k \ge 2r$, $N \in \mathbb{N}$ | `lasserre_critical_two_sevenths_all_r_k` | Exact integer identity `7 * sumObjLasserre N μ = 2 * N * 7^(2*r)` + explicit nonnegativity `∀ S, 0 ≤ μ S` + PSD for all `v`. |
| Abstract bounded-pair-codegree linear blindness: for every $k$-uniform hypergraph $\mathcal{H}$ with pair-codegree $\le \Delta_2$, every $r \ge 1$, $k \ge r + 2$, and $N \in \mathbb{N}$, $L_r^+(\mathcal{H}) \ge N / (2 + 8^r(r + r^2 \Delta_2 k + 1)^r)$ | `bounded_codegree_lasserre_linear_barrier` | Pure-integer $p$-biased Möbius decomposition + 3-line cancellation (`deltaInt_eq_zero_of_unhit`) + pair-codegree pinning (`deltaInt_nonzero_subset_neighborPool`) + square-root-free weighted AM-GM (`quad_dom_abs`). |
| Specialization to $H_k(N)$ ($\Delta_2 = k(k-1)/2$) for all $r \ge 1, k \ge r+2, N$ | `lasserre_linear_blindness_all_k_ge_r_plus_2` | Instantiates `kapHypergraph k hk2`; gives concrete Degree-6 SoS barrier on $H_5(N)$ and Degree-8 SoS barrier on $H_6(N)$. |
| Tightness at $k = r + 1$: unboosted Bernoulli has unbounded $\Theta(N)$ row degree on $[0]$ | `pure_bernoulli_unbounded_degree_at_k_eq_r_plus_1` | Explicit family $B_d = [d, 2d, \dots, rd]$ ($1 \le d \le m$, $N = rm + 1$) with `HasKAP (r+1) ([0] ∪ B_d)` and `¬ HasKAP (r+1) B_d`. |

## Non-Vacuity & Negative Controls
1. **Concrete non-vacuity (`NonVacuity.lean`):** Exhibits explicit feasible solutions on $N = 100$ for $L_2^+(H_4(100)) \ge 200/7$ and $L_3^+(H_6(100)) \ge 200/7$, plus explicit rank-1 indicator feasibility on $A = [0, 1, 3, 4] \subset [0, 5)$.
2. **Negative semantic control (`Falsify/NegControlBadZero.lean`):** Proves that setting a forbidden 4-AP moment nonzero violates `FeasibleLasserre (HasKAP 4) 4 2 1`.
3. **Live negative tamper test (`run_6kernel_audit.py`):** Confirms that introducing `sorry` or a false arithmetic claim causes non-zero exit rejection.

## Epistemic Boundary
These theorems prove **linear lower bounds on the Lasserre/SoS SDP relaxation optima** $L_r^+(H_k(N))$ (demonstrating that fixed-degree SoS cannot establish $o(N)$ density bounds in the proved regimes). They do **NOT** prove Erdős Problem #142, which remains **OPEN**.
