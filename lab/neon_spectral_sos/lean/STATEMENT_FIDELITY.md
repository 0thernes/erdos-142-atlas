# Statement Fidelity Audit (`NeonSpectralSos`)

- **Toolchain:** `leanprover/lean4:v4.35.0` (zero Mathlib, zero external dependencies).
- **Author:** Alexander S. Donahue (`ORCID: 0009-0006-8168-9648`, Independent Researcher, Spokane, WA, USA).
- **Root module:** `NeonSpectralSos` (imports all 18 submodules).

## Statement-by-Statement Fidelity

1. **Cyclic Order-2 Lasserre & Exact `cap_3(Z_p)` (`Lasserre2CyclicCore`, `Lasserre2CertsA..41`):**
   - `Cyclic3APFree p S`: $\forall a, b, c \in \mathrm{Fin}\,p$, $a \ne b \implies (a + c) \bmod p \ne (2b) \bmod p \lor \neg(S(a) \land S(b) \land S(c))$.
   - `FeasibleL2Cyclic p D μ`: scaled integer moment matrix $M_{U, V} = \mu(U \cup V)$ over basis $\mathcal{B}_p = \{\emptyset\} \cup \{ \{i\} \} \cup \{ \{i, j\} : i < j \}$, PSD ($\forall f, \sum f_U f_V \mu(U \cup V) \ge 0$), normalized $\mu(\emptyset) = D > 0$, set-valued, and vanishing on cyclic 3-APs.
   - Fidelity lemma `integral_L2Cyclic_feasible` proves every cyclic 3-AP-free subset $S \subseteq \mathbb{Z}_p$ defines a feasible `FeasibleL2Cyclic p 1` moment functional with objective `cyclicCard p S`.
   - Proves exact `cap_3(Z_p)` and rational `L_2(Z_p)` upper bounds for all 11 primes $p \in \{5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41\}$ (`p = 41` proves `9 <= cap_3(Z_41) <= 10` and `L_2(Z_41) <= 10.848255`; exact `cap_3(Z_41) = 9` is closed by the 6,351-line CaDiCaL LRAT proof `results/lrat/cap3_z41_ge10.lrat` and primal gap `L_2(Z_41) >= 10.293788` by `verify_p41_primal_gap.rs`).

2. **Unconditional All-$N$ Biased-Fourier Order-2 Lasserre $\Omega(N^{2/3})$ Barrier (`Lasserre2BernoulliBarrier`):**
   - `FeasibleL2Interval N D μ`: scaled integer Order-2 Lasserre feasibility on interval $H_3(N)$ (`0..N-1`), PSD over all $f : \mathrm{List}\,\mathbb{N} \to \mathbb{Z}$, normalized $\mu(\emptyset) = D > 0$, set-invariant, and vanishing on every subset containing a non-trivial integer 3-AP $a + c = 2b$ ($a, b, c$ distinct).
   - Fidelity lemma `integral_L2Interval_feasible` proves every 3-AP-free subset $A \subseteq [0, N)$ yields a feasible moment functional with objective $|A|$.
   - `lasserre2_interval_cubic_barrier`: $\forall N \ge 1000$, $\exists D > 0, \mu$, `FeasibleL2Interval N D μ` $\land$ $8 (\mathrm{sumObjInterval}\,N\,\mu)^3 \ge N^2 D^3$ (literally $L_2(H_3(N)) \ge \frac{1}{2} N^{2/3}$).
   - `lasserre2_interval_all_N`: explicit bound for all $N \ge 1$.
   - **Honest scope boundary:** Proves an unconditional polynomial $\Omega(N^{2/3})$ lower bound on Order-2 Lasserre (beating random alteration $\Theta(N^{1/2})$ by $N^{1/6}$); whether fixed-level Order-2 Lasserre achieves linear $\Omega(N)$ remains open.

3. **Positional Games on Interval APs (`PositionalGames`, `PositionalGamesDag`, `PositionalGamesProofs`):**
   - Exact bitmask-inductive definitions of `MakerWins`, `BreakerWins`, `AvoiderWins`, `EnforcerWins` on `0..N-1` with non-trivial interval $k$-APs.
   - `ae3_nonmonotonic_paradox_avoider_first` & `ae3_nonmonotonic_paradox_enforcer_first`: strict parity-driven non-monotonicity of 3-AP Avoider–Enforcer under both move orders (Avoider-first: `Enforcer wins N=5`, `Avoider wins N=6`, `Enforcer wins N=7`; Enforcer-first: `Avoider wins N=5`, `Enforcer wins N=6`, `Avoider wins N=7`, `Enforcer wins N=8`; standard axioms `[propext, Classical.choice, Quot.sound]`).
   - `mb4_maker_first_threshold`: $\forall N \in \mathbb{N}$, `MakerWins N 4 0 0 false ↔ 13 ≤ N` (complete universal characterization; standard axioms `[propext, Classical.choice, Quot.sound]`). Companion `erdos-142-atlas` Lean modules extend this to $N_{\mathrm{MB2}}(4) = 17$ and all-$N$ $3$-AP Avoider–Enforcer.

4. **Unique $A_{104}^\star$ Crystal & Non-Abelian Order-64 Heisenberg $H_4$ (`Order64AndN104`):**
   - Zero-axiom `[]` theorems: `A104_length` (`28`), `A104_palindromic`, `L14_palindromic`, `n104_tail_logconcavity_failure` (`268^2 < 76618 * 1`), `n105_tail_logconcavity_restored`, `h4_nonabelian`, `h4_exponent_gt_4` (`(1,1,0)^4 = (0,0,2) ≠ 0`), `h4_exponent_dvd_8`.
   - `[propext]` / `[propext, Quot.sound]` theorems: `A104_no_3ap` (`[propext]`), `h4_assoc` (`[propext, Quot.sound]`).
   - Standard 3-axiom theorems: `witnessH4_32_valid` (`32`), `witnessZ4_3_36_valid` (`36`), `witnessZ2Z4Z8_32_valid` (`32`).
   - **Honest scope boundary & companion closures:** Inside this standalone module, the *uniqueness* $c_{28}(104) = 1$, counts $c_{27}(104) = 268, c_{26}(104) = 76618$, and group upper bounds $\alpha_4(H_4) \le 32$, $\alpha_4(\mathbb{Z}_4^3) \le 36$, $\alpha_4(\mathbb{Z}_2 \times \mathbb{Z}_4 \times \mathbb{Z}_8) \le 32$ are `computer-assisted` (double-verified C++20/ASM + Zig and independent CaDiCaL pure-RUP LRAT proofs, respectively), while all witness validity, symmetry, algebraic group laws, and inequality steps are `proof-checked` in Lean 4.35.0. Companion top-level modules in `erdos-142-atlas` (`lean/Order64AbelianComplete.lean`, `lean/Order64CommutatorStaircase.lean`, `lean/Order64H4LRAT.lean`) additionally certify $\alpha_4(\mathbb{Z}_8^2) = 28$ (11/11 abelian) and the unconfounded 5-group commutator staircase `(36, 36, 36, 34, 32)` inside the Lean kernel.
