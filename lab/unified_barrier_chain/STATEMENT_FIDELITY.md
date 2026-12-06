# Statement Fidelity Audit — Unified 4-Link Barrier & Zero-Gap Phase-Transition Chain

Every machine-checked theorem in `VerifyUnifiedBarrierAxioms.lean` matches its literal mathematical statement with zero vacuity, zero hidden hypotheses, and zero custom axioms (`[propext, Classical.choice, Quot.sound]` only):

| Theorem | Formal Statement Summary | Non-Vacuity & Fidelity Notes |
|---|---|---|
| `LasserreAllOrderBarrier.lasserre_all_order_linear_blindness` | $\forall t \ge 2, k \ge t+2, N : \mathbb{N}$, constructs explicit integer-scaled degree-$2t$ PSD pseudo-expectation $\mu$ vanishing on all $k$-APs with $\sum_i \mu(\{i\}) \ge N / (M(t,k)^2+1)$ | Explicit witness `mu`; zero unstated side conditions |
| `LasserreAllOrderBarrier.lasserre_Lt_H2t_two_sevenths_all_N` | $\forall t \ge 2, N : \mathbb{N}$, sharp $L_t^+(H_{2t}(N)) \ge \frac{2}{7}N$ | Uniform constant $2/7$ independent of both $t$ and $N$ |
| `LasserreAllOrderBarrier.lasserre3_H6_one_third_all_N` | $\forall N : \mathbb{N}$, sharp $L_3^+(H_6(N)) \ge \frac{1}{3}N$ | Exact 6-item complement pool |
| `Lasserre2SharpTenth.lasserre2_sharp_tenth_all_N` | $\forall N : \mathbb{N}$, feasible order-2 Lasserre moment vector (`D = 60000`) with $\sum_i \mu(\{i\}) = 6000 N = \frac{1}{10} D N$ | Paired with explicit `lasserre2_sharp_tenth_nonvacuity` |
| `Z4Pow4ExactAndHadamard.exact_Z4Pow4_128` | `(Z4Pow 4).ExactMax 128` (both explicit 128-witness `lower_Z4Pow4_128` and unconditional `upper_Z4Pow4_128`) | Exact 4-AP-free definition over all 4-tuples $(a, ag, ag^2, ag^3)$ of distinct elements in $(\mathbb{Z}/4\mathbb{Z})^4$; verified maximal (`128/128` +1 additions fail) |
| `Z4Pow4ExactAndHadamard.z4Pow4_extremal_balanced` | $\forall S$ 4-AP-free in $(\mathbb{Z}/4\mathbb{Z})^4$ with $|S| = 128$, $\forall c \in \mathrm{Fin}\;16, |F_c| = 8$ | Follows from `z4Pow4_heavy_card_le_124` ($124 < 128$) |
| `Z4PowZeroGapPhaseTransition.nearHalfCube_hyperplane_dominated` | $\forall n \ge 3, \forall A \subseteq \mathbb{F}_2^n$ with $|A| = 2^{n-1} - 1$, $\exists \varphi \in \mathbb{F}_2^n$ with $\langle \varphi, d \rangle = 1$ for all $d \in D(A)$ | Pure Walsh–Fourier parity rigidity proof; sharp (`n = 2` fails since $|A|=1$) |
| `Z4PowZeroGapPhaseTransition.upper_Z4Pow5_492` | `(Z4Pow 5).UpperBound 492` ($492 < 512 = 4^5 / 2$) | Zero new SAT/LRAT; combines `clebsch_dichotomy_f2_5`, `hadamard_bound_heavy`, and 4D kernel restriction to `heavy_hyperplane_f2_4_le_11` |
| `Z4PowZeroGapPhaseTransition.z4Pow_complete_zero_gap_phase_transition` | Exact `3, 10, 36` ($n=1,2,3$), exact `128` + balanced rigidity ($n=4$), `≤ 492` ($n=5$), exponential deficit $3\cdot 2^{n-1} - 2n^2 - 2$ ($\forall n \ge 6$), and $\forall n \ge 5, |S| < 4^n/2$ | Zero gap across all positive integers $n \ge 1$ |
| `SosDegree6AdditiveEnergy.sos6_additive_energy_exact_identity` | $\forall m \ge 1, \forall x : \mathrm{Fin}\;m \to \mathrm{Bool}$, $2(|x|^3 - E_+(x)) = \sum_{a,b,c} (x_a x_b x_c - x_a x_b x_{(a+b-c)\bmod m})^2 \ge 0$ | Paired with general degree-3 PSD pseudo-expectation theorem `lasserre3_pseudoexp_energy_bound` |
| `SosDegree6AdditiveEnergy.capProd_isCapSet` | Product of any two cap sets in $\mathbb{F}_3^{d_1}, \mathbb{F}_3^{d_2}$ is a cap set in $\mathbb{F}_3^{d_1+d_2}$ | Honest separation: ZeHua Lu's Nov 2026 $\Lambda > 2.22920646813$ is cited strictly as `reported`, not re-proved |
