# Claims and verification

| Claim | Evidence | Rejection criterion |
|---|---|---|
| The first periodic profile has ratio $104/89$ at every prescribed positive scale and admits all Stanley lifts. | Theorems 3.1 and 4.3, F104_89_ratio and F104_89_all_stanley_lifts | An invalid finite comparison, failed proof replay or counterexample would contradict the claimed model. No optimality is asserted. |
| The companion profiles realize $48/41$ and $32/27$ with the displayed cap tests. | Theorem 3.1, F48_41_ratio, F32_27_ratio and corresponding lift_universal declarations | A rejected certificate or mismatched cap invalidates this entry. |
| The unrestricted half-density lift fails for $r_3$. | Theorem 4.1 and Corollary 4.2, free3_count_18_le_8 and meshBarrier_lift_false_for_r3 | A free set of size nine on 18 sites refutes this bound. |
| Two earlier knot tests admit counterexamples. | Theorem 5.1, print_mono_fails and print_cap_fails | Recompute the two printed tests and their conclusions, then replay the stand-alone proof. |

[Replication](REPLICATION.md) explains the exact commands. [Dependencies](AXIOMS.txt) records the revised audit.
