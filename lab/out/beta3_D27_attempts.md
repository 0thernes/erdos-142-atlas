# beta_3(27) exact: the memory wall

The exact Rust solver `neon4-dossier/rust/beta_exact.exe 3 27` has not completed. Three attempts:

| attempt | date | free RAM at launch | failure | evidence |
|---:|---|---:|---|---|
| 1 | 2026-11-30 | ~8.1 GB | `memory allocation of 8,589,934,592 bytes failed` | commit `2cfc42c`; MEGA_REPORT sec 3.6 |
| 2 | 2026-11-30 | ~8.1 GB | `memory allocation of 8,589,934,592 bytes failed` | same |
| 3 | 2026-12-01 | 8.1 GB | `memory allocation of 4,294,967,296 bytes failed` | `lab/out/beta3_D27_rust.err` |

The original runs emitted no result. The [failure record](beta3_D27_rust.json) identifies the final [allocation error](beta3_D27_rust.err). A smaller failed allocation alone does not measure the total memory requirement or the progress of the solver. Neon4 counted 2,353,123,228 vertices and 3,183,508,708 edges. The estimated memory use of the dense CSR and Bellman–Ford computation was 50.38 GB (46.92 GiB).

Astra's [strict-prefix theorem](../astra_cyclic27/README.md) subsequently established $\beta_3(27)=2/7$ independently (ASB10). The former interval $[2/7,384/1321]$ is of historical interest only.
