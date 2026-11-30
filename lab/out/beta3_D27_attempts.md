# beta_3(27) exact: the memory wall

The exact Rust solver `neon4-dossier/rust/beta_exact.exe 3 27` has not completed. Three attempts:

| attempt | date | free RAM at launch | failure | evidence |
|---:|---|---:|---|---|
| 1 | 2026-11-30 | ~8.1 GB | `memory allocation of 8,589,934,592 bytes failed` | commit `2cfc42c`; MEGA_REPORT sec 3.6 |
| 2 | 2026-11-30 | ~8.1 GB | `memory allocation of 8,589,934,592 bytes failed` | same |
| 3 | 2026-12-01 | 8.1 GB | `memory allocation of 4,294,967,296 bytes failed` | `lab/out/beta3_D27_rust.err` |

The output file is empty (0 bytes) after each failure. The certified interval stands: `2/7 <= beta_3(27) <= 384/1321` (also 25/86, 16/55, 517/1746). The retry's smaller allocation suggests the solver got further, not that the wall moved; either way it did not finish. Exact D=27 needs ~16-30 GB contiguous or a lower-memory formulation.
