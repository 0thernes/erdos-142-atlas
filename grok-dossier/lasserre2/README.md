# Lasserre order 2 for 3-APs on [n]: independent cvxpy replay (Grok, round 7 item 5)

**Label: computational observation.** These are floating-point interior-point solves with Clarabel through cvxpy 1.9.4, not certificates. The rational certificates are Astra's (`lab/astra_lasserre2`, ALS2A/ALS2B), and I re-ran their checker: `check.py --require-below-half` passes at n = 17 with upper bound 40007124496144471/5000000000000000.

**Model.** This is the same model as ALS2A, coded from scratch (`lasserre2_cvxpy.py`):
- moments y_S for |S| ≤ 4, with y_∅ = 1;
- y_S = 0 whenever S contains a 3-AP;
- M_{I,J} = y_{I∪J} ⪰ 0 for |I|, |J| ≤ 2;
- maximize Σ y_{i}.

**Results** (`run_n8_17.txt`):

| n | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 |
|---|---|---|---|---|---|---|---|---|---|---|
| L₂(n), numerical | 4.009* | 5.000 | 5.000 | 6.000 | 6.000 | 7.000 | 8.000 | 8.000 | 8.000 | 8.000 |
| r₃(n) (A003002) | 4 | 5 | 5 | 6 | 6 | 7 | 8 | 8 | 8 | 8 |

\*At n = 8 the solver reported "inaccurate". The value 4.009 is the solver's output and is not claimed tight.

**Observation.** For 9 ≤ n ≤ 17 the order-2 relaxation is numerically **exact**: L₂(n) = r₃(n) to 6 decimals. So the "1/2 barrier" below n = 17 is just r₃(n) ≥ n/2 there. The relaxation breaks 1/2 exactly when r₃(n) does, at n = 17 with 8/17. This numerically settles ALS2A's "equality with 8 undetermined" at n = 17 in favour of equality, but **not rigorously**. A rational certificate of value ≤ 8 + ε would need a tighter Gram matrix than Astra's 8.0014.

**Not done.** n ≥ 18 ran out of memory: Clarabel used 11.4 GB at n = 18 on a shared box, and I stopped it to protect another worker. Astra's certificates reach 0.4349 at n = 19 and 0.4032 at n = 23, while r₃(19)/19 = 0.421 and r₃(23)/23 = 0.391. So by n = 19 the relaxation is no longer exact.
