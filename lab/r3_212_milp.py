#!/usr/bin/env python3
"""Attempt r_3(212): find a 44-set or certify 43, by MILP with AP + window constraints."""
from __future__ import annotations

import json
import time
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "lab" / "out"
r3 = {}
for line in (ROOT / "opus-dossier" / "data" / "b003002.txt").read_text(encoding="utf-8").splitlines():
    p = line.split()
    if len(p) >= 2 and p[0].isdigit() and p[1].isdigit():
        r3[int(p[0])] = int(p[1])

N = 212
rows, rhs = [], []
# all 3-APs in [N]
for d in range(1, N // 2 + 1):
    for a in range(1, N - 2 * d + 1):
        row = np.zeros(N); row[a - 1] = 1; row[a + d - 1] = 1; row[a + 2 * d - 1] = 1
        rows.append(row); rhs.append(2)
# window constraints (valid upper bounds on every interval)
for L in range(2, N):
    if L not in r3:
        continue
    for a in range(1, N - L + 2):
        row = np.zeros(N); row[a - 1:a - 1 + L] = 1
        rows.append(row); rhs.append(r3[L])
A = np.array(rows); b = np.array(rhs)
print("constraints", A.shape, flush=True)
t0 = time.time()
res = milp(c=-np.ones(N), constraints=LinearConstraint(A, -np.inf, b),
           integrality=np.ones(N), bounds=Bounds(0, 1),
           options={"time_limit": 600, "mip_rel_gap": 0.0, "disp": True})
elapsed = time.time() - t0
out = {"N": N, "status": int(res.status), "message": str(res.message),
       "fun": None if res.fun is None else float(res.fun),
       "mip_gap": getattr(res, "mip_gap", None), "elapsed_s": round(elapsed, 2),
       "x": None if res.x is None else [int(round(v)) for v in res.x]}
if res.x is not None:
    S = [i + 1 for i, v in enumerate(res.x) if round(v) == 1]
    out["witness_size"] = len(S); out["witness"] = S
    out["witness_ap_free"] = all(not (a in S and a + d in S and a + 2 * d in S)
                                  for d in range(1, N // 2 + 1)
                                  for a in range(1, N - 2 * d + 1))
(OUT / "r3_212_milp.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
print(json.dumps({k: out[k] for k in ("status", "fun", "mip_gap", "elapsed_s", "witness_size", "witness_ap_free")}, indent=2))
