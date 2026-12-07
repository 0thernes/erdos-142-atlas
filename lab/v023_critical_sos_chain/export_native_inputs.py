#!/usr/bin/env python3
"""Export compact zero-float flat binary inputs to %TEMP%/v023_native/ for independent
Safe Rust, Zig+ASM, and ISO C11+x86-64 NASM ASM verification of all 4 links.

NOTE: Native verifiers rebuild ALL orbit tables, 3-AP checks, reflection symmetries,
and template expansions 100% FROM SCRATCH in native code (zero trust in Python orbit maps!).
Only raw certificate weights/vectors/templates are exported.
"""
from __future__ import annotations

import hashlib
import json
import os
import struct
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
CHAIN = ROOT / "lab" / "v023_critical_sos_chain"
sys.path.insert(0, str(CHAIN))
import gen_l3_cyclic_certs as gl3  # noqa: E402

OUT = Path(os.environ.get("TEMP", "/tmp")) / "v023_native"


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def export_link2_p23() -> Path:
    z = np.load(CHAIN / "l3_p23_primal_circulant_cert.npz")
    mu_int = z["mu_int"].astype(np.int64)
    D = int(z["D"])
    Rs_int = z["Rs_int"].astype(np.int64)
    scale_R = int(z["scale_R"])

    mod23 = gl3.build_affine_model(23)
    # reps[0] is () (empty); non-empty reps are reps[1..78] (78 masks)
    reps = [sum(1 << e for e in r) for r in mod23["reps"][1:]]
    id_to_orb = mod23["id_to_orb"]
    orb_masks = [
        0 if x == 0 else (1 if x == 1 else (3 if x == 2 else sum(1 << e for e in x)))
        for x in id_to_orb
    ]
    assert len(reps) == 78 and len(orb_masks) == 33
    assert Rs_int.shape == (23, 78, 78) and mu_int.shape == (33,)

    p = OUT / "link2_p23_circulant.bin"
    with p.open("wb") as f:
        f.write(struct.pack("<qqqqq", 23, len(orb_masks), len(reps), D, scale_R))
        f.write(struct.pack(f"<{len(orb_masks)}q", *orb_masks))
        f.write(struct.pack(f"<{len(reps)}q", *reps))
        f.write(mu_int.tobytes())
        f.write(Rs_int.tobytes())
    return p


def export_link2_duals() -> Path:
    bundle = json.loads((CHAIN / "l3_phase_lean_bundle.json").read_text(encoding="utf-8"))
    duals = bundle["duals"]
    primes = ["5", "7", "11", "13", "17", "19"]
    p = OUT / "link2_duals.bin"
    with p.open("wb") as f:
        f.write(struct.pack("<q", len(primes)))
        for ps in primes:
            d = duals[ps]
            pv = int(d["p"])
            m = len(d["reps"])
            nO = len(d["orb_masks"])
            nT = len(d["terms"])
            f.write(struct.pack("<qqqqqqq", pv, d["r3"], d["num_uncon"], d["ubDen"], m, nO, nT))
            f.write(struct.pack(f"<{m}q", *d["reps"]))
            f.write(struct.pack(f"<{nO}q", *d["orb_masks"]))
            f.write(struct.pack(f"<{pv}q", *d["cos_int"]))
            f.write(struct.pack(f"<{pv}q", *d["sin_int"]))
            for t in d["terms"]:
                if t["kind"] == "B0":
                    f.write(struct.pack("<qqq", 0, int(t["w"]), int(t["v0"])))
                    f.write(struct.pack(f"<{m}q", *[int(x) for x in t["u"]]))
                else:
                    f.write(struct.pack("<qqq", 1, int(t["w"]), 0))
                    f.write(struct.pack(f"<{m}q", *[int(x) for x in t["a"]]))
                    f.write(struct.pack(f"<{m}q", *[int(x) for x in t["b"]]))
    return p


def export_link3_sa2() -> Path:
    data = json.loads((CHAIN / "sa2_unbroken_ladder_11_13_14_15.json").read_text(encoding="utf-8"))
    ks = ["11", "13", "14", "15"]
    p = OUT / "link3_sa2.bin"
    with p.open("wb") as f:
        f.write(struct.pack("<q", len(ks)))
        for k_str in ks:
            v = data[k_str]
            k, M = int(v["k"]), int(v["M"])
            numR, denR = int(v["numR"]), int(v["denR"])
            ts = list(v["templates"])
            for t in v["templates"]:
                ts.append({
                    "w": t["w"],
                    "a0": M - (t["a0"] + (k - 1) * t["d0"]),
                    "d0": t["d0"],
                    "I": [M - x for x in t["I"]],
                    "J": [M - x for x in t["J"]],
                })
            f.write(struct.pack("<qqqqq", k, M, numR, denR, len(ts)))
            for t in ts:
                I = t["I"]
                J = t["J"]
                f.write(struct.pack("<qqqqq", int(t["w"]), int(t["a0"]), int(t["d0"]), len(I), len(J)))
                for x in I:
                    f.write(struct.pack("<q", int(x)))
                for x in J:
                    f.write(struct.pack("<q", int(x)))
    return p


def export_link4_q8() -> Path:
    z = np.load(CHAIN / "q8_n49_sos_dual_cert.npz")
    V = z["V_int"].astype(np.int64)
    scale = int(z["scale"])
    assert V.shape == (404, 1226)
    p = OUT / "link4_q8_n49.bin"
    with p.open("wb") as f:
        f.write(struct.pack("<qqqq", 49, V.shape[0], V.shape[1], scale))
        f.write(V.tobytes())
    return p


def main() -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    for fn in [export_link2_p23, export_link2_duals, export_link3_sa2, export_link4_q8]:
        path = fn()
        print(f"Exported {path.name:28s} {path.stat().st_size:10,d} bytes  sha256={sha256_file(path)[:16]}")


if __name__ == "__main__":
    main()
