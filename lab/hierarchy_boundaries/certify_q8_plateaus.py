#!/usr/bin/env python3
"""
Certify ALL remaining Q8 plateau right-endpoints N in {12, 19, 23, 25, 29, 31, 35, 39}
as lossless exact-integer .bin.xz SoS dual certificates on RTX 5070 Ti GPU + CPU exact arithmetic.

Combined with:
  - Lean kernel-checked Lasserre2Cert.lean: N = 1 (<=1), 3 (<=2), 4 (<=3), 8 (<5), 10 (<6), 13 (<8),
  - Saved exact-integer certificates: N = 40 (<16), N = 49 (<17), and strict-PD primal N = 50 (>17),
this yields a 100% zero-gap, zero-float exact-integer proof of Q8 for EVERY 1 <= N <= 50!
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import solve_q8_n49 as sq  # noqa: E402

TARGETS = [
    (12, 6, 7),
    (19, 8, 9),
    (23, 9, 10),
    (25, 10, 11),
    (29, 11, 12),
    (31, 12, 13),
    (35, 13, 14),
    (39, 14, 15),
]


def main() -> None:
    rec_dir = HERE / "receipts"
    rec_dir.mkdir(parents=True, exist_ok=True)
    out = {}
    for N, r3, target_lt in TARGETS:
        p = rec_dir / f"q8_n{N}_sos_dual.bin.xz"
        if p.exists():
            print(f"[N={N}] Re-verifying cached {p.name}...", flush=True)
            # Re-verify directly using solve_q8_n49 logic
            import lzma, struct, numpy as np
            raw = lzma.decompress(p.read_bytes())
            N_f, r, m, scale = struct.unpack("<IIII", raw[:16])
            assert N_f == N
            W_int = np.frombuffer(raw[16:], dtype="<i4").reshape(r, m).astype(np.int64)
            model = sq.il2.build_interval_model(N)
            K = model["K"]
            orb_flat = model["orb_flat"]
            id_size = model["id_size"]
            id_mult = model["id_mult"]
            B = 1 << 15
            limbs = []
            rem = W_int.copy()
            while np.any(rem):
                lo = rem % B
                lo = np.where(lo >= B // 2, lo - B, lo)
                limbs.append(lo.astype(np.int64))
                rem = (rem - lo) // B
            orbit_sums = [0] * K
            for p_i, Lp in enumerate(limbs):
                for q_i, Lq in enumerate(limbs):
                    G_pq = Lp.T @ Lq
                    acc = np.zeros(K, dtype=np.int64)
                    np.add.at(acc, orb_flat, G_pq.ravel())
                    shift = B ** (p_i + q_i)
                    for oid in np.nonzero(acc)[0]:
                        orbit_sums[int(oid)] += int(acc[oid]) * shift
            scale2 = scale * scale
            c0 = orbit_sums[1]
            slack_gen = 0
            slack_nn = 0
            for oid in range(2, K):
                coeff = orbit_sums[oid]
                rem_v = coeff + scale2 * id_mult[oid] if id_size[oid] == 1 else coeff
                if id_size[oid] <= 2:
                    if rem_v > 0:
                        slack_gen += rem_v
                        slack_nn += rem_v
                else:
                    slack_gen += abs(rem_v)
                    if rem_v > 0:
                        slack_nn += rem_v
            ub_num = c0 + slack_gen
            assert ub_num < target_lt * scale2, f"Cached N={N} failed!"
            out[f"N{N}"] = {
                "N": N, "r3_N": r3, "target_lt": target_lt, "status": "certified_dual_cached",
                "scale": scale, "n_sos_vecs": r,
                "exact_ub_num": str(ub_num), "exact_ub_den": str(scale2),
                "exact_ub_float": round(ub_num / scale2, 8),
                "exact_ub_nonneg_float": round((c0 + slack_nn) / scale2, 8),
                "proved_lt": True,
                "cert_file": f"lab/hierarchy_boundaries/receipts/q8_n{N}_sos_dual.bin.xz",
                "cert_bytes": p.stat().st_size,
            }
            print(f"  [N={N}] OK: {ub_num/scale2:.6f} < {target_lt}", flush=True)
            continue

        print(f"[N={N}] Solving GPU ADMM dual for L_2(H_3({N})) < {target_lt} (r_3={r3})...", flush=True)
        res = sq.solve_gpu_admm(N, "dual_lt", target_lt, max_iters=4500)
        c = res["cert"]
        assert c is not None and c["exact_ub_num"] < target_lt * c["exact_ub_den"], f"Failed to certify N={N}!"
        sz = sq.save_dual_xz(p, N, c["scale"], c["W_int"])
        out[f"N{N}"] = {
            "N": N, "r3_N": r3, "target_lt": target_lt, "status": res["status"],
            "iters": res["iters"], "elapsed_s": res["elapsed_s"],
            "scale": c["scale"], "n_sos_vecs": c["n_sos_vecs"],
            "exact_ub_num": str(c["exact_ub_num"]), "exact_ub_den": str(c["exact_ub_den"]),
            "exact_ub_float": round(c["exact_ub"], 8),
            "exact_ub_nonneg_float": round(c["exact_ub_nonneg"], 8),
            "proved_lt": True,
            "cert_file": f"lab/hierarchy_boundaries/receipts/q8_n{N}_sos_dual.bin.xz",
            "cert_bytes": sz,
        }
        print(f"  [N={N}] CERTIFIED: {c['exact_ub']:.8f} < {target_lt} ({sz} bytes)", flush=True)

    out_path = rec_dir / "q8_all_plateaus_receipt.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"\nALL 8 PLATEAU RECEIPTS SAVED TO {out_path}", flush=True)


if __name__ == "__main__":
    main()
