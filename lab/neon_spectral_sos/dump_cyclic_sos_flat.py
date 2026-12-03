#!/usr/bin/env python3
"""Dump cyclic_l2_sos_certs.json + witnesses to flat exact-integer text for Zig i256 verifier."""
import json
from pathlib import Path

root = Path(__file__).resolve().parent
certs = json.loads((root / "results" / "cyclic_l2_sos_certs.json").read_text(encoding="utf-8"))
wits = json.loads((root / "results" / "cyclic_cap3_witnesses.json").read_text(encoding="utf-8"))
out = [str(len(certs))]
for c in certs:
    p = c["p"]
    w = wits[str(p)]
    out.append(f"{p} {c['exact_ub_l2_num']} {c['exact_ub_l2_den']} {c['floor_cap3_proved']} {len(w)}")
    out.append(" ".join(map(str, w)))
    out.append(f"{len(c['blk0_vecs'])} {len(c['blk1_vecs'])}")
    out.append(" ".join(map(str, c["c_vec"])))
    for v in c["blk0_vecs"]:
        out.append(" ".join(map(str, v)))
    for v in c["blk1_vecs"]:
        out.append(" ".join(map(str, v)))
dst = root / "results" / "cyclic_sos_flat.txt"
dst.write_text("\n".join(out) + "\n", encoding="utf-8")
print(f"Wrote {dst} ({len(certs)} prime certificates)")
