#!/usr/bin/env python3
"""Export frozen JSON certificates to deterministic flat integer text `certs/chain_certs.txt`
for zero-dependency Safe Rust, Zig 0.17.1, ISO C11+ASM, and C++20/OpenMP verifiers.

SPDX-License-Identifier: Apache-2.0
"""
from __future__ import annotations

import json
from pathlib import Path

CERTS = Path(__file__).resolve().parent / "certs"


def dump_mat(lines: list[str], tag: str, mat: list[list[int]]) -> None:
    n = len(mat)
    lines.append(f"{tag} {n}")
    for row in mat:
        lines.append(" ".join(str(int(x)) for x in row))


def dump_factor(lines: list[str], name: str, fac: dict) -> None:
    g = int(fac.get("g", fac.get("gcd", 1)))
    s = int(fac["s"])
    sc = [int(x) for x in fac.get("sc", fac.get("sc_vec", []))]
    M = fac["M"]
    Ms = fac["Ms"]
    U = fac["U"]
    n = len(M)
    lines.append(f"FACTOR {name} {n} {g} {s}")
    lines.append("SC " + " ".join(str(x) for x in sc))
    dump_mat(lines, "M", M)
    dump_mat(lines, "MS", Ms)
    dump_mat(lines, "U", U)


def main() -> None:
    f1 = json.loads((CERTS / "link1_factors.json").read_text(encoding="utf-8"))
    f2 = json.loads((CERTS / "link2_factors.json").read_text(encoding="utf-8"))
    f3 = json.loads((CERTS / "link3_f33_exact.json").read_text(encoding="utf-8"))
    f4 = json.loads((CERTS / "h17_sa2_exact.json").read_text(encoding="utf-8"))

    lines: list[str] = []
    # Link 1
    lines.append(f"LINK1_META {int(f1['D_lcm'])} {len(f1['mu_int'])}")
    lines.append(" ".join(str(int(x)) for x in f1["mu_int"]))
    lines.append(f"LINK1_FACTORS {len(f1['factors'])}")
    for name, fac in f1["factors"].items():
        dump_factor(lines, f"L1_{name}", fac)

    # Link 2
    lines.append(f"LINK2_FACTORS {len(f2['factors'])}")
    for name, fac in f2["factors"].items():
        dump_factor(lines, f"L2_{name}", fac)

    # Link 3
    lines.append("CAP9 " + " ".join(str(int(x)) for x in f3["cap9_F33"]))
    lines.append("CAP20 " + " ".join(str(int(x)) for x in f3["cap20_F34"]))
    dual3 = f3["f33_dual"]
    lines.append(f"LINK3_DUAL_META {int(dual3['L_den'])} {int(dual3['target_num'])} {int(dual3['target_den'])}")
    dump_factor(lines, "L3_W0", dual3["fac_W0"])
    dump_factor(lines, "L3_W6", dual3["fac_W6"])
    primal3 = f3["f33_L2_primal"]
    lines.append(f"LINK3_PRIMAL_META {int(primal3['D_L2'])} {int(primal3['c0'])} {int(primal3['cp'])} {int(primal3['cq'])}")
    lines.append("YI " + " ".join(str(int(x)) for x in primal3["yi"]))

    # Link 4 (H_17)
    tpls = f4["templates"]
    lines.append(
        f"H17_META {int(f4['k'])} {int(f4['M'])} {int(f4['c0'])} {int(f4['c1'])} {int(f4['scale'])} {len(tpls)}"
    )
    for t in tpls:
        I_l = [int(x) for x in t["I"]]
        J_l = [int(x) for x in t["J"]]
        lines.append(
            f"TPL {int(t['w'])} {int(t['a0'])} {int(t['d0'])} {len(I_l)} "
            + (" ".join(str(x) for x in I_l) + " " if I_l else "")
            + f"{len(J_l)}"
            + (" " + " ".join(str(x) for x in J_l) if J_l else "")
        )

    out_path = CERTS / "chain_certs.txt"
    out_path.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    print(f"WROTE {out_path} ({out_path.stat().st_size:,} B, {len(lines)} lines)")


if __name__ == "__main__":
    main()
