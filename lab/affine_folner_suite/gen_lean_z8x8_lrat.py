#!/usr/bin/env python3
"""Generate Lean 4 LRAT proof data module `lean/Order64_Z8xZ8_LRAT_Data.lean`
from the 11 verified AGL(2, Z_4) orbit LRAT proofs for Z_8 x Z_8 <= 28
(4,786 LRAT steps total) plus the 1,214-entry sorted AGL(2, Z_4) witness table
for masks with bit0=1, bit1=0.
"""
from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parent.parent
CERT_DIR = ROOT / "certs" / "order64"
OUT_DATA = REPO / "lean" / "Order64_Z8xZ8_LRAT_Data.lean"


def dimacs_lit_to_lean(lit: int) -> int:
    """1-indexed DIMACS literal -> 0-indexed LeanLRAT.Lit (2*v pos, 2*v+1 neg)."""
    if lit > 0:
        return 2 * (lit - 1)
    return 2 * ((-lit) - 1) + 1


def parse_lrat(path: Path) -> list[tuple[str, int, list[int], list[int]]]:
    steps = []
    for raw in path.read_text(encoding="utf-8").splitlines():
        raw = raw.strip()
        if not raw:
            continue
        toks = raw.split()
        cid = int(toks[0])
        if toks[1] == "d":
            cids = [int(t) for t in toks[2:] if t != "0"]
            steps.append(("del", cid, [], cids))
        else:
            zero_idx = toks.index("0", 1)
            cl = [dimacs_lit_to_lean(int(t)) for t in toks[1:zero_idx]]
            hints = [int(t) for t in toks[zero_idx + 1 :] if t != "0"]
            if any(h < 0 for h in hints):
                raise ValueError(f"RAT hint found in {path}: {raw}")
            steps.append(("add", cid, cl, hints))
    return steps


def format_step(st: tuple[str, int, list[int], list[int]]) -> str:
    kind, cid, cl, hs = st
    if kind == "del":
        return f"  .del [{','.join(map(str, hs))}]"
    return f"  .add {cid} [{','.join(map(str, cl))}] [{','.join(map(str, hs))}]"


def agl2_image(a: int, b: int, c: int, d: int, tx: int, ty: int, mask: int) -> int:
    out = 0
    for u in range(4):
        for v in range(4):
            if (mask >> (4 * u + v)) & 1:
                x = (a * u + b * v + tx) % 4
                y = (c * u + d * v + ty) % 4
                out |= 1 << (4 * x + y)
    return out


def main() -> None:
    manifest = json.loads((CERT_DIR / "manifest.json").read_text(encoding="utf-8"))
    orbits = manifest["z8x8_orbits"]

    ap4_z4x4 = set()
    for x in range(4):
        for y in range(4):
            for dx in range(4):
                for dy in range(4):
                    pts = {4 * ((x + t * dx) % 4) + ((y + t * dy) % 4) for t in range(4)}
                    if len(pts) == 4:
                        m = 0
                        for p in pts:
                            m |= 1 << p
                        ap4_z4x4.add(m)
    ap4_z4x4_list = sorted(ap4_z4x4)

    # Build witness map for all masks with bit0=1, bit1=0 reachable from the 11 orbits
    wit_map: dict[int, int] = {}
    for orb_idx, orb in enumerate(orbits):
        omask = orb["mask"]
        for a in range(4):
            for b in range(4):
                for c in range(4):
                    for d in range(4):
                        if ((a * d - b * c) % 2) != 1:
                            continue
                        for tx in range(4):
                            for ty in range(4):
                                img = agl2_image(a, b, c, d, tx, ty, omask)
                                if (img & 3) == 1 and img not in wit_map:
                                    packed = orb_idx + 16 * (a + 4 * (b + 4 * (c + 4 * (d + 4 * (tx + 4 * ty)))))
                                    wit_map[img] = packed

    # Verify complete coverage of all 1,214 valid (bit0=1, bit1=0) size >= 8 4-AP-free masks!
    valid01 = [m for m in range(1 << 16) if (m & 3) == 1 and m.bit_count() >= 8 and not any((m & ap) == ap for ap in ap4_z4x4_list)]
    assert set(valid01) == set(wit_map.keys()), f"Mismatch: {len(valid01)} vs {len(wit_map)}"
    wits_sorted = [(m, wit_map[m]) for m in valid01]

    lines: list[str] = [
        "import LeanLRAT",
        "",
        "/-!",
        "# LRAT Proof Certificates for `α_4(ℤ_8 × ℤ_8) ≤ 28` (All 11 `AGL(2, ℤ_4)` Orbits)",
        "",
        "Auto-generated from WSL `lrat-check`-verified certificates in",
        "`lab/affine_folner_suite/certs/order64/z8x8/` (`4,786` RUP/LRAT steps total)",
        "plus the exact 1,214-entry sorted `AGL(2, ℤ_4)` orbit witness table for `(0,0) ∈ S, (0,1) ∉ S`.",
        "-/",
        "",
        "set_option autoImplicit false",
        "set_option relaxedAutoImplicit false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 8000000",
        "",
        "namespace Order64Z8xZ8LRATData",
        "",
        "open LeanLRAT",
        "",
        f"def ap4MasksZ4x4 : List Nat := [{', '.join(map(str, ap4_z4x4_list))}]",
        "",
        "def z8x8Orbits : List (Nat × Nat) := [",
    ]
    for i, orb in enumerate(orbits):
        comma = "," if i + 1 < len(orbits) else ""
        lines.append(f"  ({orb['size']}, {orb['mask']}){comma}  -- orb {i:02d}: sz={orb['size']} mask=0x{orb['mask']:04x} ({orb['lrat_steps']} LRAT steps)")
    lines.append("]")
    lines.append("")

    # Emit sorted 1,214-entry witness table in 60-element chunks
    WCHUNK = 60
    wchunks = [wits_sorted[k : k + WCHUNK] for k in range(0, len(wits_sorted), WCHUNK)]
    for ci, ch in enumerate(wchunks):
        lines.append(f"private def z4x4Wits_c{ci} : List (Nat × Nat) := [")
        for r in range(0, len(ch), 6):
            row = ch[r : r + 6]
            s = ", ".join(f"({m},{w})" for m, w in row)
            comma = "," if r + 6 < len(ch) else ""
            lines.append(f"  {s}{comma}")
        lines.append("]")
    lines.append("def z4x4OrbitWits : List (Nat × Nat) :=")
    lines.append("  " + " ++ ".join(f"z4x4Wits_c{ci}" for ci in range(len(wchunks))))
    lines.append("")

    CHUNK = 60
    for idx, orb in enumerate(orbits):
        lrat_path = ROOT / orb["lrat"]
        steps = parse_lrat(lrat_path)
        n = len(steps)
        lines.append(f"-- Orbit {idx:02d}: sz={orb['size']}, mask=0x{orb['mask']:04x}, vars={orb['num_vars']}, cl={orb['num_clauses']}, lrat={n}")
        if n <= CHUNK:
            lines.append(f"def lrat_orb_{idx:02d} : List LRATStep := [")
            for j, st in enumerate(steps):
                comma = "," if j + 1 < n else ""
                lines.append(format_step(st) + comma)
            lines.append("]")
        else:
            chunks = [steps[k : k + CHUNK] for k in range(0, n, CHUNK)]
            for ci, ch in enumerate(chunks):
                lines.append(f"private def lrat_orb_{idx:02d}_c{ci} : List LRATStep := [")
                for j, st in enumerate(ch):
                    comma = "," if j + 1 < len(ch) else ""
                    lines.append(format_step(st) + comma)
                lines.append("]")
            concat = " ++ ".join(f"lrat_orb_{idx:02d}_c{ci}" for ci in range(len(chunks)))
            lines.append(f"def lrat_orb_{idx:02d} : List LRATStep := {concat}")
        lines.append("")

    lines.append("end Order64Z8xZ8LRATData")
    OUT_DATA.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    print(f"Wrote {OUT_DATA} ({len(lines)} lines, {len(wits_sorted)} Z4^2 wits, {sum(o['lrat_steps'] for o in orbits)} LRAT steps)")


if __name__ == "__main__":
    main()
