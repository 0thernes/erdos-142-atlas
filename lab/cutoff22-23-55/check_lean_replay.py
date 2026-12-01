"""Replay positive and negative binary certificates against the native Lean CLI."""

import argparse
from pathlib import Path
import struct
import subprocess
import tempfile


def dump(rows, p=3, q=4, count=None):
    header = struct.pack("<4IQ", 4, 22, p, q, len(rows) if count is None else count)
    return header + b"".join(struct.pack("<QQi", lo, hi, label) for lo, hi, label in rows)


def run_controls(executable: Path):
    base = [(1, 0, 1), (3, 0, 2), (7, 0, 3)]
    # From age 63 the old one crosses first to age 64 then to age 65.
    cross64 = [(1 | 1 << 63, 0, 1), (3, 1, 2), (7, 2, 3)]
    # At gap one a 22-step progression needs ages 21, 43 and 65.
    step22 = 1 | 1 << 21 | 1 << 43
    cases = [
        ("three states", dump(base), True, "histories=3 edges=2 max_label=3"),
        ("reverse records", dump(base[::-1]), True, "histories=3 edges=2 max_label=3"),
        ("ages 63-65", dump(base+cross64), True, "histories=6 edges=4 max_label=3"),
        ("step 22", dump(base+[(step22, 2, 1)]), True, "histories=4 edges=2 max_label=3"),
        ("deleted age 65", dump(base+[(step22, 0, 1)]), False, "missing successor"),
        ("missing start", dump(base[1:]), False, "initial label fails"),
        ("missing successor", dump(base[:2]), False, "missing successor"),
        ("weak label", dump([base[0], (3,0,1), base[2]]), False, "insufficient successor label"),
        ("ceiling exceeded", dump([base[0], base[1], (7,0,4)]), False, "invalid history or label"),
        ("negative label", dump([base[0], base[1], (7,0,-1)]), False, "invalid history or label"),
        ("duplicate", dump(base+[base[0]]), False, "duplicate history"),
        ("age 66", dump(base+[(1,4,1)]), False, "invalid history or label"),
        ("latest site absent", dump(base+[(2,0,1)]), False, "invalid history or label"),
        ("wrong slope", dump(base, p=2), False, "unexpected certificate parameters"),
        ("wrong record count", dump(base, count=4), False, "incorrect record count"),
        ("trailing data", dump(base)+b"x", False, "incorrect record count"),
        ("truncated record", dump(base)[:-1], False, "incorrect record count"),
        ("truncated header", dump(base)[:23], False, "truncated header"),
    ]
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "certificate.bin"
        for name, payload, succeeds, message in cases:
            path.write_bytes(payload)
            result = subprocess.run([str(executable), str(path), "3", "4", "3"],
                                    capture_output=True, text=True, check=False)
            output = result.stdout if succeeds else result.stderr
            if (result.returncode == 0) != succeeds or message not in output:
                raise RuntimeError(f"{name}: exit {result.returncode}, output {output!r}")
    return len(cases)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    print(f"Passed {run_controls(parser.parse_args().executable.resolve())} native Lean controls.")
