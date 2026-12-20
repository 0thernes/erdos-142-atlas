# SPDX-License-Identifier: Apache-2.0
"""Run inside lake env. Require only the expected Lean 4.35 fixture diagnostics."""

import hashlib
import json
import subprocess
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


def false_by_decide(proposition):
    return f"Tactic `decide` proved that the proposition\n  {proposition}\nis false"


# The first theorem in NegativeTamperNeon4 derives a valid contradiction.
# Only the following three declarations should fail.
# Omega reports a tactic failure without identifying the rejected proposition.
# Also pin these two inputs so a different goal at the same location cannot pass.
OMEGA = (
    "omega could not prove the goal:\n"
    "No usable constraints found. You may need to unfold definitions so `omega` can see "
    "linear arithmetic facts about `Nat` and `Int`, which may also involve multiplication, "
    "division, and modular remainder by constants."
)
OMEGA_INPUTS = {
    "lean/NegativeTamperTest.lean": "f61ec8e3a4bfddb558208c2bd35cf6178a4805b6693c2bad4bbe89d2b0d9a3d1",
    "lean/NegativeTamperNeon4.lean": "6ac6334df384a596742d9c1cbab498bffe3ea0708e92aac1810bf8ca14735421",
}
EXPECTED = {
    "lean/NegativeTamperCapSetDeg6.lean": {
        (15, 2): false_by_decide("Lasserre3CapSetF33Exact.cap9_F33.length = 10"),
    },
    "lean/NegativeTamperTest.lean": {
        (19, 2): false_by_decide(
            "SheraliAdams1.checkDual 15 false 5508 46763 PSDSeparation.psdCenterDual15 = true"
        ),
        (23, 2): OMEGA,
    },
    "lean/NegativeTamperNeon4.lean": {
        (22, 55): false_by_decide("466 ≤ 465"),
        (26, 2): OMEGA,
        (29, 2): false_by_decide("2 * (0 * 0 + 3 * 0 + 3) < 2 * (0 + 1) * (0 + 3)"),
    },
    "neon4-dossier/lean/NegativeTamperTest.lean": {
        (12, 2): false_by_decide(
            "Neon4Erdos142.checkSatCertBool 17 Neon4Erdos142.satWitness16 Neon4Erdos142.cert16 = true"
        ),
    },
}


def validate_source(fixture, source):
    if fixture in OMEGA_INPUTS:
        digest = hashlib.sha256(source.replace(b"\r\n", b"\n")).hexdigest()
        if digest != OMEGA_INPUTS[fixture]:
            raise ValueError(f"{fixture}: review changed omega input before updating the expected digest")


def validate(fixture, result):
    if result.returncode != 1 or result.stderr:
        raise ValueError(f"expected exit 1 with empty stderr, got exit {result.returncode}")
    pending = EXPECTED[fixture].copy()
    for line in result.stdout.splitlines():
        message = json.loads(line)
        if not isinstance(message, dict) or message.get("severity") != "error":
            raise ValueError(f"unexpected diagnostic: {line}")
        if message.get("fileName") != Path(fixture).name:
            raise ValueError(f"wrong diagnostic source: {line}")
        pos = message.get("pos")
        if not isinstance(pos, dict) or any(type(pos.get(k)) is not int for k in ("line", "column")):
            raise ValueError(f"invalid location: {line}")
        location = (pos["line"], pos["column"])
        expected = pending.pop(location, None)
        data = message.get("data")
        if expected is None or not isinstance(data, str):
            raise ValueError(f"unexpected or repeated error: {line}")
        if data != expected:
            raise ValueError(f"wrong rejection at {location}, expected {expected!r}")
    if pending:
        raise ValueError(f"missing rejection(s) at {list(pending)}")


def main(filename):
    fixture = (Path.cwd() / filename).relative_to(ROOT).as_posix()
    if fixture not in EXPECTED:
        raise SystemExit(f"Unknown Lean control: {fixture}")
    try:
        validate_source(fixture, Path(filename).read_bytes())
    except ValueError as error:
        raise SystemExit(str(error)) from error
    result = subprocess.run(
        ["lean", "--json", filename], capture_output=True, encoding="utf-8", timeout=300
    )
    try:
        validate(fixture, result)
    except ValueError as error:
        raise SystemExit(f"{fixture}: {error}\n{result.stdout}{result.stderr}") from error
    print(f"{fixture}: matched all {len(EXPECTED[fixture])} expected Lean errors")


if __name__ == "__main__":
    main(*sys.argv[1:])
