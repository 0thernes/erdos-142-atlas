"""Compile the exact Atlas bridge and the finite threshold in a fresh directory."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
BRIDGE = ROOT / "erdos142-opus-computation" / "lean_drafts" / "FV142BridgeB.lean"
BRIDGE_SHA256 = "bcf797e7313d2df3d144cf463fbd268c7ac95fc008d5324be1ef1fac271df0c1"
DECLARATIONS = {
    "FV142BridgeB": (
        "FV142B",
        (
            "fc_isAPOfLength_of_pos",
            "maxCard_eq_extremalNumber",
            "extremalNumber_two_le_one",
            "logarithmicBound_two_two",
            "isLittleO_of_logarithmicBound_two",
            "variants_lower_of_logarithmic",
            "logarithmicBound_of_quantitativeDensityBound",
            "variants_lower_of_quantitativeDensityTheorem",
            "maxCard_one",
            "extremalNumber_one",
            "conventions_disagree_at_one",
        ),
    ),
    "Threshold": (
        "ExactThree",
        ("maxCard_lt_self_iff", "one_le_maxCard", "defect_pos_iff", "four_three"),
    ),
}


def reports(module):
    namespace, names = DECLARATIONS[module]
    return [
        f"'{namespace}.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        for name in names
    ]


def verify(module, lines):
    if lines != reports(module):
        raise ValueError(f"Unexpected output for {module}\n" + "\n".join(lines))


def controls():
    lines = reports("Threshold")
    for malformed in (
        lines[:-1],
        lines[1:] + lines[1:2],
        [lines[0].replace("propext", "sorryAx")] + lines[1:],
    ):
        try:
            verify("Threshold", malformed)
        except ValueError:
            continue
        raise ValueError("Negative control failed")


def main():
    controls()
    manifest = ROOT / "grok-dossier" / "lean-ci" / "lake-manifest.json"
    packages = json.loads(manifest.read_text(encoding="utf8"))["packages"]
    if [p["rev"] for p in packages if p["name"] == "mathlib"] != [MATHLIB]:
        raise ValueError("The Lake manifest differs from the cited Mathlib revision")
    source = BRIDGE.read_bytes()
    if hashlib.sha256(source).hexdigest() != BRIDGE_SHA256:
        raise ValueError("The bridge differs from the cited revision")
    env = dict(os.environ, ELAN_TOOLCHAIN="leanprover/lean4:v4.33.1")
    version = subprocess.check_output(["lean", "--version"], env=env, encoding="utf8").strip()
    if not version.startswith("Lean (version 4.33.1,"):
        raise ValueError(version)
    print(version, flush=True)
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp).resolve()
        (work / BRIDGE.name).write_bytes(source)
        (work / "Threshold.lean").write_bytes((HERE / "Threshold.lean").read_bytes())
        paths = [os.path.abspath(p) for p in env["LEAN_PATH"].split(os.pathsep) if p]
        env["LEAN_PATH"] = os.pathsep.join([str(work), *paths])
        for module in DECLARATIONS:
            proc = subprocess.run(
                ["lean", "-j1", "-DwarningAsError=true", "-o", module + ".olean", module + ".lean"],
                cwd=work, env=env, encoding="utf8", stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, timeout=1200,
            )
            print(proc.stdout, end="", flush=True)
            proc.check_returncode()
            verify(module, proc.stdout.splitlines())
    print("PASS fresh bridge and threshold, 15 named dependency reports, 3 rejection controls")


if __name__ == "__main__":
    main()
