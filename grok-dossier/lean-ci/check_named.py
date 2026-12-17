"""Check the dependencies of the named results used in the December audit.

Run under lake env after the ordinary compilation and receipt checks.
The import-only query never edits the source files.
"""
from __future__ import annotations

import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
WORK = HERE / "work"
SCOPE = {
    "FV142BridgeA": ("FV142A.exists_free_not_summable", "FV142A.variants_lower_of_erdos3"),
    "GrokFV142A3": ("GrokFV.exists_free_not_summable", "GrokFV.variants_lower_of_erdos3"),
    "GrokFV142Variants": ("GrokFV.three_noPowerLaw",),
    "HistoricalFindings": ("HistoricalFindings.maxCard_three_eq_rothNumberNat",),
    "GrokSandwichLower": ("GrokStmt.sandwich_lower", "GrokStmt.thm5_3"),
    "GrokThm55": ("GrokStmt.beta_three_lower", "GrokStmt.thm5_5"),
    "GrokCor59": ("GrokStmt.cor5_9_pointwise",),
    "GrokFixedIndex": ("GrokStmt.fixed_index_4096_from_estimates",),
    "GrokThm513": (
        "GrokU.grokU_not_below_half",
        "GrokU.tendsto_UFull_div",
        "GrokU.thm5_13_limit_of_N26",
        "GrokU.thm5_13_below_half_all_N",
    ),
}
NAMES = tuple(n for names in SCOPE.values() for n in names)
ALLOWED = frozenset({"propext", "Classical.choice", "Quot.sound"})
REPORT = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)")


def validate(output: str, expected: tuple[str, ...] = NAMES) -> None:
    """Require one report per requested name, in query order, and no diagnostics."""
    if not expected or len(set(expected)) != len(expected):
        raise ValueError("empty or duplicate query list")
    seen = []
    for line in output.splitlines():
        if not line.strip():
            continue
        match = REPORT.fullmatch(line.strip())
        if match is None:
            raise ValueError(f"unexpected Lean output {line!r}")
        name, record = match.groups()
        deps = [] if record is None else [a.strip() for a in record.split(",")]
        if len(set(deps)) != len(deps) or not set(deps) <= ALLOWED:
            raise ValueError(f"unexpected dependency list for {name}: {deps}")
        seen.append(name)
    if tuple(seen) != expected:
        raise ValueError(f"expected {expected}, got {seen}")


def main() -> None:
    version = (HERE / "lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
    banner = subprocess.check_output(["lean", "--version"], cwd=HERE, text=True).strip()
    if f"version {version}," not in banner:
        raise RuntimeError(f"expected Lean {version}, found {banner}")
    print(banner, flush=True)
    for module in SCOPE:
        local = WORK / (module + ".lean")
        obj = WORK / (module + ".olean")
        if not obj.is_file() or obj.stat().st_size == 0 or not local.is_file():
            raise RuntimeError(f"missing build for {module}, run run_all.sh first")
        print(hashlib.sha256(local.read_bytes()).hexdigest(), local.name)
    query = WORK / "AuditDependencies.lean"
    imports = [f"import {module}" for module in SCOPE]
    commands = [f"#print axioms {name}" for name in NAMES]
    query.write_text("\n".join(imports + commands) + "\n", encoding="utf-8")
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, (str(WORK), env.get("LEAN_PATH"))))
    result = subprocess.run(
        ["lean", "-j1", str(query)],
        cwd=HERE, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8"
    )
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    validate(result.stdout)
    print(f"Verified {len(NAMES)} named dependency reports from {len(SCOPE)} modules.")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
