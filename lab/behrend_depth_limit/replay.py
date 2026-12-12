# SPDX-License-Identifier: MIT
"""Sequential, fail-closed replay. Run inside a Mathlib v4.35.0 environment."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
MODULES = "Area Rows Contraction Sharp Upper Total Limit Mesh".split()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(command, env):
    for attempt in range(4):
        proc = subprocess.run(command, env=env, cwd=HERE, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, encoding="utf8")
        if not proc.returncode or "failed to read file" not in proc.stdout:
            break
        if attempt < 3:
            print("Retry after dependency read error", file=sys.stderr, flush=True)
    if proc.returncode or "warning:" in proc.stdout or "error:" in proc.stdout:
        raise RuntimeError(proc.stdout or f"Exit code {proc.returncode}")
    return proc.stdout.strip()


def main():
    env = os.environ.copy()
    lean = env.get("LEAN_BIN", "lean")
    version = run([lean, "--version"], env)
    if not re.search(r"version 4\.35\.0(?:\s|,|\))", version):
        raise RuntimeError(version)
    print("Lean 4.35.0")
    print(run([sys.executable, "-I", "-B", "check.py"], env))
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (tmp, env.get("LEAN_PATH"))))
        env["TMP"] = env["TEMP"] = tmp
        names = []
        for module in MODULES:
            source = HERE / (module + ".lean")
            content = source.read_bytes()
            code = content.decode()
            if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", code):
                raise RuntimeError(f"Check source of {module}")
            decls = re.findall(r"^theorem\s+([\w'.]+)", code, re.M)
            if not decls:
                raise RuntimeError(module)
            prefix = "Tower.Depth." if module == "Limit" else "Tower."
            names.extend(prefix + d for d in decls)
            run([lean, "-j1", "-o", str(Path(tmp) / (module + ".olean")), source.name], env)
            print(hashlib.sha256(content).hexdigest(), source.name, len(decls), flush=True)
        audit = Path(tmp) / "Inspect.lean"
        audit.write_text("".join("import " + m + "\n" for m in MODULES) +
                         "".join("#print axioms " + name + "\n" for name in names), encoding="utf8")
        log = run([lean, "-j1", str(audit)], env)
        for name in names:
            hit = re.search("'" + re.escape(name) +
                            r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)
            if not hit or (hit[1] and set(hit[1].split(", ")) - ALLOWED):
                raise RuntimeError(name + "\n" + log)
        print(log)
        print(f"PASS {len(names)} theorem declarations, {len(MODULES)} modules")


if __name__ == "__main__":
    main()
