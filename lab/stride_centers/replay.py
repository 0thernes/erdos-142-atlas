"""Replay in a clean directory. Requires Python 3.9+ and the pinned Lean toolchain."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
ORDER = "Leaf Mixture Down Prefix Maximal Stride Variation Exposed Local Variance Center Examples".split()
TRUST = {"propext", "Classical.choice", "Quot.sound"}


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true", help="write axioms.txt")
    parser.add_argument("--bundle", type=Path, help="also export the tested single Lean file")
    args = parser.parse_args()
    pin = (ROOT/"lean-toolchain").read_text().strip()
    check(pin == "leanprover/lean4:v4.35.0", pin)
    with tempfile.TemporaryDirectory(dir=ROOT) as folder:
        tmp = Path(folder)
        env = dict(os.environ, LEAN_PATH=str(tmp))

        def lean(*flags):
            proc = subprocess.run(["lean", "+"+pin, *flags], cwd=tmp, env=env,
                                  capture_output=True, text=True, encoding="utf-8")
            content = proc.stdout + proc.stderr
            check(proc.returncode == 0, content)
            return content

        def audit(stem, source):
            target = tmp/(stem+".lean")
            target.write_bytes(source.encode("utf-8"))
            output = lean("-DwarningAsError=true", "-j1", "-o", stem+".olean", target.name)
            export = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output)
            check(len(export) == source.count("#print axioms") > 0, output)
            lines = []
            for name, deps in export:
                tokens = {x.strip() for x in deps.split(",") if x.strip()}
                check(tokens <= TRUST, (name, tokens))
                lines.append(name+"    "+", ".join(sorted(tokens)))
            print(stem, len(lines), "checked", flush=True)
            return lines

        version = lean("--version").strip()
        check("version 4.35.0" in version, version)
        all_lines, parts = [], ["import Init\n"]
        for stem in ORDER:
            source = (ROOT/(stem+".lean")).read_text(encoding="utf-8")
            check(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", source), stem)
            all_lines.extend(audit(stem, source))
            parts.append("-- "+stem+".lean\n"+re.sub(r"(?m)^import \w+\n", "", source))
        merged = "\n".join(parts)
        check(audit("Standalone", merged) == all_lines, "standalone dependency mismatch")
        record = "\n".join([pin, "Modular and single-file checks", *all_lines])+"\n"
        if args.record:
            (ROOT/"axioms.txt").write_bytes(record.encode())
        check(record == (ROOT/"axioms.txt").read_text(encoding="utf-8"), "axioms.txt differs")
        if args.bundle:
            check(not args.bundle.exists(), "Choose a fresh bundle path")
            args.bundle.write_bytes(merged.encode())
        print(version, len(all_lines), "dependency reports passed twice")


if __name__ == "__main__":
    main()
