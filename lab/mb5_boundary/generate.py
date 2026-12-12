"""Optional regeneration using the existing Atlas searcher. Output is untrusted."""
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def main():
    source = HERE.parent / "v023_frontier_chain" / "mb_k5_strict_audit.cpp"
    text = source.read_text(encoding="utf-8")
    marker = "int main()"
    old = "if (sumPhi >= INF_PN) {"
    threshold = "if (minDelta >= thPhi || sumPhi >= thDelta)"
    for phrase in (marker, old, threshold):
        if text.count(phrase) != 1:
            raise ValueError("check searcher version before regenerating")
    core = text.split(marker)[0].replace("#include <omp.h>", "")
    # Do not confuse a saturated sum of finite numbers with a proof.
    core = core.replace(old, "if (minDelta == INF_PN) {").replace(
        threshold, "if (sumPhi >= INF_PN) std::abort();\n            " + threshold
    )
    adapter = (HERE / "export.inc").read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / "generate.cpp"
        exe = Path(tmp) / "generate.exe"
        src.write_text(core + adapter, encoding="utf-8")
        compiler = sys.argv[1] if len(sys.argv) > 1 else "g++"
        subprocess.run([compiler, "-std=c++20", "-O3", "-march=native",
                        str(src), "-o", str(exe)], check=True)
        rows = subprocess.check_output([exe, *sys.argv[2:]]).replace(b"\r\n", b"\n")
        if len(rows.splitlines()) != (31 if "--counter" in sys.argv else 16):
            raise ValueError("incomplete output")
        sys.stdout.buffer.write(rows)


if __name__ == "__main__":
    main()
