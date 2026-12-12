"""Run a standalone strategy replay and reject corrupt or incomplete certificates."""
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def main():
    checker = Path(sys.argv[1]).resolve()
    rows = (HERE / "moves32.txt").read_bytes().replace(b"\r\n", b"\n")
    expected = (HERE / "replay32.txt").read_text(encoding="ascii")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "test.txt"

        def check(data):
            path.write_bytes(data)
            return subprocess.run([checker, path], capture_output=True, text=True)

        result = check(rows)
        if result.returncode or result.stdout != expected:
            raise RuntimeError("positive replay mismatch " + result.stderr)
        tests = {
            "occupied move": b"A" + rows[1:],
            "illegal symbol": b"!" + rows[1:],
            "missing final move": rows[:-2] + b"\n",
            "omitted opening": rows[:rows.rfind(b"\n", 0, -1) + 1],
            "unused move": rows.replace(b"\n", b"A\n", 1),
            "extra row": rows + b"A\n",
        }
        for name, data in tests.items():
            result = check(data)
            if result.returncode != 1 or "FAIL opening" not in result.stderr:
                raise RuntimeError(name + " did not produce a validation failure")
        other = (HERE / "counter31.txt").read_bytes().replace(b"\r\n", b"\n")
        path.write_bytes(other)
        result = subprocess.run([checker, path, "--counter"], capture_output=True, text=True)
        expected = (HERE / "counter31-replay.txt").read_text(encoding="ascii")
        if result.returncode or result.stdout != expected:
            raise RuntimeError("counterstrategy replay mismatch " + result.stderr)
        for bad in [b"G" + other[1:], other.splitlines(keepends=True)[0], other + b"X\n"]:
            path.write_bytes(bad)
            result = subprocess.run([checker, path, "--counter"], capture_output=True, text=True)
            if result.returncode != 1 or "FAIL opening" not in result.stderr:
                raise RuntimeError("invalid counterstrategy accepted")
        print("PASS both replays and", len(tests)+3, "corruption checks")


if __name__ == "__main__":
    main()
