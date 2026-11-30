"""One-off: normalise tracked text files in the probe folder to LF (repo policy: eol=lf)."""
import pathlib

ROOT = pathlib.Path(__file__).resolve().parent
CRLF = bytes([13, 10])
LF = bytes([10])
changed = 0
for path in sorted(list(ROOT.rglob("*.py")) + list(ROOT.rglob("*.json")) + list(ROOT.rglob("*.md"))):
    if "__pycache__" in path.parts:
        continue
    data = path.read_bytes()
    fixed = data.replace(CRLF, LF)
    if fixed != data:
        path.write_bytes(fixed)
        changed += 1
        print("  LF-normalized:", path.relative_to(ROOT))
print("normalized:", changed)
