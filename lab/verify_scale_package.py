"""Check the two papers, Lean sources and supporting files against IDENTIFIERS.md."""
from hashlib import sha1, sha256
from pathlib import Path
import re
import sys

ROW = re.compile(r"\| \[([A-Za-z0-9._-]+)\]\(\1\) \| \x60swh:1:cnt:([0-9a-f]{40})\x60 \| \x60([0-9a-f]{64})\x60 \|")


def check(directory: Path) -> None:
    index = directory / "IDENTIFIERS.md"
    seen = set()
    for line in index.read_text(encoding="utf-8").splitlines():
        if not line.startswith("| ["):
            continue
        match = ROW.fullmatch(line)
        if not match:
            raise ValueError(f"Malformed identifier row {line!r}")
        name, expected_id, expected_hash = match.groups()
        if name in seen or name in (".", "..", index.name):
            raise ValueError(f"Unexpected identifier {name!r}")
        seen.add(name)
        payload = (directory / name).read_bytes()
        intrinsic = sha1(f"blob {len(payload)}\0".encode("ascii") + payload).hexdigest()
        if intrinsic != expected_id or sha256(payload).hexdigest() != expected_hash:
            raise ValueError(f"Digest mismatch for {name}")
    files = {f.name for f in directory.iterdir() if f.is_file() and f != index}
    if seen != files:
        raise ValueError(f"Identifier coverage differs by {sorted(files ^ seen)}")
    if len(seen) != 37 or sum(f.endswith(".lean") for f in seen) != 21:
        raise ValueError("Review package coverage before changing the release inventory")
    print(f"Verified both digests for {len(seen)} files including 21 Lean sources.")


if __name__ == "__main__":
    try:
        check(Path(__file__).resolve().parent / "scale_windows")
    except (OSError, ValueError) as error:
        sys.exit(str(error))
