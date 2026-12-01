"""Independently compare a source inventory with a streamed Git tar export."""
import argparse
import csv
import hashlib
from pathlib import Path
import subprocess
import tarfile


def verify(ref, inventory):
    with inventory.open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream))
    expected = {r["path"]: (int(r["bytes"]), r["sha256"]) for r in rows}
    if len(expected) != len(rows):
        raise ValueError("Duplicate paths in the inventory")
    revision = subprocess.check_output(
        ["git", "rev-parse", "--verify", "--end-of-options", ref + "^{commit}"],
        text=True).strip()
    with subprocess.Popen(["git", "archive", "--format=tar", revision],
                          stdout=subprocess.PIPE) as child:
        with child.stdout as stream, tarfile.open(fileobj=stream, mode="r|") as archive:
            for entry in archive:
                if entry.isdir():
                    continue
                if entry.issym():
                    raw = entry.linkname.encode("utf-8", "surrogateescape")
                    signature = (len(raw), hashlib.sha256(raw).hexdigest())
                elif entry.isfile():
                    with archive.extractfile(entry) as member:
                        signature = (entry.size, hashlib.file_digest(member, "sha256").hexdigest())
                else:
                    raise ValueError(f"Unsupported tar member {entry.name}")
                if expected.pop(entry.name, None) != signature:
                    raise ValueError(f"Path, size or digest mismatch at {entry.name}")
        if child.wait():
            raise subprocess.CalledProcessError(child.returncode, child.args)
    if expected:
        raise ValueError(f"Archive is missing {next(iter(expected))}")
    print(f"{revision}: matched all {len(rows)} paths, byte lengths and SHA-256 digests")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", help="Git revision named in AUDIT_REVIEW.md")
    parser.add_argument("inventory", type=Path)
    args = parser.parse_args()
    verify(args.ref, args.inventory)
