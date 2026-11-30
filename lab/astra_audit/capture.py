"""Capture specified local trees, every ordinary byte and directory, plus a pinned Git tree."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
from datetime import datetime, timezone


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git(root, *args, **kw):
    return subprocess.check_output(["git", *args], cwd=root, **kw)


def capture(repo, references, out, revision):
    roots = {"workspace": repo, **references}
    for root in roots.values():
        if out.resolve().is_relative_to(root.resolve()):
            raise ValueError("Use a destination outside the input trees")
    out.mkdir(parents=True, exist_ok=True)
    destination = out / "snapshot.json"
    if destination.exists():
        raise FileExistsError(destination)
    objects = out / "objects"
    objects.mkdir(exist_ok=True)
    files, folders, exceptions = [], [], []
    started = datetime.now(timezone.utc).isoformat()
    commit = git(repo, "rev-parse", "--verify", revision + "^{commit}").decode().strip()

    def save(data):
        digest = sha(data)
        p = objects / digest
        if not p.exists():
            p.write_bytes(data)
        return digest

    def error(exc):
        exceptions.append(str(exc))

    for label, root in roots.items():
        for base, dirs, names in os.walk(root, onerror=error):
            here = Path(base)
            folders.append([label, here.relative_to(root).as_posix()])
            for name in sorted(dirs + names):
                p = here / name
                if p.is_symlink() or p.is_junction():
                    exceptions.append(f"Link: {p} -> {os.readlink(p)}")
                    if name in dirs:
                        dirs.remove(name)
            for name in sorted(names):
                p = here / name
                if p.is_symlink():
                    continue
                try:
                    before = p.stat()
                    data = p.read_bytes()
                    after = p.stat()
                    if (before.st_size, before.st_mtime_ns) != (after.st_size, after.st_mtime_ns):
                        exceptions.append(f"Changed during read: {p}")
                    files.append([label, p.relative_to(root).as_posix(), len(data), save(data)])
                except OSError as exc:
                    error(exc)
    tree = git(repo, "ls-tree", "-rz", commit)
    entries = []
    for item in tree.split(b"\0"):
        if item:
            prefix, path = item.split(b"\t", 1)
            mode, typ, oid = prefix.split()
            if typ != b"blob" or mode == b"120000":
                exceptions.append(f"Special Git entry {item!r}")
            else:
                entries.append((oid, path.decode()))
    ids = sorted({oid for oid, _ in entries})
    from io import BytesIO
    stream = BytesIO(git(repo, "cat-file", "--batch", input=b"\n".join(ids) + b"\n"))
    blobs = {}
    for oid in ids:
        found, kind, n = stream.readline().split()
        assert found == oid and kind == b"blob"
        data = stream.read(int(n))
        assert len(data) == int(n) and stream.read(1) == b"\n"
        blobs[oid] = (len(data), save(data))
    for oid, name in entries:
        files.append(["main", name, *blobs[oid]])
    record = dict(started=started, ended=datetime.now(timezone.utc).isoformat(),
                  commit=commit, roots={k: str(v) for k, v in roots.items()},
                  directories=sorted(folders), files=sorted(files), exceptions=exceptions)
    destination.write_text(json.dumps(record, indent=1, ensure_ascii=False), encoding="utf-8")
    print(commit, len(files), "file entries,", len(folders), "directories;", len(exceptions), "exceptions")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--revision", default="HEAD")
    parser.add_argument("--reference", nargs=2, metavar=("LABEL", "DIRECTORY"), action="append", default=[])
    args = parser.parse_args()
    capture(args.repository.resolve(), {k: Path(v).resolve() for k, v in args.reference},
            args.output, args.revision)
