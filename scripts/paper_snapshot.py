"""Materialize the white paper's research inputs from reachable Git blobs."""
import io
import json
import os
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
import re
import subprocess
import tempfile


SOURCE_LIST = "scripts/white_paper_sources.json"
BASE_INPUTS = {"ATLAS.md", "VERSION", "CITATION.cff", "LICENSE", "NOTICE",
               "FINDINGS.tsv", "BOUND_ZOO.csv", "white-paper/README.md", "docs/research/ATLAS_ABSTRACT.md",
               "scripts/build_white_paper.py", "scripts/finalize_white_paper.py", "scripts/paper_snapshot.py",
               "requirements.lock", SOURCE_LIST}


@dataclass
class PaperSnapshot:
    commit: str
    root: Path
    inputs: list[str]
    paths: dict[str, str]

    def drift(self, checkout):
        changed = []
        for name in self.inputs:
            live = checkout / name
            if not live.is_file() or live.read_bytes().replace(b"\r\n", b"\n") != (
                    self.root / name).read_bytes().replace(b"\r\n", b"\n"):
                changed.append(name)
        return changed


@contextmanager
def paper_snapshot(checkout, ref, *, recorded=False):
    """A stored pin must name a full commit, reachable from HEAD or a local ref."""
    if recorded and not (isinstance(ref, str) and re.fullmatch(r"[0-9a-f]{40}|[0-9a-f]{64}", ref)):
        raise ValueError(f"Invalid recorded paper source commit: {ref!r}")
    env = os.environ.copy()
    for key in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE"):
        env.pop(key, None)

    def git(*args, data=None, check=True):
        return subprocess.run(["git", "-C", str(checkout), *args], input=data, capture_output=True,
                              env=env, check=check)

    result = git("rev-parse", "--verify", "--end-of-options", ref + "^{commit}", check=False)
    if result.returncode:
        raise ValueError(f"Paper source commit cannot be resolved in this clone: {ref}")
    commit = result.stdout.decode().strip()
    if recorded and commit != ref:
        raise ValueError(f"Paper pin is not a commit object: {ref}")
    if git("merge-base", "--is-ancestor", commit, "HEAD", check=False).returncode:
        if not git("for-each-ref", "--contains=" + commit, "--count=1", "--format=%(refname)").stdout.strip():
            raise ValueError(f"Paper source commit is unreachable from Git refs: {commit}")

    paths, blobs = {}, {}
    for item in git("ls-tree", "-rz", "-t", commit).stdout.split(b"\0"):
        if not item:
            continue
        info, path = item.split(b"\t", 1)
        mode, kind, oid = info.split()
        name = path.decode("utf-8")
        paths[name] = kind.decode()
        if mode in (b"100644", b"100755"):
            blobs[name] = oid
    sources = json.loads(git("cat-file", "blob", commit + ":" + SOURCE_LIST).stdout)
    inputs = sorted(BASE_INPUTS.union(s[0] for s in sources))
    for name in inputs:
        if name not in blobs or PurePosixPath(name).is_absolute() or ".." in PurePosixPath(name).parts:
            raise ValueError(f"Missing regular publication input in {commit}: {name}")
    oids = sorted({blobs[name] for name in inputs})
    stream = io.BytesIO(git("cat-file", "--batch", data=b"\n".join(oids) + b"\n").stdout)
    data = {}
    for oid in oids:
        actual, kind, size = stream.readline().split()
        content = stream.read(int(size))
        if actual != oid or kind != b"blob" or len(content) != int(size) or stream.read(1) != b"\n":
            raise ValueError(f"Malformed Git blob response for {oid!r}")
        data[oid] = content
    with tempfile.TemporaryDirectory(prefix="erdos142-paper-source-") as scratch:
        root = Path(scratch)
        for name in inputs:
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data[blobs[name]])
        yield PaperSnapshot(commit, root, inputs, paths)
