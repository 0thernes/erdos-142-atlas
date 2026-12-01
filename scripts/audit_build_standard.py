"""Refresh the atlas Build Standard reports from one scan of the checkout."""

import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from make_repo_checklist import ROOT, publish


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare fresh results without rewriting reports")
    args = parser.parse_args()
    scratch = ROOT / ".tmp"
    scratch.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="checklist-", dir=scratch) as tmp:
        output = Path(tmp) / "results.json"
        subprocess.run(
            ["pwsh", "-NoProfile", "-File", str(ROOT / "scripts" / "Audit-Repo.ps1"),
             "-Path", str(ROOT), "-Quiet", "-Json", str(output)],
            cwd=ROOT, check=True,
        )
        report = json.loads(output.read_text(encoding="utf-8-sig"))

    # A checkout may be cloned into any directory. Publish the declared project name.
    manifest = (ROOT / "repo.yaml").read_text(encoding="utf-8").splitlines()
    repo_name = next(line for line in manifest if line.startswith("name:"))
    report["repo"] = json.loads(repo_name.partition(":")[2].strip())
    publish(report, args.check, include_report=True)


if __name__ == "__main__":
    main()
