"""Replay the original and vendored PowerShell checkers against one clean main checkout."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile


def git(repo, *args):
    return subprocess.check_output(["git", *args], cwd=repo).decode("utf-8").strip()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replay(repo, script, output):
    rules = script.with_name("audit-checks.tsv")
    definitions = {
        line.split("\t", 1)[0]: line
        for line in rules.read_text(encoding="utf-8-sig").splitlines()
        if line and not line.startswith("#")
    }
    subprocess.run(["pwsh", "-NoProfile", "-File", str(script), "-Path", ".",
                    "-Json", str(output), "-Quiet"], cwd=repo, check=True)
    report = json.loads(output.read_text(encoding="utf-8-sig"))
    items = report["items"]
    counts = Counter(row["result"] for row in items)
    if ([row["id"] for row in items] != list(definitions)
            or dict(+Counter(report["counts"])) != counts):
        raise ValueError(f"Rule identities or tallies disagree in {script}")
    return definitions, {"script_sha256": digest(script), "rules_sha256": digest(rules),
                         "score": report["score"], "counts": report["counts"],
                         "placeholder_files": report["placeholder_files"], "items": items,
                         "standard_version": report["standard_version"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True, help="clean full-history checkout on main")
    parser.add_argument("--external-script", type=Path, required=True,
                        help="original Audit-Repo.ps1, adjacent to its audit-checks.tsv")
    parser.add_argument("--output", type=Path, required=True, help="receipt path outside the audited tree")
    args = parser.parse_args()
    repo, external_script, output = (p.resolve() for p in (args.repo, args.external_script, args.output))
    if output.is_relative_to(repo):
        parser.error("Choose an output path outside the audited checkout")
    if git(repo, "branch", "--show-current") != "main" or git(repo, "status", "--porcelain"):
        parser.error("A clean checkout on main is required")
    revision = git(repo, "rev-parse", "HEAD")
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        external_rules, external = replay(repo, external_script, Path(tmp) / "external.json")
        local_rules, local = replay(repo, repo / "scripts/Audit-Repo.ps1", Path(tmp) / "vendored.json")
        if git(repo, "rev-parse", "HEAD") != revision or git(repo, "status", "--porcelain"):
            raise RuntimeError("The audited checkout changed during the replay")
        if external_rules.keys() != local_rules.keys():
            raise ValueError("The checkers evaluated different item sets")
        local_rows = {row["id"]: row for row in local["items"]}
        receipt = {
            "git_commit": revision, "git_branch": "main", "clean_before_and_after": True,
            "powershell": subprocess.check_output(["pwsh", "-NoProfile", "-Command",
                                                   "$PSVersionTable.PSVersion.ToString()"], text=True).strip(),
            "external": external, "vendored": local,
            "rule_differences": {k: {"external": row, "vendored": local_rules[k]}
                                 for k, row in external_rules.items() if row != local_rules[k]},
            "outcome_differences": [row["id"] for row in external["items"]
                                    if row["result"] != local_rows[row["id"]]["result"]],
        }
        staged = Path(tmp) / "receipt.json"
        staged.write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n",
                          encoding="utf-8", newline="\n")
        staged.replace(output)
    print(f"{revision[:12]} external {external['counts']} vendored {local['counts']}")


if __name__ == "__main__":
    main()
