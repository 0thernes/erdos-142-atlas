"""Check group coverage, source addresses and the optional full finite replay."""
import argparse
from collections import Counter
import csv
import io
import json
from pathlib import Path
import re
import subprocess
from urllib.parse import unquote

from reproduce import check, PIN

HERE = Path(__file__).resolve().parent
AUDIT = "docs/research/interrupted-audit/"
ESCAPE = "3d84b66a678c2cabe984d8d3dd3ed3d53c7589d5"

def require(test, evidence):
    if not test:
        raise ValueError(evidence)

def validate(root, full):
    def git(*args):
        return subprocess.check_output(["git", *args],cwd=root)
    require((HERE/"advances.tsv").read_bytes().replace(b"\r\n",b"\n") ==
            git("show", PIN+":"+AUDIT+"advances.tsv"),"original group mapping differs")
    rows = list(csv.DictReader(io.StringIO((HERE/"advances.tsv").read_text(encoding="utf8")),delimiter="\t"))
    require(len(rows)==len({(r["reader"],r["reader_item"]) for r in rows})==127,"proposals")
    require(Counter(r["saved_plan_selection"] for r in rows)==
            {"deferred":55,"queued":55,"deferred;queued":17},"selection")
    links = Counter()
    for row in rows:
        groups = row["triage_groups"].split(";")
        require(len(set(groups))==len(groups),row)
        links.update(groups)
    require(sum(links.values())==190 and sorted(links)==[f"DA-{i:02}" for i in range(1,67)],"coverage")
    original = set(git("ls-tree","-r","-z","--name-only",PIN).decode().split("\0"))
    proof = AUDIT+"Escape.lean"
    require(git("show",ESCAPE+":"+proof)==(HERE/"Escape.lean").read_bytes().replace(b"\r\n",b"\n"),proof)
    labels = Counter()
    seen = []
    for line in (HERE/"REVIEW.md").read_text(encoding="utf8").splitlines():
        if not line.startswith("| DA-"):
            continue
        group,n,status,reference,decision = (s.strip() for s in line.split("|")[1:-1])
        seen.append(group)
        require(int(n)==links[group] and decision,group)
        labels[status] += 1
        require(status in {"reported","verified","derived","computer-assisted","proof-checked"},status)
        path = unquote(re.fullmatch(r"\[.+?\]\(\.\./\.\./\.\./(.+?)\)",reference).group(1))
        require(path in original or path in [proof,AUDIT+"calc.json"],path)
        require((root/path).is_file() or (path==AUDIT+"calc.json" and (HERE/"calc.json").is_file()),path)
    require(seen==sorted(links),"decision order")
    print("127 proposals, 190 associations, 66 group decisions",dict(labels))
    if full:
        require(check(root)==json.loads((HERE/"calc.json").read_bytes()),"calculation changed")
        print("Finite replay matches calc.json")

if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo",type=Path,default=HERE.parents[2])
    parser.add_argument("--full",action="store_true")
    args = parser.parse_args()
    validate(args.repo,args.full)
