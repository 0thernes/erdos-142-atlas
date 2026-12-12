"""Check the audit links, coverage and small arithmetic claims against local git objects.

python verify_audit.py path/to/atlas path/to/frontier-dossier
Use checkouts containing the two revisions named in ROADMAP_08_28.md.
This script performs no fetch, build, proof search or checkout.
"""
import argparse
import csv
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import re
import subprocess


def require(ok, label):
    if not ok:
        raise ValueError(label)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("atlas", type=Path)
    parser.add_argument("dossier", type=Path)
    args = parser.parse_args()
    pins = {
        "atlas": (args.atlas, "330c4caeb50f80bd4de83d88c0cdbae0157d4e8c"),
        "frontier-dossier": (args.dossier, "5ef928d03102b32ad7afb5081fbebd8106317ca0"),
    }

    def git(repo, *argv):
        return subprocess.check_output(
            ["git", "-C", str(pins[repo][0]), *argv], encoding="utf8"
        )

    body = Path(__file__).with_name("ROADMAP_08_28.md").read_text(encoding="utf8")
    rows = re.findall(r"^\| \*\*(\d+)\*\* ([^\n]*)$", body, flags=re.M)
    require([int(n) for n, _ in rows] == list(range(8, 29)), "Check item coverage")
    links = re.compile(r"\]\(([^)\s]+)\)")
    github = r"https://github\.com/0thernes/erdos-142-([^/]+)/(commit|blob)/([0-9a-f]{40})(?:/(.+))?"
    sources = {}
    file_links = set()
    for link in sorted(set(links.findall(body))):
        if link == "https://www.erdosproblems.com/142":
            continue
        m = re.fullmatch(github, link)
        require(m, link)
        repo, mode, sha, path = m.groups()
        require(repo in pins and sha == pins[repo][1], link)
        if mode == "commit":
            require(path is None and git(repo, "cat-file", "-t", sha).strip() == mode, link)
        else:
            require(path and git(repo, "cat-file", "-t", f"{sha}:{path}").strip() == mode, link)
            sources[(repo, path)] = git(repo, "show", f"{sha}:{path}")
            file_links.add(link)
    for n, row in rows:
        evidence, result, remaining, end = row.split("|")
        require(result.strip() and remaining.strip() and not end.strip(), f"Empty item {n}")
        require(file_links.intersection(links.findall(evidence)), f"Missing evidence for item {n}")
    print(f"OK: 21 distinct consecutive items, {len(sources)} distinct pinned files.")
    for repo, (_, sha) in pins.items():
        print(f"{repo} {sha}  {sum(r == repo for r, _ in sources)} files")

    require(F(952, 2475) - F(8, 21) == F(64, 17325), "Item 14 lower bound")
    require(F(7776, 20165) - F(952, 2475) == F(9704, 9981675), "Item 14 gap")
    k = 7
    require(F((k-1)*(k*k-3*k+3), k**3-3*k*k+5*k-2) == F(186, 229), "Item 15")
    print("OK: item 14 strict inequality and residual gap, item 15 specialization.")

    def table(path, delim, size):
        rows = list(csv.reader(sources["atlas", path].splitlines(), delimiter=delim))[1:]
        result = {int(r[0]): tuple(map(F, r[1:6])) for r in rows}
        require(len(result) == len(rows) == size, path)
        for d, (denom, lo, hi, ql, qh) in result.items():
            require((lo/denom, hi/denom) == (ql, qh), f"Ratio at {d}")
            require(ql == qh if d <= 42 else ql < qh, f"Status at {d}")
        return result

    a = table("lab/angle23/doubling.csv", ",", 20)
    b = table("lab/exceptional_cutoffs/ratios.tsv", "\t", 45)
    require(sorted(a) == list(range(26, 46)), "Item 23 range")
    require(sorted(b) == list(range(1, 46)), "Item 25 range")
    require(all(a[d] == b[d] for d in a), "Items 23 and 25 disagree")
    require(min(v[3] for v in b.values()) == b[2][3] == F(2, 3), "Item 25 finite minimum")
    require(all(a[d][3:] == (F(17, 21), F(5, 6)) for d in range(43, 46)), "Enclosures")
    require(a[42][3] - a[43][4] == F(1, 30), "Lower drop")
    require(a[42][4] - a[43][3] == F(2, 35), "Upper drop")
    print("OK: 45 ratio rows, all 20 overlap rows agree, 42 exact and 3 enclosed.")

    for xs, expected in [((0, 1, 2, 6, 12), 25), ((0, 1, 2, 3, 6), 23)]:
        edges = [set((x, y, z)) for x, y, z in combinations(xs, 3) if x+z == 2*y]
        free = [ss for i in range(6) for ss in combinations(xs, i)
                if not any(edge.issubset(ss) for edge in edges)]
        require(len(free) == expected, f"Count on {xs}")
        if expected == 25:
            for q, target in ((F(1, 2), F(50, 49)), (F(1, 3), F(339, 338))):
                prob = sum(q**len(ss) * (1-q)**(5-len(ss)) for ss in free)
                require(prob / (1-q**3)**2 == target, f"Sampling law at {q}")
        else:
            require(len(free) / (32 * F(7, 8)**2) == F(46, 49), "Cover factor")
    print("OK: two five-point hosts, both lower multipliers and the upper factor.")


if __name__ == "__main__":
    main()
