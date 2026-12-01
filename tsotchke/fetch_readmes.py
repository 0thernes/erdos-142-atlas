# SPDX-License-Identifier: Apache-2.0
import json
import re
import urllib.error
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "tsotchke" / "readmes"
OUT.mkdir(parents=True, exist_ok=True)

def get(url, accept="application/vnd.github.raw"):
    req = urllib.request.Request(url, headers={"User-Agent": "atlas", "Accept": accept})
    return urllib.request.urlopen(req).read()

repos = []
for owner in ("tsotchke", "Tsotchke-Corporation"):
    data = json.loads(get(f"https://api.github.com/users/{owner}/repos?per_page=100&sort=updated", "application/vnd.github+json"))
    if isinstance(data, dict):
        data = [data]
    for r in data:
        repos.append((owner, r["name"], r.get("description") or "", r.get("language") or "", r["stargazers_count"], r["html_url"]))

rows = []
for owner, name, desc, lang, stars, html in repos:
    try:
        readme = get(f"https://api.github.com/repos/{owner}/{name}/readme").decode("utf-8", "replace")
    except urllib.error.HTTPError as e:
        readme = f"<!-- README fetch failed: {e.code} -->\n"
    (OUT / f"{owner}__{name}.md").write_text(readme, encoding="utf-8")
    first = next((ln.strip("# ").strip() for ln in readme.splitlines() if ln.strip() and not ln.startswith("<!--")), "")
    rows.append((owner, name, lang, stars, desc, first[:160], len(readme), html))

with (ROOT / "tsotchke" / "REPOS.tsv").open("w", encoding="utf-8", newline="") as f:
    f.write("owner\trepo\tlanguage\tstars\tdescription\treadme_first_line\treadme_bytes\turl\n")
    for r in rows:
        f.write("\t".join(str(x).replace("\t", " ") for x in r) + "\n")

print(f"{len(rows)} repos, {sum(r[6] for r in rows):,} README bytes")
for r in rows:
    print(f"{r[0]}/{r[1]}\t{r[2]}\t{r[3]}\t{r[4][:80]}\t{r[5][:80]}")
