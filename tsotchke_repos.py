import json
import urllib.request

def get(url):
    req = urllib.request.Request(url, headers={"User-Agent": "atlas"})
    return json.load(urllib.request.urlopen(req))

for label, url in [
    ("personal", "https://api.github.com/users/tsotchke/repos?per_page=100&sort=updated"),
    ("corporate", "https://api.github.com/orgs/Tsotchke-Corporation/repos?per_page=100&sort=updated"),
]:
    repos = get(url)
    print(f"=== {label}: {len(repos)} repos ===")
    for r in repos:
        desc = (r.get("description") or "").replace("\n", " ")[:120]
        print(f"{r['name']}\t{r.get('language')}\t{r['stargazers_count']}\t{desc}")
