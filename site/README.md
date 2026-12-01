# Site

This folder is the GitHub Pages site of the Erdős #142 Atlas: <https://0thernes.github.io/erdos-142-atlas/>.

AI-assisted working material, not peer-reviewed. Erdős Problem #142 is open, and nothing here solves it.

## What is published

| URL path | Source in the repository |
|---|---|
| `/` | `site/index.html`, the Erdős #142 Research Dossier |
| `/white-paper/` | the `white-paper/` folder, copied as it is |

The `pages` workflow (`.github/workflows/pages.yml`) assembles these two parts and deploys them. It runs when `site/`, `white-paper/` or `reports/` changes on `main`, and it can be started by hand from the Actions tab. It reports; it never blocks a commit.

## How the front page is built

`site/index.html` is generated. Do not edit it by hand: edit the report, then rebuild.

```bash
python -m pip install -r site/requirements.txt
python site/build_site.py
```

- Source: `reports/Erdős 142 Opus research dossier.md`.
- The build is deterministic. The same report gives a byte-identical page.
- `python site/build_site.py --check` exits with status 1 when the committed page is out of date. The `pages` workflow runs this check and reports the result.
- The build asserts that every table, heading and link of the report reaches the page, so nothing is dropped silently.

## What the builder does to the text

- Turns project-relative file links into links to the file on GitHub.
- Typesets plain-text subscripts and superscripts, such as `r_k` and `(log N)^{1/12}`, outside code.
- Adds the contents rail, the scrolling table boxes and the chart of the exponent window for k = 3.

It changes no number and no claim.
