"""Assemble the exact Pages artifact and check links emitted by the dossier builder."""
from html.parser import HTMLParser
from pathlib import Path
from shutil import copy2, copytree
from urllib.parse import unquote, urlsplit


class Document(HTMLParser):
    def __init__(self, markup: str):
        super().__init__(convert_charrefs=True)
        self.ids = set()
        self.links = []
        self.feed(markup)
        self.close()

    def handle_starttag(self, tag, attrs):
        values = dict(attrs)
        if "id" in values:
            self.ids.add(values["id"])
        if tag == "a" and "name" in values:
            self.ids.add(values["name"])
        self.links.extend(value for key, value in attrs if key in {"href", "src"} and value)


def check_links(root: Path, repo: Path | None = None) -> None:
    root = root.resolve()
    docs = {page: Document(page.read_text(encoding="utf-8")) for page in root.rglob("*.html")}
    repository_prefix = "/0thernes/erdos-142-atlas/"
    errors = set()
    for page, doc in docs.items():
        name = page.relative_to(root).as_posix()
        for ref in doc.links:
            url = urlsplit(ref)
            if url.scheme or url.netloc:
                if repo is not None and url.hostname == "github.com":
                    for kind in ("tree", "blob"):
                        prefix = repository_prefix + kind + "/main/"
                        if url.path.startswith(prefix):
                            path = repo / unquote(url.path[len(prefix):])
                            if not (path.is_dir() if kind == "tree" else path.is_file()):
                                errors.add(f"{name}: missing repository {kind}: {ref}")
                continue
            local = unquote(url.path)
            if local.startswith("/"):
                errors.add(f"{name}: Pages project links must be relative: {ref}")
                continue
            target = (page.parent / local).resolve() if local else page
            if not target.is_relative_to(root):
                errors.add(f"{name}: outside artifact: {ref}")
                continue
            if target.is_dir():
                target = target / "index.html"
            if not target.is_file():
                errors.add(f"{name}: missing deployed file: {ref}")
                continue
            fragment = unquote(url.fragment)
            if fragment and target in docs and fragment not in docs[target].ids:
                errors.add(f"{name}: missing anchor: {ref}")
    if errors:
        raise SystemExit("Pages artifact link check failed:\n" + "\n".join(sorted(errors)))


def assemble(root: Path, destination: Path, pages: dict) -> None:
    # No recursive deletion. A fresh staging directory cannot retain stale pages.
    destination.mkdir(parents=True)
    for name, markup in pages.items():
        (destination / name).write_bytes(markup.encode("utf-8"))
    for folder, glob, inputs in (
        ("papers", "E142-P*.pdf", root / "papers" / "suite"),
        ("figures", "fig_*.png", root / "papers" / "suite" / "figures"),
    ):
        assets = sorted(inputs.glob(glob))
        if not assets:
            raise SystemExit(f"No {folder} assets matched {glob}")
        (destination / folder).mkdir()
        for asset in assets:
            copy2(asset, destination / folder / asset.name)
    copytree(root / "white-paper", destination / "white-paper")
    (destination / ".nojekyll").touch()
    check_links(destination, root)
