"""Assemble the public Pages artifact and check each local document, asset and anchor."""
from __future__ import annotations

import argparse
import hashlib
import json
from html.parser import HTMLParser
from pathlib import Path
from shutil import copy2, copytree, rmtree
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


def check_links(root: Path, source_root: Path | None = None) -> tuple[int, int, int]:
    root = root.resolve()
    if source_root is not None:
        source_root = source_root.resolve()
    docs = {path: Document(path.read_text(encoding="utf-8")) for path in sorted(root.rglob("*.html"))}
    errors = set()
    local_refs = 0
    source_refs = 0
    for page, document in docs.items():
        name = page.relative_to(root).as_posix()
        for ref in document.links:
            url = urlsplit(ref)
            parts = unquote(url.path).split("/")
            if (source_root is not None and url.netloc.lower() == "github.com" and
                parts[1:3] == ["0thernes", "erdos-142-atlas"] and parts[3:4] in (["blob"], ["tree"])
                and parts[4:5] == ["main"]):
                source_refs += 1
                target = source_root.joinpath(*parts[5:]).resolve()
                correct_type = target.is_dir() if parts[3] == "tree" else target.is_file()
                if not target.is_relative_to(source_root) or not correct_type:
                    errors.add(f"{name}: missing repository source: {ref}")
            if url.scheme or url.netloc:
                continue
            local_refs += 1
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
            if fragment and target.suffix == ".html":
                if fragment not in docs[target].ids:
                    errors.add(f"{name}: missing anchor: {ref}")
    if errors:
        raise SystemExit("Pages artifact link check failed:\n" + "\n".join(sorted(errors)))
    return len(docs), local_refs, source_refs


def assemble(root: Path, destination: Path, pages: dict) -> None:
    # The staging directory is a build artifact, not tracked content, so a
    # previous run's pages are removed before the new ones are written: a
    # fresh staging directory cannot retain stale pages. Without this the
    # second run of the build failed on an existing directory.
    if destination.exists():
        rmtree(destination)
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
    suite = root / "atlas-suite"
    if suite.is_dir():
        target = destination / "atlas-suite"
        target.mkdir()
        for name in ("index.html", "machinery.html", "obstruction.html", "isr.html", "triple.html", "ledger.json",
                     "Erdos-142-Super-Atlas.html", "check-super-atlas.py"):
            copy2(suite / name, target / name)
        packet_source = suite / "proof-packets"
        packet_index = packet_source / "index.json"
        if packet_index.is_file():
            packet_target = target / "proof-packets"
            packet_target.mkdir()
            for name in ("index.html", "index.json"):
                copy2(packet_source / name, packet_target / name)
            catalogue = json.loads(packet_index.read_text(encoding="utf-8"))
            for entry in catalogue["packets"]:
                slug = entry["slug"]
                directory = (packet_source / slug).resolve()
                if directory.parent != packet_source.resolve():
                    raise SystemExit("Unsafe proof packet directory")
                manifest = directory / "SHA256SUMS"
                if hashlib.sha256(manifest.read_bytes()).hexdigest() != entry["manifestSha256"]:
                    raise SystemExit("Proof packet manifest differs from public index")
                out = packet_target / slug
                out.mkdir()
                copy2(manifest, out / "SHA256SUMS")
                for line in manifest.read_text(encoding="utf-8").splitlines():
                    digest, name = line.split("  ", 1)
                    source = (directory / name).resolve()
                    if not source.is_relative_to(directory) or not source.is_file():
                        raise SystemExit("Unsafe or missing proof packet path")
                    if hashlib.sha256(source.read_bytes()).hexdigest() != digest:
                        raise SystemExit("Proof packet file hash mismatch")
                    dest = out / name
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    copy2(source, dest)

    (destination / ".nojekyll").touch()
    documents, references, sources = check_links(destination, root.resolve())
    print(f"Checked {documents} HTML documents, {references} local references and "
          f"{sources} current repository source links in {destination}.")


if __name__ == "__main__":
    from build_site import ROOT, build, companion_pages

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, help="a new directory for the validated Pages artifact")
    options = parser.parse_args()
    document, _, _ = build()
    assemble(ROOT, options.destination, {"index.html": document, **companion_pages()})
