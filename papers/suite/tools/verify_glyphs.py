"""Check the text layer of all five printed volumes for missing math glyphs."""
from collections import Counter
from pathlib import Path
import argparse


def check_pages(markdown, page_texts, paper):
    signs = Counter({"≤": 0, "≥": 0})
    for page, text in enumerate(page_texts, 1):
        for mark in ("\ufffd", "\ufffe", "\uffff"):
            at = text.find(mark)
            if at >= 0:
                excerpt = text[max(0, at - 24):at + 25].replace("\n", " ")
                raise ValueError(f"{paper} page {page}: U+{ord(mark):04X} in {excerpt!r}")
        signs.update({op: text.count(op) for op in ("≤", "≥")})
    # Typeset TeX commands can add signs to the PDF. Every literal relation
    # in the published Markdown should also survive in the printable edition.
    for op, count in signs.items():
        expected = markdown.count(op)
        if count < expected:
            raise ValueError(f"{paper}: PDF count for {op} is {count}, Markdown contains {expected}")
    return signs


def verify(suite):
    from pypdf import PdfReader

    for number in range(1, 6):
        markdown, = suite.glob(f"E142-P{number}-*.md")
        pages = PdfReader(markdown.with_suffix(".pdf")).pages
        signs = check_pages(markdown.read_text(encoding="utf-8"),
                            (page.extract_text() or "" for page in pages), f"P{number}")
        print(f"P{number}: {len(pages)} pages, U+2264={signs['≤']}, U+2265={signs['≥']}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--suite", type=Path, default=Path(__file__).resolve().parents[1])
    args = parser.parse_args()
    try:
        verify(args.suite)
    except ValueError as error:
        parser.exit(1, f"Printed glyph verification failed: {error}\n")
