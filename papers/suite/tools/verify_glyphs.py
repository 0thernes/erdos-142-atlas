"""Check the printed volumes for missing math glyphs and misplaced PDF text."""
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


def check_rectangle(rectangle, bounds, paper, page):
    left, bottom, right, top = bounds
    x0, y0, x1, y1 = rectangle
    # PDF points. Permit a one-point rounding or font-bearing discrepancy.
    if not (left - 1 <= x0 <= x1 <= right + 1 and bottom - 1 <= y0 <= y1 <= top + 1):
        raise ValueError(f"{paper} page {page}: extracted text rectangle {rectangle} outside {bounds}")


def verify_geometry(path):
    import pypdfium2 as pdfium

    rectangles = 0
    with pdfium.PdfDocument(path) as document:
        for page_index in range(len(document)):
            page = document[page_index]
            try:
                bounds = page.get_bbox()
                text = page.get_textpage()
                try:
                    count = text.count_rects()
                    for index in range(count):
                        check_rectangle(text.get_rect(index), bounds, path.name, page_index + 1)
                    rectangles += count
                finally:
                    text.close()
            finally:
                page.close()
    return rectangles


def verify(suite):
    from pypdf import PdfReader

    for number in range(1, 6):
        markdown, = suite.glob(f"E142-P{number}-*.md")
        path = markdown.with_suffix(".pdf")
        pages = PdfReader(path).pages
        signs = check_pages(markdown.read_text(encoding="utf-8"),
                            (page.extract_text() or "" for page in pages), f"P{number}")
        rectangles = verify_geometry(path)
        print(f"P{number}: {len(pages)} pages, U+2264={signs['≤']}, U+2265={signs['≥']}, "
              f"{rectangles} text rectangles within the page bounds")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--suite", type=Path, default=Path(__file__).resolve().parents[1])
    args = parser.parse_args()
    try:
        verify(args.suite)
    except ValueError as error:
        parser.exit(1, f"Printed glyph verification failed: {error}\n")
