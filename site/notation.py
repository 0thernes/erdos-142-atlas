"""Turn register text into readable HTML mathematics without a math renderer.

Registers store mathematics as ASCII (``beta_4(22) <= 23/55``, ``r_3(N)``, ``(log N)^(1/6)``)
or as short inline TeX (``$\\beta_3(D)$``, ``$s_3(N)\\le4\\sqrt N$``).  The site has no
MathJax, so the raw forms used to reach readers unchanged.  ``notate`` escapes the text and
rewrites only unambiguous patterns; identifiers such as ``GrokStmt.f_subadditive`` or
``r_4_7`` are left alone because a subscript must end at a non-word character.
"""
from __future__ import annotations

import html
import re

_TEX_SPAN = re.compile(r"\$([^$]{1,200})\$")
_TEX_WORDS = [
    (r"\leq", "\u2264"), (r"\geq", "\u2265"), (r"\le", "\u2264"), (r"\ge", "\u2265"),
    (r"\neq", "\u2260"), (r"\to", "\u2192"), (r"\infty", "\u221e"), (r"\cdot", "\u00b7"),
    (r"\beta", "\u03b2"), (r"\alpha", "\u03b1"), (r"\theta", "\u03b8"), (r"\varepsilon", "\u03b5"),
    (r"\eta", "\u03b7"), (r"\log", "log"), (r"\,", "\u2009"), (r"\;", " "), (r"\ ", " "),
]
_END = r"(?![A-Za-z0-9_])"


def _tex(match: re.Match) -> str:
    body = match.group(1)
    for macro, glyph in _TEX_WORDS:
        body = body.replace(macro, glyph)
    body = re.sub(r"\\sqrt\s*\{([^{}]+)\}", "\u221a(\\1)", body)
    body = re.sub(r"\\sqrt\s*", "\u221a", body)
    return body


def notate(text: str) -> str:
    parts = re.split(r"(`[^`]+`)", text)
    out = []
    for part in parts:
        if part.startswith("`") and part.endswith("`") and len(part) >= 2:
            out.append("<code>%s</code>" % html.escape(part[1:-1], quote=True))
        else:
            out.append(_notate_prose(part))
    return "".join(out)


def _notate_prose(text: str) -> str:
    """Escape ``text`` and typeset its plain or inline-TeX mathematics as HTML."""
    s = html.escape(text or "", quote=True)
    s = _TEX_SPAN.sub(_tex, s)
    s = s.replace("&lt;=", "\u2264").replace("&gt;=", "\u2265").replace("!=", "\u2260")
    s = s.replace("-&gt;", "\u2192")
    s = re.sub(r"\bsqrt\(", "\u221a(", s)
    s = re.sub(r"\bloglog\b", "log log", s)
    s = re.sub(r"\b(beta|alpha|theta)(?=[_(\[])", lambda m: {"beta": "\u03b2", "alpha": "\u03b1",
                                                         "theta": "\u03b8"}[m.group(1)], s)
    s = re.sub(r"(?<![A-Za-z0-9_.])Z_(\d+)xZ_(\d+)" + _END, "\u2124<sub>\\1</sub>\u00d7\u2124<sub>\\2</sub>", s)
    s = re.sub(r"_\{([^{}]{1,30})\}", r"<sub>\1</sub>", s)
    s = re.sub(r"(?<![A-Za-z0-9_.])(SA|cap|log)_([0-9krt]+)" + _END, r"\1<sub>\2</sub>", s)
    s = re.sub(r"(?<![A-Za-z0-9_.])(U)_(full)" + _END, r"\1<sub>\2</sub>", s)
    s = re.sub(r"(?<![A-Za-z0-9_.])(M)_(MF|BF)" + _END, r"\1<sub>\2</sub>", s)
    s = re.sub(r"(?<![A-Za-z0-9_.])(A)_(AF|EF)" + _END, r"\1<sub>\2</sub>", s)
    s = re.sub(r"(?<![A-Za-z0-9_.\u2124])([A-Za-z\u03b1-\u03c9\u2124])_([0-9]+|[A-Za-z])" + _END, r"\1<sub>\2</sub>", s)
    s = re.sub(r"\^\{([^{}]{1,80})\}", r"<sup>\1</sup>", s)
    s = re.sub(r"\^\(([^()]{1,30})\)", r"<sup>\1</sup>", s)
    s = re.sub(r"\^(full|[0-9]+|[a-zA-Z]|\+)" + _END, r"<sup>\1</sup>", s)
    return s
