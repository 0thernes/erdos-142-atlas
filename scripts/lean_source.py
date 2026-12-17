"""Lexical masking for the atlas's Lean source reports.

Positions and newlines match the input. The scanner understands ordinary and
raw strings, nested comments, characters, and holes in common interpolated
strings. Lean can define new syntax and expand macros. Only elaboration,
kernel replay and axiom inspection establish a theorem's proof dependencies.
"""
import re


# Keep the original character offsets to recover exact declaration names,
# including qualified names whose last component contains spaces.
ESCAPED = re.compile(r"«[^»]*»")
NAME = r"(?:«[^»]*»|[^\s«»(){}\[\]:;,])+"
AXIOM = re.compile(
    r"^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*"
    r"(?:(?:private|protected|public|noncomputable|unsafe|nonrec)[ \t]+)*"
    r"axiom(?:\s+|(?=«))(?P<name>" + NAME + r")", re.M
)
SORRY = re.compile(r"(?<![\w'])sorry(?![\w'!?])")
ADMIT = re.compile(r"(?<![\w'])admit(?![\w'!?])")
NATIVE_DECIDE = re.compile(r"(?<![\w'])native_decide(?![\w'!?])")


def keyword_view(masked: str) -> str:
    """Hide words inside escaped identifiers without changing source positions."""
    return ESCAPED.sub(lambda m: re.sub(r"[^«»\r\n]", "_", m[0]), masked)


def axiom_names(masked: str, keywords: str) -> list[str]:
    return [masked[m.start("name"):m.end("name")] for m in AXIOM.finditer(keywords)]


MARK = re.compile(
    r'--|/-|(?P<raw>\br(?P<hashes>#*)")|(?P<interp>\b(?:s!|m!|f!|dbg_trace)\s*"'
    r'|\btrace\[[^\]\n]+\]\s*")|(?P<string>")|(?P<char>\'(?:\\.|[^\\\'\n])\')'
    r'|(?P<ident>«[^»]*»)|[{}]'
)
BLOCK_MARK = re.compile(r"/-|-/")
STRING_MARK = re.compile(r'\\.|["{]', re.DOTALL)
ORDINARY_END = re.compile(r'(?:\\(?:.|\Z)|[^"\\])*(?:"|\Z)', re.DOTALL)


def mask_noncode(text: str) -> str:
    # Copy whole spans. Expanding a large proof into a Python list of
    # individual characters multiplies the peak memory required by the scan.
    result = []
    copied = 0

    def hide(start, end):
        nonlocal copied
        result.append(text[copied:start])
        result.append(re.sub(r"[^\r\n]+", lambda m: " " * (m.end() - m.start()), text[start:end]))
        copied = end

    def block_end(pos):
        depth = 1
        for item in BLOCK_MARK.finditer(text, pos):
            depth += 1 if item[0] == "/-" else -1
            if depth == 0:
                return item.end()
        return len(text)

    def interpolated(start, pos):
        while item := STRING_MARK.search(text, pos):
            pos = item.end()
            if item[0].startswith("\\"):
                continue
            hide(start, pos)
            if item[0] == '"':
                return pos
            pos = scan(pos, braces=1)
            start = pos
        hide(start, len(text))
        return len(text)

    def scan(pos, braces=0):
        while item := MARK.search(text, pos):
            start, pos = item.span()
            if item[0] == "--":
                end = text.find("\n", pos)
                pos = len(text) if end < 0 else end
            elif item[0] == "/-":
                pos = block_end(pos)
            elif item["raw"]:
                closing = '"' + item["hashes"]
                end = text.find(closing, pos)
                pos = len(text) if end < 0 else end + len(closing)
            elif item["interp"]:
                pos = interpolated(start, pos)
                continue
            elif item["string"]:
                pos = ORDINARY_END.match(text, pos).end()
            elif item["ident"]:
                # An escaped identifier can contain literal comment delimiters.
                continue
            elif not item["char"]:
                if braces:
                    braces += 1 if item[0] == "{" else -1
                    if braces == 0:
                        hide(start, pos)
                        return pos
                continue
            hide(start, pos)
        return len(text)

    scan(0)
    if not result:
        return text
    result.append(text[copied:])
    return "".join(result)
