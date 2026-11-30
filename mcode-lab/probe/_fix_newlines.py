"""One-off: force LF-only writes (no Windows newline translation) in the probe scripts."""
import pathlib

ROOT = pathlib.Path(__file__).resolve().parent


def add_newline(text: str) -> tuple[str, int]:
    out = []
    i = 0
    changed = 0
    while True:
        j = text.find(".write_text(", i, newline="\n")
        if j < 0:
            out.append(text[i:])
            break
        k = j + len(".write_text(", newline="\n")
        depth = 1
        while depth:
            ch = text[k]
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
            k += 1
        call = text[j:k]
        if "newline=" in call:
            out.append(text[i:k])
            i = k
            continue
        out.append(text[i:k - 1])
        out.append(', newline="' + chr(92) + 'n")')
        changed += 1
        i = k
    return "".join(out), changed


for path in sorted(ROOT.glob("*.py")):
    body = path.read_text(encoding="utf-8")
    new_body, n = add_newline(body)
    if n:
        path.write_text(new_body, encoding="utf-8", newline="")
        print(f"  {path.name}: {n} write_text call(s) forced to LF")
print("done")
