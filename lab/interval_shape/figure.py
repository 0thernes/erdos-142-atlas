"""Generate the paper's TeX plot. Only marker positions are rounded."""
from fractions import Fraction
from pathlib import Path

from verify import load_rows


def plot():
    rows = load_rows()
    parts = [r"""% From A334892, A003002. Heinz, Cariboni, OEIS Foundation, CC BY-SA 4.0.
\begingroup\small
\definecolor{below}{RGB}{171,47,20}
\definecolor{inside}{RGB}{0,108,108}
\definecolor{edge}{RGB}{34,54,92}
\centering
\setlength{\unitlength}{1pt}
\begin{picture}(425,218)
\put(0,204){\textbf{Adjacent ratios in the complete rows, $54\le n\le80$}}
\put(0,186){\color{inside}\rule[.4ex]{10pt}{1.7pt} Minimum interior}
\put(131,186){\color{edge}$\bullet$ Top triple}
\put(225,186){\color{below}$\blacktriangledown$ Top failure}
"""]
    for i in range(6):
        y = 16 + 31*i
        parts.append(rf"\put(0,{y}){{\makebox(13,0)[r]{{{i}}}}}")
        shade = ".43" if i == 1 else ".84"
        parts.append(rf"\put(19,{y}){{\color[gray]{{{shade}}}\line(1,0){{393}}}}")
    for n in range(54, 81):
        x = 23 + (n-54)*14.75
        if n % 2 == 0:
            parts.append(rf"\put({x},3){{\makebox(0,0){{{n}}}}}")
        t = rows[n]
        ratios = [Fraction(b*b, a*c) for a,b,c in zip(t, t[1:], t[2:])]
        y1 = 16 + 31*float(min(ratios[:-1]))
        y2 = 16 + 31*float(ratios[-1])
        parts.append(rf"\put({x-5},{y1:.2f}){{\color{{inside}}\rule{{10pt}}{{1.6pt}}}}")
        mark = r"\color{below}$\blacktriangledown$" if ratios[-1] < 1 else r"\color{edge}$\bullet$"
        parts.append(rf"\put({x},{y2:.2f}){{\makebox(0,0){{{mark}}}}}")
    parts.append(r"""\put(420,3){$n$}
\end{picture}\par
\endgroup
""")
    return "\n".join(parts)


if __name__ == "__main__":
    Path(__file__).with_name("figure.tex").write_bytes(plot().encode("ascii"))
