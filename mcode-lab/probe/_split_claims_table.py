"""Split the 11-row claims tabularx into two float tables (C1-C6, C7-C11)."""
import pathlib
import re
import sys

NL = chr(10)
BS = chr(92)
ROW_END = BS + BS
PATH = pathlib.Path(r"Z:\unsolved-problems-mega-atlas") / "paper" / "main.tex"
text = PATH.read_text(encoding="utf-8")

start = text.index(BS + "begin{table}[t]")
end = text.index(BS + "end{table}", start) + len(BS + "end{table}")
block = text[start:end]

rows = [line for line in block.splitlines() if re.match(r"^C\d+ & ", line)]
ids = [re.match(r"^(C\d+) & ", row).group(1) for row in rows]
print("rows found:", ids)
if len(rows) != 11:
    print("unexpected row count")
    sys.exit(1)

first, second = rows[:6], rows[6:]

HEAD = (
    BS + "begin{table}[t]" + NL
    + BS + "centering" + NL
    + BS + "caption{%s}" + NL
    + BS + "label{%s}" + NL
    + BS + "scriptsize" + NL
    + BS + "renewcommand{" + BS + "arraystretch}{1.14}" + NL
    + BS + "begin{tabularx}{" + BS + "textwidth}{@{}P{0.55cm}P{1.95cm}YP{2.95cm}P{2.55cm}@{}}" + NL
    + BS + "toprule" + NL
    + BS + "textbf{ID} & " + BS + "textbf{Tier} & " + BS + "textbf{Exact Claim Statement} & "
    + BS + "textbf{Primary Artifact} & " + BS + "textbf{Refutation Condition} " + ROW_END + NL
    + BS + "midrule" + NL
)
CAP_A = ("Numbered Claims Ledger, first half (C1--C6) (1-to-1 parity with " + BS + "code{CLAIMS.md}) "
         "separating kernel-checked software-model invariants from program-audited dataset "
         "properties and registry indices.")
CAP_B = ("Numbered Claims Ledger, second half (C7--C11) (1-to-1 parity with " + BS + "code{CLAIMS.md}) "
         "covering the Track~B finite probes, the compiled paper, editorial rubric disclosure, "
         "the open-parent guarantee, and the certified bounded-difference local-density probe.")

TAIL = NL + BS + "bottomrule" + NL + BS + "end{tabularx}" + NL + BS + "end{table}"
block_a = (HEAD % (CAP_A, "tab:claims")) + NL.join(first) + TAIL
block_b = (HEAD % (CAP_B, "tab:claimsB")) + NL.join(second) + TAIL

text = text[:start] + block_a + NL + NL + block_b + text[end:]

old_ref = "Table~" + BS + "ref{tab:claims}; exact 1-to-1 parity with " + BS + "code{CLAIMS.md}"
new_ref = ("Tables~" + BS + "ref{tab:claims} and~" + BS + "ref{tab:claimsB}; exact 1-to-1 parity with "
           + BS + "code{CLAIMS.md}")
if old_ref not in text:
    print("reference sentence not found")
    sys.exit(1)
text = text.replace(old_ref, new_ref)

PATH.write_text(text, encoding="utf-8", newline="")
print("claims table split into tab:claims (C1-C6) and tab:claimsB (C7-C11)")
