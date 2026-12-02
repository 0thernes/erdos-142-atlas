from pathlib import Path

p = Path("README.md")
p.write_text(p.read_text(encoding="utf-8").replace("v0.10.0", "v0.11.0"), encoding="utf-8")

p = Path("MEGA_REPORT.md")
t = p.read_text(encoding="utf-8")
t = t.replace("Edition 0.3.6.", "Edition 0.4.0 (v0.11.0 release).")
t = t.replace("2026-12-01 (second pass, Manila).", "2026-12-02 (v0.11.0 release).")
t = t.replace("495 findings / 115 bounds", "611 findings / 144 bounds")
t = t.replace("495-row", "611-row").replace("115-row", "144-row")
t = t.replace(
    "**Problem:** Erdos #142",
    "**Release:** `v0.11.0` — core Lean `r_3(0..48)`, LRAT/RUP soundness, Roth-escape and `cap_3` certificates, multi-AI dossier refresh. **Problem:** Erdos #142",
    1,
)
p.write_text(t, encoding="utf-8")
print("README/MEGA updated")
