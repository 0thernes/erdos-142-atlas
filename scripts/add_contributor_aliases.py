import json
from pathlib import Path

p = Path("grok-dossier/pages/contributors.json")
d = json.loads(p.read_text(encoding="utf-8", errors="replace"))
for lane in d["lanes"]:
    if lane["name"].startswith("Neon"):
        for a in ("Antigravity Gemini 4", "Antigravity"):
            if a not in lane["also_named"]:
                lane["also_named"].append(a)
    if lane["name"].startswith("OpenCode"):
        for a in ("DeepSeek V4.1 Flash Abliterated", "Abliterated Refuseless Heretic OpenCode Go"):
            if a not in lane["also_named"]:
                lane["also_named"].append(a)
p.write_text(json.dumps(d, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
print("aliases written")
