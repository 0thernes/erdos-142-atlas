-- SPDX-License-Identifier: Apache-2.0
-- Turn "**Theorem 5.3 (title).** text" paragraphs into amsthm environments carrying the paper's own
-- number (so numbers in the text stay valid), with \label{st:5.3}; turn "*Proof.* ... $\square$"
-- paragraphs into amsthm proof environments. LaTeX output only.
local KINDS = {Theorem="eplain", Lemma="eplain", Proposition="eplain", Corollary="eplain",
  Conjecture="eplain", Definition="edefn", Remark="eremark", Example="eremark"}

local function latex(inls)
  return pandoc.write(pandoc.Pandoc({pandoc.Plain(inls)}), "latex"):gsub("%s+$", "")
end

local function strip_trailing_square(inls)
  local n = #inls
  while n > 0 and (inls[n].t == "Space" or inls[n].t == "SoftBreak") do inls:remove(n); n = n - 1 end
  if n > 0 and inls[n].t == "Math" and inls[n].text:match("^%s*\\square%s*$") then
    inls:remove(n); n = n - 1
    while n > 0 and (inls[n].t == "Space" or inls[n].t == "SoftBreak") do inls:remove(n); n = n - 1 end
    return true
  end
  return false
end

function Para(p)
  if not FORMAT:match("latex") then return nil end
  local first = p.content[1]
  if first and first.t == "Strong" then
    local s = pandoc.utils.stringify(first)
    local kind, num = s:match("^(%a+) (%d+%.%d+)")
    if kind and KINDS[kind] then
      -- optional title in parentheses inside the Strong
      local inner = first.content
      local title = pandoc.List()
      local txt = latex(inner)
      local t = txt:match("^%a+ %d+%.%d+%s*%((.*)%)%.?$")
      local rest = pandoc.List(p.content); rest:remove(1)
      while #rest > 0 and rest[1].t == "Space" do rest:remove(1) end
      local env = KINDS[kind]
      local head = "\\def\\gname{" .. kind .. " " .. num .. "}\\begin{" .. env .. "}" ..
        (t and ("[" .. t .. "]") or "") .. "\\label{st:" .. num .. "}"
      return {pandoc.RawBlock("latex", head), pandoc.Para(rest), pandoc.RawBlock("latex", "\\end{" .. env .. "}")}
    end
  end
  if first and first.t == "Emph" and pandoc.utils.stringify(first) == "Proof." then
    local rest = pandoc.List(p.content); rest:remove(1)
    while #rest > 0 and rest[1].t == "Space" do rest:remove(1) end
    if strip_trailing_square(rest) then
      -- one block, so the QED box ends the last line instead of standing alone
      return pandoc.RawBlock("latex", "\\begin{proof}\n" .. latex(rest) .. "\n\\end{proof}")
    end
  end
  return nil
end
