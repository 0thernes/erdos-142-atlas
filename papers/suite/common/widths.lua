-- Permit syllable breaks in register labels when a narrow header needs them.
-- TeX prints the original spelling everywhere that the word fits.
local headerBreaks = {
  conjecture="con\\-jec\\-ture", derived="de\\-rived", reported="re\\-port\\-ed",
  speculation="spec\\-u\\-la\\-tion", unverified="un\\-ver\\-i\\-fied",
  concern="con\\-cern", dilemma="di\\-lem\\-ma", problem="prob\\-lem",
  blindspot="blind\\-spot",
}

local function breakHeader(word)
  if headerBreaks[word.text] then return pandoc.RawInline("latex", headerBreaks[word.text]) end
end

-- Let TeX split paths, compound seat names and qualified theorem names in table cells.
-- The break has no printed character. Markdown and the path itself keep their spelling.
local function splitTableToken(word)
  local separators
  if word.text:find("/", 1, true) then
    separators = "()[/]"
  elseif word.text:match("[%a][%w_]*%.[%a][%w_]*") then
    -- A qualified name can occur in a plain-text evidence note as well as in code.
    separators = "()[._]"
  else
    return
  end
  local result, first = {}, 1
  for stop in word.text:gmatch(separators) do
    result[#result+1] = pandoc.Str(word.text:sub(first, stop))
    result[#result+1] = pandoc.RawInline("latex", "\\allowbreak{}")
    first = stop + 1
  end
  if first <= #word.text then result[#result+1] = pandoc.Str(word.text:sub(first)) end
  return result
end

function Table(t)
  local n = #t.colspecs
  local tot = {}; local mw = {}
  for i=1,n do tot[i]=1; mw[i]=1 end
  local function add(row)
    for i,c in ipairs(row.cells) do
      if i<=n then
        local s = pandoc.utils.stringify(c.contents)
        tot[i] = math.max(tot[i], 0) + #s
        for wd in s:gmatch("%S+") do if utf8.len(wd) and utf8.len(wd) > mw[i] then mw[i] = utf8.len(wd) end end
      end
    end
  end
  for _,r in ipairs(t.head.rows) do add(r) end
  for _,b in ipairs(t.bodies) do for _,r in ipairs(b.body) do add(r) end end
  local w = {}; local sum=0
  for i=1,n do w[i]=math.sqrt(tot[i]); sum=sum+w[i] end
  local x = {}; local s2 = 0
  for i=1,n do
    x[i] = w[i]/sum
    if x[i] < 0.05 then x[i] = 0.05 end
    -- keep the longest unbreakable word (paths, ids) on one line where possible
    local mult = (mw[i] <= 8) and 0.0135 or 0.0105
    local need = math.min(mw[i], 28) * mult
    if x[i] < need then x[i] = need end
    s2 = s2 + x[i]
  end
  for i=1,n do t.colspecs[i] = {t.colspecs[i][1], x[i]/s2*0.98} end
  if FORMAT:match('latex') then
    for _,r in ipairs(t.head.rows) do
      for _,cell in ipairs(r.cells) do cell.contents = cell.contents:walk({Str = breakHeader}) end
    end
    return t:walk({Str = splitTableToken})
  end
  return t
end

-- The Latin Modern text fonts omit common mathematical glyphs. Select the
-- document's math font for literal signs in prose, table cells and code.
local symbols = {
  ['≤']='\\leq', ['≥']='\\geq', ['≠']='\\neq',
  ['β']='\\beta', ['θ']='\\theta', ['∈']='\\in', ['ℤ']='\\mathbb{Z}'
}

function Str(s)
  if not FORMAT:match('latex') then return end
  local pieces, start = {}, 1
  for pos, code in utf8.codes(s.text) do
    local c = utf8.char(code)
    if symbols[c] then
      if start < pos then pieces[#pieces+1] = pandoc.Str(s.text:sub(start, pos-1)) end
      pieces[#pieces+1] = pandoc.Math('InlineMath', symbols[c])
      start = pos + #c
    end
  end
  if start == 1 then return end
  if start <= #s.text then pieces[#pieces+1] = pandoc.Str(s.text:sub(start)) end
  return pieces
end

local function esc(s)
  local map = {['\\']='\\textbackslash{}', ['{']='\\{', ['}']='\\}', ['$']='\\$', ['&']='\\&', ['#']='\\#', ['^']='\\^{}', ['_']='\\_', ['%']='\\%', ['~']='\\textasciitilde{}'}
  local out = {}
  for ch in s:gmatch(utf8.charpattern) do
    local e = map[ch] or (symbols[ch] and ('\\ensuremath{' .. symbols[ch] .. '}')) or ch
    if ch=='/' or ch=='_' or ch=='-' or ch=='.' or ch==',' or ch=='*' then e = e .. '\\allowbreak{}' end
    out[#out+1]=e
  end
  return table.concat(out)
end
function Code(c)
  if FORMAT:match('latex') then
    return pandoc.RawInline('latex', '\\texttt{' .. esc(c.text) .. '}')
  end
end

-- Run Table first, so that column widths see the text of code spans
-- before Code turns them into raw LaTeX.
return {{Table = Table}, {Code = Code, Str = Str}}
