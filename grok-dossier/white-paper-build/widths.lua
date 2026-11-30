function Table(t)
  local n = #t.colspecs
  local tot = {}
  for i=1,n do tot[i]=1 end
  local function add(row)
    for i,c in ipairs(row.cells) do
      if i<=n then
        local s = pandoc.utils.stringify(c.contents)
        tot[i] = math.max(tot[i], 0) + #s
      end
    end
  end
  for _,b in ipairs(t.bodies) do for _,r in ipairs(b.body) do add(r) end end
  local w = {}; local sum=0
  for i=1,n do w[i]=math.sqrt(tot[i]); sum=sum+w[i] end
  for i=1,n do
    local x = w[i]/sum
    if x < 0.05 then x = 0.05 end
    t.colspecs[i] = {t.colspecs[i][1], x*0.98}
  end
  return t
end

local function esc(s)
  local map = {['\\']='\\textbackslash{}', ['{']='\\{', ['}']='\\}', ['$']='\\$', ['&']='\\&', ['#']='\\#', ['^']='\\^{}', ['_']='\\_', ['%']='\\%', ['~']='\\textasciitilde{}'}
  local out = {}
  for ch in s:gmatch(utf8.charpattern) do
    local e = map[ch] or ch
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
