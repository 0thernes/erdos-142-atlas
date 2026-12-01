# SPDX-License-Identifier: Apache-2.0
import json,urllib.request,urllib.parse,re,time,sys
ARX=["2302.05537","2309.02353","2302.07211","2007.03528","2603.27045","2406.12290","1705.01703","2402.17995","0811.3057","0907.2831","2401.06283","1405.5800","2606.04016","2605.13171"]
DOI=["10.1073/pnas.32.12.331","10.1073/pnas.28.12.561","10.4064/aa-27-1-199-245","10.1112/jlms/s1-28.1.104","10.4007/annals.2011.174.1.20","10.1137/0403036","10.1137/S1052623400366802","10.4064/aa-34-1-81-90","10.37236/546","10.1109/FOCS57990.2023.00059","10.2140/ent.2023.2.15","10.1112/S0025579317000316","10.1016/j.jcta.2025.106061","10.1137/040609574","10.1017/S0080454100017726","10.1112/jlms/jdw010"]
out={}
import html
for a in ARX:
    try:
        r=urllib.request.Request("https://arxiv.org/abs/"+a,headers={"User-Agent":"Mozilla/5.0 erdos142-refcheck"})
        x=urllib.request.urlopen(r,timeout=60).read().decode()
        t=html.unescape(re.search(r'<meta name="citation_title" content="([^"]*)"',x).group(1))
        au=[html.unescape(z) for z in re.findall(r'<meta name="citation_author" content="([^"]*)"',x)]
        pub=re.search(r'<meta name="citation_date" content="([^"]*)"',x).group(1)
        out["arXiv:"+a]={"title":t,"authors":au,"published":pub}
    except Exception as ex: out["arXiv:"+a]={"error":str(ex)}
    time.sleep(1)
for d in DOI:
    try:
        j=json.load(urllib.request.urlopen("https://api.crossref.org/works/"+urllib.parse.quote(d),timeout=60))["message"]
        out["doi:"+d]={"title":(j.get("title") or [""])[0],"authors":[(a.get("given","")+" "+a.get("family","")).strip() for a in j.get("author",[])],"container":(j.get("container-title") or [""])[0],"year":(j.get("issued",{}).get("date-parts",[[None]])[0][0]),"volume":j.get("volume"),"page":j.get("page"),"update-to":j.get("update-to"),"relation":list(j.get("relation",{}).keys())}
    except Exception as ex: out["doi:"+d]={"error":str(ex)}
    time.sleep(0.5)
json.dump(out,open("refs_verified.json","w"),indent=1,ensure_ascii=False)
for k,v in out.items(): print(k,"|",v.get("title",v.get("error")),"|",", ".join(v.get("authors",[])[:5]),"|",v.get("published",v.get("year")),v.get("container",""),v.get("volume",""),v.get("page",""))
