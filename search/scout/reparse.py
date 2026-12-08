import re, html, json, sys
s=open(sys.argv[1],encoding='utf-8',errors='replace').read()
s=re.sub(r'<span[^>]*overline[^>]*>(.*?)</span>', lambda m: 'OVL['+re.sub(r'<[^>]+>','',m.group(1))+']', s, flags=re.S|re.I)
s=re.sub(r'<sub>(.*?)</sub>', lambda m: '_{'+m.group(1)+'}', s, flags=re.S|re.I)
s=re.sub(r'<sup>(.*?)</sup>', lambda m: '^{'+m.group(1)+'}', s, flags=re.S|re.I)
s=re.sub(r'<font face="Symbol">(.*?)</font>', lambda m: 'SYM['+m.group(1)+']', s, flags=re.S|re.I)
rows=re.split(r'<tr', s, flags=re.I)
out={}
for i,r in enumerate(rows):
    m=re.search(r"<b>\s*(\d+)\.(?:\s|&nbsp;)*</b>", r, flags=re.I)
    if not m: continue
    num=int(m.group(1))
    cells=re.findall(r'<td[^>]*>(.*?)</td>', r, flags=re.S|re.I)
    txt=[html.unescape(re.sub(r'<[^>]+>','',c)) for c in cells]
    txt=[re.sub(r'\s+',' ',t).strip() for t in txt]
    status=txt[0] if txt else ''
    stmt=txt[2] if len(txt)>2 else ''
    if num not in out: out[num]=(status,stmt)
json.dump(out,open('stmts_ovl.json','w'),ensure_ascii=False,indent=0)
import sys
for k in sys.argv[1:]:
    print(k, out.get(int(k)))
