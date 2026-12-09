import sys, io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    from cgu import cong_gen
from models import *
from collections import Counter
def test(M):
    n=len(M); r=range(n)
    O=[frozenset(M[x]) for x in r]; d=[len(o) for o in O]; k=min(d)
    u=d.index(k); o=list(O[u])
    th=cong_gen(M,[(o[0],x) for x in o[1:]])
    cl={}
    for i,c in enumerate(th):
        for x in c: cl[x]=i
    m=len(th); Q=[[None]*m for _ in range(m)]
    for x in r:
        for y in r: Q[cl[x]][cl[y]]=cl[M[x][y]]
    bad=0; tot=0
    for a in r:
        for v in O[a]:
            for z in O[v]:
                if Q[cl[a]][cl[z]]==cl[v]:
                    tot+=1
                    if M[a][z]!=v: bad+=1
    res=dict(m=m,k=k,RLbad=bad,RLtot=tot)
    if m==2:
        hq=cl[o[0]]; low=[x for x in r if cl[x]==hq]
        A2=Counter(sum(1 for y in low if y in O[x] and z in O[y]) for x in low for z in low)
        res['A2']=dict(A2)
    return res
ms=[('iso8',m) for m in load(R+'iso8.txt')]+[('tw32',twisted()),('C9xT',product(central(3),T))]+[('m16',m) for m in load(R+'models16_sample.txt')]
print(Counter((nm,str(test(M))) for nm,M in ms))
