from models import *
from cgu import cong_gen
from collections import Counter
def test(M):
    n=len(M); r=range(n)
    O=[frozenset(M[x]) for x in r]; d=[len(o) for o in O]; k=min(d)
    u=d.index(k); o=list(O[u])
    th=cong_gen(M,[(o[0],x) for x in o[1:]])
    cl={}; 
    for i,c in enumerate(th):
        for x in c: cl[x]=i
    m=len(th)
    Q=[[None]*m for _ in range(m)]
    for x in r:
        for y in r: Q[cl[x]][cl[y]]=cl[M[x][y]]
    dQ=[len(set(row)) for row in Q]
    degconst=all(d[x]==k*dQ[cl[x]] for x in r)
    hq=cl[o[0]]; Hc=[x for x in r if cl[x]==hq]
    meet=Counter(len([y for y in O[w] if cl[y]==j]) for w in Hc for j in range(m))
    meetall=Counter(len([y for y in O[x] if cl[y]==j]) for x in r for j in set(Q[cl[x]]))
    return degconst, dict(meet), dict(meetall), k
ms=[('iso8',m) for m in load(R+'iso8.txt')]+[('tw32',twisted()),('C9xT',product(central(3),T))]+[('m16',m) for m in load(R+'models16_sample.txt')]
print(Counter((nm,str(test(M))) for nm,M in ms))
