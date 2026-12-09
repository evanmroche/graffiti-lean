from models import *
from collections import Counter
def tq(M):
    n=len(M); r=range(n)
    O=[frozenset(M[x]) for x in r]; d=[len(o) for o in O]; k=min(d)
    Tt=[[y for y in O[x] if d[x]*d[y]==n] for x in r]
    S=[frozenset(z for y in Tt[x] for z in Tt[y]) for x in r]
    # classes: use S-sets as labels (they partition)
    lab={}; cls=[]
    for x in r:
        if S[x] not in lab: lab[S[x]]=len(lab)
    # element -> class containing it
    cof=[None]*n
    for s,i in lab.items():
        for z in s: cof[z]=i
    m=len(lab)
    Q=[[None]*m for _ in range(m)]; ok=True
    for x in r:
        for y in r:
            c=cof[M[x][y]]
            if Q[cof[x]][cof[y]] is None: Q[cof[x]][cof[y]]=c
            elif Q[cof[x]][cof[y]]!=c: ok=False
    if not ok: return dict(cong=False)
    dq=[len(set(row)) for row in Q]
    return dict(cong=True, m=m, k=k, quot1485=is1485(Q), quotk=min(dq), qdeg=sorted(Counter(dq).items()))
ms=[('iso8',m) for m in load(R+'iso8.txt')]+[('tw32',twisted()),('C9xT',product(central(3),T)),('tw32xC4',product(twisted(),central(2)))]+[('m16',m) for m in load(R+'models16_sample.txt')]
seen=Counter()
for name,M in ms: seen[(name,str(tq(M)))]+=1
for k,v in seen.items(): print(v,k)
