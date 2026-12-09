from models import *
from collections import Counter
def tightsq(M):
    n=len(M); r=range(n)
    O=[frozenset(M[x]) for x in r]; d=[len(o) for o in O]
    T=[[1 if (y in O[x] and d[x]*d[y]==n) else 0 for y in r] for x in r]
    T2=[[sum(T[x][y]*T[y][z] for y in r) for z in r] for x in r]
    vals=Counter(v for row in T2 for v in row)
    refl=all(T2[x][x]>0 for x in r)
    sym=all((T2[x][z]>0)==(T2[z][x]>0) for x in r for z in r)
    # classes
    cls=Counter(frozenset(z for z in r if T2[x][z]) for x in r)
    sizes=Counter(len(c) for c in cls)
    trans=all(any(True for _ in [0]) for _ in [0])
    k=min(d)
    tout=Counter(sum(T[x]) for x in r)
    return dict(vals=dict(vals), refl=refl, sym=sym, classes=dict(sizes), k=k, tout=dict(tout), partition=sum(len(c) for c in cls)==n)
ms=[('iso8',m) for m in load(R+'iso8.txt')]+[('tw32',twisted()),('C9xT',product(central(3),T))]+[('m16',m) for m in load(R+'models16_sample.txt')]
for name,M in ms: print(name, len(M), tightsq(M))
