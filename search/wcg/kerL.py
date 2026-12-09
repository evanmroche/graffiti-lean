from models import *
from collections import Counter
def parts(M):
    n=len(M); r=range(n)
    O=[frozenset(M[x]) for x in r]; d=[len(o) for o in O]
    Tt=[[y for y in O[x] if d[x]*d[y]==n] for x in r]
    S=[frozenset(z for y in Tt[x] for z in Tt[y]) for x in r]
    cls={}
    for x in r:
        for z in S[x]: cls[z]=S[x]
    tight=frozenset(cls[x] for x in r)
    def kern(f):
        g={}
        for x in r: g.setdefault(f(x),set()).add(x)
        return frozenset(frozenset(v) for v in g.values())
    kL=kern(lambda x: tuple(M[M[x][a]][b] for a in r for b in r))
    kR=kern(lambda x: tuple(M[b][M[a][x]] for a in r for b in r))
    kLR=kern(lambda x: tuple(M[M[x][a]][b] for a in r for b in r)+tuple(M[b][M[a][x]] for a in r for b in r))
    return tight==kL, tight==kR, tight==kLR, len(tight), len(kL), len(kR)
ms=[('iso8',m) for m in load(R+'iso8.txt')]+[('tw32',twisted()),('C9xT',product(central(3),T))]+[('m16',m) for m in load(R+'models16_sample.txt')]
print(Counter((nm,parts(M)) for nm,M in ms))
