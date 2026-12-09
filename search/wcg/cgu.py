from models import *
from collections import Counter
def cong_gen(M, pairs):
    n=len(M); p=list(range(n))
    def f(x):
        while p[x]!=x: p[x]=p[p[x]]; x=p[x]
        return x
    def un(a,b):
        a,b=f(a),f(b)
        if a!=b: p[a]=b; return True
        return False
    for a,b in pairs: un(a,b)
    ch=True
    while ch:
        ch=False
        cls={}
        for x in range(n): cls.setdefault(f(x),[]).append(x)
        for c in cls.values():
            for x in c[1:]:
                for z in range(n):
                    if un(M[c[0]][z],M[x][z]): ch=True
                    if un(M[z][c[0]],M[z][x]): ch=True
    cls={}
    for x in range(n): cls.setdefault(f(x),[]).append(x)
    return frozenset(frozenset(c) for c in cls.values())
def test(M):
    n=len(M); r=range(n)
    O=[frozenset(M[x]) for x in r]; d=[len(o) for o in O]; k=min(d)
    Tt=[[y for y in O[x] if d[x]*d[y]==n] for x in r]
    S=[frozenset(z for y in Tt[x] for z in Tt[y]) for x in r]
    tight=frozenset(S)
    res=set()
    for u in r:
        if d[u]!=k: continue
        o=list(O[u]); th=cong_gen(M,[(o[0],x) for x in o[1:]])
        res.add((th==tight, tuple(sorted(Counter(len(c) for c in th).items()))))
    # all principal congruences uniform?
    uni=all(len(set(len(c) for c in cong_gen(M,[(0,b)])))==1 for b in range(1,n))
    return k, tuple(sorted(res)), uni
ms=[('iso8',m) for m in load(R+'iso8.txt')]+[('tw32',twisted()),('C9xT',product(central(3),T))]+[('m16',m) for m in load(R+'models16_sample.txt')]
print(Counter((nm,test(M)) for nm,M in ms))
