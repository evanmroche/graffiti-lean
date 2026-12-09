from models import *
from collections import Counter
seen=Counter(); out=Counter()
for name,M in allmodels():
    seen[name]+=1
    if seen[name]>60 or len(M)>40: continue
    n=len(M); r=range(n)
    d=[len(set(M[x])) for x in r]; k=min(d)
    K=[x for x in r if d[x]==k]
    Z=[frozenset(t for t in r if d[x]*d[M[x][t]]==n) for x in r]
    cls={}
    for x in r: cls.setdefault(Z[x],[]).append(x)
    for u in K[:2]:
        w=M[u][u]
        st=lambda a,b: M[M[w][a]][M[b][w]]
        res=[]
        for C in cls.values():
            closed=all(st(a,b) in C for a in C for b in C)
            rect=all(st(st(a,b),c)==st(a,c) and st(a,st(b,c))==st(a,c) for a in C for b in C for c in C)
            rows=len({frozenset(st(a,b) for b in C) for a in C}); cols=len({frozenset(st(a,b) for a in C) for b in C})
            res.append((closed,rect,rows,cols,len(C)))
        out[(name,tuple(sorted(Counter(res).items())))]+=1
for kk,v in sorted(out.items()): print(v,kk)
