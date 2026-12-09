from models import *
from collections import Counter
def test(M):
    n=len(M); r=range(n)
    O=[frozenset(M[x]) for x in r]; I=[frozenset(M[a][x] for a in r) for x in r]
    c=Counter()
    for v in r:
        R={a: frozenset(w for w in r if M[a][w]==v) for a in I[v]}
        rows=set(R.values())
        for a in I[v]:
            Y=[y for y in r if M[y][v]==a]
            for a2 in I[v]:
                inter=R[a]&R[a2]
                for y in Y:
                    S=frozenset(M[v][M[x0][y]] for x0 in R[a2])
                    c['eq' if S==inter else ('sub' if S<inter else 'other')]+=1
                c['closed' if inter in rows else 'notclosed']+=1
    return dict(c)
ms=[('iso8',m) for m in load(R+'iso8.txt')]+[('tw32',twisted())]+[('m16',m) for m in load(R+'models16_sample.txt',6)]
for name,M in ms: print(name, test(M))
