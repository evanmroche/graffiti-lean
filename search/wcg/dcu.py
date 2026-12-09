from models import *
from collections import Counter
def test(M):
    n=len(M); r=range(n)
    O=[frozenset(M[x]) for x in r]; d=[len(o) for o in O]; k=min(d); D=max(d)
    K=[x for x in r if d[x]==k]; H=[x for x in r if d[x]==D]
    c=Counter()
    for u in K:
        Ou=sorted(O[u])
        c['D1']+=all(len(set(d[M[w][a]] for w in Ou))==1 for a in r)
        c['D2']+=all(len(set(d[M[a][w]] for w in Ou))==1 for a in r)
    c['HHinK']=all(d[M[w][w2]]==k for w in H for w2 in H)
    c['beta']=tuple(sorted(Counter(len([y for y in O[w] if d[y]==k]) for w in H).items()))
    c['K,H']=(len(K),len(H),k,D)
    return dict(c)
ms=[('iso8',m) for m in load(R+'iso8.txt')]+[('tw32',twisted()),('C9xT',product(central(3),T))]+[('m16',m) for m in load(R+'models16_sample.txt',8)]
print(Counter((nm,str(test(M))) for nm,M in ms))
