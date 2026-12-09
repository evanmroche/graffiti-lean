from models import *
from collections import Counter
def test(M):
    n=len(M); r=range(n)
    O=[frozenset(M[x]) for x in r]
    rows={}
    def row(x,z):
        if (x,z) not in rows: rows[(x,z)]=frozenset(w for w in r if M[x][w]==z)
        return rows[(x,z)]
    c=Counter()
    for a in r:
        for z in r:
            m=M[a][z]
            for v in O[a]:
                if z not in O[v] or v==m: continue
                Rv,Rm=row(v,z),row(m,z)
                c['sub' if Rv<=Rm else 'nosub']+=1
                c['strict' if Rv<Rm else ('eq' if Rv==Rm else 'other')]+=1
    return dict(c)
ms=[('iso8',m) for m in load(R+'iso8.txt')]+[('tw32',twisted()),('C9xT',product(central(3),T))]+[('m16',m) for m in load(R+'models16_sample.txt',8)]
print(Counter((nm,str(test(M))) for nm,M in ms))
