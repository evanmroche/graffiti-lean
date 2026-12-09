import io, contextlib, random
with contextlib.redirect_stdout(io.StringIO()):
    from cg9use import groupoid, natural
from models import *
from collections import Counter
random.seed(5)
mats=[l.strip() for l in open('cg9_mats.txt')]
Cs=[groupoid(s) for s in random.sample(mats,30)]
Cs=[C for C in Cs if not natural(C)][:1]
def test(M):
    n=len(M); r=range(n)
    O=[frozenset(M[x]) for x in r]; I=[frozenset(M[a][x] for a in r) for x in r]
    d=[len(o) for o in O]; k=min(d); K=[x for x in r if d[x]==k]
    per=[u for u in K if M[M[u][u]][M[u][u]]==u]
    res={'nK':len(K),'per':len(per)}
    out=[]
    for u in per:
        uu=M[u][u]; cell=O[uu]&I[uu]
        closed=all(M[a][b] in cell for a in cell for b in cell)
        degs=sorted(Counter(len(set(M[a][b] for b in cell)) for a in cell).items()) if closed else None
        sizes=Counter(len(O[w1]&I[w2]) for w1 in O[u] for w2 in I[u])
        out.append((len(cell),closed,degs[0] if degs else None,tuple(sorted(sizes.items()))))
    res['cells']=Counter(out)
    res['N/k2']=n/k/k
    return str(res)
ms=[('iso8',mm) for mm in load(R+'iso8.txt')]+[('tw32',twisted()),('C9xT',product(central(3),T))]+[('m16',mm) for mm in load(R+'models16_sample.txt',6)]+[('nnCxT',product(C,T)) for C in Cs]+[('tw32xC4',product(twisted(),central(2)))]
for nm,M in ms: print(nm, test(M))
