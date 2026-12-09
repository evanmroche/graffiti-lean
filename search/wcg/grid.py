import io, contextlib, random
with contextlib.redirect_stdout(io.StringIO()):
    from cg9use import groupoid, natural
    from cgu import cong_gen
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
    th=cong_gen(M,[(a,b) for a in K for b in K])
    cl={}
    for i,c in enumerate(th):
        for x in c: cl[x]=i
    m=len(th)
    Qt={}
    for x in r:
        for y in r: Qt[(cl[x],cl[y])]=cl[M[x][y]]
    OQ=[set(Qt[(t,s)] for s in range(m)) for t in range(m)]
    IQ=[set(Qt[(s,t)] for s in range(m)) for t in range(m)]
    u=K[0]
    cells=[O[w]&I[w2] for w in O[u] for w2 in I[u]]
    cellbij=all(len(c)==m and len(set(cl[z] for z in c))==m for c in cells)
    # unique 2-path lifting
    u2l=True
    for x in r:
        for z in r:
            mids=O[x]&I[z]
            cnt=Counter(cl[y] for y in mids)
            want=OQ[cl[x]]&IQ[cl[z]]
            if set(cnt)!=want or any(v!=1 for v in cnt.values()): u2l=False; break
        if not u2l: break
    return (m, len(cells), cellbij, u2l)
ms=[('iso8',mm) for mm in load(R+'iso8.txt')]+[('tw32',twisted()),('C9xT',product(central(3),T))]+[('m16',mm) for mm in load(R+'models16_sample.txt',6)]+[('nnCxT',product(C,T)) for C in Cs]+[('tw32xC4',product(twisted(),central(2)))]
print(Counter((nm,str(test(M))) for nm,M in ms))
