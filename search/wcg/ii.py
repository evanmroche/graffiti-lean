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
    n=len(M); r=range(n); d=[len(set(M[x])) for x in r]; k=min(d)
    K=[x for x in r if d[x]==k]
    I=[set(M[a][x] for a in r) for x in r]
    ii=all(d[M[w][w2]]==k for z in K for w in I[z] for w2 in I[z])
    oo=all(d[M[w][w2]]==k for z in K for w in set(M[z]) for w2 in set(M[z]))
    return ii, oo
ms=[('iso8',mm) for mm in load(R+'iso8.txt')]+[('tw32',twisted()),('C9xT',product(central(3),T))]+[('m16',mm) for mm in load(R+'models16_sample.txt',6)]+[('nnCxT',product(C,T)) for C in Cs]+[('tw32xC4',product(twisted(),central(2)))]
print(Counter((nm,test(M)) for nm,M in ms))
