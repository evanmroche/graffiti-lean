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
    n=len(M); r=range(n); d=[len(set(M[x])) for x in r]; k=min(d); D=max(d)
    H=[x for x in r if d[x]==D]
    hk=all(d[b]==k for a in H for b in r if d[M[a][b]]==D)
    hk2=all(d[a]==k for b in H for a in r if d[M[a][b]]==D)
    return hk,hk2
ms=[('iso8',mm) for mm in load(R+'iso8.txt')]+[('tw32',twisted()),('C9xT',product(central(3),T))]+[('m16',mm) for mm in load(R+'models16_sample.txt',6)]+[('nnCxT',product(C,T)) for C in Cs]+[('tw32xC4',product(twisted(),central(2)))]
print(Counter((nm,test(M)) for nm,M in ms))
