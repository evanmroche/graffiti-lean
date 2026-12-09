import io, contextlib, random
with contextlib.redirect_stdout(io.StringIO()):
    from cg9use import groupoid, natural
from models import *
from collections import Counter
random.seed(5)
mats=[l.strip() for l in open('cg9_mats.txt')]
Cs=[groupoid(s) for s in random.sample(mats,30)]
Cs=[C for C in Cs if not natural(C)][:2]
def test(M):
    n=len(M); r=range(n)
    O=[frozenset(M[x]) for x in r]; d=[len(o) for o in O]
    T=[frozenset(y for y in O[x] if d[x]*d[y]==n) for x in r]
    S=[frozenset(z for y in T[x] for z in T[y]) for x in r]
    sh=sum(1 for x in r for y in r if S[M[x][y]]==frozenset(M[a][b] for a in S[x] for b in S[y]))
    sub=sum(1 for x in r for y in r if frozenset(M[a][b] for a in S[x] for b in S[y])<=S[M[x][y]])
    return (sh, sub, n*n)
ms=[('iso8',m) for m in load(R+'iso8.txt')]+[('tw32',twisted()),('C9xT',product(central(3),T))]+[('m16',m) for m in load(R+'models16_sample.txt',6)]+[('nnCxT',product(C,T)) for C in Cs]
print(Counter((nm,str(test(M))) for nm,M in ms))
