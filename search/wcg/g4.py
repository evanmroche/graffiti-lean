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
    n=len(M); r=range(n); d=[len(set(M[x])) for x in r]
    tot=bad=0
    # good 4-cycle: x1=x0*x2, x3=x2*x0, x0=x3*x1, x2=x1*x3
    for x0 in r:
        for x2 in r:
            x1=M[x0][x2]; x3=M[x2][x0]
            if M[x3][x1]==x0 and M[x1][x3]==x2:
                tot+=1
                if d[x0]!=d[x2] or d[x1]!=d[x3]: bad+=1
    return tot,bad
ms=[('iso8',mm) for mm in load(R+'iso8.txt')]+[('tw32',twisted()),('C9xT',product(central(3),T))]+[('m16',mm) for mm in load(R+'models16_sample.txt',6)]+[('nnCxT',product(C,T)) for C in Cs]+[('tw32xC4',product(twisted(),central(2)))]
for nm,M in ms: print(nm, test(M))
