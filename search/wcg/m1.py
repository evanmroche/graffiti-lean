from models import *
from iso import tpow
def test(M):
    n=len(M); r=range(n)
    O=[frozenset(M[x]) for x in r]; I=[frozenset(M[a][x] for a in r) for x in r]
    d=[len(o) for o in O]; u=d.index(1); h=M[u][0]
    si=[M[h][x] for x in r]
    m1=all((O[x]&I[y])==O[si[M[x][y]]] for x in r for y in r)
    icl=all(any((I[y]&I[z])==I[w] for w in r) for y in r for z in r)
    ocl=all(any((O[y]&O[z])==O[w] for w in r) for y in r for z in r)
    return m1,icl,ocl
for nm,M in [('T2',tpow(2)),('T3',tpow(3)),('T4',tpow(4)),('tw32',twisted())]:
    print(nm,test(M))
