import sys
from analyze import load
from collections import Counter
def comps(M,m):
    n=len(M); R=range(n)
    P=[(a,b) for a in R for b in R if M[a][b]==m]
    par={}
    def f(x):
        while par.setdefault(x,x)!=x: x=par[x]
        return x
    for a,b in P: par[f(('a',a))]=f(('b',b))
    roots=set(f(v) for v in par)
    # is P_m complete bipartite?
    As=set(a for a,b in P); Bs=set(b for a,b in P)
    return len(roots), len(P)==len(As)*len(Bs)
for fn in sys.argv[1:]:
    c=Counter()
    for M in load(fn):
        for m in range(len(M)): c[comps(M,m)]+=1
    print(fn,dict(c))
