import sys
from analyze import load
def check(M):
    n=len(M); R=range(n)
    O=[set(M[x]) for x in R]; I=[set(M[y][x] for y in R) for x in R]
    res={}
    res['B1']=all(M[x][M[t][y]]==t for x in R for y in R for t in set(M[x][r] for r in I[y]))
    res['B2']=all(M[M[x][t]][y]==t for x in R for y in R for t in set(M[s][y] for s in O[x]))
    res['Lfib']=all(set(t for t in R if M[M[y][x]][t]==x)==set(M[x][r] for r in I[y]) for x in R for y in R)
    # degree identity: d(u)=|O(u)|=|I(u)|
    d=[len(O[u]) for u in R]
    res['inout']=all(len(O[u])==len(I[u]) for u in R)
    k=min(d); D=max(d)
    res['kD=N']=(k*D==n); res['#min=k^2']=(d.count(k)==k*k)
    return res
from collections import Counter
for fn in sys.argv[1:]:
    c=Counter()
    for M in load(fn): c[tuple(sorted(check(M).items()))]+=1
    for k,v in c.items(): print(fn,v,dict(k))
