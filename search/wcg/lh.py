import sys
from analyze import load
from collections import Counter
for fn in sys.argv[1:]:
    c=Counter()
    for M in load(fn):
        n=len(M); R=range(n)
        O=[set(M[x]) for x in R]; d=[len(O[x]) for x in R]
        k=min(d); D=max(d)
        L=[u for u in R if d[u]==k]; H=[u for u in R if d[u]==D]
        XY=all(len(O[u]&set(v for v in R if w in O[v]))==1 for u in L for w in L)
        YX=all(len([w for w in L if w in O[v] and v2 in O[w]])==1 for v in H for v2 in H)
        p=Counter(len([w for w in L if v in O[w]]) for v in H); q=Counter(len([w for w in L if w in O[v]]) for v in H)
        c[(n,k,D,len(L),len(H),XY,YX,tuple(sorted(p.items())),tuple(sorted(q.items())))]+=1
    for kk,v in c.items(): print(fn,v,kk)
