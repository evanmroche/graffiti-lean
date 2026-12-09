import sys
from analyze import load
from collections import Counter, deque
def stats(M):
    n=len(M); R=range(n); out=Counter()
    O=[set(M[x]) for x in R]
    # sibling classes
    par=list(R)
    def f(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    for r in R:
        l=list(O[r])
        for v in l[1:]: par[f(v)]=f(l[0])
    sib=len(set(f(x) for x in R))
    for m in R:
        P=[(a,b) for a in R for b in R if M[a][b]==m]
        adjA={};adjB={}
        for a,b in P: adjA.setdefault(a,set()).add(b); adjB.setdefault(b,set()).add(a)
        As=list(adjA)
        # A-side diameter in steps of 2
        def bfs(s):
            dist={s:0}; q=deque([s])
            while q:
                a=q.popleft()
                for b in adjA[a]:
                    for a2 in adjB[b]:
                        if a2 not in dist: dist[a2]=dist[a]+1; q.append(a2)
            return max(dist.values()), len(dist)
        dm=max(bfs(a)[0] for a in As)
        out[('Adiam',dm)]+=1
    out[('sibclasses',sib)]+=1
    return out
for fn in sys.argv[1:]:
    c=Counter()
    for M in load(fn): c.update(stats(M))
    print(fn, dict(c))
