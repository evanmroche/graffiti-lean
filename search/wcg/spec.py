import sys
from fractions import Fraction
from analyze import load
from collections import Counter
def charpoly(Mx):
    n=len(Mx); A=[[Fraction(x) for x in r] for r in Mx]
    # Faddeev-LeVerrier
    I=[[Fraction(int(i==j)) for j in range(n)] for i in range(n)]
    Mk=[[Fraction(0)]*n for _ in range(n)]; c=[Fraction(1)]
    for k in range(1,n+1):
        # Mk = A*Mk_prev + c_{k-1} I
        P=[[sum(A[i][l]*Mk[l][j] for l in range(n)) for j in range(n)] for i in range(n)]
        Mk=[[P[i][j]+c[-1]*I[i][j] for j in range(n)] for i in range(n)]
        AM=[[sum(A[i][l]*Mk[l][j] for l in range(n)) for j in range(n)] for i in range(n)]
        ck=-sum(AM[i][i] for i in range(n))/k
        c.append(ck)
    return [int(x) for x in c]
def introots(c):
    # integer roots with multiplicity
    n=len(c)-1; roots=[]; p=c[:]
    import math
    for r in range(-100,101):
        while True:
            # synthetic division
            q=[p[0]]
            for a in p[1:]: q.append(a+r*q[-1])
            if q[-1]==0 and len(p)>1: roots.append(r); p=q[:-1]
            else: break
    return roots, len(p)-1
for fn in sys.argv[1:]:
    c=Counter()
    for M in load(fn):
        n=len(M); R=range(n)
        W=[[sum(1 for t in R if M[u][t]==v) for v in R] for u in R]
        cp=charpoly(W); rts,rest=introots(cp)
        c[(tuple(sorted(Counter(rts).items())),rest)]+=1
    for k,v in c.items(): print(fn,v,k)
