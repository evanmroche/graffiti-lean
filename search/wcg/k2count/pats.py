# Degree patterns for the |K|=2, k=2 base case at order N=2c that satisfy the counting constraints:
# U' (c-2 elts) degrees in (2,c), V' (c-4 elts) even degrees in (2,c), all dividing N; tight
# alternation (delta in U' <=> 2c/delta in V'); edge identity sum_{U'}(d-2) = sum_{V'} d/2;
# minimal U' degree in {3,4}.
import sys
from itertools import combinations_with_replacement as cwr
def pats(c):
    N=2*c
    du=[d for d in range(3,c) if N%d==0]
    dv=[d for d in range(3,c) if N%d==0 and d%2==0]
    res=[]
    for dmin in (3,4):
        if dmin not in du or N//dmin not in dv: continue
        # U' degrees >= dmin, V' degrees <= N/dmin
        U=[d for d in du if d>=dmin and N//d in dv]
        V=[e for e in dv if e<=N//dmin and N//e in U]
        S=set(U)
        # choose which degree set appears (must be closed under mirror), then counts via DP on sums
        from itertools import chain, combinations
        for r in range(1,len(U)+1):
            for ds in combinations(U,r):
                if dmin not in ds: continue
                es=[N//d for d in ds]
                # find nonneg counts nu_d>=1 (d in ds), sum nu = c-2, and nv_e>=1, sum nv=c-4 with
                # sum nu_d (d-2) = sum nv_e e/2
                # enumerate via generating sets of achievable (count,sum) pairs
                def ach(vals,total,w):
                    st={(0,0)}
                    for vv in vals:
                        new=set()
                        for (n,s) in st:
                            for m in range(1,total-n+1): new.add((n+m,s+m*w(vv)))
                        st=new
                    return {s for (n,s) in st if n==total}
                A=ach(ds,c-2,lambda d:d-2); B=ach(es,c-4,lambda e:e//2)
                if A&B: res.append((ds,es))
    return res
for c in range(6,int(sys.argv[1])+1,2):
    N=2*c
    r=pats(c)
    if r: print(N,len(r),r[:3])
