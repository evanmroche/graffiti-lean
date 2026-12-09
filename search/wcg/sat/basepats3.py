# Degree patterns allowed in the base case (hom onto T with classes U, V of size c = N/2, K ⊆ U,
# H ⊆ V): V-degrees even; tight partner of x has degree N/d(x) in the other class; |K| <= k^2;
# |H| >= |K|; edge identity sum_U d = sum_V d / 2.
import sys, itertools
N=int(sys.argv[1]); k=int(sys.argv[2]); c=N//2; D=N//k
divs=[d for d in range(k,D+1) if N%d==0]
Vd=[d for d in divs if d%2==0 and d!=k]
Ud=[d for d in divs if (N//d) in Vd]
Vd=[d for d in Vd if (N//d) in Ud]
assert k in Ud and D in Vd
def comps(total, vals):
    if not vals: 
        if total==0: yield ()
        return
    for n in range(total+1):
        for rest in comps(total-n, vals[1:]): yield (n,)+rest
out=[]
for cu in comps(c,Ud):
    nK=cu[Ud.index(k)]
    if nK<1 or nK>k*k: continue
    for cv in comps(c,Vd):
        nH=cv[Vd.index(D)]
        if nH<nK: continue
        if c>k*k and nK==k*k: continue          # |K| = k^2 forces U = K
        if nH>k*nK or nH>nK*nK or nK*k*k>nH*nH: continue
        if nH*c//k - k*nK > (c-nK)*nK: continue  # H->U edges vs |K x| <= |K|
        if nH < nK*(2*k-nK) or k*nH > k*k*nK + k*nK - nK*nK: continue   # tiling inequalities
        if 2*sum(n*d for n,d in zip(cu,Ud))!=sum(n*d for n,d in zip(cv,Vd)): continue
        # every degree present must have its tight partner present in the other class
        if any(n and cv[Vd.index(N//d)]==0 for n,d in zip(cu,Ud)): continue
        if any(n and cu[Ud.index(N//d)]==0 for n,d in zip(cv,Vd)): continue
        U=[d for n,d in zip(cu,Ud) for _ in range(n)]; V=[d for n,d in sorted(zip(cv,Vd),key=lambda t:-t[1]) for _ in range(n)]
        out.append(','.join(map(str,U+V)))
print('\n'.join(out)) if out else None
