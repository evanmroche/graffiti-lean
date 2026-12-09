# Enumerate K x K product tables: cells -> rectangle ids (H elements), each id a combinatorial
# rectangle S x T, each row/column meets exactly k ids, |T(w) ∩ T^-(w')| <= 1 for all w, w'.
# Canonical up to diagonal relabelling of K and relabelling of ids.  argv: |K| |H| k
import sys, itertools
nK,nH,k=map(int,sys.argv[1:4]); K=range(nK)
cells=[(a,b) for a in K for b in K]
out=set()
def canon(tab):
    best=None
    for p in itertools.permutations(K):
        t={(p[a],p[b]):w for (a,b),w in tab.items()}
        ren={}; flat=[]
        for c in cells:
            w=t[c]
            if w not in ren: ren[w]=len(ren)
            flat.append(ren[w])
        flat=tuple(flat)
        if best is None or flat<best: best=flat
    return best
def check(tab):
    ids=set(tab.values())
    if len(ids)!=nH: return False
    S={w:set() for w in ids}; T={w:set() for w in ids}
    for (a,b),w in tab.items(): S[w].add(a); T[w].add(b)
    for w in ids:
        if len(S[w])*len(T[w])!=sum(1 for c in cells if tab[c]==w): return False
    for a in K:
        if len({tab[(a,b)] for b in K})!=k: return False
    for b in K:
        if len({tab[(a,b)] for a in K})!=k: return False
    for w in ids:
        for w2 in ids:
            if len(T[w]&S[w2])>1: return False
    return True
# backtracking over rows, ids introduced in order
def rec(i,tab,used):
    if i==len(cells):
        if check(tab): out.add(canon(tab))
        return
    a,b=cells[i]
    for w in range(min(used+1,nH)):
        tab[(a,b)]=w
        # prune: row a so far has <= k ids
        if len({tab[(a,bb)] for bb in K if (a,bb) in tab})<=k:
            rec(i+1,tab,max(used,w+1))
        del tab[(a,b)]
rec(0,{},0)
for t in sorted(out): print(','.join(map(str,t)))
