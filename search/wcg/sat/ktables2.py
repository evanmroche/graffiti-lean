# Enumerate K x K product tables up to relabelling: cell (a,b) -> id of H element ab.
# Constraints (proved): each id's preimage is a combinatorial rectangle S(w) x T(w); each row and
# each column meets exactly k ids; |T(w) & S(w')| <= 1 for all ids w, w' (unique K-midpoint).
# Backtracking fills cells row by row, ids introduced in order; canonical form under K-permutations.
import sys, itertools
nK,nH,k=map(int,sys.argv[1:4]); K=range(nK)
out=set()
def canon(tab):
    best=None
    for p in itertools.permutations(K):
        t=[[None]*nK for _ in K]
        for a in K:
            for b in K: t[p[a]][p[b]]=tab[a][b]
        ren={}; flat=[]
        for a in K:
            for b in K:
                w=t[a][b]
                if w not in ren: ren[w]=len(ren)
                flat.append(ren[w])
        flat=tuple(flat)
        if best is None or flat<best: best=flat
    return best
tab=[[None]*nK for _ in K]
S=[set() for _ in range(nH)]; T=[set() for _ in range(nH)]
def ok_partial(a,b,w):
    # rectangle consistency: for every filled cell (a2,b2) with id w: (a,b2),(a2,b) must be w or empty
    for a2 in S[w]:
        if tab[a2][b] is not None and tab[a2][b]!=w: return False
    for b2 in T[w]:
        if tab[a][b2] is not None and tab[a][b2]!=w: return False
    # cells (a,b2) for b2 in T[w] already filled must be w (checked); cells (a2,b) for a2 in S[w]
    # also: if (a, b') = w' with w' != w then b' not in T[w]
    return True
def rowids(a): return {tab[a][b] for b in K if tab[a][b] is not None}
def colids(b): return {tab[a][b] for a in K if tab[a][b] is not None}
def rec(i,used):
    if i==nK*nK:
        if used!=nH: return
        for a in K:
            if len(rowids(a))!=k: return
        for b in K:
            if len(colids(b))!=k: return
        for w in range(nH):
            for w2 in range(nH):
                if len(T[w]&S[w2])>1: return
            if any(tab[a][b]!=w for a in S[w] for b in T[w]): return
        out.add(canon(tab)); return
    a,b=divmod(i,nK)
    for w in range(min(used+1,nH)):
        if not ok_partial(a,b,w): continue
        # w must not already be known in row a at other column unless rectangle allows (fine)
        tab[a][b]=w; addS=a not in S[w]; addT=b not in T[w]
        S[w].add(a); T[w].add(b)
        good=len(rowids(a))<=k and len(colids(b))<=k
        # rectangle closure: every (a2,b2) in S x T already filled must be w
        if good:
            for a2 in S[w]:
                for b2 in T[w]:
                    if tab[a2][b2] is not None and tab[a2][b2]!=w: good=False
        # remaining ids must still fit
        if good and nH-max(used,w+1) <= nK*nK-i-1:
            rec(i+1,max(used,w+1))
        tab[a][b]=None
        if addS: S[w].discard(a)
        if addT: T[w].discard(b)
rec(0,0)
for t in sorted(out): print(','.join(map(str,t)))
