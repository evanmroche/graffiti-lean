# Enumerate the K x K product tables forced for |K|=4, |H|=8, k=3: each row a has one horizontal
# domino {a}x{b1,b2}; each column b has one vertical domino {a1,a2}x{b}; every cell lies in exactly
# one domino; a horizontal domino's column pair never equals a vertical domino's row pair.
# Output canonical tables (up to relabelling K diagonally) as 16 entries in 0..7 (domino ids).
import itertools
K=range(4)
seen=set(); out=[]
pairs=list(itertools.combinations(K,2))
for hp in itertools.product(pairs,repeat=4):          # horizontal pair for each row
    Hc={(a,b) for a in K for b in hp[a]}
    # each column needs exactly 2 non-H cells forming its vertical domino
    vp=[]
    ok=True
    for b in K:
        rows=tuple(a for a in K if (a,b) not in Hc)
        if len(rows)!=2: ok=False; break
        vp.append(rows)
    if not ok: continue
    if any(set(hp[a])==set(vp[b]) for a in K for b in K): continue
    tab={}
    for a in K:
        for b in hp[a]: tab[(a,b)]=a          # horizontal domino id a
    for b in K:
        for a in vp[b]: tab[(a,b)]=4+b        # vertical domino id 4+b
    # canonical form under diagonal relabelling of K and relabelling of domino ids
    best=None
    for p in itertools.permutations(K):
        t=[[None]*4 for _ in K]
        for (a,b),w in tab.items(): t[p[a]][p[b]]=w
        ren={}; flat=[]
        for a in K:
            for b in K:
                w=t[a][b]
                if w not in ren: ren[w]=len(ren)
                flat.append(ren[w])
        flat=tuple(flat)
        if best is None or flat<best: best=flat
    if best not in seen:
        seen.add(best); out.append(best)
for t in out: print(','.join(map(str,t)))
