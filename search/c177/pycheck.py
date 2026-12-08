# Independent pure-Python cross-check (no shared code with the C files).
import sys, itertools
def dec(s):
    n=ord(s[0])-63; bits=[]
    for ch in s[1:]:
        v=ord(ch)-63
        for i in range(5,-1,-1): bits.append((v>>i)&1)
    adj=[set() for _ in range(n)]; k=0
    for j in range(1,n):
        for i in range(j):
            if bits[k]: adj[i].add(j); adj[j].add(i)
            k+=1
    return n,adj
def connected(adj,S):
    S=set(S)
    if not S: return False
    st=[next(iter(S))]; seen={st[0]}
    while st:
        u=st.pop()
        for v in adj[u]:
            if v in S and v not in seen: seen.add(v); st.append(v)
    return seen==S
def comps(adj,S):
    S=set(S); out=[]
    while S:
        r=S.pop(); C={r}; st=[r]
        while st:
            u=st.pop()
            for v in adj[u]:
                if v in S: S.discard(v); C.add(v); st.append(v)
        out.append(C)
    return out
def indep(adj,S): return all(v not in adj[u] for u in S for v in S)
def alpha(adj,S):
    S=list(S)
    for r in range(len(S),-1,-1):
        for T in itertools.combinations(S,r):
            if indep(adj,T): return r
def bipartite(adj,S):
    S=set(S); col={}
    for s in S:
        if s in col: continue
        col[s]=0; st=[s]
        while st:
            u=st.pop()
            for v in adj[u]:
                if v in S:
                    if v not in col: col[v]=1-col[u]; st.append(v)
                    elif col[v]==col[u]: return False
    return True
def is_cds(adj,n,D):
    D=set(D)
    return connected(adj,D) and all(v in D or adj[v]&D for v in range(n))
def gamma_c(adj,n):
    for r in range(1,n+1):
        for D in itertools.combinations(range(n),r):
            if is_cds(adj,n,D): return r
def maxleaf_trees(adj,n):
    E=[(u,v) for u in range(n) for v in adj[u] if u<v]; best=0
    for T in itertools.combinations(E,n-1):
        par=list(range(n))
        def f(x):
            while par[x]!=x: par[x]=par[par[x]]; x=par[x]
            return x
        ok=True
        for u,v in T:
            a,b=f(u),f(v)
            if a==b: ok=False; break
            par[a]=b
        if not ok: continue
        d=[0]*n
        for u,v in T: d[u]+=1; d[v]+=1
        best=max(best,sum(1 for x in d if x==1))
    return best
def construction(adj,n,A,w,k):
    A=set(A); B=set(range(n))-A
    def Kof(a):
        R=set(range(n))-adj[a]-{a}
        for C in comps(adj,R):
            if w in C: return C
    cands=[a for a in sorted(A) if a!=w]
    a0=max(cands,key=lambda a:(len(Kof(a)),-a))
    Ks=Kof(a0); N0=adj[a0]; R=set(range(n))-N0-{a0}
    W=[y for y in sorted(N0) if adj[y]&Ks]; assert W
    ys=W[0]; Y={ys}; Zz=set()
    for C in comps(adj,R):
        if C==Ks: continue
        if C&A:
            for a in C&A: assert ys in adj[a], "maximality claim"
        else:
            yK=min(y for y in N0 if adj[y]&C); Y.add(yK)
            r=min(adj[yK]&C)
            # BFS distances in G[C] from r; z = farthest (largest dist, then largest label)
            dist={r:0}; q=[r]
            for u in q:
                for v in sorted(adj[u]&C):
                    if v not in dist: dist[v]=dist[u]+1; q.append(v)
            z=max(C,key=lambda v:(dist[v],v)); Zz.add(z)
    Z=(N0-Y)|Zz; assert len(Z)>=len(N0)-1>=k-1
    X=set(sorted(Z)[:k-1])
    V=set(range(n))
    assert connected(adj,V-X)
    Xp={x for x in X if not (adj[x]&(B-X))}
    assert Xp<=N0
    assert adj[w]&(B-X)
    D=set(B-X)|({a0} if Xp else set())
    c=len(comps(adj,B-X)); c0=len(comps(adj,D)); assert c0<=c
    added=0
    while not connected(adj,D):
        for a in sorted(A-D):
            nb=adj[a]&D
            if not nb: continue
            cs=[C for C in comps(adj,D) if C&nb]
            if len(cs)>=2: D.add(a); added+=1; break
        else: raise AssertionError("connect")
    assert added<=c0-1
    assert is_cds(adj,n,D)
    I={min(C) for C in comps(adj,B-X)}|({min(Xp)} if Xp else set()); assert indep(adj,I) and len(I)==c+(1 if Xp else 0)
    return D
NC=[0]
def main(path,maxn_trees):
    cnt=0
    for line in open(path):
        s=line.strip()
        if not s: continue
        n,adj=dec(s)
        if n<3: continue
        cnt+=1
        deg=[len(adj[v]) for v in range(n)]; sd=sorted(deg); sig=sd[1]
        gc=gamma_c(adj,n); L=n-gc
        if n<=maxn_trees: assert maxleaf_trees(adj,n)==L, ("L mismatch",s)
        al=alpha(adj,range(n))
        b=max(len(S) for r in range(n+1) for S in itertools.combinations(range(n),r) if bipartite(adj,S))
        assert L+b>=2*al+sig, ("CONJ FAILS",s)
        for r in range(2,n+1):
            for A in itertools.combinations(range(n),r):
                if not indep(adj,A): continue
                B=set(range(n))-set(A); aB=alpha(adj,B)
                if len(A)==al: assert b>=al+aB  # Lemma 2
                for w in A:
                    k=min(deg[a] for a in A if a!=w)
                    D=construction(adj,n,A,w,k); NC[0]+=1
                    assert len(D)<=len(B)+aB-k, ("bound",s,A,w)
                    assert gc<=len(D)
    print(path,"graphs",cnt,"constructions",NC[0],"OK")
main(sys.argv[1],int(sys.argv[2]))
