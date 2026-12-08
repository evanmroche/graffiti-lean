import sys; sys.path.insert(0, '.')
from pyinv import *
def report(name, s, lhs, rhs, extra=''):
    n, adj = parse_g6(s)
    print(f"{name}: {s} n={n} E={edges_of(adj)} | {extra} | bound side={rhs} actual={lhs} -> {'VIOLATED' if lhs>rhs else 'holds'}")
def degs(adj): return {v: len(adj[v]) for v in adj}
# 401b: gamma2 <= floor(3*Tdistmax/freq[Tmax])
for s in ['E?Bw', 'G?~vf_', 'GJem^_']:
    n, adj = parse_g6(s); g2 = two_domination_number(adj); td = total_distance(adj); T = {v: triangles_at(adj, v) for v in adj}
    tm = max(T.values()); fr = sum(1 for v in adj if T[v] == tm)
    report('401b', s, g2, (3*max(td.values()))//fr, f"gamma2={g2} Tdistmax={max(td.values())} Tmax={tm} freq={fr}")
# 382b: gamma2 <= -1 + alpha*(delta + |A1|)
s='Bw'; n, adj = parse_g6(s); d=degs(adj); dl=min(d.values()); nonmin={v for v in adj if d[v]!=dl}; A1=[v for v in adj if len(adj[v]&nonmin)==1]
report('382b', s, two_domination_number(adj), -1+independence_number(adj)*(dl+len(A1)), f"alpha={independence_number(adj)} delta={dl} |A1|={len(A1)}")
# 399a: gamma2 <= WP(Gc) + floor(alpha(G[C])/2)
s='Bw'; n, adj = parse_g6(s); D=dist_matrix(adj); ecc={v:max(D[v].values()) for v in adj}; C=[v for v in adj if ecc[v]==min(ecc.values())]
report('399a', s, two_domination_number(adj), welsh_powell_complement(adj)+independence_number(adj,C)//2, f"WP={welsh_powell_complement(adj)} alpha(G[C])={independence_number(adj,C)}")
# 398: gamma2 <= |E(G[V-N(N(P))])| + |{v: |N(v) & (V-N(P))|=1}| + |E(P,V-P)|
s='DBk'; n, adj = parse_g6(s); P={v for v in adj if len(adj[v])==1}; NP=N_of(adj,P); NNP=N_of(adj,NP); R=set(adj)-NNP
t1=sum(1 for a in R for b in adj[a] if b in R and a<b); t2=sum(1 for v in adj if len(adj[v]&(set(adj)-NP))==1); t3=sum(1 for a in P for b in adj[a] if b not in P)
report('398', s, two_domination_number(adj), t1+t2+t3, f"P={sorted(P)} terms={t1},{t2},{t3}")
# 412f: |H| >= mu(G[V-N(P)])
s='Bw'; n, adj = parse_g6(s); P={v for v in adj if len(adj[v])==1}; H=critical_union(adj); mu=matching_number(adj,set(adj)-N_of(adj,P))
print(f"412f: {s} |H|={len(H)} mu(G[V-N(P)])={mu} -> {'VIOLATED' if len(H)<mu else 'holds'}")
# 413b: |H| >= kappa*cL(G[N(A2)-A2]) + #pendants
s='BW'; n, adj = parse_g6(s); A2={v for v in adj if len(adj[v])==2}; X=N_of(adj,A2)-A2; cl=max([len(c) for c in components(adj,X)] or [0]); k=vertex_connectivity(adj); H=critical_union(adj); P=[v for v in adj if len(adj[v])==1]
print(f"413b: {s} E={edges_of(adj)} |H|={len(H)} kappa={k} cL={cl} pendants={len(P)} rhs={k*cl+len(P)} -> {'VIOLATED' if len(H)<k*cl+len(P) else 'holds'}")
# 413a: |H| >= kappa*alpha(G[V-A]) + mu(G[N(N(P))])
s='DL{'; n, adj = parse_g6(s); d=degs(adj); A={v for v in adj if d[v]==min(d.values())}; P={v for v in adj if d[v]==1}; H=critical_union(adj)
rhs=vertex_connectivity(adj)*independence_number(adj,set(adj)-A)+matching_number(adj,N_of(adj,N_of(adj,P)))
print(f"413a: {s} E={edges_of(adj)} |H|={len(H)} rhs={rhs} -> {'VIOLATED' if len(H)<rhs else 'holds'}")
# 415a/b/c
for s,which in [('DNw','a'),('DL{','b'),('DL{','c')]:
    n, adj = parse_g6(s); d=degs(adj); A2={v for v in adj if d[v]==2}; B2={v for v in adj if d[v]<=2}; H=critical_union(adj)
    if which=='a': rhs=(epN(adj,A2)-1)*isolates(adj,N_of(adj,A2))
    if which=='b': rhs=(epN(adj,A2)-1)*isolates(adj,B2)
    if which=='c': rhs=(epN(adj,B2)-1)*isolates(adj,B2)
    print(f"415{which}: {s} E={edges_of(adj)} |H|={len(H)} rhs={rhs} -> {'VIOLATED' if len(H)<rhs else 'holds'}")
# 432a: i <= A + min(de-do)
s='CN'; n, adj = parse_g6(s); D=dist_matrix(adj); mn=min(sum(1 for w in adj if D[v][w]%2==0)-sum(1 for w in adj if D[v][w]%2==1) for v in adj)
report('432a', s, indep_domination_number(adj), annihilation(adj)+mn, f"A={annihilation(adj)} min(de-do)={mn}")
# 434c second clause (delta=1): i <= delta(G[V-M]) + SW(Gc)
s='CL'; n, adj = parse_g6(s); d=degs(adj); M={v for v in adj if d[v]==max(d.values())}; R=set(adj)-M; dm=min(len(adj[v]&R) for v in R)
report('434c(2nd)', s, indep_domination_number(adj), dm+szekeres_wilf(complement(adj)), f"delta(G[V-M])={dm} SW(Gc)={szekeres_wilf(complement(adj))}")
# 435 literal: a2 <= SW(Gc) + ceil((1+|E(G2[A])|)/3)
s='CL'; n, adj = parse_g6(s); H2=square(adj); d2={v:len(H2[v]) for v in H2}; A=[v for v in H2 if d2[v]==min(d2.values())]; e=sum(1 for a in A for b in H2[a] if b in A and a<b)
report('435', s, k_independence_number(adj,2), szekeres_wilf(complement(adj))+math.ceil((1+e)/3), f"SW(Gc)={szekeres_wilf(complement(adj))} |E(G2[A])|={e}")
# 448b: a2 <= |V-A| + |E(G[N(S)])| + p(G)
s='C~'; n, adj = parse_g6(s); d=degs(adj); A={v for v in adj if d[v]==min(d.values())}; Sup=N_of(adj,{v for v in adj if d[v]==1}); NS_=N_of(adj,Sup); e=sum(1 for a in NS_ for b in adj[a] if b in NS_ and a<b)
report('448b', s, k_independence_number(adj,2), len(set(adj)-A)+e+path_cover_number(adj), f"|V-A|={len(set(adj)-A)} e={e} p={path_cover_number(adj)}")
