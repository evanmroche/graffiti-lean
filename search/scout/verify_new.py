import sys; sys.path.insert(0, '.')
from pyinv import *
def K4count(adj, v):
    N = sorted(adj[v]); return sum(1 for a, b, c in itertools.combinations(N, 3) if b in adj[a] and c in adj[a] and c in adj[b])
def check402(s):
    n, adj = parse_g6(s); d = {v: len(adj[v]) for v in adj}; dmin = min(d.values()); dmax = max(d.values())
    Ad = {v for v in adj if d[v] == dmin}; AD = {v for v in adj if d[v] == dmax}
    iso = isolates(adj, Ad); cnt = sum(1 for v in adj if len(adj[v] & AD) == 1); gt = total_domination_number(adj); g2 = two_domination_number(adj)
    rhs = 2*(iso + cnt + gt)
    print(f"402 {s} n={n} m={len(edges_of(adj))} deg={[d[v] for v in range(n)]} gamma2={g2} iso(G[Ad])={iso} #{{v:|N(v)∩AΔ|=1}}={cnt} gamma_t={gt} RHS={rhs} -> {'VIOLATED' if g2 > rhs else 'holds'}")
def check444(s):
    n, adj = parse_g6(s); K = [K4count(adj, v) for v in range(n)]; dd = len(set(K)); a2 = k_independence_number(adj, 2)
    rhs = n - dd//2
    print(f"444 {s} n={n} m={len(edges_of(adj))} K4(v)={K} dd={dd} alpha2={a2} RHS={rhs} -> {'VIOLATED' if a2 > rhs else 'holds'}")
def check425d(s):
    n, adj = parse_g6(s); T = [triangles_at(adj, v) for v in range(n)]; tmin = min(T); Tset = [v for v in range(n) if T[v] == tmin]
    K = [K4count(adj, v) for v in range(n)]; P = {v for v in adj if len(adj[v]) == 1}; R = set(adj) - N_of(adj, P)
    g = domination_number(adj, R); i = indep_domination_number(adj)
    r_set = len(Tset) + sum(K) + g; r_val = tmin + sum(K) + g
    print(f"425d {s} n={n} T={T} |Tmin set|={len(Tset)} Tmin={tmin} sumK4={sum(K)} gamma(G[V-N(P)])={g} i={i} RHS_set={r_set} RHS_val={r_val} -> set:{'VIOLATED' if i > r_set else 'holds'} val:{'VIOLATED' if i > r_val else 'holds'}")
for s in sys.argv[1:]:
    c, g = s.split(':')
    {'402': check402, '444': check444, '425d': check425d}[c](g)
