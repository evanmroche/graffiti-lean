# Independent pure-Python implementation (B) of graph invariants used in the WOWII screening.
# Deliberately uses different algorithms from the C code: itertools.combinations by increasing size,
# explicit BFS on adjacency sets, no bit tricks.
import itertools, math
from collections import deque

def parse_g6(s):
    s = s.strip()
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        bits += [(v >> (5 - i)) & 1 for i in range(6)]
    adj = {v: set() for v in range(n)}
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                adj[i].add(j); adj[j].add(i)
            k += 1
    return n, adj

def to_g6(n, edges):
    adj = [[0]*n for _ in range(n)]
    for a, b in edges: adj[a][b] = adj[b][a] = 1
    bits = [adj[i][j] for j in range(1, n) for i in range(j)]
    while len(bits) % 6: bits.append(0)
    s = chr(63 + n)
    for i in range(0, len(bits), 6):
        v = 0
        for b in bits[i:i+6]: v = 2*v + b
        s += chr(63 + v)
    return s

def from_edges(n, edges):
    adj = {v: set() for v in range(n)}
    for a, b in edges: adj[a].add(b); adj[b].add(a)
    return adj

def edges_of(adj):
    return sorted((a, b) for a in adj for b in adj[a] if a < b)

def bfs(adj, s):
    d = {s: 0}; q = deque([s])
    while q:
        x = q.popleft()
        for y in adj[x]:
            if y not in d: d[y] = d[x] + 1; q.append(y)
    return d

def dist_matrix(adj):
    return {v: bfs(adj, v) for v in adj}

def is_connected(adj):
    return len(bfs(adj, next(iter(adj)))) == len(adj)

def degrees(adj): return {v: len(adj[v]) for v in adj}

def total_domination_number(adj):
    V = list(adj)
    for k in range(1, len(V)+1):
        for D in itertools.combinations(V, k):
            Ds = set(D)
            if all(adj[v] & Ds for v in V): return k
    return math.inf

def two_domination_number(adj):
    V = list(adj)
    for k in range(0, len(V)+1):
        for D in itertools.combinations(V, k):
            Ds = set(D)
            if all(v in Ds or len(adj[v] & Ds) >= 2 for v in V): return k

def domination_number(adj, S=None):
    V = list(adj) if S is None else list(S)
    Vs = set(V)
    for k in range(0, len(V)+1):
        for D in itertools.combinations(V, k):
            Ds = set(D)
            if all(v in Ds or (adj[v] & Ds) for v in Vs): return k

def triangles_at(adj, v):
    N = sorted(adj[v]); return sum(1 for a, b in itertools.combinations(N, 2) if b in adj[a])

def total_distance(adj):
    D = dist_matrix(adj); return {v: sum(D[v].values()) for v in adj}

def independence_number(adj, S=None):
    V = list(adj) if S is None else list(S)
    best = 0
    for k in range(len(V), 0, -1):
        for I in itertools.combinations(V, k):
            if all(b not in adj[a] for a, b in itertools.combinations(I, 2)): return k
    return 0

def annihilation(adj):
    d = sorted(degrees(adj).values()); m = sum(d) // 2; s = 0; k = 0
    for i, x in enumerate(d):
        s += x
        if s <= m: k = i + 1
        else: break
    return k

def is_traceable(adj):
    V = list(adj)
    for perm in itertools.permutations(V):
        if all(perm[i+1] in adj[perm[i]] for i in range(len(V)-1)): return True
    return False

# ---- more invariants (implementation B)
def induced(adj, S):
    S = set(S); return {v: adj[v] & S for v in S}

def matching_number(adj, S=None):
    V = sorted(adj if S is None else S); Vs = set(V)
    E = [(a, b) for a in V for b in adj[a] if b in Vs and a < b]
    best = 0
    def rec(i, used, k):
        nonlocal best
        if k + (len(E) - i) <= best: 
            best = max(best, k); return
        if i == len(E): best = max(best, k); return
        a, b = E[i]
        if a not in used and b not in used: rec(i+1, used | {a, b}, k+1)
        rec(i+1, used, k)
    rec(0, frozenset(), 0)
    return best

def components(adj, S):
    S = set(S); comps = []
    while S:
        s = S.pop(); comp = {s}; q = [s]
        while q:
            x = q.pop()
            for y in adj[x]:
                if y in S: S.remove(y); comp.add(y); q.append(y)
        comps.append(comp)
    return comps

def N_of(adj, S):
    r = set()
    for v in S: r |= adj[v]
    return r

def isolates(adj, S):
    S = set(S); return sum(1 for v in S if not (adj[v] & S))

def is_indep(adj, S):
    return all(b not in adj[a] for a, b in itertools.combinations(S, 2))

def critical_union(adj):
    V = list(adj); best = None; sets = []
    for k in range(0, len(V)+1):
        for S in itertools.combinations(V, k):
            if is_indep(adj, S):
                d = len(S) - len(N_of(adj, S)); sets.append((d, len(S), set(S)))
    dmax = max(s[0] for s in sets)
    kmax = max(s[1] for s in sets if s[0] == dmax)
    H = set()
    for d, k, S in sets:
        if d == dmax and k == kmax: H |= S
    return H

def vertex_connectivity(adj):
    V = list(adj); n = len(V)
    for k in range(0, n-1):
        for X in itertools.combinations(V, k):
            R = set(V) - set(X)
            if len(R) >= 2 and len(components(adj, R)) > 1: return k
    return n - 1

def epN(adj, S):
    S = set(S); return sum(1 for v in adj if v not in S and len(adj[v] & S) == 1)

def pN(adj, S):
    S = set(S); return sum(1 for v in adj if len(adj[v] & S) == 1)

def indep_domination_number(adj):
    V = list(adj)
    for k in range(1, len(V)+1):
        for D in itertools.combinations(V, k):
            Ds = set(D)
            if is_indep(adj, D) and all(v in Ds or adj[v] & Ds for v in V): return k

def complement(adj):
    V = set(adj); return {v: V - adj[v] - {v} for v in adj}

def szekeres_wilf(adj):
    # max over subgraphs of min degree = degeneracy (repeatedly delete a min-degree vertex)
    alive = set(adj); best = 0
    while alive:
        v = min(alive, key=lambda x: len(adj[x] & alive)); best = max(best, len(adj[v] & alive)); alive.remove(v)
    return best

def square(adj):
    D = dist_matrix(adj); return {v: {w for w in adj if w != v and D[v].get(w, 10**9) <= 2} for v in adj}

def k_independence_number(adj, k):
    V = list(adj)
    for size in range(len(V), 0, -1):
        for S in itertools.combinations(V, size):
            Ss = set(S)
            if all(len(adj[v] & Ss) <= k-1 for v in S): return size
    return 0

def welsh_powell_complement(adj):
    d = sorted(len(adj[v]) for v in adj); n = len(d)
    return max(k for k in range(1, n+1) if k + d[k-1] <= n)

def path_cover_number(adj):
    V = list(adj); n = len(V)
    # min number of paths = n - max edges in a linear forest; brute force over edge subsets is too slow; use DP over orderings
    best = n
    from functools import lru_cache
    idx = {v: i for i, v in enumerate(V)}
    @lru_cache(maxsize=None)
    def f(mask, last):
        # min paths to cover vertices in mask, last = end of current path (or -1)
        if mask == (1 << n) - 1: return 0
        res = 10**9
        for v in V:
            b = 1 << idx[v]
            if mask & b: continue
            if last != -1 and v in adj[V[last]]: res = min(res, f(mask | b, idx[v]))
            res = min(res, 1 + f(mask | b, idx[v]))
        return res
    return f(0, -1)
