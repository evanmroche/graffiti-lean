# Translation-invariant cyclotomic ansatz for E20911 on Q = {e} u F_q (q prime), c = 1:
#   k*j = k + f(j-k),  f(d) = alpha_{i(d)} d^m, i(d) = index of the coset of d in F_q^*/(F_q^*)^r.
import sys, itertools
from math import gcd
def prim_root(q):
    fac = [p for p in range(2, q) if (q - 1) % p == 0 and all(p % r for r in range(2, int(p ** .5) + 1))]
    for g in range(2, q):
        if all(pow(g, (q - 1) // p, q) != 1 for p in fac): return g
def run(q, r):
    g = prim_root(q)
    log = [None] * q; t = 1
    for k in range(q - 1): log[t] = k; t = t * g % q
    found = 0
    for m in range(1, q - 1):
        if gcd(m, q - 1) != 1: continue
        ci = lambda d: log[d] % r
        cm1 = ci(q - 1)
        a_fixed = (-2 * pow(pow(q - 1, m, q), q - 2, q)) % q   # alpha for coset of -1: alpha*(-1)^m = -2
        others = [i for i in range(r) if i != cm1]
        for vals in itertools.product(range(1, q), repeat=len(others)):
            al = [0] * r; al[cm1] = a_fixed
            for i, v in zip(others, vals): al[i] = v
            F = lambda d: al[log[d] % r] * pow(d, m, q) % q
            E = q
            def op(a, b):
                if a == E: return E if b == E else (b + 1) % q
                if b == E: return a
                if a == b: return E
                return (a + F((b - a) % q)) % q
            ok = True
            for x in range(1, q):
                if op(op(op(0, x), x), 0) != (x - 1) % q: ok = False; break
            if not ok: continue
            f = [None] + [F(d) for d in range(1, q)]
            if len(set(f[1:])) != q - 1 or 0 in f[1:]: continue
            gg = set((f[d] - d) % q for d in range(1, q))
            if len(gg) != q - 1 or 1 in gg: continue
            Q = list(range(q)) + [E]
            if all(op(op(y, y), op(op(op(z, x), x), z)) == x for x in Q for y in [0] for z in Q) and all(op(y, y) == E for y in Q):
                print('MODEL q', q, 'r', r, 'm', m, 'alpha', al, flush=True); found += 1
    return found
r = int(sys.argv[1]); lo, hi = int(sys.argv[2]), int(sys.argv[3])
for q in range(max(lo, 5), hi + 1):
    if any(q % p == 0 for p in range(2, int(q ** .5) + 1)): continue
    if (q - 1) % r: continue
    n = run(q, r)
    print('q', q, 'r', r, 'found', n, flush=True)
