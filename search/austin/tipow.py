# Translation-invariant power-map ansatz for E20911 on Q = {e} u F_q (q prime):
#   k*k = e, k*e = k, e*e = e, e*k = k + c (c = 1 by scaling), k*j = k + f(j - k), f(d) = 2 d^m (m odd, gcd(m, q-1) = 1).
# Checks the derived conditions, then verifies E20911 on the full table for any survivor.
import sys
from math import gcd
def quick(q, m):
    # K at z = 0 for a few x using lazy evaluation
    E = q
    F = lambda d: 2 * pow(d, m, q) % q
    def op(a, b):
        if a == E: return E if b == E else (b + 1) % q
        if b == E: return a
        if a == b: return E
        return (a + F((b - a) % q)) % q
    for x in range(1, min(q, 40)):
        if op(op(op(0, x), x), 0) != (x - 1) % q: return False
    return True
def check(q, m):
    if not quick(q, m): return False
    f = [None] + [2 * pow(d, m, q) % q for d in range(1, q)]
    if len(set(f[1:])) != q - 1 or 0 in f[1:]: return False
    g = set((f[d] - d) % q for d in range(1, q))
    if len(g) != q - 1 or 1 in g: return False
    c = 1
    E = q
    def op(a, b):
        if a == E: return E if b == E else (b + c) % q
        if b == E: return a
        if a == b: return E
        return (a + f[(b - a) % q]) % q
    # K at z = 0 for every x (translation invariance), target L^{-1}(x) = x - c
    for x in range(1, q):
        if op(op(op(0, x), x), 0) != (x - c) % q: return False
    # full check of E20911
    Q = list(range(q)) + [E]
    sq = {op(y, y) for y in Q}
    if len(sq) != 1: return False
    s = sq.pop()
    return all(op(s, op(op(op(z, x), x), z)) == x for x in Q for z in Q)
def primes(lo, hi):
    return [p for p in range(max(lo, 3), hi + 1) if all(p % r for r in range(2, int(p ** 0.5) + 1))]
lo, hi = int(sys.argv[1]), int(sys.argv[2])
for q in primes(lo, hi):
    for m in range(1, q - 1, 2):
        if gcd(m, q - 1) != 1: continue
        if check(q, m): print('MODEL q', q, 'm', m, flush=True)
    if q % 500 < 5: print('done through', q, flush=True)
print('finished', lo, hi)
