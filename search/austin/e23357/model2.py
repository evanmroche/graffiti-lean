# Model attempt for E23357, rule G*:  <p, y> <> v = x  if  y<>x = p  and  v = x<>w  for some w in Img(L_y).
# Candidates for x: p[1] when p = <y, .> (default product), and v[0] when v is a pair.
# Candidates for w: v[1] (default x<>w), plus small terms (to witness collapses).
import sys
from functools import lru_cache
sys.setrecursionlimit(1000000)
GENS = ('a', 'b')
SMALL = []
@lru_cache(maxsize=None)
def op(u, v):
    if isinstance(u, tuple):
        p, y = u
        cands = []
        if isinstance(p, tuple) and p[0] == y: cands.append(p[1])
        if isinstance(v, tuple): cands.append(v[0])
        if v == y and isinstance(p, tuple) and p[0] == y: pass
        res = set()
        for x in cands:
            if x == u: continue
            if op(y, x) != p: continue
            ws = []
            if isinstance(v, tuple) and v[0] == x: ws.append(v[1])
            ws += SMALL
            for w in ws:
                if inImg(y, w) and op(x, w) == v:
                    res.add(x); break
        if len(res) > 1: raise Exception('conflict %r %r %r' % (u, v, res))
        if res: return res.pop()
    return (u, v)
@lru_cache(maxsize=None)
def inImg(y, q):
    if isinstance(q, tuple) and q[0] == y and op(y, q[1]) == q: return True
    for z in SMALL:
        if op(y, z) == q: return True
    # collapse witness z = <q, q'>: y = <p2, y2> with op(y2, q) = p2 and some q' in Img(y2)
    if isinstance(y, tuple):
        p2, y2 = y
        if op(y2, q) == p2:
            for g in GENS:
                z = (q, (y2, g))
                if op(y2, g) == (y2, g) and op(q, (y2, g)) == z and op(y, z) == q: return True
    return False
def terms(k):
    by = {0: list(GENS)}
    for n in range(1, k + 1):
        cur = []
        for i in range(n):
            for l in by[i]:
                for r in by[n - 1 - i]:
                    if op(l, r) == (l, r): cur.append((l, r))
        by[n] = cur
    return [t for n in range(k + 1) for t in by[n]]
def show(t): return t if not isinstance(t, tuple) else '(' + show(t[0]) + show(t[1]) + ')'
K = int(sys.argv[1]); KS = int(sys.argv[2]) if len(sys.argv) > 2 else 1
SMALL.extend(terms(KS)); op.cache_clear(); inImg.cache_clear()
U = terms(K)
bad = 0
for x in U:
    for y in U:
        for z in U:
            r = op(op(op(y, x), y), op(x, op(y, z)))
            if r != x:
                bad += 1
                if bad <= 6: print('FAIL x=%s y=%s z=%s  y<>x=%s (y<>x)<>y=%s y<>z=%s x<>(y<>z)=%s result=%s' % tuple(map(show, (x, y, z, op(y, x), op(op(y, x), y), op(y, z), op(x, op(y, z)), r))))
print('K', K, 'KS', KS, 'universe', len(U), 'failures', bad)
