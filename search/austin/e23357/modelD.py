# Structural definition D of the (conjectural) free E23357 magma.
#   op(u, v) = x  iff  u = <p, y>,  x in Cand = {p_R if p = <y, .>} u {v_L if v is a pair},
#                      op(y, x) == p,  and  v in L_x(Im L_y);  otherwise op(u, v) = <u, v>.
# Existential predicates are decided by searching witnesses among subterms of the inputs,
# results of op on them, and fresh generators (depth-limited).
import sys, itertools
from functools import lru_cache
sys.setrecursionlimit(10**6)
FRESH = ['g%d' % i for i in range(3)]
def subterms(t, acc):
    acc.add(t)
    if isinstance(t, tuple): subterms(t[0], acc); subterms(t[1], acc)
    return acc
@lru_cache(maxsize=None)
def op(u, v):
    if isinstance(u, tuple):
        p, y = u
        cands = []
        if isinstance(p, tuple) and p[0] == y: cands.append(p[1])
        if isinstance(v, tuple) and v[0] not in cands: cands.append(v[0])
        res = [x for x in cands if op(y, x) == p and inLxImLy(x, y, v)]
        if len(set(res)) > 1: raise Exception('AMBIGUOUS %r %r %r' % (u, v, res))
        if res: return res[0]
    return (u, v)
@lru_cache(maxsize=None)
def inIm(y, q):
    if isinstance(q, tuple) and q[0] == y and op(y, q[1]) == q: return True
    if isinstance(y, tuple) and op(y[1], q) == y[0]:
        # witness z = <q, <y', g>> with a fresh generator g
        for g in FRESH:
            z = (q, (y[1], g))
            if op(y, z) == q: return True
    return False
@lru_cache(maxsize=None)
def inLxImLy(x, y, v):
    # exists q with inIm(y, q) and op(x, q) == v
    if isinstance(v, tuple) and v[0] == x and inIm(y, v[1]) and op(x, v[1]) == v: return True
    if not isinstance(x, tuple): return False
    # collapse x<>q -> v : candidate q's: q = <v, w>, or q in Im(L_y) built from pieces of y, v, x
    pool = set()
    for t in (x, y, v): subterms(t, pool)
    base = list(pool) + FRESH
    qs = set(base)
    for a in base:
        if isinstance(a, tuple) or a in FRESH:
            for b in base: qs.add(op(a, b))
    for w in list(base):
        qs.add((v, w))
        if isinstance(y, tuple): qs.add((v, (y[1], w)))
    for q in qs:
        if inIm(y, q) and op(x, q) == v: return True
    return False
def size(t): return 0 if not isinstance(t, tuple) else 1 + size(t[0]) + size(t[1])
def terms(k, gens):
    by = {0: list(gens)}
    for n in range(1, k + 1):
        by[n] = [(l, r) for i in range(n) for l in by[i] for r in by[n - 1 - i] if op(l, r) == (l, r)]
    return [t for n in range(k + 1) for t in by[n]]
def show(t): return t if not isinstance(t, tuple) else '(' + show(t[0]) + show(t[1]) + ')'
if __name__ == '__main__':
    K = int(sys.argv[1]); gens = list(sys.argv[2]) if len(sys.argv) > 2 else ['a', 'b']
    U = terms(K, gens); bad = 0; Pcol = 0
    for x in U:
        for y in U:
            if op(op(y, x), y) != (op(y, x), y): Pcol += 1
            for z in U:
                r = op(op(op(y, x), y), op(x, op(y, z)))
                if r != x:
                    bad += 1
                    if bad <= 5: print('FAIL x=%s y=%s z=%s y<>x=%s y<>z=%s x<>(y<>z)=%s res=%s' % tuple(map(show, (x, y, z, op(y, x), op(y, z), op(x, op(y, z)), r))))
    print('K', K, 'gens', gens, 'universe', len(U), 'law failures', bad, '(y<>x)<>y collapses', Pcol)
