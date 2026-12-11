# Experimental "pairs with collapses" model for E23357:  x = ((y<>x)<>y)<>(x<>(y<>z)).
# Terms: generators are str, products are tuples (u, v). op(u, v) returns (u, v) unless a collapse rule fires.
import sys, itertools
from functools import lru_cache
sys.setrecursionlimit(100000)
RULES = set(sys.argv[1].split(',')) if len(sys.argv) > 1 else {'G'}
@lru_cache(maxsize=None)
def op(u, v):
    # Rule G: <y<>x, y> <> <x, q> = x   (q unrestricted when 'Gfree', else q must have left component y or be default-looking)
    if isinstance(u, tuple) and isinstance(v, tuple):
        p, y = u; x, q = v
        if op(y, x) == p:
            if 'Gfree' in RULES: return x
            if 'G' in RULES and inImg(y, q): return x
    # Rule H: <y<>x, y> <> y = x  when x = <y'<>y, y'>
    if 'H' in RULES and isinstance(u, tuple) and u[1] == v:
        p, y = u
        # find x with op(y, x) == p: default case p = (y, x)
        if isinstance(p, tuple) and p[0] == y:
            x = p[1]
            if op(y, x) == p and isinstance(x, tuple):
                pp, yy = x
                if op(yy, y) == pp: return x
    return (u, v)
@lru_cache(maxsize=None)
def inImg(y, q):
    # is there z with op(y, z) == q ?
    if isinstance(q, tuple) and q[0] == y and op(y, q[1]) == q: return True      # default product
    if isinstance(y, tuple):                                                       # rule-G collapse: y = <y2<>q, y2>, z = <q, q'>
        p2, y2 = y
        if op(y2, q) == p2: return True
    if 'H' in RULES and isinstance(y, tuple):                                      # rule-H collapse: y = <z<>q, z>, q = <y'<>z, y'>
        p2, z = y
        if isinstance(q, tuple) and op(z, q) == p2 and op(q[1], z) == q[0]: return True
    return False
def size(t): return 0 if not isinstance(t, tuple) else 1 + size(t[0]) + size(t[1])
def terms(k, gens=('a', 'b')):
    by = {0: list(gens)}
    for n in range(1, k + 1):
        cur = []
        for i in range(n):
            for l in by[i]:
                for r in by[n - 1 - i]:
                    if op(l, r) == (l, r): cur.append((l, r))
        by[n] = cur
    return [t for n in range(k + 1) for t in by[n]]
def show(t): return t if not isinstance(t, tuple) else '(' + show(t[0]) + show(t[1]) + ')'
K = int(sys.argv[2]) if len(sys.argv) > 2 else 2
U = terms(K)
bad = 0
for x in U:
    for y in U:
        for z in U:
            r = op(op(op(y, x), y), op(x, op(y, z)))
            if r != x:
                bad += 1
                if bad <= 8: print('FAIL x=%s y=%s z=%s  y<>x=%s (y<>x)<>y=%s y<>z=%s x<>(y<>z)=%s result=%s' % tuple(map(show, (x, y, z, op(y, x), op(op(y, x), y), op(y, z), op(x, op(y, z)), r))))
print('rules', sorted(RULES), 'K', K, 'universe', len(U), 'failures', bad)
