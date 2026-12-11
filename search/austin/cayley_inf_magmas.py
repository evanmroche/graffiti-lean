# Left-invariant magmas on G u {inf}: G acts by left multiplication and fixes inf.
#   x<>y = x g(x^-1 y) (g may take the value inf), x<>inf = x a1 (or inf), inf<>y = y a2 (or inf), inf<>inf = inf.
# By invariance the law holds iff it holds with y in {1, inf}; x, z range over G u {inf}.
import sys, time, itertools
from pysat.solvers import Solver
from groups import catalogue
from cay import LAWS
def solve(law, T):
    n = len(T); H = range(n); INF = n; D = list(range(n + 1))
    inv = [next(b for b in H if T[a][b] == 0) for a in H]
    vid = {}
    def V(*a):
        if a not in vid: vid[a] = len(vid) + 1
        return vid[a]
    cl = []
    def onehot(name, idx):
        cl.append([V(name, idx, v) for v in D])
        for v in D:
            for w in range(v + 1, n + 1): cl.append([-V(name, idx, v), -V(name, idx, w)])
    for t in H: onehot('g', t)
    onehot('a1', 0); onehot('a2', 0)
    term = LAWS[law]; subs = []
    def walk(t):
        if isinstance(t, tuple): walk(t[0]); walk(t[1]); subs.append(t)
    walk(term)
    def deps(t):
        if not isinstance(t, tuple): return {t}
        return deps(t[0]) | deps(t[1])
    DOM = {'x': D, 'z': D, 'y': [0, INF]}
    def asg(dl):
        dl = sorted(dl)
        for vals in itertools.product(*[DOM[v] for v in dl]): yield dict(zip(dl, vals))
    def key(t, A): return tuple(A[v] for v in sorted(deps(t)))
    def opts(c, A):
        if not isinstance(c, tuple): return [(A[c], None)]
        return [(v, -V('s', c, key(c, A), v)) for v in D]
    def prod_cases(a, b):
        # list of (literal or None, result) alternatives for a<>b
        if a < n and b < n:
            d = T[inv[a]][b]
            return [(V('g', d, gv), (T[a][gv] if gv < n else INF)) for gv in D]
        if a < n and b == INF:
            return [(V('a1', 0, gv), (T[a][gv] if gv < n else INF)) for gv in D]
        if a == INF and b < n:
            return [(V('a2', 0, gv), (T[b][gv] if gv < n else INF)) for gv in D]
        return [(None, INF)]
    for t in subs:
        for A in asg(deps(t)):
            for a, la in opts(t[0], A):
                for b, lb in opts(t[1], A):
                    base = [l for l in (la, lb) if l is not None]
                    for lit, r in prod_cases(a, b):
                        c = base + ([-lit] if lit is not None else [])
                        if t is term:
                            if r != A['x']: cl.append(c)
                        else:
                            cl.append(c + [V('s', t, key(t, A), r)])
    s = Solver(name='cadical195', bootstrap_with=cl)
    t0 = time.time(); r = s.solve(); dt = time.time() - t0
    res = None
    if r:
        m = set(l for l in s.get_model() if l > 0)
        g = [next(v for v in D if V('g', t, v) in m) for t in H]
        a1 = next(v for v in D if V('a1', 0, v) in m); a2 = next(v for v in D if V('a2', 0, v) in m)
        def op(a, b):
            if a < n and b < n:
                gv = g[T[inv[a]][b]]; return T[a][gv] if gv < n else INF
            if a < n: return T[a][a1] if a1 < n else INF
            if b < n: return T[b][a2] if a2 < n else INF
            return INF
        def ev(t, x, y, z):
            if t == 'x': return x
            if t == 'y': return y
            if t == 'z': return z
            return op(ev(t[0], x, y, z), ev(t[1], x, y, z))
        ok = all(ev(term, x, y, z) == x for x in D for y in D for z in D)
        res = (ok, g, a1, a2)
    s.delete()
    return r, dt, res
if __name__ == '__main__':
    laws = sys.argv[1].split(','); lo, hi = int(sys.argv[2]), int(sys.argv[3])
    for name, T in catalogue(lo, hi):
        for law in laws:
            r, dt, res = solve(law, T)
            print(law, name, len(T) + 1, 'SAT' if r else 'UNSAT', '%.1fs' % dt, res if r else '', flush=True)
