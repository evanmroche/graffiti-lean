# Left-invariant (Cayley) magmas on a group G: x<>y = x * g(x^-1 y), g: G -> G arbitrary.
# Left translations by G are automorphisms, so a law holds iff it holds with y = 1.
# Generic encoding: every subterm s of the law gets one-hot value variables V[s][x][z][v].
import sys, time, itertools
from pysat.solvers import Solver
from groups import catalogue
LAWS = {  # trees over 'x','y','z'; tuple = product
 '23357': ((('y','x'),'y'), ('x',('y','z'))),
 '23653': ((('y','z'),'x'), ('z',('x','z'))),
 '23337': ((('y','x'),'x'), ('z',('x','z'))),
 '23354': ((('y','x'),'y'), ('x',('x','z'))),
 '17260': (('y','x'), ('z',('x',('z','z')))),
 '28740': (((('y','y'),'x'),'y'), ('x','z')),
 '20911': (('y','y'), ((('z','x'),'x'),'z')),
 '677': ('y', ('x', (('y','x'),'y'))),
 '25087': (('y',('x',('x','y'))), ('z','z')),
}
def solve(law, T):
    n = len(T); H = range(n)
    inv = [next(b for b in H if T[a][b] == 0) for a in H]
    vid = {}
    def V(*a):
        if a not in vid: vid[a] = len(vid) + 1
        return vid[a]
    cl = []
    for t in H:
        cl.append([V('g', t, v) for v in H])
        for v in H:
            for w in range(v + 1, n): cl.append([-V('g', t, v), -V('g', t, w)])
    term = LAWS[law]
    subs = []
    def walk(t):
        if isinstance(t, tuple): walk(t[0]); walk(t[1]); subs.append(t)
    walk(term)
    def val(t, x, z, v):  # literal "subterm t evaluates to v" ; leaves are fixed
        if t == 'x': return True if v == x else False
        if t == 'z': return True if v == z else False
        if t == 'y': return True if v == 0 else False
        return V('s', t, x, z, v)
    def leafval(t, x, z):
        return x if t == 'x' else z if t == 'z' else 0
    def deps(t):
        if t in ('x', 'z'): return {t}
        if t == 'y': return set()
        return deps(t[0]) | deps(t[1])
    def asg(dl):  # all assignments of the variables in dl
        dl = sorted(dl)
        for vals in itertools.product(H, repeat=len(dl)): yield dict(zip(dl, vals))
    def key(t, A):
        return tuple(A[v] for v in sorted(deps(t)))
    def opts(c, A):
        if c == 'x': return [(A['x'], None)]
        if c == 'z': return [(A['z'], None)]
        if c == 'y': return [(0, None)]
        return [(v, -V('s', c, key(c, A), v)) for v in H]
    for t in subs:
        for A in asg(deps(t)):
            for a, la in opts(t[0], A):
                for b, lb in opts(t[1], A):
                    d = T[inv[a]][b]
                    base = [l for l in (la, lb) if l is not None]
                    if t is term:
                        cl.append(base + [V('g', d, T[inv[a]][A['x']])])
                    else:
                        for gv in H:
                            cl.append(base + [-V('g', d, gv), V('s', t, key(t, A), T[a][gv])])
    s = Solver(name='cadical195', bootstrap_with=cl)
    t0 = time.time(); r = s.solve(); dt = time.time() - t0
    res = None
    if r:
        m = set(l for l in s.get_model() if l > 0)
        g = [next(v for v in H if V('g', t, v) in m) for t in H]
        op = lambda a, b: T[a][g[T[inv[a]][b]]]
        def ev(t, x, y, z):
            if t == 'x': return x
            if t == 'y': return y
            if t == 'z': return z
            return op(ev(t[0], x, y, z), ev(t[1], x, y, z))
        ok = all(ev(term, x, y, z) == x for x in H for y in H for z in H)
        res = (ok, g)
    s.delete()
    return r, dt, res
if __name__ == '__main__':
    laws = sys.argv[1].split(','); lo, hi = int(sys.argv[2]), int(sys.argv[3])
    for name, T in catalogue(lo, hi):
        for law in laws:
            r, dt, res = solve(law, T)
            print(law, name, len(T), 'SAT' if r else 'UNSAT', '%.1fs' % dt, res if r else '', flush=True)
