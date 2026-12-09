# Models of E20911 x = (y*y)*(((z*x)*x)*z) with an automorphism group H fixing e and regular on Q\{e}.
# Q = {e} u H; x*x = e, x*e = x, e*y = y c, x*y = x g(x^-1 y) (x != y in H), g a permutation of H\{1}.
import sys, time
from pysat.solvers import Solver
from groups import catalogue
def solve(name, T):
    n = len(T); H = range(n); Hs = range(1, n)
    inv = [next(b for b in H if T[a][b] == 0) for a in H]
    E = n  # index of e
    res = []
    for c in Hs:
        cinv = inv[c]; cm2 = T[cinv][cinv]
        if cm2 == 0: continue
        vid = {}
        def V(*a):
            if a not in vid: vid[a] = len(vid) + 1
            return vid[a]
        G = lambda t, v: V('G', t, v)
        Rv = lambda x, r: V('R', x, r)
        cl = []
        for t in Hs:
            cl.append([G(t, v) for v in Hs])
            for v in Hs:
                for w in range(v + 1, n): cl.append([-G(t, v), -G(t, w)])
        for v in Hs:
            cl.append([G(t, v) for t in Hs])
            for t in Hs:
                for s in range(t + 1, n): cl.append([-G(t, v), -G(s, v)])
        # columns: t -> t^-1 g(t) injective, never c
        for t in Hs:
            for v in Hs:
                if T[inv[t]][v] == c: cl.append([-G(t, v)])
        for t in Hs:
            for s in range(t + 1, n):
                for v in Hs:
                    # t^-1 v = s^-1 w  <=> w = s t^-1 v
                    w = T[T[s][inv[t]]][v]
                    if w != 0: cl.append([-G(t, v), -G(s, w)])
        cl.append([G(cinv, cm2)])
        for x in Hs:
            for p in Hs:
                if p == x:
                    cl.append([-G(x, p), Rv(x, E)])
                else:
                    u = T[inv[p]][x]
                    for w in Hs: cl.append([-G(x, p), -G(u, w), Rv(x, T[p][w])])
            target = T[x][cinv]
            for r in list(H) + [E]:
                if r == E:
                    if x != T[c][c]: cl.append([-Rv(x, E)])
                elif r == 0: cl.append([-Rv(x, 0)])
                else:
                    want = T[inv[r]][target]
                    if want == 0: cl.append([-Rv(x, r)])
                    else: cl.append([-Rv(x, r), G(inv[r], want)])
        s = Solver(name='cadical195', bootstrap_with=cl)
        if s.solve():
            m = set(l for l in s.get_model() if l > 0)
            g = {t: next(v for v in Hs if G(t, v) in m) for t in Hs}
            def op(a, b):
                if a == E: return E if b == E else T[b][c]
                if b == E: return a
                if a == b: return E
                return T[a][g[T[inv[a]][b]]]
            Q = list(H) + [E]
            isq = all(len({op(a, b) for b in Q}) == n + 1 and len({op(b, a) for b in Q}) == n + 1 for a in Q)
            ok = all(op(op(y, y), op(op(op(z, x), x), z)) == x for x in Q for y in Q for z in Q)
            res.append((c, ok, isq, g))
            print(name, 'c', c, 'MODEL order', n + 1, 'E20911 verified' if ok else 'NOT VERIFIED', 'quasigroup' if isq else '', flush=True)
            s.delete()
            return res
        s.delete()
    return res
if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    for name, T in catalogue(lo, hi):
        t0 = time.time()
        r = solve(name, T)
        print(name, 'order', len(T) + 1, 'found' if r else 'none', '%.1fs' % (time.time() - t0), flush=True)
