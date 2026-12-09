# Local (partial-model) test: can a finite model of E20911 have an L-cycle of length k?
# Elements: 0=e, 1..k = x_0..x_{k-1} with L x_i = x_{i+1}, k+1..k+M fresh; value INF = "outside the chosen set".
# A finite model with an L-k-cycle and >= k+1+M elements restricts to a solution (outside values -> INF).
import sys, time
from pysat.solvers import Solver
k, M = int(sys.argv[1]), int(sys.argv[2])
S = list(range(k + 1 + M)); INF = len(S); V = S + [INF]
orb = list(range(1, k + 1))
def Lof(a):
    if a == 0: return 0
    if 1 <= a <= k: return 1 + (a - 1 + 1) % k
    return None
def Linv(a):
    if a == 0: return 0
    if 1 <= a <= k: return 1 + (a - 1 - 1) % k
    return None
vid = {}
def v(*a):
    if a not in vid: vid[a] = len(vid) + 1
    return vid[a]
m = lambda a, b, c: v('m', a, b, c)
cl = []
for a in S:
    for b in S:
        cl.append([m(a, b, c) for c in V])
        for c in V:
            for c2 in V:
                if c < c2: cl.append([-m(a, b, c), -m(a, b, c2)])
for a in S:
    for c in S:
        for b in S:
            for b2 in S:
                if b < b2:
                    cl.append([-m(a, b, c), -m(a, b2, c)])   # rows injective
                    cl.append([-m(b, a, c), -m(b2, a, c)])   # columns injective
for a in S:
    cl.append([m(a, a, 0)]); cl.append([m(a, 0, a)])
for a in orb: cl.append([m(0, a, Lof(a))])
# e*f for fresh f is not in the orbit / e (injectivity of row e handles it)
# K: ((z x) x) z = L^{-1} x   <=>  e * (((z x) x) z) = x
for x in S:
    for z in S:
        for p in S:
            for q in S:
                cl.append([-m(z, x, p), -m(p, x, q), v('P', x, z, q)])
        for q in S:
            for r in S:
                cl.append([-v('P', x, z, q), -m(q, z, r), m(0, r, x)])
# facts valid in every finite model (all values lie in S for orbit elements):
#  (A) L(x)*x = L^{-1}(x)      (K with z = e, using q*e = q)
#  (B) L^{-2}(x)*x = x         (x/x = L^{-2}x)
for a in orb:
    cl.append([m(Lof(a), a, Linv(a))])
    cl.append([m(Linv(Linv(a)), a, a)])
# K with z = e for every x: (e x) x = L^{-1} x, so e*((e x) x) = x; outside values impossible
for x in S:
    for p in V:
        if p == INF: cl.append([-m(0, x, INF)]) if False else None
    for p in S:
        for q in V:
            if q == INF: cl.append([-m(0, x, p), -m(p, x, INF)])
            else: cl.append([-m(0, x, p), -m(p, x, q), m(0, q, x)])
s = Solver(name='cadical195', bootstrap_with=cl)
t = time.time(); r = s.solve()
print('k', k, 'M', M, 'SAT' if r else 'UNSAT', round(time.time() - t, 1), flush=True)
