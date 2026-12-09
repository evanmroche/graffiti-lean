# Dilation-invariant ansatz for finite models of E20911: x = (y*y)*(((z*x)*x)*z).
# Carrier F_q, e = 0, automorphisms x -> l*x for all l in F_q^*.
#   0*y = beta*y,  x*y = x*phi(y/x) (x != 0),  phi a permutation of F_q, phi(0)=1, phi(1)=0.
# Finite models are unipotent quasigroups with x*e = x and ((z*x)*x)*z = L^{-1}(x), L(x) = e*x.
import sys, time
from pysat.solvers import Solver
from gf import field
p, k = int(sys.argv[1]), int(sys.argv[2])
q, ADD, MUL, NEG, INV = field(p, k)
F = range(q); Fs = range(1, q)
def div(a, b): return MUL[a][INV[b]]
found = 0
t0 = time.time()
for beta in Fs:
    if beta == 1: continue  # L = id contradicts L(x)*x = L^{-1}(x) with x*x = e
    vid = {}
    def P(t, v):
        if ('P', t, v) not in vid: vid[('P', t, v)] = len(vid) + 1
        return vid[('P', t, v)]
    def B(x, b):
        if ('B', x, b) not in vid: vid[('B', x, b)] = len(vid) + 1
        return vid[('B', x, b)]
    cl = []
    for t in F:
        cl.append([P(t, v) for v in F])
        for v in F:
            for w in range(v + 1, q): cl.append([-P(t, v), -P(t, w)])
    for v in F:
        cl.append([P(t, v) for t in F])
        for t in F:
            for s in range(t + 1, q): cl.append([-P(t, v), -P(s, v)])
    cl.append([P(0, 1)]); cl.append([P(1, 0)])
    # columns: psi(t) = phi(t)/t injective on F^* and never beta
    for t in Fs:
        cl.append([-P(t, MUL[beta][t])])
        for s in range(t + 1, q):
            for v in F:
                w = MUL[v][MUL[s][INV[t]]]  # phi(s)/s = v/t  <=> phi(s) = v*s/t
                cl.append([-P(t, v), -P(s, w)])
    def prod(a, b):  # returns either ('val', c) for a == 0, or ('phi', a, b/a)
        return None
    target = lambda x: div(x, beta)
    # z = 0: (beta x) * x = x/beta  -> phi(1/beta) = 1/beta^2
    ib = INV[beta]
    cl.append([P(ib, MUL[ib][ib])])
    # z = 1: B_x = (1*x)*x ; then B_x * 1 = x/beta
    for x in F:
        for a in F:  # 1*x = phi(x) = a
            if a == 0:
                cl.append([-P(x, 0), B(x, MUL[beta][x])])
            else:
                r = div(x, a)
                for w in F:
                    cl.append([-P(x, a), -P(r, w), B(x, MUL[a][w])])
        for b in F:
            tx = target(x)
            if b == 0:
                if beta != tx: cl.append([-B(x, 0)])
            else:
                cl.append([-B(x, b), P(INV[b], div(tx, b))])
    s = Solver(name='cadical195', bootstrap_with=cl)
    if s.solve():
        mdl = set(l for l in s.get_model() if l > 0)
        phi = [next(v for v in F if P(t, v) in mdl) for t in F]
        def op(a, b): return MUL[beta][b] if a == 0 else MUL[a][phi[div(b, a)]]
        Linv = lambda x: div(x, beta)
        ok = all(op(op(op(z, x), x), z) == Linv(x) for x in F for z in F)
        ok2 = all(op(op(y, y), op(op(op(z, x), x), z)) == x for x in F for y in F for z in F)
        print('q', q, 'beta', beta, 'MODEL', 'verified' if ok2 else 'NOT VERIFIED', phi, flush=True)
        found += 1
    s.delete()
print('q', q, 'DONE', 'found' if found else 'none', '%.1fs' % (time.time() - t0), flush=True)
