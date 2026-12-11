# Exhaustive search, loop form of E20911: finite loops (Q,*,e=0) with ((a*z)*b)*b = z where b = lambda(a), b*a = e.
# lambda is fixed to a canonical permutation with cycle type CT on {1..N-1} (parts >= 5 by Lemma 3).
# Equivalence with E20911: u.v := u // v (right division of the loop); see notes/austin/E20911.md.
import sys, os, time
from pysat.solvers import Solver
N = int(sys.argv[1]); CT = list(map(int, sys.argv[2].split('.'))); R = range(N)
lam = [0] * N; pos = 1
for ln in CT:
    cyc = list(range(pos, pos + ln)); pos += ln
    for i, c in enumerate(cyc): lam[c] = cyc[(i - 1) % ln]   # lambda maps each element to its predecessor
assert pos == N
rho = [0] * N
for a in R: rho[lam[a]] = a
m = lambda a, b, c: 1 + (a * N + b) * N + c
cl = []
for a in R:
    for b in R:
        cl.append([m(a, b, c) for c in R])
        for c in R:
            for c2 in range(c + 1, N): cl.append([-m(a, b, c), -m(a, b, c2)])
for a in R:
    for c in R:
        cl.append([m(a, b, c) for b in R]); cl.append([m(b, a, c) for b in R])
        for b in R:
            for b2 in range(b + 1, N):
                cl.append([-m(a, b, c), -m(a, b2, c)]); cl.append([-m(b, a, c), -m(b2, a, c)])
for a in R:
    cl.append([m(0, a, a)]); cl.append([m(a, 0, a)])
    cl.append([m(lam[a], a, 0)]); cl.append([m(a, rho[a], 0)])
    cl.append([m(a, lam[a], lam[lam[a]])])          # a * a^lambda = a^lambda lambda
    cl.append([m(a, a, rho[rho[a]])])               # a * a = a^rho rho
    cl.append([m(rho[a], a, lam[a])])               # a^rho * a = a^lambda
# identity: L_a = R_b^{-2}, b = lambda(a):  a*z = w and w*b = v  ->  v*b = z ; and  w*b = v and v*b = z -> a*z = w
for a in R:
    b = lam[a]
    for z in R:
        for w in R:
            for v in R:
                cl.append([-m(a, z, w), -m(w, b, v), m(v, b, z)])
                cl.append([-m(w, b, v), -m(v, b, z), m(a, z, w)])
s = Solver(name='cadical195', bootstrap_with=cl)
t = time.time(); r = s.solve()
print('N', N, 'CT', sys.argv[2], 'SAT' if r else 'UNSAT', round(time.time() - t, 1), 's', flush=True)
if r:
    mod = set(l for l in s.get_model() if l > 0)
    T = [[next(c for c in R if m(a, b, c) in mod) for b in R] for a in R]
    # convert to E20911 quasigroup: u.v = u // v  (w with w*v = u)
    D = [[next(w for w in R if T[w][v] == u) for v in R] for u in R]
    ok = all(D[x][x] == D[0][0] for x in R) and all(D[D[y][y]][D[D[D[z][x]][x]][z]] == x for x in R for y in R for z in R)
    print('E20911 verified', ok); print(D)
