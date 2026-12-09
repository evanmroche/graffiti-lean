# Consistency test of reg20911 chain clauses: for random g, the clauses for x (with Rv set to actual values)
# are satisfied iff K holds at (x, z=1) directly.
import random
from groups import semidirect, dicyclic, A4
def check(T, trials=300):
    n = len(T); H = range(n); Hs = list(range(1, n)); E = n
    inv = [next(b for b in H if T[a][b] == 0) for a in H]
    agree = dis = holds = 0
    for _ in range(trials):
        c = random.choice(Hs); perm = Hs[:]; random.shuffle(perm); g = dict(zip(Hs, perm))
        cinv = inv[c]
        def op(a, b):
            if a == E: return E if b == E else T[b][c]
            if b == E: return a
            if a == b: return E
            return T[a][g[T[inv[a]][b]]]
        for x in Hs:
            direct = op(op(op(0, x), x), 0) == T[x][cinv]
            # clause evaluation
            p = g[x]
            r = E if p == x else T[p][g[T[inv[p]][x]]]
            target = T[x][cinv]
            if r == E: cl = (x == T[c][c])
            elif r == 0: cl = False
            else:
                want = T[inv[r]][target]
                cl = want != 0 and g[inv[r]] == want
            holds += direct
            if cl == direct: agree += 1
            else: dis += 1
    return agree, dis, holds
for T in [semidirect(7, 1, 1), semidirect(5, 2, 4), dicyclic(3), A4, semidirect(3, 4, 2)]:
    print(len(T), check(T))
