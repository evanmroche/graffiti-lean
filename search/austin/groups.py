# Small finite groups as multiplication tables (elements 0..n-1, identity 0).
from math import gcd
def from_op(elems, op):
    idx = {g: i for i, g in enumerate(elems)}
    T = [[idx[op(a, b)] for b in elems] for a in elems]
    # move identity to 0
    e = next(i for i in range(len(elems)) if all(T[i][j] == j for j in range(len(elems))))
    perm = list(range(len(elems))); perm[0], perm[e] = perm[e], perm[0]
    inv = {p: i for i, p in enumerate(perm)}
    return [[inv[T[perm[a]][perm[b]]] for b in range(len(elems))] for a in range(len(elems))]
def semidirect(n, m, r):  # Z_n x| Z_m, b acts by a -> r^b a ; needs r^m = 1 mod n
    assert pow(r, m, n) == 1 % n
    el = [(a, b) for b in range(m) for a in range(n)]
    return from_op(el, lambda x, y: ((x[0] + pow(r, x[1], n) * y[0]) % n, (x[1] + y[1]) % m))
def direct(T1, T2):
    n1, n2 = len(T1), len(T2)
    el = [(a, b) for a in range(n1) for b in range(n2)]
    return from_op(el, lambda x, y: (T1[x[0]][y[0]], T2[x[1]][y[1]]))
def cyc(n): return semidirect(n, 1, 1)
def perm_group(gens):
    n = len(gens[0]); idp = tuple(range(n))
    comp = lambda p, q: tuple(p[q[i]] for i in range(n))  # p after q
    seen = {idp}; frontier = [idp]
    while frontier:
        nf = []
        for g in frontier:
            for h in gens:
                k = comp(g, h)
                if k not in seen: seen.add(k); nf.append(k)
        frontier = nf
    el = sorted(seen)
    return from_op(el, comp)
def dicyclic(n):  # order 4n: <a, x | a^2n = 1, x^2 = a^n, x a x^-1 = a^-1>
    el = [(k, s) for s in range(2) for k in range(2 * n)]
    def op(p, q):
        (k1, s1), (k2, s2) = p, q
        if s1 == 0: return ((k1 + k2) % (2 * n), s2)
        if s2 == 0: return ((k1 - k2) % (2 * n), 1)
        return ((k1 - k2 + n) % (2 * n), 0)
    return from_op(el, op)
def mat_group(gens, p):
    def mul(A, B): return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(2)) % p for j in range(2)) for i in range(2))
    I = ((1, 0), (0, 1)); seen = {I}; fr = [I]
    while fr:
        nf = []
        for g in fr:
            for h in gens:
                k = mul(g, h)
                if k not in seen: seen.add(k); nf.append(k)
        fr = nf
    return from_op(sorted(seen), mul)
A4 = perm_group([(1, 2, 0, 3), (1, 0, 3, 2)])
S4 = perm_group([(1, 2, 3, 0), (1, 0, 2, 3)])
S3 = semidirect(3, 2, 2)
SL23 = mat_group([((1, 1), (0, 1)), ((0, 2), (1, 0))], 3)
def is_abelian(T): return all(T[a][b] == T[b][a] for a in range(len(T)) for b in range(len(T)))
def catalogue(nmin, nmax):
    out = []
    for n in range(nmin, nmax + 1):
        # metacyclic Z_a x| Z_b
        for a in range(1, n + 1):
            if n % a: continue
            b = n // a
            for r in range(1, a + 1):
                if a > 1 and gcd(r, a) != 1: continue
                if pow(r, b, a) != 1 % a: continue
                if a == 1 and r > 1: continue
                out.append(('Z%d:%d^Z%d' % (a, r, b), semidirect(a, b, r % a if a > 1 else 0)))
        if n % 4 == 0 and n >= 8: out.append(('Dic%d' % n, dicyclic(n // 4)))
    # products with small non-abelian groups
    smalls = [('S3', S3), ('A4', A4), ('Q8', dicyclic(2)), ('D4', semidirect(4, 2, 3)), ('SL23', SL23), ('S4', S4)]
    for name, T in smalls:
        for k in range(1, nmax // len(T) + 1):
            if nmin <= len(T) * k <= nmax:
                out.append((name + 'xZ%d' % k, direct(T, cyc(k))))
                if k % 2 == 0 and k >= 4: out.append((name + 'xZ2xZ%d' % (k // 2), direct(T, direct(cyc(2), cyc(k // 2)))))
    for a in range(2, nmax + 1):
        for b in range(2, nmax // a + 1):
            if nmin <= a * b <= nmax and a <= b and b % a == 0:
                out.append(('Z%dxZ%d' % (a, b), direct(cyc(a), cyc(b))))
    for a, b, c in [(2, 2, 2), (2, 2, 4), (2, 2, 6), (2, 2, 8), (2, 4, 4), (3, 3, 3), (2, 2, 10), (2, 2, 12), (2, 2, 14), (2, 4, 8), (2, 2, 2)]:
        n = a * b * c
        if nmin <= n <= nmax: out.append(('Z%dxZ%dxZ%d' % (a, b, c), direct(cyc(a), direct(cyc(b), cyc(c)))))
    for k in [4, 5]:
        if nmin <= 2 ** k <= nmax: out.append(('Z2^%d' % k, perm_group_elem_ab(k)))
    return out
def perm_group_elem_ab(k):
    el = list(range(2 ** k)); return from_op(el, lambda x, y: x ^ y)
