# Minimal GF(p^k): elements are ints 0..q-1 (base-p digits = polynomial coefficients).
import itertools
def _polymulmod(a, b, mod, p):
    # a, b, mod: coefficient lists low->high; mod monic of degree k
    k = len(mod) - 1
    res = [0] * (2 * k)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] = (res[i + j] + x * y) % p
    for d in range(len(res) - 1, k - 1, -1):
        c = res[d]
        if c:
            for i in range(k + 1):
                res[d - k + i] = (res[d - k + i] - c * mod[i]) % p
    return res[:k]
def field(p, k):
    q = p ** k
    def toc(x): return [(x // p ** i) % p for i in range(k)]
    def fromc(c): return sum(v * p ** i for i, v in enumerate(c))
    if k == 1:
        mod = [0, 1]
    else:
        for tail in itertools.product(range(p), repeat=k):
            mod = list(tail) + [1]
            if mod[0] == 0: continue
            # irreducible iff x^(p^k) = x mod f and gcd conditions; brute: check the multiplicative group has an element of order q-1
            ok = True
            # test: no roots / factors by trying to build a field and checking every nonzero has an inverse
            elems = [toc(x) for x in range(q)]
            one = toc(1)
            inv_ok = True
            for x in range(1, q):
                if not any(_polymulmod(elems[x], elems[y], mod, p) == one for y in range(1, q)):
                    inv_ok = False; break
            if inv_ok: break
    add = [[fromc([(a + b) % p for a, b in zip(toc(x), toc(y))]) for y in range(q)] for x in range(q)]
    mul = [[fromc(_polymulmod(toc(x), toc(y), mod, p)) if k > 1 else (x * y) % p for y in range(q)] for x in range(q)]
    neg = [next(y for y in range(q) if add[x][y] == 0) for x in range(q)]
    inv = [None] + [next(y for y in range(1, q) if mul[x][y] == 1) for x in range(1, q)]
    return q, add, mul, neg, inv
