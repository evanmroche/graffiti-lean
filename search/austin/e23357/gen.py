# Enumerate laws s = t of order <= MAXO over variables X,Y,Z (canonical renaming), excluding trivial ones.
import sys, itertools
MAXO = int(sys.argv[1])
V = ['X', 'Y', 'Z']
def shapes(k):
    if k == 0: return ['_']
    out = []
    for i in range(k):
        for l in shapes(i):
            for r in shapes(k - 1 - i): out.append((l, r))
    return out
def leaves(sh): return 1 if sh == '_' else leaves(sh[0]) + leaves(sh[1])
def fill(sh, it):
    if sh == '_': return next(it)
    return '(' + fill(sh[0], it) + '*' + fill(sh[1], it) + ')'
def canon(seq):
    m = {}; out = []
    for v in seq:
        if v not in m: m[v] = V[len(m)]
        out.append(m[v])
    return out
seen = set(); laws = []
for o1 in range(MAXO + 1):
    for o2 in range(MAXO + 1 - o1):
        for s1 in shapes(o1):
            for s2 in shapes(o2):
                n = leaves(s1) + leaves(s2)
                for vs in itertools.product(range(3), repeat=n):
                    c = canon(vs)
                    key = (repr(s1), repr(s2), tuple(c))
                    if key in seen: continue
                    seen.add(key)
                    l = fill(s1, iter(c[:leaves(s1)])); r = fill(s2, iter(c[leaves(s1):]))
                    if l == r: continue
                    laws.append(l + ' = ' + r)
for L in laws: print(L)
