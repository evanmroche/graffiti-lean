import sys
from collections import Counter
exec(open('fix2.py').read().split('# final check')[0])
C = Counter(); ex = {}
for (u, v), x in forced.items():
    k = []
    if not isinstance(u, tuple): k.append('u-gen')
    else:
        h0, y = u
        k.append('xR' if (isinstance(h0, tuple) and h0[0] == y and h0[1] == x) else '-')
        k.append('vL' if (isinstance(v, tuple) and v[0] == x) else '-')
        k.append('v=y' if v == y else '')
    C[tuple(k)] += 1; ex.setdefault(tuple(k), (u, v, x))
for k, c in C.most_common(): print(c, k, ex[k] if c < 50 else '')
