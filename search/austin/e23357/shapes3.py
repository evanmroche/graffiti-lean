import sys
from collections import Counter
exec(open('fix2.py').read().split('# final check')[0])
def path_to(t, target, path=''):
    if t == target: return path or 'self'
    if isinstance(t, tuple):
        r = path_to(t[0], target, path + 'L')
        if r: return r
        return path_to(t[1], target, path + 'R')
    return None
C = Counter(); ex = {}
for (u, v), x in forced.items():
    p, y = u
    if isinstance(v, tuple) and v[0] == x: k = 'v=<x,.>'
    else:
        py = path_to(y, v); px = path_to(x, v)
        k = 'v=y.' + py if py else ('v=x.' + px if px else 'other')
    C[k] += 1; ex.setdefault(k, (u, v, x))
for k, c in C.most_common(): print(c, k, ex[k] if c < 200 else '')
