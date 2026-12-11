import sys
exec(open('fix2.py').read().split('# final check')[0])
NORM = [t for t in CAND if not (isinstance(t, tuple) and t in forced)]
both = 0; ex = None
for x in NORM:
    for y in NORM:
        yx = op(y, x)
        if yx == (y, x): continue
        for z in NORM:
            yz = op(y, z); v = op(x, yz)
            if v != (x, yz):
                both += 1
                if ex is None: ex = (x, y, z, yx, yz, v)
print('S', S, 'triples with both y<>x and x<>(y<>z) collapsed:', both, ex)
