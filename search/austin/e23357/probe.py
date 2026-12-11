# In the greedy free E23357 magma (closure over seeds with <= S products), check which inner products collapse.
import sys
exec(open('fix2.py').read().split('# final check')[0].replace("S = int(sys.argv[1])", "S = int(sys.argv[1])"))
NORM = [t for t in CAND if not (isinstance(t, tuple) and t in forced)]
c_yx = c_P = c_yz = c_Q = 0; tot = 0; ex = {}
for x in NORM:
    for y in NORM:
        yx = op(y, x); P = op(yx, y)
        if yx != (y, x): c_yx += 1
        if P != (yx, y): c_P += 1; ex.setdefault('P', (x, y, yx, P))
        for z in NORM:
            yz = op(y, z); Qv = op(x, yz); tot += 1
            if yz != (y, z): c_yz += 1
            if Qv != (x, yz): c_Q += 1; ex.setdefault('Q', (x, y, z, yz, Qv))
print('pairs', len(NORM) ** 2, 'y<>x collapsed', c_yx, '(y<>x)<>y collapsed', c_P)
print('triples', tot, 'y<>z collapsed', c_yz, 'x<>(y<>z) collapsed', c_Q)
print(ex)
