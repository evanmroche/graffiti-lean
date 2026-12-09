# Independent check: n = 2*3*5*7^3*11*13^10. Enumerate ALL divisor pairs (a,b), c = n/(ab), compute ab+bc+ca.
from itertools import product
n = 15604202692388310
fac = {2:1,3:1,5:1,7:3,11:1,13:10}
P = 1
for p,e in fac.items(): P *= p**e
assert P == n, (P, n)
divs = [1]
for p,e in fac.items():
    divs = [d*p**k for d in divs for k in range(e+1)]
divs.sort()
print("tau =", len(divs))
best = None; arg = set()
for a in divs:
    m = n // a
    for b in divs:
        if m % b: continue
        c = m // b
        e2 = a*b + b*c + c*a
        t = tuple(sorted((a,b,c)))
        if best is None or e2 < best:
            best = e2; arg = {t}
        elif e2 == best:
            arg.add(t)
print("min e2 =", best)
print("minimizers:", sorted(arg))
for t in sorted(arg):
    a,b,c = t
    print(t, "product ok:", a*b*c == n, "half-surface:", a*b+b*c+c*a, "surface:", 2*(a*b+b*c+c*a))
# also list the next few values
vals = {}
for a in divs:
    m = n // a
    for b in divs:
        if m % b: continue
        c = m // b
        t = tuple(sorted((a,b,c)))
        vals[t] = a*b+b*c+c*a
srt = sorted(set(vals.values()))[:5]
for v in srt:
    print(v, [t for t in vals if vals[t]==v])
