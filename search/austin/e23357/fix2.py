# Least fixed point of collapses forced by E23357 on valuations x,y,z drawn from small normal terms
# (intermediate products unbounded). Detects conflicts: a pair forced to two different values.
import sys
S = int(sys.argv[1]); GENS = list(sys.argv[2]) if len(sys.argv) > 2 else ['a', 'b']
forced = {}
def op(u, v):
    return forced.get((u, v), (u, v))
def size(t): return 0 if not isinstance(t, tuple) else 1 + size(t[0]) + size(t[1])
def gen_terms(k):
    by = {0: GENS[:]}
    for n in range(1, k + 1):
        by[n] = [(l, r) for i in range(n) for l in by[i] for r in by[n - 1 - i]]
    return [t for n in range(k + 1) for t in by[n]]
CAND = gen_terms(S)
conflicts = 0; rounds = 0
while True:
    rounds += 1; changed = False
    NORM = [t for t in CAND if not (isinstance(t, tuple) and t in forced)]
    for x in NORM:
        for y in NORM:
            u = op(op(y, x), y)
            for z in NORM:
                v = op(x, op(y, z))
                cur = op(u, v)
                if cur == x: continue
                if (u, v) in forced:
                    conflicts += 1
                    if conflicts <= 5: print('CONFLICT u=%r v=%r has %r needs %r (x=%r y=%r z=%r)' % (u, v, forced[(u, v)], x, x, y, z))
                    continue
                forced[(u, v)] = x; changed = True
    NORM2 = [t for t in CAND if not (isinstance(t, tuple) and t in forced)]
    print('round', rounds, 'forced', len(forced), 'conflicts', conflicts, 'normal candidates', len(NORM2), flush=True)
    if not changed or rounds > 40: break
# final check of the law on the normal candidates
bad = 0
NORM = [t for t in CAND if not (isinstance(t, tuple) and t in forced)]
for x in NORM:
    for y in NORM:
        for z in NORM:
            if op(op(op(y, x), y), op(x, op(y, z))) != x: bad += 1
print('S', S, 'normal', len(NORM), 'forced', len(forced), 'conflicts', conflicts, 'law failures', bad)
