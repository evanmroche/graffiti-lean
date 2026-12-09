# |K|=2, k=2 base case at order N=2c: U = K u U', V = H u V' (|U'|=c-2, |V'|=c-4).
# Integer feasibility of degree counts under PROVED constraints:
#  - U' degrees in [4, c) dividing N (degree 3 excluded by the Degree-3 Lemma); V' degrees even, in (2,c)
#  - every element has 1..k=2 tight out- and in-neighbours, of degree N/d, on the other side
#    (tight edges alternate between U and V); so n_d <= 2 m_{N/d}, m_e <= 2 n_{N/e} and both are
#    zero together
#  - degree-4 elements are clones with exactly 2 tight out- and 2 tight in-neighbours:
#    2 n_4 <= 2 m_{N/4} and m_{N/4} <= 2 n_4
#  - edge identity  sum_{U'} (d-2) = sum_{V'} d/2
#  - Hall from the k-regular U<->V pentagon graph (d d' >= N on edges), both directions
import sys
from z3 import *
def feasible(N):
    c=N//2
    du=[d for d in range(4,c) if N%d==0]
    dv=[d for d in range(3,c) if N%d==0 and d%2==0]
    n={d:Int('n%d'%d) for d in du}; m={e:Int('m%d'%e) for e in dv}
    s=Solver()
    for x in list(n.values())+list(m.values()): s.add(x>=0)
    s.add(Sum([n[d] for d in du]+[IntVal(0)])==c-2, Sum([m[e] for e in dv]+[IntVal(0)])==c-4)
    for d in du:
        e=N//d
        if e in m: s.add(n[d]<=2*m[e], m[e]<=2*n[d])
        else: s.add(n[d]==0)
    for e in dv:
        if N//e not in n: s.add(m[e]==0)
    if 4 in n and N//4 in m: s.add(n[4]<=m[N//4])
    s.add(n[4]>=1) if 4 in n else s.add(False)
    for e in dv:
        if e>N//4: s.add(m[e]==0)
    s.add(Sum([(d-2)*n[d] for d in du]+[IntVal(0)])==Sum([(e//2)*m[e] for e in dv]+[IntVal(0)]))
    # full degree lists including K (deg 2, count 2) and H (deg c, count 4)
    U=[(2,IntVal(2))]+[(d,n[d]) for d in du]; V=[(c,IntVal(4))]+[(e,m[e]) for e in dv]
    degs=sorted(set([2,c]+du+dv))
    for t in degs:
        # #{x in U: d<=t} <= #{y in V: d >= N/t} ; #{y in V: d<=t} <= #{x in U: d >= N/t}
        s.add(Sum([cnt for (d,cnt) in U if d<=t]+[IntVal(0)]) <= Sum([cnt for (d,cnt) in V if d*t>=N]+[IntVal(0)]))
        s.add(Sum([cnt for (d,cnt) in V if d<=t]+[IntVal(0)]) <= Sum([cnt for (d,cnt) in U if d*t>=N]+[IntVal(0)]))
    r=s.check()
    return r, (s.model() if r==sat else None)
for N in range(8,int(sys.argv[1])+1,8):
    r,mo=feasible(N)
    if r!=unsat: print(N,r,mo)
print('done')
