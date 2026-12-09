# E20911 finite models with an automorphism sigma fixing the unique square e and cycling the other
# m = N-1 elements:  carrier {e} u Z_m,  k*k = e, k*e = k, e*k = k+c, e*e = e,
# k*j = k + f(j-k) (j != k) with f a permutation of Z_m\{0}.  The law (v) ((zx)x)z = L^{-1}x
# reduces (by translation invariance) to x = 0, i.e. conditions on f and c.  Verified at the end.
import sys, time
from math import gcd
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
m=int(sys.argv[1])
def divisors(n): return [d for d in range(1,n) if n%d==0]
found=False
for c in divisors(m):
    vid={}
    def F(d,v):
        d%=m; v%=m
        if (d,v) not in vid: vid[(d,v)]=len(vid)+1
        return vid[(d,v)]
    NZ=range(1,m)
    for d in NZ:
        for v in NZ: F(d,v)
    top=len(vid); cl=[]
    def card1(lits):
        global top
        enc=CardEnc.equals(lits=lits,bound=1,top_id=top,encoding=EncType.seqcounter); top=max(top,enc.nv); cl.extend(enc.clauses)
    for d in NZ: card1([F(d,v) for v in NZ])
    for v in NZ: card1([F(d,v) for d in NZ])
    # f(-c) = -2c  (needs -2c != 0)
    if (2*c)%m==0: continue
    cl.append([F(-c,-2*c)])
    for k in NZ:
        # p = k + f(-k)
        for p in range(m):
            if p==k%m: continue
            a=F(-k,p-k)
            if p==0:
                if (k+2*c)%m!=0: cl.append([-a])
                continue
            for q in range(m):
                if q==p: continue
                b=F(-p,q-p)
                if q==k%m: cl.append([-a,-b]); continue
                if (-c-q)%m==0: cl.append([-a,-b]); continue      # q*k = q+f(k-q) must be -c, f value nonzero
                cl.append([-a,-b,F(k-q,-c-q)])
    s=Solver(name='cadical195',bootstrap_with=cl); t=time.time(); r=s.solve()
    if r:
        mod=set(l for l in s.get_model() if l>0)
        f={d:next(v for v in NZ if F(d,v) in mod) for d in NZ}
        E=m; N=m+1; R=range(N)
        def mul(a,b):
            if a==E and b==E: return E
            if a==E: return (b+c)%m
            if b==E: return a
            if a==b: return E
            return (a+f[(b-a)%m])%m
        ok=all(mul(mul(y,y),mul(mul(mul(z,x),x),z))==x for x in R for y in R for z in R)
        print('m',m,'c',c,'SAT verified-E20911:',ok,'f',f,flush=True); found=True; break
    else:
        print('m',m,'c',c,'UNSAT',round(time.time()-t,2),'s',flush=True)
print('m',m,'DONE found' if found else 'DONE none')
