# Finite model search (N >= 2) for the four open order-5 laws (one per duality class), O(N^4) clauses.
#  E17260: x = (y*x) * (z*(x*(z*z)))
#  E20911: x = (y*y) * (((z*x)*x)*z)
#  E23337: x = ((y*x)*x) * (z*(x*z))
#  E23357: x = ((y*x)*y) * (x*(y*z))
import sys, time
from pysat.solvers import Solver
law=sys.argv[1]; N=int(sys.argv[2]); R=range(N)
vid={}
def v(*a):
    if a not in vid: vid[a]=len(vid)+1
    return vid[a]
cl=[]
for a in R:
    for b in R:
        lits=[v('m',a,b,c) for c in R]; cl.append(lits)
        for c in R:
            for c2 in range(c+1,N): cl.append([-v('m',a,b,c),-v('m',a,b,c2)])
M=lambda a,b,c: v('m',a,b,c)
if law=='17260':
    for x in R:
        for y in R:
            for p in R: cl.append([-M(y,x,p),v('I',x,p)])          # I(x,p): p in M*x
    for x in R:
        for z in R:
            for s in R:
                for t in R: cl.append([-M(z,z,s),-M(x,s,t),v('T',x,z,t)])
    for x in R:
        for z in R:
            for t in R:
                for w in R: cl.append([-v('T',x,z,t),-M(z,t,w),v('W',x,z,w)])
    for x in R:
        for z in R:
            for p in R:
                for w in R: cl.append([-v('I',x,p),-v('W',x,z,w),M(p,w,x)])
elif law=='20911':
    for y in R:
        for s in R: cl.append([-M(y,y,s),v('S',s)])
    for x in R:
        for z in R:
            for p in R:
                for q in R: cl.append([-M(z,x,p),-M(p,x,q),v('P',x,z,q)])
    for x in R:
        for z in R:
            for q in R:
                for u in R: cl.append([-v('P',x,z,q),-M(q,z,u),v('U',x,z,u)])
    for x in R:
        for z in R:
            for s in R:
                for u in R: cl.append([-v('S',s),-v('U',x,z,u),M(s,u,x)])
elif law=='23337':
    for x in R:
        for y in R:
            for p in R:
                for a in R: cl.append([-M(y,x,p),-M(p,x,a),v('A',x,a)])
    for x in R:
        for z in R:
            for q in R:
                for w in R: cl.append([-M(x,z,q),-M(z,q,w),v('W',x,w)])
    for x in R:
        for a in R:
            for w in R: cl.append([-v('A',x,a),-v('W',x,w),M(a,w,x)])
elif law=='23357':
    for x in R:
        for y in R:
            for p in R:
                for a in R: cl.append([-M(y,x,p),-M(p,y,a),v('A',x,y,a)])
    for y in R:
        for z in R:
            for q in R: cl.append([-M(y,z,q),v('E',y,q)])
    for x in R:
        for y in R:
            for q in R:
                for s in R: cl.append([-v('E',y,q),-M(x,q,s),v('Q',x,y,s)])
    for x in R:
        for y in R:
            for a in R:
                for s in R: cl.append([-v('A',x,y,a),-v('Q',x,y,s),M(a,s,x)])
import os
if law=='20911' and os.environ.get('DERIVED'):
    # proved for finite models: unique square e=0, x*e=x, e* is a permutation
    for y in R: cl.append([M(y,y,0)])
    for x in R: cl.append([M(x,0,x)])
    for t in R: cl.append([M(0,b,t) for b in R])   # L_e surjective
    if os.environ.get('CYC'):
        # impose an automorphism sigma fixing e=0 and cycling 1..N-1
        m_=N-1
        sg=lambda t: 0 if t==0 else (t % m_)+1
        for a in R:
            for b in R:
                for c in R: cl.append([-M(a,b,c),M(sg(a),sg(b),sg(c))])
    if os.environ.get('CYCK'):
        # impose an automorphism sigma fixing e=0 with K cycles of equal length on 1..N-1
        K_=int(os.environ['CYCK']); m_=(N-1)//K_; assert m_*K_==N-1
        sg=lambda t: 0 if t==0 else 1+((t-1)//m_)*m_+((t-1)%m_+1)%m_
        for a in R:
            for b in R:
                for c in R: cl.append([-M(a,b,c),M(sg(a),sg(b),sg(c))])
    CT=os.environ.get('CT')
    if CT:
        # fix L = e* to a canonical permutation with cycle type CT on {1..N-1}
        parts=list(map(int,CT.split('.'))); pos=1
        for ln in parts:
            cyc=list(range(pos,pos+ln)); pos+=ln
            for i,c in enumerate(cyc): cl.append([M(0,c,cyc[(i+1)%ln])])
        assert pos==N
        if os.environ.get('LAUT'):
            # ansatz: L itself is an automorphism
            Lp=[0]*N; pos=1
            for ln in parts:
                cyc=list(range(pos,pos+ln)); pos+=ln
                for i,c in enumerate(cyc): Lp[c]=cyc[(i+1)%ln]
            for a in R:
                for b in R:
                    for c in R: cl.append([-M(a,b,c),M(Lp[a],Lp[b],Lp[c])])
    # proved: every left multiplication L_s is a bijection (finite models are quasigroups)
    for a in R:
        for t in R:
            cl.append([M(a,b,t) for b in R])
            for b in R:
                for b2 in range(b+1,N): cl.append([-M(a,b,t),-M(a,b2,t)])
    # proved: every right multiplication R_z is a bijection
    for z in R:
        for t in R:
            cl.append([M(a,z,t) for a in R])
            for a in R:
                for a2 in range(a+1,N): cl.append([-M(a,z,t),-M(a2,z,t)])
else:
    # light symmetry breaking: 0*0 in {0,1}
    cl.append([M(0,0,0)]+([M(0,0,1)] if N>1 else []))
s=Solver(name='cadical195',bootstrap_with=cl); t=time.time(); r=s.solve()
print(law,N,'SAT' if r else 'UNSAT',round(time.time()-t,1),'s',flush=True)
if r:
    mod=set(l for l in s.get_model() if l>0)
    T=[[next(c for c in R if M(a,b,c) in mod) for b in R] for a in R]
    def chk(T):
        m=lambda a,b:T[a][b]
        f={'17260':lambda x,y,z:m(m(y,x),m(z,m(x,m(z,z)))),
           '20911':lambda x,y,z:m(m(y,y),m(m(m(z,x),x),z)),
           '23337':lambda x,y,z:m(m(m(y,x),x),m(z,m(x,z))),
           '23357':lambda x,y,z:m(m(m(y,x),y),m(x,m(y,z)))}[law]
        return all(f(x,y,z)==x for x in R for y in R for z in R)
    print('verified',chk(T)); print(T)
