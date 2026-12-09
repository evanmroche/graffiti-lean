# gen_deg8: gen_deg7 with an O(N^4) encoding of E1485.
# General search for a weak central groupoid of order N with minimum degree k (no quotient
# assumed). Per-element degree variables over the divisors of N in [k, N/k], with the proven
# constraints: in-degree = out-degree, d(x)d(y) >= N on every edge, every 2-path whose first or
# second edge is tight (d d' = N) is good, at least one element of degree k.
import sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
N=int(sys.argv[1]); k=int(sys.argv[2]); D=N//k
degs=[d for d in range(k,D+1) if N%d==0]
import os as _os
BASE=int(_os.environ.get('BASE','0'))
c_=N//2
inU=lambda t: t<c_
def okm(p_,q_,r_):
    if not BASE: return True
    return inU(r_)==((not inU(p_)) and (not inU(q_)))
vid={}
def v(*a):
    if a not in vid: vid[a]=len(vid)+1
    return vid[a]
import os
OFF=set(os.environ.get('OFF','').split(','))
from pysat.solvers import Solver as _Solver
_S=_Solver(name=os.environ.get('SOLVER','cadical153'))
class _CL:
    n=0
    def append(self,c): _S.add_clause(c); _CL.n+=1
    def __iadd__(self,cs):
        for c in cs: _S.add_clause(c); _CL.n+=1
        return self
cl=_CL()
R=range(N)
for a in R:
    for b in R:
        lits=[v('m',a,b,r) for r in R if okm(a,b,r)]; cl.append(lits); cl+=CardEnc.atmost(lits,1,encoding=EncType.pairwise).clauses
        for r in R:
            if not okm(a,b,r): cl.append([-v('m',a,b,r)])
# E1485 in O(N^4): B(x,y,s) <=> s in x.I(y) (forced true by q->y, xq=s); then (yx)s = x.
for x in R:
    for y in R:
        for q in R:
            for s_ in R:
                if okm(x,q,s_): cl.append([-v('e',q,y),-v('m',x,q,s_),v('B',x,y,s_)])
for x in R:
    for y in R:
        for p in R:
            if not okm(y,x,p): continue
            for s_ in R:
                if okm(p,s_,x): cl.append([-v('m',y,x,p),-v('B',x,y,s_),v('m',p,s_,x)])
                else: cl.append([-v('m',y,x,p),-v('B',x,y,s_)])
for x in R:
    for y in R:
        e=v('e',x,y); s1=[v('m',x,t,y) for t in R]; s2=[v('m',s,y,x) for s in R]
        cl.append([-e]+s1); cl.append([-e]+s2)
        for l in s1+s2: cl.append([-l,e])
for x in R:
    for d in degs: v('d',x,d)
for _a in R:
    for _b in R:
        if _a!=_b: v('gt',_a,_b)
top=len(vid)
for x in R:
    dl=[v('d',x,d) for d in degs]; cl.append(dl); cl+=CardEnc.atmost(dl,1,encoding=EncType.pairwise).clauses
    for d in degs:
        sel=v('d',x,d)
        for lits in ([v('e',x,y) for y in R],[v('e',y,x) for y in R]):
            enc=CardEnc.equals(lits=lits,bound=d,top_id=top,encoding=EncType.seqcounter); top=max(top,enc.nv)
            cl+=[c+[-sel] for c in enc.clauses]
for x in R:
    for y in R:
        for d1 in degs:
            for d2 in degs:
                if d1*d2<N and 'cor5' not in OFF: cl.append([-v('e',x,y),-v('d',x,d1),-v('d',y,d2)])
for a in R:
    for b in R:
        for z in R:
            for d1 in degs:
                d2=N//d1
                if d2 not in degs: continue
                # tight first edge a->b, or tight second edge b->z
                if 'tight' not in OFF:
                    cl.append([-v('e',a,b),-v('e',b,z),-v('d',a,d1),-v('d',b,d2),v('m',a,z,b)])
                    cl.append([-v('e',a,b),-v('e',b,z),-v('d',b,d1),-v('d',z,d2),v('m',a,z,b)])
# midpoint minimality: if a*z = g and a->v->z with v != g then d(v) > d(g)
for vv in R:
    for g in R:
        if vv==g: continue
        for dv in degs:
            for dg in degs:
                if dv<=dg: cl.append([-v('gt',vv,g),-v('d',vv,dv),-v('d',g,dg)])
for a in R:
    for z in R:
        for g in R:
            for vv in R:
                if vv==g: continue
                if 'mid' not in OFF: cl.append([-v('m',a,z,g),-v('e',a,vv),-v('e',vv,z),v('gt',vv,g)])
NK=int(os.environ.get('NK','0')); NH=int(os.environ.get('NH','0')); KTAB=os.environ.get('KTAB','')
if NK:
    D_=N//k
    for x in range(N):
        HS=list(range(c_,c_+NH)) if BASE else list(range(NK,NK+NH))
        if x<NK: cl.append([v('d',x,k)])
        elif x in HS: cl.append([v('d',x,D_)])
        else:
            cl.append([-v('d',x,k)]); cl.append([-v('d',x,D_)])
    if KTAB:
        tab=list(map(int,KTAB.split(',')))
        for a in range(NK):
            for b in range(NK):
                cl.append([v('m',a,b,(c_ if BASE else NK)+tab[a*NK+b])])
else:
    cl.append([v('d',0,k)])
# symmetry breaking: the fibres of L_0 are the contiguous blocks of size D (0 lies in block 0)
blocks=[list(range(j*D,(j+1)*D)) for j in range(k)] if not int(os.environ.get('NK','0')) else []
for Bj in blocks:
    for x in Bj[1:]:
        for r in R: cl.append([-v('m',0,Bj[0],r),v('m',0,x,r)])
for j in (range(k) if not int(os.environ.get('NK','0')) else []):
    for jj in range(j+1,k):
        for r in R: cl.append([-v('m',0,blocks[j][0],r),-v('m',0,blocks[jj][0],r)])
if BASE:
    for x_ in R:
        if not inU(x_):
            for d_ in degs:
                if d_%2: cl.append([-v('d',x_,d_)])
print('N',N,'k',k,'degs',degs,'vars',top,'clauses',_CL.n,flush=True)
s=_S; t=time.time(); res=s.solve()
print('SAT' if res else 'UNSAT',round(time.time()-t,1),'s',flush=True)
if res:
    mod=set(l for l in s.get_model() if l>0)
    M=[[next(r for r in R if v('m',a,b,r) in mod) for b in R] for a in R]
    print('verified',all(M[M[y][x]][M[x][M[z][y]]]==x for x in R for y in R for z in R))
    print(' '.join(str(M[a][b]) for a in R for b in R))
