# Search for a weak central groupoid of order N with a surjective homomorphism onto T
# (U = 0..c-1 maps to the out-degree-1 element of T, V = c..N-1 to the other):
# U*M, M*U ⊆ V and V*V ⊆ U. A model of order N not in {n^2, 2n^2} disproves the conjecture.
import sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
N=int(sys.argv[1]); c=N//2
DEG=list(map(int,sys.argv[2].split(','))) if len(sys.argv)>2 else None
U=list(range(c)); V=list(range(c,N)); inU=lambda x: x<c
def dom(a,b): return V if (inU(a) or inU(b)) else U
vid={}
def v(*k):
    if k not in vid: vid[k]=len(vid)+1
    return vid[k]
cl=[]
for a in range(N):
    for b in range(N):
        lits=[v('m',a,b,r) for r in dom(a,b)]
        cl.append(lits); cl+=CardEnc.atmost(lits,1,encoding=EncType.pairwise).clauses
def m(a,b,r): return v('m',a,b,r) if r in dom(a,b) else None
# x = (y x)(x (z y)): aux A(x,z,y,r) <- z*y=q & x*q=r
for x in range(N):
    for z in range(N):
        for y in range(N):
            for q in dom(z,y):
                for r in dom(x,q):
                    cl.append([-v('m',z,y,q),-v('m',x,q,r),v('A',x,z,y,r)])
for x in range(N):
    for y in range(N):
        for p in dom(y,x):
            for z in range(N):
                rs=set()
                for q in dom(z,y): rs.update(dom(x,q))
                for r in rs:
                    t=m(p,r,x); cc=[-v('m',y,x,p),-v('A',x,z,y,r)]
                    if t: cc.append(t)
                    cl.append(cc)
# edge vars + Lemma 1 (implied, helps propagation)
for x in range(N):
    for y in range(N):
        s1=[v('m',x,t,y) for t in range(N) if y in dom(x,t)]
        s2=[v('m',s,y,x) for s in range(N) if x in dom(s,y)]
        e=v('e',x,y)
        cl.append([-e]+s1 if s1 else [-e]); cl.append([-e]+s2 if s2 else [-e])
        for l in s1+s2: cl.append([-l,e])
if DEG:
    top=len(vid)
    for x in range(N):
        enc=CardEnc.equals(lits=[v('e',x,y) for y in range(N)],bound=DEG[x],top_id=top,encoding=EncType.seqcounter); top=max(top,enc.nv); cl.extend(enc.clauses)
        enc=CardEnc.equals(lits=[v('e',y,x) for y in range(N)],bound=DEG[x],top_id=top,encoding=EncType.seqcounter); top=max(top,enc.nv); cl.extend(enc.clauses)
if len(sys.argv)>3:
    Hs=[x for x in range(N) if DEG[x]==max(DEG)]; kmin=min(DEG)
    cl.append([v('m',w,w2,r) for w in Hs for w2 in Hs for r in dom(w,w2) if DEG[r]!=kmin])
# symmetry breaking: 0*0 = c
cl.append([v('m',0,0,c)])
print('N',N,'vars',len(vid),'clauses',len(cl),flush=True)
s=Cadical153(bootstrap_with=cl)
t=time.time(); res=s.solve(); print('SAT' if res else 'UNSAT',round(time.time()-t,1),'s',flush=True)
if res:
    mod=set(l for l in s.get_model() if l>0)
    M=[[next(r for r in dom(a,b) if v('m',a,b,r) in mod) for b in range(N)] for a in range(N)]
    print('verified',all(M[M[y][x]][M[x][M[z][y]]]==x for x in range(N) for y in range(N) for z in range(N)))
    print(' '.join(str(M[a][b]) for a in range(N) for b in range(N)))
