# Base case M = K ∪ H: |K| = k*b (degree k), |H| = k^2 (degree k+b). SAT => counterexample to n^2/2n^2.
import sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
k=int(sys.argv[1]); b=int(sys.argv[2])
nK=k*b; nH=k*k; N=nK+nH; D=k+b
Kset=range(nK); Hset=range(nK,N)
vid={}
def v(*key):
    if key not in vid: vid[key]=len(vid)+1
    return vid[key]
cl=[]
def allowed(a,c_):
    return True
def dom(a,b_):
    # O(z) ⊆ H for z in K ; I(z) ⊆ H for z in K  => products involving a K element lie in H
    if a<nK or b_<nK: return list(Hset)
    return list(range(N))
for a in range(N):
    for bb in range(N):
        lits=[v('m',a,bb,c) for c in dom(a,bb)]
        cl.append(lits)
        for i in range(len(lits)):
            for j in range(i+1,len(lits)): cl.append([-lits[i],-lits[j]])
def mv(a,bb,c): return v('m',a,bb,c) if c in dom(a,bb) else None
for x in range(N):
    for z in range(N):
        for y in range(N):
            for q in dom(z,y):
                for r in dom(x,q):
                    cl.append([-v('m',z,y,q),-v('m',x,q,r),v('e',x,z,y,r)])
for x in range(N):
    for y in range(N):
        for p in dom(y,x):
            for z in range(N):
                rs=set()
                for q in dom(z,y): rs.update(dom(x,q))
                for r in rs:
                    t=mv(p,r,x); c=[-v('m',y,x,p),-v('e',x,z,y,r)]
                    if t: c.append(t)
                    cl.append(c)
# degree constraints via image indicators
imgs={}
for a in range(N):
    deg = k if a<nK else D
    img=[]
    for c in range(N):
        ic=v('img',a,c)
        srcs=[v('m',a,bb,c) for bb in range(N) if c in dom(a,bb)]
        cl.append([-ic]+srcs)
        for s in srcs: cl.append([-s,ic])
        img.append(ic)
    imgs[a]=(img,deg)
top=len(vid)
for a in range(N):
    img,deg=imgs[a]
    enc=CardEnc.equals(lits=img,bound=deg,top_id=top,encoding=EncType.seqcounter)
    top=max(top,enc.nv)
    cl.extend(enc.clauses)
# symmetry breaking: 0*0 = nK (first H element)
cl.append([v('m',0,0,nK)])
print('k',k,'b',b,'N',N,'vars',len(vid),'clauses',len(cl),flush=True)
s=Cadical153(bootstrap_with=cl)
t=time.time(); res=s.solve(); print('SAT' if res else 'UNSAT', round(time.time()-t,1),'s',flush=True)
if res:
    model=set(l for l in s.get_model() if l>0)
    M=[[next(c for c in dom(a,bb) if v('m',a,bb,c) in model) for bb in range(N)] for a in range(N)]
    ok=all(M[M[y][x]][M[x][M[z][y]]]==x for x in range(N) for y in range(N) for z in range(N))
    print('verified',ok); print(' '.join(str(M[a][bb]) for a in range(N) for bb in range(N)))
