# Two-degree base case M = K ⊔ H, |K| = k*b (degree k), |H| = k^2 (degree k+b), with the proven
# structure added as implied clauses: edge variables, tight edges at K, unique 2-paths w->z when
# wz in H, fibre bounds, and symmetry breaking on the row of element 0.
# SAT with b < k => counterexample to the n^2 / 2n^2 question.
import sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
k=int(sys.argv[1]); b=int(sys.argv[2])
nK=k*b; nH=k*k; N=nK+nH; D=k+b
K=list(range(nK)); H=list(range(nK,N)); isK=lambda x: x<nK
vid={}
def v(*key):
    if key not in vid: vid[key]=len(vid)+1
    return vid[key]
cl=[]
def dom(a,c): return H if (isK(a) or isK(c)) else list(range(N))
def m(a,c,r): return v('m',a,c,r) if r in dom(a,c) else None
for a in range(N):
    for c in range(N):
        lits=[v('m',a,c,r) for r in dom(a,c)]
        cl.append(lits)
        cl += CardEnc.atmost(lits,1,encoding=EncType.pairwise).clauses
# E1485 via auxiliary e1(x,z,y,r): z*y=q, x*q=r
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
                    t=m(p,r,x); c=[-v('m',y,x,p),-v('A',x,z,y,r)]
                    if t: c.append(t)
                    cl.append(c)
# edge variables: e(x,y) <-> exists t x*t=y <-> exists s s*y=x  (Lemma 1)
def e(x,y): return v('e',x,y)
for x in range(N):
    for y in range(N):
        s1=[v('m',x,t,y) for t in range(N) if y in dom(x,t)]
        s2=[v('m',s,y,x) for s in range(N) if x in dom(s,y)]
        cl.append([-e(x,y)]+s1); cl.append([-e(x,y)]+s2)
        for l in s1+s2: cl.append([-l,e(x,y)])
# degrees
top=len(vid)
def card_eq(lits,bound):
    global top
    enc=CardEnc.equals(lits=lits,bound=bound,top_id=top,encoding=EncType.seqcounter); top=max(top,enc.nv); cl.extend(enc.clauses)
def card_le(lits,bound):
    global top
    enc=CardEnc.atmost(lits=lits,bound=bound,top_id=top,encoding=EncType.seqcounter); top=max(top,enc.nv); cl.extend(enc.clauses)
for x in range(N):
    deg=k if isK(x) else D
    card_eq([e(x,y) for y in range(N)],deg)
    card_eq([e(y,x) for y in range(N)],deg)
# K->H and H->K edges are tight: every 2-path through a K vertex, or starting/ending with a K-H edge, is good
for a in range(N):
    for vv in range(N):
        for z in range(N):
            if isK(vv) or isK(a) or isK(z):
                t=m(a,z,vv)
                c=[-e(a,vv),-e(vv,z)]
                if t: c.append(t)
                cl.append(c)
# w,z with w*z in H: unique 2-path (midpoint minimality with only two degrees)
for w in H:
    for z in range(N):
        for y in range(N):
            if isK(y): continue
            my=m(w,z,y)
            if my is None: continue
            for vv in range(N):
                if vv!=y: cl.append([-my,-e(w,vv),-e(vv,z)])
# fibre bounds: for a in H each L_a fibre has <= k elements; same for R_a
for a in H:
    for r in range(N):
        card_le([m(a,c,r) for c in range(N) if m(a,c,r)],k)
        card_le([m(c,a,r) for c in range(N) if m(c,a,r)],k)
# symmetry breaking: L_0 has fibres block_j = K-block j (b elements) + H-block j (k elements)
blocks=[list(range(j*b,(j+1)*b))+list(range(nK+j*k,nK+(j+1)*k)) for j in range(k)]
for j,Bj in enumerate(blocks):
    for x in Bj:
        for y in Bj:
            if x<y:
                for r in H: cl.append([-v('m',0,x,r),v('m',0,y,r)])
for j in range(k):
    for jj in range(j+1,k):
        x=blocks[j][0]; y=blocks[jj][0]
        for r in H: cl.append([-v('m',0,x,r),-v('m',0,y,r)])
print('k',k,'b',b,'N',N,'vars',top,'clauses',len(cl),flush=True)
s=Cadical153(bootstrap_with=cl)
t=time.time(); res=s.solve(); print('SAT' if res else 'UNSAT', round(time.time()-t,1),'s',flush=True)
if res:
    model=set(l for l in s.get_model() if l>0)
    M=[[next(r for r in dom(a,c) if v('m',a,c,r) in model) for c in range(N)] for a in range(N)]
    ok=all(M[M[y][x]][M[x][M[z][y]]]==x for x in range(N) for y in range(N) for z in range(N))
    print('verified',ok); print(' '.join(str(M[a][c]) for a in range(N) for c in range(N)))
