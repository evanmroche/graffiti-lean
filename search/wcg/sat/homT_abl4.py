# Search for a weak central groupoid of order N with a surjective homomorphism onto T
# (U = 0..c-1 maps to the out-degree-1 element of T, V = c..N-1 to the other):
# U*M, M*U ⊆ V and V*V ⊆ U. A model of order N not in {n^2, 2n^2} disproves the conjecture.
import sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
N=int(sys.argv[1]); c=N//2
DEG=list(map(int,sys.argv[2].split(','))) if len(sys.argv)>2 else None
OFF=set(sys.argv[3].split(',')) if len(sys.argv)>3 else set()
FILT=sys.argv[4] if len(sys.argv)>4 else 'True'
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
FILT2=sys.argv[5] if len(sys.argv)>5 else 'True'
def keep(x,y,z): return eval(FILT2)
for x in range(N):
    for z in range(N):
        for y in range(N):
            if not keep(x,y,z): continue
            for q in dom(z,y):
                for r in dom(x,q):
                    cl.append([-v('m',z,y,q),-v('m',x,q,r),v('A',x,z,y,r)])
for x in range(N):
    for y in range(N):
        for p in dom(y,x):
            for z in range(N):
                if not keep(x,y,z): continue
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
        if 'deg' in OFF and DEG[x] not in (min(DEG),max(DEG)): continue
        if 'degall' in OFF: continue
        enc=CardEnc.equals(lits=[v('e',x,y) for y in range(N)],bound=DEG[x],top_id=top,encoding=EncType.seqcounter); top=max(top,enc.nv); cl.extend(enc.clauses)
        enc=CardEnc.equals(lits=[v('e',y,x) for y in range(N)],bound=DEG[x],top_id=top,encoding=EncType.seqcounter); top=max(top,enc.nv); cl.extend(enc.clauses)
if DEG:
    for x in range(N):
        for y in range(N):
            if DEG[x]*DEG[y]<N and 'forb' not in OFF: cl.append([-v('e',x,y)])
    for a in range(N):
        for b in range(N):
            for z in range(N):
                if ((DEG[a]*DEG[b]==N and 'tight1' not in OFF) or (DEG[b]*DEG[z]==N and 'tight2' not in OFF)):
                    t=m(a,z,b); cc=[-v('e',a,b),-v('e',b,z)]
                    if t: cc.append(t)
                    cl.append(cc)
    # midpoint minimality: a->v->z with v != az forces d(v) > d(az)
    for a in range(N):
        for z in range(N):
            for g in dom(a,z):
                for vv in range(N):
                    if vv!=g and DEG[vv]<=DEG[g] and 'mid' not in OFF:
                        cl.append([-v('m',a,z,g),-v('e',a,vv),-v('e',vv,z)])
    # fibre sizes: |L_x^{-1}(y)| <= N/d(x), |R_x^{-1}(y)| <= N/d(x)
    top=max(top,len(vid))
    for x in range(N):
        f=N//DEG[x]
        for y in range(N):
            for lits in ([v('m',x,t,y) for t in range(N) if y in dom(x,t)],[v('m',t,x,y) for t in range(N) if y in dom(t,x)]):
                if len(lits)>f and 'fib' not in OFF:
                    enc=CardEnc.atmost(lits=lits,bound=f,top_id=top,encoding=EncType.seqcounter); top=max(top,enc.nv); cl.extend(enc.clauses)
if 'kkfix' in OFF:
    # extreme pattern: K = {0..k-1} (first entries), H = first k*k elements of V; K x K -> H bijective
    kk_=DEG.count(min(DEG)); Hs=[x for x in range(c,N) if DEG[x]==max(DEG)]
    TAB=list(map(int,FILT.split(','))) if FILT.count(',')>3 else [a*kk_+b for a in range(kk_) for b in range(kk_)]
    for a in range(kk_):
        for b in range(kk_):
            cl.append([v('m',a,b,Hs[TAB[a*kk_+b]])])
# symmetry breaking: 0*0 = c
cl.append([v('m',0,0,c)]) if 'kkfix' not in OFF else None
print('N',N,'vars',len(vid),'clauses',len(cl),flush=True)
s=Cadical153(bootstrap_with=cl)
t=time.time(); res=s.solve(); print('SAT' if res else 'UNSAT',round(time.time()-t,1),'s',flush=True)
if res:
    mod=set(l for l in s.get_model() if l>0)
    M=[[next(r for r in dom(a,b) if v('m',a,b,r) in mod) for b in range(N)] for a in range(N)]
    print('verified',all(M[M[y][x]][M[x][M[z][y]]]==x for x in range(N) for y in range(N) for z in range(N)))
    print(' '.join(str(M[a][b]) for a in range(N) for b in range(N)))
