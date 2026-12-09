# "Painter" structure without E1485: a magma on N points with digraph x->y iff y in xM iff x in My,
# in-degree = out-degree = d(x), every fibre of L_p (R_r) over its image has N/d(p) (N/d(r))
# points, and pr is the unique minimum-degree midpoint of (p, r).  Does this force N = n^2 or 2n^2?
import sys, os, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
N=int(sys.argv[1]); k=int(sys.argv[2]); R=range(N)
degs=[d for d in range(k,N//k+1) if N%d==0]
vid={}
def v(*a):
    if a not in vid: vid[a]=len(vid)+1
    return vid[a]
for a in R:
    for b in R:
        for c in R: v('m',a,b,c)
        v('e',a,b)
        if a!=b: v('gt',a,b)
    for d in degs: v('d',a,d)
top=len(vid); cl=[]
def card(lits,b,sel):
    global top
    enc=CardEnc.equals(lits=lits,bound=b,top_id=top,encoding=EncType.seqcounter); top=max(top,enc.nv)
    cl.extend([c+[-s for s in sel] for c in enc.clauses])
for a in R:
    for b in R:
        lits=[v('m',a,b,c) for c in R]; cl.append(lits)
        cl.extend(CardEnc.atmost(lits,1,encoding=EncType.pairwise).clauses)
for x in R:
    for y in R:
        e=v('e',x,y); s1=[v('m',x,t,y) for t in R]; s2=[v('m',s,y,x) for s in R]
        cl.append([-e]+s1); cl.append([-e]+s2)
        for l in s1+s2: cl.append([-l,e])
for x in R:
    dl=[v('d',x,d) for d in degs]; cl.append(dl); cl.extend(CardEnc.atmost(dl,1,encoding=EncType.pairwise).clauses)
    for d in degs:
        card([v('e',x,y) for y in R],d,[v('d',x,d)])
        card([v('e',y,x) for y in R],d,[v('d',x,d)])
        for y in R:
            card([v('m',x,t,y) for t in R],N//d,[v('d',x,d),v('e',x,y)])
            card([v('m',s,x,y) for s in R],N//d,[v('d',x,d),v('e',y,x)])
for x in R:
    for y in R:
        if x==y: continue
        for dx in degs:
            for dy in degs:
                if dx<=dy: cl.append([-v('gt',x,y),-v('d',x,dx),-v('d',y,dy)])
for p in R:
    for r in R:
        for g in R:
            for w in R:
                if w!=g: cl.append([-v('m',p,r,g),-v('e',p,w),-v('e',w,r),v('gt',w,g)])
cl.append([v('d',0,k)])
s=Solver(name='cadical195',bootstrap_with=cl)
print('N',N,'k',k,'degs',degs,'clauses',len(cl),flush=True)
t=time.time(); res=s.solve(); print('SAT' if res else 'UNSAT',round(time.time()-t,1),'s',flush=True)
if res:
    mod=set(l for l in s.get_model() if l>0)
    M=[[next(c for c in R if v('m',a,b,c) in mod) for b in R] for a in R]
    d=[len(set(row)) for row in M]
    print('degrees',d)
    print('E1485',all(M[M[y][x]][M[x][M[z][y]]]==x for x in R for y in R for z in R))
    for row in M: print(' '.join(map(str,row)))
