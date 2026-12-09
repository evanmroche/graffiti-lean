# Search for a weak central groupoid of order N with a surjective homomorphism onto a given
# small WCG Q (table given), with prescribed class sizes. argv: Qtable(row-major, comma) sizes(comma)
import sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
Qv=list(map(int,sys.argv[1].split(','))); m=int(round(len(Qv)**.5)); Q=[Qv[i*m:(i+1)*m] for i in range(m)]
sizes=list(map(int,sys.argv[2].split(','))); N=sum(sizes)
DR=[tuple(map(int,t.split('-'))) for t in sys.argv[3].split(',')] if len(sys.argv)>3 else None  # per class lo-hi degree
cls=[]; q=[]
for i,s in enumerate(sizes):
    cls.append(list(range(len(q),len(q)+s))); q+= [i]*s
def dom(a,b): return cls[Q[q[a]][q[b]]]
vid={}
def v(*k):
    if k not in vid: vid[k]=len(vid)+1
    return vid[k]
cl=[]
for a in range(N):
    for b in range(N):
        lits=[v('m',a,b,r) for r in dom(a,b)]
        cl.append(lits); cl+=CardEnc.atmost(lits,1,encoding=EncType.pairwise).clauses
def mm(a,b,r): return v('m',a,b,r) if r in dom(a,b) else None
for x in range(N):
    for z in range(N):
        for y in range(N):
            for qq in dom(z,y):
                for r in dom(x,qq):
                    cl.append([-v('m',z,y,qq),-v('m',x,qq,r),v('A',x,z,y,r)])
for x in range(N):
    for y in range(N):
        for p in dom(y,x):
            for z in range(N):
                rs=set()
                for qq in dom(z,y): rs.update(dom(x,qq))
                for r in rs:
                    t=mm(p,r,x); cc=[-v('m',y,x,p),-v('A',x,z,y,r)]
                    if t: cc.append(t)
                    cl.append(cc)
for x in range(N):
    for y in range(N):
        s1=[v('m',x,t,y) for t in range(N) if y in dom(x,t)]
        s2=[v('m',s,y,x) for s in range(N) if x in dom(s,y)]
        e=v('e',x,y)
        cl.append([-e]+s1 if s1 else [-e]); cl.append([-e]+s2 if s2 else [-e])
        for l in s1+s2: cl.append([-l,e])
if DR:
    top=len(vid)
    for x in range(N):
        lo,hi=DR[q[x]]
        for lits in ([v('e',x,y) for y in range(N)],[v('e',y,x) for y in range(N)]):
            for enc in (CardEnc.atleast(lits=lits,bound=lo,top_id=top,encoding=EncType.seqcounter),CardEnc.atmost(lits=lits,bound=hi,top_id=top,encoding=EncType.seqcounter)):
                top=max(top,enc.nv); cl.extend(enc.clauses)
print('N',N,'Q',m,'sizes',sizes,'vars',len(vid),'clauses',len(cl),flush=True)
s=Cadical153(bootstrap_with=cl)
t=time.time(); res=s.solve(); print('SAT' if res else 'UNSAT',round(time.time()-t,1),'s',flush=True)
if res:
    mod=set(l for l in s.get_model() if l>0)
    M=[[next(r for r in dom(a,b) if v('m',a,b,r) in mod) for b in range(N)] for a in range(N)]
    print('verified',all(M[M[y][x]][M[x][M[z][y]]]==x for x in range(N) for y in range(N) for z in range(N)))
    print(' '.join(str(M[a][b]) for a in range(N) for b in range(N)))
