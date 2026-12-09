import sys, time, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
N=int(sys.argv[1]); hom=len(sys.argv)>2 and sys.argv[2]=='hom'
half=N//2
def cls(a): return 0 if a<half else 1   # 0 = low (h-class), 1 = high (u-class)
def allowed(a,b):
    if not hom: return range(N)
    # T: 1*1 -> 0? we use phi: low=0, high=1, table T: 0*0=1, else 0
    t = 1 if (cls(a)==0 and cls(b)==0) else 0
    return range(half,N) if t==1 else range(0,half)
vid={}
def v(*k):
    if k not in vid: vid[k]=len(vid)+1
    return vid[k]
cl=[]
for a in range(N):
    for b in range(N):
        lits=[v('m',a,b,c) for c in allowed(a,b)]
        cl.append(lits)
        for i in range(len(lits)):
            for j in range(i+1,len(lits)): cl.append([-lits[i],-lits[j]])
def mv(a,b,c):
    return v('m',a,b,c) if c in allowed(a,b) else None
# e[x,z,y,r] <- m[z][y][q] & m[x][q][r]
for x in range(N):
    for z in range(N):
        for y in range(N):
            for q in allowed(z,y):
                for r in allowed(x,q):
                    cl.append([-v('m',z,y,q),-v('m',x,q,r),v('e',x,z,y,r)])
# E1485: m[y][x][p] & e[x,z,y,r] -> m[p][r][x]
for x in range(N):
    for y in range(N):
        for p in allowed(y,x):
            for z in range(N):
                rs=set()
                for q in allowed(z,y): rs.update(allowed(x,q))
                for r in rs:
                    t=mv(p,r,x)
                    c=[-v('m',y,x,p),-v('e',x,z,y,r)]
                    if t: c.append(t)
                    cl.append(c)
# exotic tiling scenario: K={0,1} degree 2, H={2,3,4,5}
if len(sys.argv)>3 and sys.argv[3]=='exotic':
    D=N//2
    tab={(0,0):2,(0,1):3,(1,0):4,(1,1):5}
    for (a,b),c in tab.items(): cl.append([v('m',a,b,c)])
    # O(0)={2,3}, O(1)={4,5}; I(0)={2,4}, I(1)={3,5}
    for b in range(N):
        cl.append([v('m',0,b,c) for c in (2,3)])
        cl.append([v('m',1,b,c) for c in (4,5)])
        cl.append([v('m',b,0,c) for c in (2,4)])
        cl.append([v('m',b,1,c) for c in (3,5)])
    # no other element has degree <=2 is not encoded; H elements have degree D: encode |O(h)|>=D via out-image vars
    for h in range(2,N):
        bound = D if h in (2,3,4,5) else 3
        img=[v('img',h,c) for c in range(N)]
        for c in range(N):
            # img[h][c] -> exists b: h*b=c
            cl.append([-v('img',h,c)]+[v('m',h,b,c) for b in range(N)])
        from pysat.card import CardEnc
        enc=CardEnc.atleast(lits=img,bound=bound,top_id=len(vid)+100000)
        base=len(vid)+100000
        for c_ in enc.clauses: cl.append(c_)
        # reserve ids
        mx=max(abs(l) for c_ in enc.clauses for l in c_)
        while len(vid)<mx: v('pad',len(vid))
print('vars',len(vid),'clauses',len(cl),flush=True)
s=Cadical153(bootstrap_with=cl)
t=time.time(); res=s.solve(); print('SAT' if res else 'UNSAT', round(time.time()-t,1),'s',flush=True)
if res:
    model=set(l for l in s.get_model() if l>0)
    M=[[next(c for c in allowed(a,b) if v('m',a,b,c) in model) for b in range(N)] for a in range(N)]
    ok=all(M[M[y][x]][M[x][M[z][y]]]==x for x in range(N) for y in range(N) for z in range(N))
    print('verified',ok)
    print(' '.join(str(M[a][b]) for a in range(N) for b in range(N)))
