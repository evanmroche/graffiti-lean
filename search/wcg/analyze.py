import sys, itertools
from collections import Counter
def load(fn):
    ms=[]
    for line in open(fn):
        v=list(map(int,line.split()))
        if not v: continue
        n=int(round(len(v)**0.5)); ms.append([v[i*n:(i+1)*n] for i in range(n)])
    return ms
Tm=[[1,0],[0,0]]
def invariants(M):
    n=len(M); R=range(n)
    outd=sorted(len(set(M[x])) for x in R)
    ind=sorted(len(set(M[y][x] for y in R)) for x in R)
    tW=sum(1 for x in R for y in R if M[x][y]==x)
    idem=sum(1 for x in R if M[x][x]==x)
    central=all(M[M[x][y]][M[y][z]]==y for x in R for y in R for z in R)
    A=[[0]*n for _ in R]
    for x in R:
        for t in R: A[x][M[x][t]]=1
    paths=sum(A[a][c]*A[c][b] for a in R for b in R for c in R)
    # homs onto T
    homs=0; fib=[]
    for mask in range(1,2**n-1):
        ph=[(mask>>i)&1 for i in R]
        if all(ph[M[x][y]]==Tm[ph[x]][ph[y]] for x in R for y in R):
            homs+=1; fib.append(sum(ph))
    sq=len(set(M[x][x] for x in R))
    loops=sum(A[x][x] for x in R)
    return dict(outd=tuple(outd),ind=tuple(ind),tW=tW,idem=idem,central=central,bad=paths-n*n,homs=homs,fib=tuple(sorted(set(fib))),sq=sq,loops=loops)
if __name__=="__main__":
  ms=load(sys.argv[1])
  c=Counter()
  for M in ms:
      iv=invariants(M)
      c[tuple(sorted(iv.items()))]+=1
  for k,v in sorted(c.items(),key=lambda kv:-kv[1]):
      print(v, dict(k))
