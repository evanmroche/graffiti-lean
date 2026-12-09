import sys
from analyze import load
from collections import Counter
Tm=[[1,0],[0,0]]
def homs(M):
    n=len(M); R=range(n); hs=[]
    # backtracking over phi
    ph=[-1]*n
    def ok():
        for x in R:
            if ph[x]<0: continue
            for y in R:
                if ph[y]<0: continue
                z=M[x][y]
                if ph[z]>=0 and ph[z]!=Tm[ph[x]][ph[y]]: return False
        return True
    def rec(i):
        if i==n:
            if 0<sum(ph)<n: hs.append(ph[:])
            return
        for v in (0,1):
            ph[i]=v
            if ok(): rec(i+1)
            ph[i]=-1
    rec(0); return hs
if __name__=="__main__":
  for fn in sys.argv[1:]:
     c=Counter()
     for M in load(fn):
         n=len(M); R=range(n)
         d=[len(set(M[x])) for x in R]; k=min(d); D=max(d)
         hs=homs(M); a=len(hs)
         fib=Counter(tuple(h[x] for h in hs) for x in R)
         ones=tuple([1]*a); zeros=tuple([0]*a)
         Lset=set(u for u in R if d[u]==k); Hset=set(u for u in R if d[u]==D)
         f1=set(x for x in R if tuple(h[x] for h in hs)==ones); f0=set(x for x in R if tuple(h[x] for h in hs)==zeros)
         # degree as function of number of zeros in Phi(x)
         degmap=Counter((sum(1 for h in hs if h[x]==0), d[x]) for x in R)
         c[(n,a,len(fib),tuple(sorted(set(fib.values()))), f1==Lset, f0==Hset, tuple(sorted(degmap.items())))]+=1
     for kk,v in c.items(): print(fn,v,kk)
