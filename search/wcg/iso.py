from models import *
import sys
sys.setrecursionlimit(100000)
def degs(M):
    n=len(M); return [len(set(M[x])) for x in range(n)]
def isomorphic(A,B):
    n=len(A)
    if len(B)!=n: return None
    da,db=degs(A),degs(B)
    ia=[ (da[x], len(set(A[y][x] for y in range(n))), da[A[x][x]]) for x in range(n)]
    ib=[ (db[x], len(set(B[y][x] for y in range(n))), db[B[x][x]]) for x in range(n)]
    if sorted(ia)!=sorted(ib): return None
    f=[-1]*n; used=[False]*n
    order=sorted(range(n), key=lambda x:(ia[x]))
    def consistent():
        # propagate closure: for mapped x,y with f[x],f[y]: f[A[x][y]] must be B[f x][f y]
        changed=True
        stack=[]
        while changed:
            changed=False
            for x in range(n):
                if f[x]<0: continue
                for y in range(n):
                    if f[y]<0: continue
                    z=A[x][y]; w=B[f[x]][f[y]]
                    if f[z]<0:
                        if used[w] or ia[z]!=ib[w]: return False, stack
                        f[z]=w; used[w]=True; stack.append(z); changed=True
                    elif f[z]!=w: return False, stack
        return True, stack
    def rec():
        xs=[x for x in order if f[x]<0]
        if not xs: return True
        x=xs[0]
        for w in range(n):
            if used[w] or ia[x]!=ib[w]: continue
            f[x]=w; used[w]=True
            ok,stack=consistent()
            if ok and rec(): return True
            for z in stack: used[f[z]]=False; f[z]=-1
            used[w]=False; f[x]=-1
        return False
    return list(f) if rec() else None
def tpow(a):
    M=T
    for _ in range(a-1): M=product(M,T)
    return M
if __name__=='__main__':
    W=R
    for fn,a in [('k1_8.txt',3),('k1_16.txt',4)]:
        for M in load(W+fn):
            print(fn, is1485(M), isomorphic(M,tpow(a)) is not None)
