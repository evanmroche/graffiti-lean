import sys
from analyze import load
from collections import Counter
def test(M):
    n=len(M); R=range(n)
    O=[set(M[x]) for x in R]; I=[set(M[y][x] for y in R) for x in R]; d=[len(O[x]) for x in R]
    tout=all(any(d[v]*d[b]==n for b in O[v]) for v in R)
    tin=all(any(d[a]*d[v]==n for a in I[v]) for v in R)
    # helly: intersection of all rows of P_v nonempty
    helly=all(set.intersection(*[set(b for b in R if M[a][b]==v) for a in I[v]]) for v in R)
    return (tout,tin,helly)
if __name__=="__main__":
    c=Counter()
    for fn in sys.argv[1:]:
        if fn=='T32':
            from twist import M as M32; c[(fn,test(M32))]+=1
        else:
            for M in load(fn): c[(fn,test(M))]+=1
    for k,v in c.items(): print(v,k)
