import sys
from analyze import load
from collections import Counter
def ispow2(q):
    from fractions import Fraction
    q=Fraction(q)
    if q<=0: return False
    while q>1 and q.denominator==1 and q.numerator%2==0: q/=2
    while q<1 and q.numerator==1 and q.denominator%2==0: q*=2
    return q==1
def test(M):
    n=len(M); R=range(n)
    O=[frozenset(M[x]) for x in R]; I=[frozenset(M[y][x] for y in R) for x in R]
    d=[len(O[x]) for x in R]; k=min(d); D=max(d)
    Os=set(O)
    H=set(u for u in R if d[u]==D)
    from fractions import Fraction
    res={}
    res['C1']=all((O[x]&O[y]) in Os or not (O[x]&O[y]) for x in R for y in R)
    res['C2']=all(ispow2(Fraction(d[u]*d[v],n)) for u in R for v in O[u])
    res['C3']=all(len(O[x]&H)==k and len(I[x]&H)==k for x in R)
    res['C4']=all(ispow2(Fraction(d[x],k)) for x in R)
    res['C5']=(len(Os), Fraction(n,k))
    res['detOI']=len(set((O[x],I[x]) for x in R))==n
    return res
if __name__=="__main__":
    ms=[]
    for fn in sys.argv[1:]:
        if fn=='T32':
            from twist import M as M32; ms.append(('T32',M32))
        else:
            ms += [(fn,M) for M in load(fn)]
    c=Counter()
    for fn,M in ms: c[(fn,tuple(sorted(test(M).items())))]+=1
    for k,v in c.items(): print(v,k)
