from models import *
from iso import tpow
W=R
def k1data(M):
    n=len(M); r=range(n)
    d=[len(set(M[x])) for x in r]
    u=d.index(1); h=M[u][0]
    s=[M[x][h] for x in r]; si=[M[h][x] for x in r]
    return n,r,d,u,h,s,si
def tests(M):
    n,r,d,u,h,s,si=k1data(M)
    O=[set(M[x]) for x in r]
    K=all((y in O[x])==(s[s[x]] in O[y]) for x in r for y in r)
    K2=all((y in O[x])==(si[si[x]] in O[y]) for x in r for y in r)
    jn=lambda a,b: M[si[a]][s[b]]
    comm=all(jn(a,b)==jn(b,a) for a in r for b in r)
    assoc=all(jn(jn(a,b),c)==jn(a,jn(b,c)) for a in r for b in r for c in r)
    s2aut=all(s[s[M[x][y]]]==M[s[s[x]]][s[s[y]]] for x in r for y in r)
    saut=all(s[M[x][y]]==M[s[y]][s[x]] for x in r for y in r)
    # order of sigma
    o=1; x=list(r)
    while True:
        x=[s[t] for t in x]
        if x==list(r): break
        o+=1
    return dict(K=K,K2=K2,comm=comm,assoc=assoc,s2aut=s2aut,santi=saut,ordsigma=o)
for name,M in [('T',T),('T2',tpow(2)),('T3',tpow(3)),('T4',tpow(4)),('tw32',twisted()),('tw32b',twisted(5,2))]:
    print(name, tests(M))
