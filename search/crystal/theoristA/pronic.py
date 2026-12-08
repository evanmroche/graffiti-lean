from gen import crystals
from math import isqrt
from collections import Counter
def factor(n):
    f={}; d=2
    while d*d<=n:
        while n%d==0: f[d]=f.get(d,0)+1; n//=d
        d+=1 if d==2 else 2
    if n>1: f[n]=f.get(n,0)+1
    return f
def merge(*fs):
    r={}
    for f in fs:
        for p,e in f.items(): r[p]=r.get(p,0)+e
    return r
def divisors(f):
    ds=[1]
    for p,e in f.items():
        ds=[d*p**k for d in ds for k in range(e+1)]
    return ds
cs=crystals(10**13)
stat=Counter(); ex=[]
for c in cs:
    m=c['m']; u=c['u']; w=c['w']
    f=merge(factor(w),factor(c['y']),factor(c['y']-1))
    ts=[t for t in divisors(f) if t>=2 and m%(t+1)==0 and t!=u]
    big=[t for t in ts if t>u]
    ok=[t for t in ts if m//(t*(t+1)) <= (t+3)/2 and m//(t*(t+1))>=3]
    okbig=[t for t in ok if t>u]
    stat['crystals']+=1
    stat['has t>u']+= bool(big)
    stat['has t!=u with 3<=w_t<=(t+3)/2']+= bool(ok)
    stat['has t>u with 3<=w_t<=(t+3)/2']+= bool(okbig)
    if okbig and len(ex)<15: ex.append((c['w'],c['i'],u,m,okbig,[m//(t*(t+1)) for t in okbig]))
print(stat)
for e in ex: print(e)
