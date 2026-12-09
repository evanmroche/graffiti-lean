import itertools
def is_prime(n):
    if n<2: return False
    for p in [2,3,5,7,11,13,17,19,23,29,31,37]:
        if n%p==0: return n==p
    d=n-1; s=0
    while d%2==0: d//=2; s+=1
    for a in [2,3,5,7,11,13,17,19,23,29,31,37]:
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
n=3232819590
q=n+1
while not is_prime(q): q+=1
print("q =",q)
fac={2:1,3:1,5:1,7:3,11:1,13:4,q:1}
divs=[1]
for p,e in fac.items(): divs=[d*p**k for d in divs for k in range(e+1)]
divs.sort(); N=n*q; print("N =",N,"tau =",len(divs))
dset=set(divs)
best=None; arg=set()
# all sorted 4-tuples a<=b<=c<=d, product N: enumerate a,b,c divisors
for a in divs:
    if a**4>N: break
    r1=N//a
    for b in divs:
        if b<a: continue
        if b**3>r1: break
        if r1%b: continue
        r2=r1//b
        for c in divs:
            if c<b: continue
            if c*c>r2: break
            if r2%c: continue
            d=r2//c
            t=(a,b,c,d); hs=b*c*d+a*c*d+a*b*d+a*b*c
            if best is None or hs<best: best=hs; arg={t}
            elif hs==best: arg.add(t)
print("min half-surface:",best); print("minimizers:",sorted(arg))
