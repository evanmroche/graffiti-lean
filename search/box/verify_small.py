import sys
def check(n, fac):
    P=1
    for p,e in fac.items(): P*=p**e
    assert P==n
    divs=[1]
    for p,e in fac.items(): divs=[d*p**k for d in divs for k in range(e+1)]
    vals={}
    for a in divs:
        m=n//a
        for b in divs:
            if m%b: continue
            t=tuple(sorted((a,b,m//b))); vals[t]=t[0]*t[1]+t[1]*t[2]+t[0]*t[2]
    v=sorted(set(vals.values()))
    print("n=",n,"tau=",len(divs),"min=",v[0],[t for t in vals if vals[t]==v[0]],"next=",v[1],[t for t in vals if vals[t]==v[1]])
check(3232819590,{2:1,3:1,5:1,7:3,11:1,13:4})
check(7102504639230,{2:1,3:1,5:1,7:3,11:1,13:7})
# brute force without factorization assumptions for the small one: all a<=cbrt(n), b<=sqrt(n/a)
n=3232819590; best=None; arg=set()
a=1
while a*a*a<=n:
    if n%a==0:
        m=n//a; b=a
        while b*b<=m:
            if m%b==0:
                c=m//b; e=a*b+b*c+c*a
                if best is None or e<best: best=e; arg={(a,b,c)}
                elif e==best: arg.add((a,b,c))
            b+=1
    a+=1
print("raw brute force:",best,sorted(arg))
