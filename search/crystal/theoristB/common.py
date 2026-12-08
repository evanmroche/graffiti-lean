import math, random
def isqrt(n): return math.isqrt(n)
def is_square(n):
    if n<0: return False
    r=math.isqrt(n); return r*r==n
def is_crystal_pair(a,b):
    return a>1 and b>1 and (a+b)**2 % ((a+1)*(b+1))==0
def B_seq(j, R):
    B=[0,1]
    while len(B)<R+2: B.append(j*B[-1]-B[-2])
    return B
def crystals_by_family(w, nmax):
    """yield (n, a, b, i) for family w with n<=nmax, via c_i recurrence"""
    c=[1,2*w-1]
    i=1
    while True:
        c.append((w-2)*c[-1]-c[-2]+w)
        n=c[i]*c[i+1]
        if n>nmax: break
        yield n, c[i], c[i+1], i
        i+=1
        if w==3: break
def all_crystals(nmax):
    out=[]
    w=3
    while 4*w**3 <= 2*nmax+100:
        for t in crystals_by_family(w,nmax): out.append((t[0],w,t[3],t[1],t[2]))
        w+=1
    return out
# factoring
def pollard(n):
    if n%2==0: return 2
    if n%3==0: return 3
    while True:
        x=random.randrange(2,n); y=x; c=random.randrange(1,n); d=1
        while d==1:
            x=(x*x+c)%n; y=(y*y+c)%n; y=(y*y+c)%n
            d=math.gcd(abs(x-y),n)
        if d!=n: return d
def is_prime(n):
    if n<2: return False
    for p in [2,3,5,7,11,13,17,19,23,29,31,37]:
        if n%p==0: return n==p
    d=n-1;s=0
    while d%2==0: d//=2;s+=1
    for a in [2,3,5,7,11,13,17,19,23,29,31,37]:
        x=pow(a,d,n)
        if x==1 or x==n-1: continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
def factor(n, res=None):
    if res is None: res={}
    if n==1: return res
    for p in [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]:
        while n%p==0: res[p]=res.get(p,0)+1; n//=p
    if n==1: return res
    if is_prime(n): res[n]=res.get(n,0)+1; return res
    d=pollard(n); factor(d,res); factor(n//d,res); return res
def divisors_from(f):
    ds=[1]
    for p,e in f.items():
        ds=[d*p**k for d in ds for k in range(e+1)]
    return ds
